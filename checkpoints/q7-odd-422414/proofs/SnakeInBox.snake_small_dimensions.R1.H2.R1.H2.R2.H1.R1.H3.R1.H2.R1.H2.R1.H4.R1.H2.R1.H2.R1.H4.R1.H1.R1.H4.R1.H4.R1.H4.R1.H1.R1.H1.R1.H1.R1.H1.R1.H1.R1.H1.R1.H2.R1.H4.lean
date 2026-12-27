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
private def s2573788 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695672337) (lf 133605361344659) (lf 1711438235534458972)) (node (lf 44532435656719) (lf 31339772796951) (lf 14832853149) (lf 3350935)) (node (lf 10537361549) (lf 12550840477) (lf 132506789404873) (lf 3252619)) (node (lf 32438747504683) (lf 12175328519691929477130) (lf 132507192107241) (lf 1966192))) (node (node (lf 11208351879) (lf 132503030833297) (lf 1540282755446358038) (lf 3187075)) (node (lf 10403111059) (lf 35737953558581) (lf 1827037) (lf 3539279)) (node (lf 12953329809) (lf 1581121) (lf 1630362445917470762) (lf 3473791)) (node (lf 129204361715851) (lf 14832738507) (lf 1666395641519816754) (lf 117660227125306))) (node (node (lf 1138699) (lf 63225878437907) (lf 2040021) (lf 3178789)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 133606435250403) (lf 3162467)) (node (lf 100617059377319) (lf 1745101) (lf 68726792478765) (lf 138548129792016)) (node (lf 1417357) (lf 1504253957957533710) (lf 68727329415221) (lf 128657222615126))) (node (node (lf 95118293082253) (lf 1089973376486105234) (lf 999920078253867210) (lf 3244337)) (node (lf 50029725442059) (lf 9150449853405299277976) (lf 131407143526567) (lf 3244397)) (node (lf 3825541159) (lf 7047028807) (lf 1135039063399170220) (lf 105563585773596)) (node (lf 1071953480082866342) (lf 50033618231379) (lf 2039929) (lf 133056611369066)))) (node (node (node (lf 9799024774) (lf 91880723694654925561987088) (lf 1744981) (lf 139104597410012)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 14832803997) (lf 3522881)) (node (lf 35736342732825) (lf 16980074653) (lf 128108608430249) (lf 3449251)) (node (lf 58827831894059) (lf 129207314768011) (lf 132507057660081) (lf 105564793733166))) (node (node (lf 13356032135) (lf 132504104607889) (lf 14430134471) (lf 3416479)) (node (lf 14161240211) (lf 35737953558553) (lf 1826977) (lf 3424599)) (node (lf 1482921) (lf 1441222253865271328) (lf 130307900334251) (lf 1179664)) (node (lf 1053944578930204810) (lf 15906513101) (lf 134706483585203) (lf 131953878499386))) (node (node (lf 5033517067) (lf 102816619602099) (lf 2039961) (lf 3309861)) (node (lf 118209782145171) (lf 106115288719529) (lf 1892455) (lf 3424615)) (node (lf 127005875314855) (lf 6912925767) (lf 139104396091627) (lf 102264782405656)) (node (lf 26941189349415) (lf 7583965257) (lf 13724936103172250435636) (lf 138552827412566))) (node (node (lf 25839664226311) (lf 7852204085) (lf 990912328639266970) (lf 3359031)) (node (lf 102814874558611) (lf 172627285393434) (lf 1071984270166769830) (lf 3408241)) (node (lf 11879653543) (lf 15638012103) (lf 16040943847) (lf 128653330300956)) (node (lf 1450033) (lf 63228026216531) (lf 1693423836756607032) (lf 136355548954736)))) (node (node (node (lf 4764852231) (lf 106114751783081) (lf 1745107) (lf 1949918)) (node (lf 1204243) (lf 100617327796375) (lf 9298154428528259072156) (lf 3293509)) (node (lf 1297071879269613592) (lf 16980123821) (lf 136904835670185) (lf 3219847)) (node (lf 10994736874783114616842) (lf 1679437) (lf 1085498367650955440) (lf 105565330604086))) (node (node (lf 40133852274697) (lf 32439284441139) (lf 999917328870719638) (lf 3547567)) (node (lf 954862087250813074) (lf 66524279136281) (lf 14832771233) (lf 3359067)) (node (lf 30239724216359) (lf 12953526433) (lf 1071986469458690250) (lf 105562780467216)) (node (lf 7315267629) (lf 15906480269) (lf 134156727763122) (lf 119859653066816))) (node (node (lf 10403045515) (lf 133602810945683) (lf 50033349713947) (lf 3244331)) (node (lf 963870386017198214) (lf 136901614297257) (lf 1612345848116297798) (lf 3342697)) (node (lf 127005338427527) (lf 127008023060679) (lf 139104127639725) (lf 128653061865496)) (node (lf 1360113478899417102) (lf 16174948557) (lf 139104664576213) (lf 136354072559706))) (node (node (lf 96216999387275) (lf 12148170901) (lf 68725718605901) (lf 3522871)) (node (lf 120409073885339) (lf 12550824091) (lf 62129454243913) (lf 3359091)) (node (lf 12416589993) (lf 1646729) (lf 1974385) (lf 1425454)) (node (lf 35737416622121) (lf 12470512453668838203410) (lf 16712114361) (lf 138555109113976)))) (node (node (node (lf 10134560903) (lf 132504104607919) (lf 2007253) (lf 8658034801)) (node (lf 5570256915) (lf 828762948696850582) (lf 778327) (lf 3408207)) (node (lf 12953329821) (lf 864793395117523100) (lf 1925227) (lf 3359103)) (node (lf 129205167038635) (lf 6241787981) (lf 64329148555315) (lf 131953610063926))) (node (node (lf 110512261243017) (lf 63225475784723) (lf 2040023) (lf 3178785)) (node (lf 47830433718291) (lf 35737953443865) (lf 63229100089443) (lf 3539291)) (node (lf 56628540203047) (lf 696397) (lf 1071985919098699946) (lf 128652524994576)) (node (lf 11611234445) (lf 6375956551) (lf 68727597867123) (lf 133053792796736))) (node (node (lf 13624369291) (lf 133603213598867) (lf 12765570287405265141786) (lf 3440943)) (node (lf 10330428900450345598984) (lf 136902151184553) (lf 131407277777123) (lf 3457387)) (node (lf 1035923583082487942) (lf 117661167575174) (lf 132507057627309) (lf 138548666662936)) (node (lf 131403519221927) (lf 14027399313) (lf 139104933028021) (lf 133056342933606))) (node (node (lf 95667176464518) (lf 1482901) (lf 12839492372788570325020) (lf 3440955)) (node (lf 981870491076804746) (lf 12953542837) (lf 66528037642313) (lf 3539315)) (node (lf 15637881001) (lf 7181279307) (lf 13577380161132188991568) (lf 1753174)) (node (lf 62126769446959) (lf 120410819158163) (lf 68727329366109) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 981902380739747986) (lf 16980549869)) (node (lf 44533509529617) (lf 30239992635415) (lf 139103053766869) (lf 3375425)) (node (lf 8117288054694580748428) (lf 16980074677) (lf 132506789404841) (lf 3375481)) (node (lf 58827026571307) (lf 129207314784459) (lf 132507192107217) (lf 1982578))) (node (node (lf 13355835527) (lf 106114751733905) (lf 1540282755446259734) (lf 3293443)) (node (lf 12013723795) (lf 31339772813337) (lf 14967087313) (lf 3293523)) (node (lf 864779649611399312) (lf 35737953509409) (lf 1630362445917274154) (lf 3506559)) (node (lf 129205167022219) (lf 15906480331) (lf 1666395641519685682) (lf 119859250413626))) (node (node (lf 2885804043) (lf 11289668611578937106450) (lf 1745049) (lf 3195173)) (node (lf 100615582834835) (lf 106115288719541) (lf 15705358563) (lf 3309923)) (node (lf 96218610196615) (lf 14228750536) (lf 68727060930637) (lf 85772107743256)) (node (lf 1941677) (lf 1504253957554880526) (lf 68727597867093) (lf 131955757547606))) (node (node (lf 112710479126669) (lf 1482805) (lf 8191345281055680184474) (lf 3162419)) (node (lf 50031738724379) (lf 1531963) (lf 1071984270166999238) (lf 3342701)) (node (lf 3825606697) (lf 7047094345) (lf 16175194347) (lf 117658213859356)) (node (lf 1071953480082866318) (lf 63227757764691) (lf 66528306077753) (lf 136355146301546)))) (node (node (node (lf 1105927) (lf 106114751783085) (lf 6241820755) (lf 1056863)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 16980353229) (lf 3547567)) (node (lf 35736342732817) (lf 12953493661) (lf 136905372803273) (lf 3473785)) (node (lf 58827026554891) (lf 119860459298954) (lf 1085498367919587536) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320616) (lf 14430134423) (lf 3449251)) (node (lf 14161436819) (lf 66524816023607) (lf 14966988961) (lf 3473751)) (node (lf 1482925) (lf 1441222253865205792) (lf 130307900137643) (lf 95667175669776)) (node (lf 1417261) (lf 14027432077) (lf 133605898215603) (lf 136351925076026))) (node (node (lf 10403029131) (lf 100617462112403) (lf 1117010369560772760) (lf 3326245)) (node (lf 118209782145159) (lf 106115288719513) (lf 57731273482279) (lf 3457383)) (node (lf 127004935774343) (lf 5839052807) (lf 132507057873101) (lf 105563317338136)) (node (lf 26941189349391) (lf 7583965201) (lf 139104933028083) (lf 126458467762266))) (node (node (lf 3154255887) (lf 11363716797751741530132) (lf 999919527894007962) (lf 3424567)) (node (lf 120407060603027) (lf 172627285327898) (lf 1071983720075411622) (lf 3441009)) (node (lf 12416524455) (lf 1712329) (lf 16040943791) (lf 131951865233436)) (node (lf 35737416622125) (lf 50033618214931) (lf 1693423836756508728) (lf 138554572243056)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 14832804051) (lf 8658067577)) (node (lf 3422740499) (lf 828762948696850582) (lf 1826911) (lf 3342661)) (node (lf 106113677893785) (lf 16980123805) (lf 1080992019110232232) (lf 3375485)) (node (lf 10994736881380184383498) (lf 5436448843) (lf 1085497268139327664) (lf 119858981978166))) (node (node (lf 92918464454791) (lf 63225610018867) (lf 1761493) (lf 3383707)) (node (lf 954862087519248530) (lf 35737953542169) (lf 1712289) (lf 3391835)) (node (lf 56628003282983) (lf 12953460897) (lf 1071986469458690218) (lf 117657408552976)) (node (lf 11068532859376786292748) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 126456722931776))) (node (node (lf 11476787339) (lf 102816619585683) (lf 12765570287955625001034) (lf 3457325)) (node (lf 1253401) (lf 136901614297241) (lf 1612345848116297766) (lf 3359083)) (node (lf 127005875298439) (lf 127007083520135) (lf 130307900154029) (lf 131951596797976)) (node (lf 1360113478899384334) (lf 14027432081) (lf 139104664576181) (lf 138553095848026))) (node (node (lf 96216999387271) (lf 16443154611) (lf 68725718605853) (lf 3211577)) (node (lf 120409073868947) (lf 12550758555) (lf 62129454243881) (lf 3391859)) (node (lf 11879653513) (lf 15638012041) (lf 62129722695729) (lf 1490998)) (node (lf 26941189333009) (lf 120410953392339) (lf 16712016057) (lf 26941189333009)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 16443482325) (lf 8658034753)) (node (lf 5570453523) (lf 101167352037526) (lf 1827035) (lf 3440975)) (node (lf 106113677861009) (lf 1135012671697354924) (lf 59930564976683) (lf 3383707)) (node (lf 129204227498123) (lf 7315529805) (lf 64329148424243) (lf 136351656640566))) (node (node (lf 900803498022609030) (lf 32439284424723) (lf 1761433) (lf 3244321)) (node (lf 47830433718279) (lf 66524816023593) (lf 194620672491619) (lf 3178845)) (node (lf 56628003266567) (lf 178126521466952) (lf 1941613) (lf 131951059927056)) (node (lf 15906218155) (lf 5033746447) (lf 66528306159701) (lf 136352327729216))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 122610379350227) (lf 3457327)) (node (lf 10805780631) (lf 136902151184537) (lf 128108608643239) (lf 3506539)) (node (lf 1035927981128999046) (lf 126457260597382) (lf 139104127393965) (lf 1277980)) (node (lf 96218744414351) (lf 16174948497) (lf 1117027414004367540) (lf 136354877866086))) (node (node (lf 95667109314694) (lf 2007221) (lf 14832853205) (lf 3473723)) (node (lf 1286173) (lf 12953542829) (lf 66528037642281) (lf 3277173)) (node (lf 15637749897) (lf 7181393995) (lf 13577380161132188991536) (lf 1785946)) (node (lf 62125695688721) (lf 133605361377491) (lf 14020102025498824900700) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 1089988771796639890) (lf 16980549853)) (node (lf 6493974569610265067656) (lf 1396146674501828646) (lf 139103053766861) (lf 3440961)) (node (lf 1318945) (lf 12550774941) (lf 136904835915977) (lf 3408249)) (node (lf 58827831877675) (lf 120410282221707) (lf 132507057856721) (lf 2031736))) (node (node (lf 11208417415) (lf 132504104607913) (lf 12617996332616565440534) (lf 3326211)) (node (lf 14161207443) (lf 66524279136309) (lf 14967087265) (lf 3359063)) (node (lf 160532187676712) (lf 1441187618644951072) (lf 1630361895557480490) (lf 3539327)) (node (lf 837765199746654346) (lf 13758980237) (lf 1666395090623021106) (lf 126456320278586))) (node (node (lf 5033287691) (lf 11289920813158069854226) (lf 2040009) (lf 3227941)) (node (lf 100615582834823) (lf 101717107974297) (lf 16242229475) (lf 3342691)) (node (lf 127005338443943) (lf 1630279) (lf 68727060930605) (lf 1245208)) (node (lf 15906218125) (lf 1712209) (lf 68727597867061) (lf 133055269191766))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 999920078253867162) (lf 3309875)) (node (lf 50031738707987) (lf 32439015923739) (lf 1071984270166999206) (lf 3285391)) (node (lf 7046832169) (lf 14027399367) (lf 16175194343) (lf 119857237147676)) (node (lf 1071953480082833550) (lf 63228026200147) (lf 1693423836756607080) (lf 138554169589866)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 7852433491) (lf 25636634718)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 14832738461) (lf 3178821)) (node (lf 35736342700049) (lf 16980123829) (lf 136905372803241) (lf 3539321)) (node (lf 58827831861259) (lf 128656552321162) (lf 1085498367919587504) (lf 136351119769646))) (node (node (lf 13745036271623) (lf 8855234388183685070992) (lf 14430036119) (lf 3482023)) (node (lf 29139004497941) (lf 31339772715033) (lf 1810641) (lf 3490135)) (node (lf 12081004712) (lf 11806492703664302850080) (lf 131407411962027) (lf 100065222246416)) (node (lf 3288703019) (lf 15906611405) (lf 134156727894226) (lf 138550948364346))) (node (node (lf 11476770955) (lf 133602945179827) (lf 1794139) (lf 3326247)) (node (lf 963853893275631750) (lf 136902151184567) (lf 57731273252903) (lf 3539303)) (node (lf 100617059360903) (lf 6912794631) (lf 132507057873069) (lf 119856968712216)) (node (lf 26941189316623) (lf 62127843418129) (lf 136905641320661) (lf 128657491050586))) (node (node (lf 3154239499) (lf 12416622771) (lf 1810525) (lf 3473719)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 1908841) (lf 3457393)) (node (lf 11342766217) (lf 15638077641) (lf 16040911023) (lf 136349911810076)) (node (lf 26941189365777) (lf 63227757748243) (lf 16712114409) (lf 136355683172466)))) (node (node (node (lf 79187223900077411688054791) (lf 132503030849705) (lf 16443416787) (lf 8658067569)) (node (lf 5570224147) (lf 101167352135846) (lf 6376087639) (lf 3162443)) (node (lf 10805813401) (lf 16980025501) (lf 1117020816129196200) (lf 3391869)) (node (lf 102816082665643) (lf 6241755211) (lf 1990771) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 32439150206995) (lf 16711868629) (lf 3522823)) (node (lf 1237015) (lf 66524816023605) (lf 122060556337312) (lf 3440987)) (node (lf 56628540153895) (lf 106115288670369) (lf 1071986469458493610) (lf 119856431841296)) (node (lf 11879686315) (lf 5436432455) (lf 133605831098546) (lf 128655746220096))) (node (node (lf 13624270987) (lf 133603213631667) (lf 12765570287955625000986) (lf 3359023)) (node (lf 31338296188951) (lf 136902151184565) (lf 1612345848116068390) (lf 3391851)) (node (lf 819750800968704134) (lf 127008023044231) (lf 139104396091597) (lf 133051108442136)) (node (lf 1360112928808026126) (lf 132505178579089) (lf 134706483601589) (lf 128658296356966))) (node (node (lf 79174434898054) (lf 1515701) (lf 68725718556701) (lf 3359035)) (node (lf 120409073868939) (lf 102816351084699) (lf 66527500755017) (lf 3424627)) (node (lf 15637815465) (lf 1663051) (lf 62129722499121) (lf 1523770)) (node (lf 62125695688745) (lf 133605092925651) (lf 136905574121656) (lf 62125695688745)))) (node (node (node (lf 13355786375) (lf 106114751766673) (lf 47834326425623) (lf 8657969217)) (node (lf 10403094675) (lf 100617260679318) (lf 1827031) (lf 3457359)) (node (lf 10805780625) (lf 1135009372759752860) (lf 58830516477995) (lf 3408255)) (node (lf 102816082649227) (lf 7315628109) (lf 63228563054643) (lf 138550679928886))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 16711868617) (lf 3293473)) (node (lf 47832447000599) (lf 66524816023577) (lf 194621209362531) (lf 3318163)) (node (lf 56628540137479) (lf 1679561) (lf 68727060930667) (lf 133050571571216)) (node (lf 1450157) (lf 1504253957957566534) (lf 66528306159669) (lf 138551351017536))) (node (node (lf 7453250302387237781643) (lf 1089973376620331187) (lf 121510733439179) (lf 3506479)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 128108608413863) (lf 3539307)) (node (lf 1035927981531652230) (lf 1646665) (lf 1080994218401956012) (lf 100066027552796)) (node (lf 131403384938639) (lf 1080978823225868432) (lf 1135041812513849524) (lf 138553901154406))) (node (node (lf 44531361898509) (lf 1499191) (lf 14832853197) (lf 3506491)) (node (lf 51129505521691) (lf 12953542813) (lf 13282196226605859799080) (lf 3309941)) (node (lf 8560118009301034123400) (lf 6107521035) (lf 13577380161132188794928) (lf 1884262)) (node (lf 35737416605713) (lf 120410953375891) (lf 1711438235534524524) (lf 35737416605713))))) (node (node (node (node (lf 1204363) (lf 62126769446929) (lf 1089990970819895442) (lf 16980484317)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 16980353237) (lf 3473729)) (node (lf 18143888220177) (lf 16980074669) (lf 136904835915945) (lf 3424633)) (node (lf 32438747488267) (lf 129206375243915) (lf 132507057856689) (lf 2064508))) (node (node (lf 13355901063) (lf 132503030800529) (lf 14967038163) (lf 3350935)) (node (lf 12013756563) (lf 35737953558569) (lf 1827025) (lf 3408215)) (node (lf 1417385) (lf 1441222253865271344) (lf 131407546245323) (lf 85771570872336)) (node (lf 1053937981860438154) (lf 14832771277) (lf 134706483716275) (lf 128655343566906))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 1646745) (lf 3260709)) (node (lf 118209782161559) (lf 136901614297269) (lf 16242262243) (lf 3359079)) (node (lf 100616656707719) (lf 5839069255) (lf 13429788193594314162220) (lf 100065759117336)) (node (lf 1433647) (lf 7583965261) (lf 13724918087124272185396) (lf 136353804124246))) (node (node (lf 1171471) (lf 7852171315) (lf 999920078253801626) (lf 3391797)) (node (lf 50031738707979) (lf 172627285393450) (lf 1044962122311188646) (lf 3375473)) (node (lf 7046897705) (lf 1646791) (lf 16175194287) (lf 126454307012636)) (node (lf 1071952929991475342) (lf 63227623530515) (lf 13872528070710125199416) (lf 133057014022256)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 7852499029) (lf 1958111)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 16980353181) (lf 3227973)) (node (lf 1297054836503805968) (lf 12953428125) (lf 132506789159081) (lf 3187075)) (node (lf 10994520702001000833034) (lf 128657491845258) (lf 1085498367919390896) (lf 102266795671606))) (node (node (lf 22541666230281) (lf 1466419) (lf 118211661586583) (lf 3514795)) (node (lf 86321931657363) (lf 66524279136297) (lf 1810593) (lf 3539287)) (node (lf 1368103) (lf 12953526449) (lf 131407411765419) (lf 102264245534736)) (node (lf 7315234859) (lf 14832738445) (lf 134156727894194) (lf 117660629778496))) (node (node (lf 13624254603) (lf 133603213615283) (lf 51133398278171) (lf 3162411)) (node (lf 963870386017198226) (lf 101717107875993) (lf 56631493189671) (lf 3211625)) (node (lf 127005875364007) (lf 56630687883271) (lf 139104127639757) (lf 126454038577176)) (node (lf 1360113478899417126) (lf 62127843385361) (lf 136905641320629) (lf 131956025983066))) (node (node (lf 3154239495) (lf 1482931) (lf 68725718605909) (lf 3506487)) (node (lf 120407060603019) (lf 12550824107) (lf 66528037642343) (lf 3482023)) (node (lf 15637749927) (lf 1908937) (lf 1080995317913796782) (lf 138548935098396)) (node (lf 62125695688749) (lf 63228026183699) (lf 136905641238713) (lf 138554706460786)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 1810645) (lf 8658067521)) (node (lf 3422773267) (lf 101167352135830) (lf 778331) (lf 3359055)) (node (lf 10805813393) (lf 16979959965) (lf 1117024664621220008) (lf 3416479)) (node (lf 129204361732267) (lf 7315497035) (lf 64329148555347) (lf 128655075131446))) (node (node (lf 110512261177481) (lf 63225878454323) (lf 1761481) (lf 3490073)) (node (lf 30238247673875) (lf 66524279119897) (lf 1859683) (lf 3490139)) (node (lf 30239724199943) (lf 106115221553312) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 1417387) (lf 5436399631) (lf 2007157) (lf 131954281152576))) (node (node (lf 11476885643) (lf 133602945163411) (lf 12765570287955624935450) (lf 3408175)) (node (lf 10330428900450345598996) (lf 106115288604825) (lf 1612345298024710182) (lf 3441003)) (node (lf 1035927981531660455) (lf 126458200129735) (lf 139104396091565) (lf 136349643374616)) (node (lf 97318524510375) (lf 16174948553) (lf 139104933028053) (lf 131956831289446))) (node (node (lf 95667176464522) (lf 16443187381) (lf 68725718491165) (lf 3391803)) (node (lf 837755303000948874) (lf 102816283967642) (lf 66527500754985) (lf 3506547)) (node (lf 12416524425) (lf 6107537483) (lf 70926084153393) (lf 1572928)) (node (lf 35737416622097) (lf 133605361361107) (lf 2072701) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 1540282755446358086) (lf 3162371)) (node (lf 12013707411) (lf 1515577) (lf 14967070935) (lf 3490127)) (node (lf 12953329817) (lf 1135012671294636188) (lf 1630362445917470794) (lf 3441023)) (node (lf 129205167055019) (lf 14027432139) (lf 1666395641519816786) (lf 105565599039546))) (node (node (lf 900812294652559497) (lf 63225610002451) (lf 16711868569) (lf 3326241)) (node (lf 47832446984211) (lf 66524279021593) (lf 194621209395299) (lf 3514795)) (node (lf 10847144912192706764806) (lf 1745097) (lf 68726792478797) (lf 136349106503696)) (node (lf 15906250925) (lf 1504253957957566478) (lf 68727329415253) (lf 119861129461846))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 122610245066955) (lf 3522863)) (node (lf 1269787) (lf 9150418326558640242840) (lf 131407143526599) (lf 3178861)) (node (lf 1384489) (lf 5436416071) (lf 1135037413930401964) (lf 102265050841116)) (node (lf 792729753094504590) (lf 1728595) (lf 1135043461982617780) (lf 131957099724906))) (node (node (lf 26940249612303) (lf 31339772796967) (lf 16980353243) (lf 3522875)) (node (lf 10805813403) (lf 16980123835) (lf 136905372803303) (lf 3342709)) (node (lf 1400875) (lf 7181262859) (lf 13577380161131920359472) (lf 1917034)) (node (lf 62126769446957) (lf 133605092909203) (lf 1711438235534524508) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e260fd82070f11 0x1e2439581f90e61 0x1e261b583428e57 0x1962363c71b0d8d) (w 0x1a0a3f9c6c90e12 0x18c434447f58e36 0x1fde38487068d13 0x1c2437547f98d0a)) (q (w 0x1c1e2bf86eb8e0e 0x19523fdc4c109c5 0x1ffe38187fd8e36 0x1832400c4ef0bc9) (w 0x1c62401c6330e32 0x1c6c33a48058e36 0x1b2e31686ca8ceb 0x5ac14b480789ae))) (q (q (w 0x20143814809853a 0x1952405c60d100b 0x5bc28b46558fea 0x203e1cf8788901b) (w 0x1c64408c71b0dcd 0x79a409c60d0afe 0x4e40e74815833e 0x3140a6829a902f)) (q (w 0x206e3fe86e69033 0x1c9240ec7230c19 0x1dd240fc60d0c62 0x742410c771033e) (w 0x1dc43ba88238312 0x209e12c8008904b 0x1904331c70f0cc5 0xa12122c125048a)))) (q (q (q (w 0x9dc2ef48298556 0x184c2e285fc9057 0x7d427d857a905b 0x20c600d803c905f) (w 0x1bae2f586eb0af5 0x15340f180550a69 0x96a419c197041e 0x15242c5483584da)) (q (w 0x12d4208880e906f 0x20e624d846708ca 0x1eb241dc5cb0b61 0x1e7a41ec7bd05fa) (w 0x20f641e83130612 0x1e1a319c6330e25 0x1a7241fc7770626 0xf04390869d8dde))) (q (q (w 0x89419b48418c1a 0x1a7e35f869e9087 0x18ac335465d8cba 0x3ac07780088cd7) (w 0x3a40768008908b 0x1ac638d86b081db 0x19da33ec62f0cf9 0x19f435b48478e2e)) (q (w 0x3b442287a28cfb 0x1ac63588712908b 0x212619b81bd0639 0xcec425c6270d25) (w 0x1c7c306484d8c96 0x207e40f86708e3f 0x213e24584870685 0x196a428c14f03c1))))) (q (q (q (q (w 0x1a1c0e988538c5a 0x215e24c877890ab 0x17a2334c71b0cd1 0x19a434148598ff2) (w 0x8bc17446698512 0x18be317866e90b7 0x11fc25a880f08c1 0x1c24354485d8936)) (q (w 0x1a9638d86a490bf 0x183432d86ef0e41 0x197a430c1d30cb7 0x217c34d465f8c62) (w 0x21961e0842310c7 0xd0a433c14f0539 0x1c5c38a4869890a 0x19cc388864290d7))) (q (q (w 0x8440964673824a 0x21be105812c90db 0x4b2438c68d0675 0x189c325487385ae) (w 0x8444374627824a 0x21be0ce80088c97 0x14d243ac19f03c1 0x172c2d74877833e)) (q (w 0x21ee260853290f3 0x1aca43ec3d7109d 0x184c3dd46b38e2e 0x186c3c2487f8c2e) (w 0x1f1a441c7771103 0x15542c748858c36 0x22261f4877a910f 0x222e0a2850309d1)))) (q (q (q (w 0x1aaa446c3110259 0x224626a888f8d96 0x18ac35484230ef1 0x9bc14a46a98cb2) (w 0x225632581d91127 0x192a432c8650ef1 0x13a2449c14f1126 0x79a44bc14f0ada)) (q (w 0xfa43e54899829e 0x1fd438c489b8fb2 0x135238cc60d0656 0x19cc16047f589de) (w 0x19ce25c877e8583 0x9c4059489d8f06 0x9c60ce81e28167 0x145244fc5590b15))) (q (q (w 0x22862c7858d06da 0x228e0a0821103c9 0x1642391c6bf0e45 0x1bb2452c36b06de) (w 0x229e2bf862d8c5a 0x22a602c8535098d 0x22ae0db81c30a69 0x1b4a456c3a90ac1)) (q (w 0x22be38186d38e36 0xb7a458c18905d5 0xcb2459c1270256 0x215419648b583ee) (w 0x1bd242ac60b03ee 0x22de33c86f58e12 0x157a38dc71b0de1 0x22e62c8858d0752)))))) (q (q (q (q (q (w 0x4e43e548bb82f2 0x18cc37848bd8f26 0x1bc613a831c8c67 0x187a45fc1b50259) (w 0x432088c18e1e 0x60c0c588c3824a 0x231e2dc8784918b 0x1c0a379c7170de5)) (q (w 0x6240ea48c98e36 0x231e46387869197 0x187e310861f0001 0x168a310c86b0dd1) (w 0x6d40d446e98b72 0x233e38b8656919b 0xaac3ab48d18cee 0x4a418e48d38552))) (q (q (w 0x6243c648d5824e 0x8f4176478d8f56 0x18c6318867e91af 0x135a33fc53b0c01) (w 0x19d438948d98272 0x15c02c853891b7 0x237e29d853291bb 0x238602980550a71)) (q (w 0x14ca471c4ef0bd5 0x204434b48e58a92 0x20462a486088d2f 0x17aa473c2ab0eed) (w 0x120c43447ff8ffe 0x176a474c46110d3 0x3cc23248eb8832 0x1b6637786d891db)))) (q (q (q (w 0x9ec30448ef8cf6 0x6dc0de81e291e3 0x23d60b481e291e7 0x23de304827b0bb5) (w 0x148a47cc23d05d1 0x23bc17548fb8312 0x1c5c36a48ef8a46 0x23fe2c4855c91fb)) (q (w 0xb9a480c4b90a49 0x206c0e849038c62 0x233e46786d49037 0x1a52482c1390509) (w 0xdc404746958e1e 0x1e2c0fb873a86e3 0x241e0e381f90f17 0x238a3c5c72b0f15))) (q (q (w 0x14f430049098c16 0x243615887ba9217 0x1b2429283b909ad 0x1964314862b0daa) (w 0x12e40c481d50cae 0x18ae1fd846a8c53 0x1b2236ac53d0af9 0x11f41a146c98e12)) (q (w 0x243e20b83428e13 0x162c2c781750a29 0x10cc21b83429223 0x245622283429227) (w 0xb8248bc8c90bd1 0x23242d14919824e 0x1c2248dc5b90bd2 0x12e43da470988f6))))) (q (q (q (q (w 0x9b416e491d8f66 0x247e36c852285bb 0x742490c4cb0af5 0x249633d892390a6) (w 0x249e14b816b02b1 0x9d419b4929853a 0x4a4095822d1257 0x24be373857c925b)) (q (w 0xcec00088c10d19 0x2306137825a8d1b 0x24c62b6856b0985 0x24ce118823b1185) (w 0x181449ac27b0bbd 0x24e61eb8342926f 0x112a49dc2550539 0x12d249ec33d0682))) (q (q (w 0x95417b493f901e 0x213642681249283 0x12d24a1c1bd066d 0x1064304494586d6) (w 0xf442c18343128f 0x252631882e88b07 0x1d8e3df80e30ec5 0x119a4a5c36706b1)) (q (w 0x16b24a6c4850706 0x15a443d494f8836 0x324065800890f7 0x11ac1d0846492a3) (w 0x29c17880f692a7 0x255e12a85b492ab 0x12d24acc24b052d 0x17a24adc12107a6)))) (q (q (q (w 0x16e4402c60d100a 0x114c359871c92bb 0xdf4346495f8c1a 0xd94274496186ee) (w 0x1641c6436586da 0xca24b1c46508c2 0x16a42ed49658c2e 0x2164194496784e6)) (q (w 0xeb42af48598c36 0x149417285a492d3 0x25ae112858c85cb 0x16424b6c53d0a3d) (w 0x183c49f496f89fe 0xfac1f0868c927f 0x1c86390860c92e3 0x110c1a149738dde))) (q (q (w 0x13b42c84975888e 0xcb42f5897783d2 0x110448a4979857a 0x24e61e88938922b) (w 0x16442c581bf12d1 0x22c00b803c92f7 0x23d40f3497d811e 0x25fe2a7853091eb)) (q (w 0xa1a4c0c2550b5d 0x18bc356481f903e 0x260e2a6812c8c5f 0x13924c2c2d90259) (w 0x26260a489878a06 0x18324c5c223066d 0x263e38b898d8e3a 0x264e2fe89918e2a))))))) (q (q (q (q (q (q (w 0x1c8e30687230d59 0xa6a4cac1bb0349 0x1c724cbc147059e 0x17ea38ac7150e2e) (w 0x1a4c19d45fb9322 0x1c760a3812c8d27 0x17f24ccc177066d 0xd041c5499b8e26)) (q (w 0x15840a58986933b 0x1afc3564987825a 0x183438a86008d5b 0x267e0d188268e2b) (w 0x19c24d0c0070349 0xac440f46718d16 0xa7c19b49a3817a 0x269e0bc8336934b))) (q (q (w 0x26a601480270535 0x15e4376c9730dd9 0x26ae405880092e7 0xa5c4d6c02502b1) (w 0x4a44d649af852a 0x107a4d6c295052e 0x202c2f549b18692 0x18424d9c2b11017)) (q (w 0x13bc26849b58ac6 0x26e60b8829a936f 0xa5a4ddc2c90529 0xdd429c49bd814a) (w 0x27060a484e4937f 0x9342d749c38a0e 0x15a430849c58b9e 0x1a3e347833a938f)))) (q (q (q (w 0x2726272802906b1 0x203427549cb89c6 0x263c33b480d89c6 0x96a4c7c2eb0cef) (w 0x172c30449cd85de 0xe0c23e8460939f 0x274e0b7851293a3 0x27562e7824d0b61)) (q (w 0x16b2348c6910675 0x9cc2ef49d7896e 0x19324ecc5ad0b6a 0x4b219dc33b1096) (w 0x1afc35b464d8a1a 0x212e2b189108d6f 0xe2a241c4830c11 0x276e299853100b6))) (q (q (w 0x182233bc67705d1 0x277e2e889dd890e 0x18224f0c4170969 0xd241de49e3909e) (w 0xbbc0db81a493cb 0x27a624d861093cf 0x27ae21c85ed1395 0x162a4f6c0a30011)) (q (w 0x4bc26949ef89fe 0x27ce154832c93e3 0x27d614b80250529 0x2ca418c16d1061) (w 0x127c31540b3813e 0x1e2e190878a8c57 0x200249bc41b126d 0x3144cb48018c32))))) (q (q (q (q (w 0x20ce2b38832932f 0x224a417c619105d 0x12b42c14893865e 0x27de30b87188b07) (w 0x2432c85710c9 0x189400046238c46 0x5631a80148003 0x492312c6410249)) (q (w 0x191409246358c86 0x190e32381248c83 0x6ca092c6490249 0x199c13541b38ca6) (w 0x1836392860c84d7 0x6ca135c71704d5 0x1afc31b41b38dde 0x5634580148c6f))) (q (q (w 0x193a322c70f0d81 0x1c4431a46478e1e 0x190638086408c6b 0x190a324c7010d1d) (w 0x1af431e46438dca 0x193e35e86a28c7b 0x1a42311c6bd0c45 0x1a0431f46538d7a)) (q (w 0x634080008c7f 0x23fa333c41512cd 0x185c19346818752 0x1a3e19788948d17) (w 0x160a348c0571151 0x223c268458387ae 0x1af60a9825a8d47 0x2ac00483550805)))) (q (q (q (w 0x1b060db812c8d7f 0x1a62372c37b13c9 0x14542c846998d66 0x1bbe2af81bf024e) (w 0x17f2380c0e305d1 0x6c0ac470f90d6 0x1c5e1bd84588e23 0x257a392c6b31319)) (q (w 0x15544f1488f86f6 0x100c05585ae912b 0x13d427b884c9153 0x14052892891ff) (w 0x259e0db81a692bf 0x279600380a905ee 0x17fa4fcc8030d05 0x15f24fdc8030e26))) (q (q (w 0x89409649fd8dda 0x218c1e149ff843e 0x280e2aa89109403 0x16d24a7c413129d) (w 0x1842502c5af082a 0x6fc2af4a078aca 0x1572504c58b0b22 0x27764ee8a0b8386)) (q (w 0x1c96071872508ad 0x38c30086b108ad 0xd144064a0d88e6 0xd2c1a3868c941f) (w 0x275e1ef89d69423 0xa6a509c0a50805 0x5e428b4a1582a6 0x43624a178536)))))) (q (q (q (q (q (w 0x286e08b84b49433 0xcb250ec48d07a6 0x7a41954a1f93f2 0xcb43fc85ea9443) (w 0x288e1ef85b08ff3 0x15f2512c5070259 0x6144264a278796 0x1c5629e87149453)) (q (w 0x28ae2fa84db0529 0xa524fec53d13f9 0x259c4a04a2d82d2 0x28be1cf846092cf) (w 0x258a518c3550861 0xb544c24a3387ee 0x27e64fc8328946b 0x11524d2c1e91349))) (q (q (w 0x28de2ff87010b36 0x158251cc53b0a61 0x28f629c8a3b8376 0x28fe1a5834712c1) (w 0x107c28f86d90d55 0xfa41bd83490972 0x2004457896c9483 0x27a2457c5b90972)) (q (w 0xc2c0964a438ac6 0x15142a1884c948b 0xcdc0de822c8a8b 0x21061a48840948f) (w 0x1822524c2750259 0x37c2324a4b9416 0x293e2eb8608949b 0x28de23980e3146d)))) (q (q (q (w 0x1ad24afc0ab12bd 0xd142184a518dea 0x2956011843094a7 0x1b8a52bc1bd0259) (w 0x105c4a346e38c4e 0x296e110812c94b3 0x296447b4a5d844e 0x298619e89da94bf)) (q (w 0x298e2c7836d0b19 0x1fea532c3b509a1 0x13044ec47fb8ad2 0x108c00683c294cf) (w 0x13042984a698696 0x16b2536c56914d7 0x16ba537c5d107ea 0xe541de4a718ba6))) (q (q (w 0xe8c1c64a738732 0xa06140824294eb 0x14c253bc2230259 0x184253cc54b0706) (w 0x8a419b4a7b893e 0xef4022838094fb 0x158c41b43818782 0x29fe0658a30906f)) (q (w 0xe561ce83950a3d 0x2762540c6270da1 0xe242334a83929e 0xd40be4a8581ea) (w 0x13ac1b484e4950f 0x177c41589ac9513 0x29ac1d089da935b 0x9bc12f4a8b8982))))) (q (q (q (q (w 0xdbc41b4a8d85ee 0x1a0c1964a8f86d6 0x119c05484049523 0x11f41c189d11527) (w 0x12d254ac49b0682 0x37c42d4a979272 0x1a2a42dc4650b62 0x100a54cc2050576)) (q (w 0x107a54dc38b000e 0x2ac4f24a9d87be 0x2a7e1a4842293cb 0x151415d8205064d) (w 0x18042ff85c50b86 0x12742198a969543 0x15942808a089547 0x155447b4a09867a))) (q (q (w 0x2a9e1c68466954b 0x258c20280070152 0x2aae12a82949553 0x14c429c83ad1475) (w 0x190432881909477 0xe0434a88708323 0x194601481548703 0x138a34ac5550c11)) (q (w 0x982328c4e50ca2 0x21c614e829b04da 0x10d621e84350685 0x272a556c0570349) (w 0xcda557c4e306ce 0xe9c3c442db85b6 0x152c2c54ab1882e 0x2a4e54984609567)))) (q (q (q (w 0x119255ac54f0685 0xb1c2fa40eb81d6 0xe0c4bf4ab78bb2 0x153c179853692ff) (w 0x25fc3078383129a 0x2ae62b484c4929b 0x63e3128647031d 0x2aee38f86f50b3d)) (q (w 0xa7251cc3751471 0x9ec2ee4abd84a6 0x2b06168812c957f 0x252a561c939106d) (w 0xfa44d84ac5804e 0x2ace49c8ab29363 0x16d2391c7231361 0x15bc3084ac78802))) (q (q (w 0xeb41d184609593 0x28560628a149597 0x134254eca9d0b59 0x15544e74acd8d96) (w 0x22a42d64acf8686 0x2b4612a89ae9153 0x2b4e25f86450c49 0xd0a56ac1750a25)) (q (w 0x13fc0ac4ad78a96 0x99c2e44ad98a1a 0x163a56dc59f0b4a 0xd0a56ec54d0442) (w 0x2b7e4348a4f949e 0x2b862e082330b41 0x2b8e1a1854f11ed 0x1192572c5b90bfd)))))))) (q (q (q (q (q (q (q (w 0xc340964845908a 0x189a574c31115cf 0x134a102c1ff040a 0x912575c4f7026a) (w 0x1bf42e34aed84ca 0x29641a14aef8ca6 0x1bba578c549151e 0x70c2c746ef8746)) (q (w 0x1bbc4884af3843e 0x25ae281896a8ddf 0x3aa57ac25905ed 0x104420340eb8802) (w 0x138c1b7880c880f 0x1bde35686f695ef 0x282a552c3411549 0x108257cc6090752))) (q (q (w 0xfa420f4afb87d2 0x2bfe277857e95fb 0xbaa580c5b910b1 0x11f45494b038cfa) (w 0x2b8a582c9150872 0x8bc14a4ae3909e 0x2c2651a85f4960f 0x213a585cab10c11)) (q (w 0x2c3e25a8b0d888a 0x1b6a588c54f0c11 0xeb42c546db8d3e 0x90430f4b138686) (w 0x18242f6858a962b 0x10642ee4b178aaa 0x17d258cc5f50bbb 0x170c2a24b1b84f6)))) (q (q (q (w 0x38c22a4b1d8b8a 0x2c86260880c963f 0x2c8e01280a50011 0xbda592c2bd0f35) (w 0x13bc4534b27833e 0x2cae26085389653 0x1512596c37b08ad 0x15f2597c4f909f6)) (q (w 0x25c1224b318a86 0x2cd615a83289667 0x2cde19482690bfd 0x2ce60f581f10c49) (w 0x2cee24684890685 0x221a159c2b30651 0x7c4092488787aa 0x9bc17b4b3d83d6))) (q (q (w 0x106420885ac967f 0x2d0e03981e49683 0x78a5a2c4b709c5 0x16260cf88770b12) (w 0x78a5a3c4c11681 0x10442014b49841e 0x79446681e69697 0x119c0548460919b)) (q (w 0x11045598914969b 0x2d460a284e4969f 0x1492509c4111425 0x28044d84b5386f6) (w 0xe8c1c54a018692 0xcda5aac5390a66 0x29125abc22305ae 0x13bc3fc4b59861e))))) (q (q (q (q (w 0xdcc4be47f983f2 0x56a5adc08f02f6 0x130451e4b5d82de 0xdbc1a14a3d94d6) (w 0x93c2e785ae96bf 0x275e4eb896c96c3 0x4b25b1c14503c1 0x2d9e17d8b6585f2)) (q (w 0x7425b4c1bd0b1d 0x38c4584b6b83f6 0x22c446d890a96db 0x2dc609781d296df) (w 0x2dce093820f1141 0x232640088c90b3d 0x206e36a81891035 0x2dd61a1841708c9))) (q (q (w 0xcb25bbc4930c21 0x9cc12d46698cd2 0x17f25bcc5b50b5a 0xd9c1ad4b7b8a82) (w 0x2df61fe835b8862 0x16d25bfc3fb0b69 0x2e061fd85ad04e6 0xfec5c0825b0b69)) (q (w 0x2dd64a98b749707 0x19a25c2c14f0535 0x5bc0aa46698552 0xb9a0aac4e309d6) (w 0x265429848d191a2 0x233c29149958a72 0x5ac1308296919f 0x2e1e43881590252)))) (q (q (q (w 0x4ce09d81331185 0x1cba09dc4b90b3d 0x8f42d14b8983f6 0x2e3629d85349717) (w 0x168a323c6470c49 0x197c0e745a38de6 0x2e4611e8284971f 0x73a4f9c1f913e5)) (q (w 0x72417346558caa 0x2e562b189949727 0x14da55fc605157d 0x2e5e1c18467075a) (w 0x7525ccc1c30ac1 0x8c27548d191a2 0xd445ba4b9b8042 0x7dc1954b9d8862))) (q (q (w 0x2e360bf8b8c973f 0x73c173812f160d 0x1012583c65f0c62 0x13fc2724ba18826) (w 0x2e9611882e69747 0x1f3256bc8a515ad 0x14f42fe4ba78972 0x2eae25c85a09753)) (q (w 0x17d25d6c5cb1301 0x14da5afc83516be 0x18241d0826f139a 0xbbc29b4baf8a9e) (w 0x119a22ec60908ba 0x18425d8c5390c1e 0x2ec2293c52708be 0x149c177860705e2)))))) (q (q (q (q (q (w 0x22a42fa883508ba 0x2ebc1a1843506de 0x172c2d785ad0156 0xc1c096445d9682) (w 0x14cc1d185388a4f 0x2ec60358728975f 0x1dda5d9c43910ad 0xd241e04bb583f2)) (q (w 0x2ee61e5857e976f 0x27325ddc65b03a9 0x2ac1b785130252 0x21824e6c5af0b5a) (w 0x10e445448618272 0x2ebc3078b97177b 0x2efe5a0836f0686 0x19a24f9c61d13e5))) (q (q (w 0x2f430e81f90272 0x1de43bb877d0e8a 0x2efa334c7810ee6 0x2ac094825b05e2) (w 0xdbc4e685130b5e 0x11f423349cd8b5a 0x19a25dfc49b0706 0x14dc2a9812d05b2)) (q (w 0x2efc25a82f5020a 0x1dc448a87090706 0x126c22486110ad6 0x17d441a826d088a) (w 0xfec2d780ab139a 0x24143b846698b5a 0x241617d8984906b 0x19a65a086691779)))) (q (q (q (w 0x271c213849b1151 0x6924c2cb410b5a 0x15c17a825b0256 0x203c1d484670a6e) (w 0x16b405584ad122a 0x18442b58b410b5e 0x19a64c28669094e 0x261629b82ef0b5d)) (q (w 0x19a65a086691779 0x22944e6c1710be9 0x66409683430a22 0x117c5af853916c2) (w 0x158c21388a914f2 0x2ac5a08669136a 0x14ca213c5af0b5a 0xf0a334c5630a9a))) (q (q (w 0x1de25afc7d70692 0x2e642994bbd8692 0x240c3064bc1975e 0x7840db81a89207) (w 0x77c2b6815a9787 0xd243be4bc583c6 0x2f261e58728978f 0xa725e5c1950259)) (q (w 0x2dca5e6c14d018a 0x28144154b738ace 0x159c0f04bcf8b5e 0x2f4e0db82f697a3) (w 0x13aa5eaca8906b1 0xd243d74bd78982 0x5ac0f04bd98f66 0xd142754bdb82e2))))) (q (q (q (q (w 0x11ac4a9838c97bb 0x2f860e1860897bf 0x2f8e0f381971199 0x14ca5f2c55716e5) (w 0x2f9e2b581970aa2 0x14525f4c56b0c21 0x24e42c84beb86de 0x2fbe2b288a497db)) (q (w 0x12f25f8c5490b19 0xef25f9c6270d8a 0x53414e4bf586f6 0x2fe62b58b5497ef) (w 0x130a5fdc56909d1 0x1e525fec5630aca 0xeac0324bff8972 0x19fa1d5c085011a))) (q (q (w 0x67c5fc4c0190d6 0x20562b5881497f3 0x1242511c5b71445 0x2514601c33d067e) (w 0x301e16c8336980b 0x22e2604c53d0efd 0x302e5e88567033e 0x303624d849d0805)) (q (w 0x4b4607c1431685 0x30460ca819d0012 0x304e03980710011 0x1dea608cc1103c6) (w 0x305623684731072 0x50c60bc07303bd 0xf641a14c198426 0x940f24c1b87a6)))) (q (q (q (w 0x307e3078c1d803e 0x27b2610c1bb0259 0x308e14d8295183e 0x309610a820f0259) (w 0x274a613c1970cd1 0x17744e9c5f506de 0x2d161a28b449853 0x183c0dd81bf03c1)) (q (w 0x79402981a89857 0x5ac0938bdb185b 0x13bc2bd4c2f82e2 0xa02619c1f91863) (w 0x2822140c2650126 0x2042504c33f1272 0x15942c64c3584f6 0x251c49c4c3789fe))) (q (q (w 0x251e2ab83d7109e 0x3da61cc49b12c5 0x159428a4c3b80b2 0x17d261ec58f0b26) (w 0x29043bd4c3f84ea 0x2fbc307877d1552 0xd0c3bf8783114a 0x48c5874bef8ef2)) (q (w 0xbfc52e860f0612 0xf442aa8593162e 0x2c3428689150892 0x2452620c303025a) (w 0x225628585ed112a 0x24522ecc5d9187d 0x310e3048c3f8aaa 0x14ec2aa843517dd))))))) (q (q (q (q (q (q (w 0x2fbe5d988370b26 0x8bc11e82950ee5 0x74432b884705ce 0x7a452e81691762) (w 0x159c3b8818917de 0x175c3ba88370efe 0x310c2e587830be2 0x2fbc58b891497df)) (q (w 0x17d42eb8938962f 0x16325f7cb1702e2 0x2c5c2c18bef187e 0x2c3444a8c41025a) (w 0x1dea2ecc8950bb2 0x22743be489586f6 0x185429e8972962f 0x10d621a8b4a92e7))) (q (q (w 0x5e45f7c36f0a2d 0x6242904c418be6 0xdbc1b387fa9887 0x311e21d8744988b) (w 0x95c3b988050562 0x1dec1c384970012 0x18642a7897f14d6 0x16dc5a3878513b2)) (q (w 0x13042b485b50b5a 0x312e28384e49893 0x51412d80071729 0x4b428184e50292) (w 0x14e451e81bb133e 0x2e56260856914da 0x31262268c490715 0x1dec5cec49f1739)))) (q (q (q (w 0x140c1ac87811892 0x6940a284e51512 0x16c2608569025a 0x94405380a3036e) (w 0x163a624c0050156 0xa6a52bc50314ae 0x295c50b4c4d82f2 0x276445485d304b6)) (q (w 0xe2c1a0839f0d7e 0x272c01380290a56 0x3124004835306aa 0x1afe2b484c100b6) (w 0x175412d8c4d0d81 0xe0c1a183f70b5a 0xa401389cb0d7e 0x3124004835506a6))) (q (q (w 0xbbc02d84c10ad2 0xd6400284028d7f 0xd541ff80088d83 0xd0c1c186c0942f) (w 0x276c200800894af 0x285c52b833d06a6 0x16c35f85b5140a 0x1afe26085690a56)) (q (w 0x1004624c3890011 0x19740e94a9b9536 0x16b430189d8989f 0xcfc1a883531536) (w 0x15a435f8baf0a66 0x2e741ac4c518982 0x2e7600280a70146 0x272c09386690a2d))))) (q (q (q (q (w 0x2e740048355130e 0xfdc2d685d50ba2 0xd0c50285330712 0x15a435f8baf18a2) (w 0x184c4c94b9d8982 0x29bc2d687870b6e 0x125c001835907ea 0xd0c5ce877b0716)) (q (w 0x14cc5d7853b18a2 0x1e1426085690d7e 0x16b42ea8b948d7f 0xd0450283f514de) (w 0x2f3c14b43f58982 0x4a428b8651049a 0x52462684e494df 0x177c09685af04b6))) (q (q (w 0x153c4ec842f14de 0xd641fa83430a96 0xc00381a10346 0x1afc29c8a6d0376) (w 0x2762217c4c10ad2 0xd5450b83f5156a 0xfd635f8a6d0982 0xd0c360854f13b1)) (q (w 0x10bc1fa8b470982 0x261a217c6bf14da 0xfdc2d685d50ba2 0x1a9420f43f78682) (w 0x1ca41e585790dce 0x18640ba83df0112 0x153c3c0851713b2 0xd0c53c83b10752)))) (q (q (q (w 0x13b45cd801d07ee 0x1de442b89cb06b2 0x6ec29d8785068a 0x15a435f853914da) (w 0xfd21fbc42f0982 0x10bc1fb862b00ae 0x13042b486bf0a72 0x141c61043f586ce)) (q (w 0x295c4e58baf14da 0x15a450b83670686 0xfd42e785cd0982 0x5144cf81a487ef) (w 0x4b428384e50052 0x6dc1fa84c10ad2 0x17342b48343175e 0x13042da83f50b9e))) (q (q (w 0x109a1fbc3f706ce 0x1304217c5af049a 0x295c22f899c8c57 0x15a45f189c7132a) (w 0x109a35fc4c10b5a 0x18ac09686bf04aa 0x2e6c01489cb0a0e 0x285c055800906a6)) (q (w 0x15a41fb85ad0b5e 0x21ea1a9c3f50982 0x270c0968551036e 0x172c22e85af049a) (w 0x16b21fbc4c10ad2 0xe245d78007086a 0xd4c0cd85690a72 0xd0a21ac4c107ea)))))) (q (q (q (q (q (w 0x10d42e6845d86ce 0x270c096819b175e 0x15a41fa8353049a 0x2ebc22e44358982) (w 0x17342e7825b133e 0x1c00184c10ad2 0x109c21a83f506a6 0x10d61fa84c1086a)) (q (w 0x2ebc1a183511535 0xd4c00185690a72 0x130421a8a050b6a 0x28f419e89ea88bb) (w 0xfdc1a9845d00b6 0x13041fa84350b5e 0x22941a145518ad2 0x5a456b85508c57))) (q (q (w 0x29b4096850709ca 0x173c22e805b0336 0xd4c21a85af140a 0xd4e260856907ea) (w 0xfd62a585010685 0xfd428b833d1479 0x28142e784358ba6 0x554096824d0b5e)) (q (w 0x16c0d0819b14da 0x15a4275816f0006 0x66e1a987fb0982 0x69405581510011) (w 0x173c5b085ad0b5e 0x240a881a488bb 0x16b42d780ab049e 0x15442ea84348aa3)))) (q (q (q (w 0x6ec295812d08ba 0x13042b484eb02de 0x10d60cd83530ff6 0x154222ec11f0eed) (w 0x1304275812b04f6 0x15462b4819b06a6 0x142f7829702a9 0x10542d484030bbe)) (q (w 0x5bc2a8812d032e 0xd4c2758b230ff6 0x10560cd84c10ad2 0x2ac2eac6bd0011) (w 0xe0c21c84148bdf 0x28142ef85050686 0x29ac0cd85ef0b5e 0x4b42fb8199086a))) (q (q (w 0x15a4275816f0aa2 0x10561a987fb0982 0x1754002825702a9 0x298428b450589d6) (w 0x10543c385cb086a 0x14142da84010b5e 0x4b40cc819b032e 0x15a4275816f0aa2)) (q (w 0x17561a987fb0982 0x2ee22f7c9470b1d 0x7ec0e787fd0dce 0x245cd80890e52) (w 0x175430c836d06e6 0x1e142f787810a2e 0x16d420a87870b96 0x6643b885050b5e))))) (q (q (q (q (w 0x4b40da81b9032e 0x5fc0cd84350aa2 0x13ac0b7812f09da 0xd4c3fd84c10ad2) (w 0xfdc2a48af68337 0x13040cd853306a6 0x2ebc5cc436d8ad2 0x13040cd853306da)) (q (w 0x9bc502436d8ad2 0xdb433483f5025a 0xd4c3fd84eb02de 0x15a4260819b0a66) (w 0xc4017884c8337 0xc61668294805f 0xd4e25c88070e41 0x8441b6c2c9066d))) (q (q (w 0x16a4055826087ef 0xd2426a441584e6 0xcfc1a083dc886b 0x154613982948a0b) (w 0x222eac56d1131 0x18cc2fe46bd8192 0x14e02981e08c67 0xa6c14a80a304c1)) (q (w 0x7840a788a08d7f 0x201e09381b70386 0x25d2029c05303c9 0xf6c5d8487b867a) (w 0x251e0cd87829133 0x22e42fa841915ad 0x2bec37b85a4930f 0x5bc0f246f787d2)))) (q (q (q (w 0x143445c499d82ea 0x27ae0a2812c933f 0x15b43084a178986 0x20e6240883894af) (w 0x1a02530c4370e11 0x10ac5094681837e 0x29ae20d8abe9427 0x21da536c56314f1)) (q (w 0x15944f748778ad6 0x29be08d8b5693df 0x120a4b5c56512d5 0x185c19544838ba2) (w 0x222e2b2888a94f3 0x2b9236ac6150da9 0x18544854a9b8c26 0x2ad624a8afa9217))) (q (q (w 0x2fc255fc56d16c5 0x32c5fb4ad78ac6 0x1b9624b86e495cb 0x2cd24d8c4971361) (w 0x18646194afb8c26 0x1c8e24b8722966b 0x16225a7c563169d 0x18545b745898ac6)) (q (w 0x267e093899e96af 0x25724d5c6191355 0x1264534495d8c26 0x2ace2b18ab294d3) (w 0x2cc259bc617166d 0x11045824b318c2a 0x25e630d8978960b 0x1de03b800300f1))))))))) (q (q (q (q (q (q (q (q (w 0x1e6067800501a1 0x2bf2067c49b13a1 0x185c5cf40d1892a 0x28f62b48a3c93a3) (w 0x2a2a447c497111d 0x15a45904a8b8ad2 0x280624c8a0095fb 0x2902590c6171205)) (q (w 0x126c5824a418932 0x1fe630e87f8960b 0x16ba40dc6151035 0x29525b1ca050bbe) (w 0x5344384a55803e 0xc00280f696df 0x2e560b584e881ef 0x27225ccc2d51635))) (q (q (w 0x134a4e4c7fb0982 0x13745ae4b9d8972 0x6ec0d444dd8052 0x4b25cfc1e100a6) (w 0x2fde1648bf18586 0xe2a2afc33d0abd 0x9bc14b4c33873e 0x9840028158989b)) (q (w 0x314e1a487dc98a3 0xa6a403c567100d 0x157c28a4c55803e 0x315e4d887788abf) (w 0x16d262cc14f13a5 0x2a2428b4c5b8152 0x4843944c5d89ca 0x1dfa630c3cb18bf)))) (q (q (q (w 0x13bc3f84c63832e 0x253c4544c658fba 0x14c402d81a498cf 0x131c2714c698a66) (w 0x31ae27085ae89c7 0x17d2636c1690d7d 0x9cc14b4c6f89fe 0x17d43c24c718bea)) (q (w 0x14cc5d7856098e7 0x1f6427787ec98eb 0x2f565ea84ea98ef 0x17fc63ccb1d0c01) (w 0x1f142dc87c898f7 0x17be2ab85ee8f8b 0x2f4263ec49b14ad 0xdcc01e4c7f832e))) (q (q (w 0x320624d8466807b 0xa5a641c3b100c9 0x9545e74c85818e 0x2d8c0a484c2990f) (w 0x322e12a8aab1913 0x2ee2646c48d1225 0xf2c36a4c8f89de 0x324e1e785449923)) (q (w 0x325656881691555 0x1cf264bc2490259 0x16e43f34c998796 0x11cc3e84c9b8fd6) (w 0x13bc2f34c9d8eda 0x32861fd85ac993f 0xcdc17d82f914ed 0x328e40c800894ef))))) (q (q (q (q (w 0x188648586210da9 0x2ae629a8ab90a6d 0x9545558025052d 0x51c64b8296994b) (w 0x1440044ca7804a 0x1d6a654c01f0142 0xd9c4874cab88e6 0x2b9435e43678862)) (q (w 0x243e58b85a08d7b 0x33258bc02118a9 0x23ca62ac4390892 0x79a656c2f700a2) (w 0x6f40294caf829a 0xbdc05082969963 0x32d62b585389967 0x32de40a856b11c1))) (q (q (w 0x14ca65cc0c70e89 0x1ca20dfcc75037e 0x2f242bf4c7583f6 0x157e2af88b89793) (w 0xa5a65dc49b0ef5 0x53c14a4cbd8192 0xa6c0a48c96997f 0x11cc65d4cc1852e)) (q (w 0x184c4c88a9a9987 0x115451185fe9323 0x200c35b87131447 0x331e24b8cc5903a) (w 0x332644e84ef09a5 0x2afa665c50d1631 0x66c3bf4ccd8422 0x2c62668c783199f)))) (q (q (q (w 0x3332669c2d90a0e 0x47c19b4cd5833e 0x53c5ea4cd785ae 0x336e11e828699b3) (w 0x2b02319c6330b41 0x27942d84cdd858e 0x33860b5812c99bf 0x208a671c2c90259)) (q (w 0x92c14a4ce580d6 0x62446788228497 0x339e18885d8919f 0x23ba674c5cb0be9) (w 0x159432848ef8312 0x23962b188e499d7 0x1dc2675c4ff19d5 0x6243cb4ced8ace))) (q (q (w 0x38c3ad4cef8f1e 0x2fd624b8bf499e3 0xbaa38bc4970e2d 0x19741df4925924a) (w 0x2e3c306465d83a2 0x1e6c09c87da971f 0x33d62b284e499e7 0xfec4a9836708c9)) (q (w 0x24c453d4367893e 0x33e630a872099ef 0xa6a67dc1f90655 0x8ec1454cfd994e) (w 0x33fe1d885608477 0x1f525c5c3e91715 0xf041df834906f6 0x241c39587b69a03)))))) (q (q (q (q (q (w 0x34160b8822a9a07 0x96a683c53d1885 0x5cc1154d09800e 0x287a0b9c08b010e) (w 0x15ac5564a1f8556 0x25362988537129a 0x69a556c2550b61 0x2462685c9310a5a)) (q (w 0xf2c4fe49198256 0x2c0c22b4d0d8c2a 0x343e10286fe9607 0x4b2688c95f0805) (w 0x171a689c20d0426 0x14e2687c2691a1e 0x165435f4d158712 0x346636184bc9a2f))) (q (q (w 0x346e2dc85c517e5 0x73c0e8800f027d 0xabc1528626827f 0x34760a0812c855f) (w 0x17f2656c19d1959 0x134a68fc57b0bc6 0x78a690c4ef0272 0x2e6c1ac4d238342)) (q (w 0x9c25cdca8909d6 0x1b64290427180e2 0x349e0a681e49a4b 0x163a625c1451895) (w 0xf6c2c743f587ea 0x34ae47f84d29a53 0x2ee2696ca1d12e9 0x28142014d2f840e)))) (q (q (q (w 0x4bc1454d318b6a 0x180428d84569a67 0x34de22089389a6b 0x288e43586b31445) (w 0x21ca69cc30f0259 0x44c1858337061e 0x21ce2b386108227 0x192a69dcc2d157d)) (q (w 0x44e0898d3d8616 0x2b5a69fc12f03bd 0x845ae4d418a06 0x103620685c896bb) (w 0x2a5a2e4c49b08c9 0x110c60d4d438882 0x19da6a3c4b51a8b 0x2b5c6174d49847a))) (q (q (w 0x327a56bc1790ace 0x7e44fb4c2f8c32 0x3536037861e9a97 0x134c26b836109f9) (w 0x22941d683429a9f 0x2d6c2c948a58b1e 0x354629e857a96b7 0x240a6a9c47d1229)) (q (w 0x7ec36a49038312 0x12d424689149aab 0x168420685a49aaf 0x191437f84bb081b) (w 0x2c226acc6250c4e 0x6040e74d5b8a0e 0x357e055825a9abb 0x15246b0c5630b1d))))) (q (q (q (q (w 0x286e1ed8a1a9ac7 0x139a452c4171149 0x2f526b2cbfb098e 0x65c29a4d678982) (w 0x35ae0c482e69ad3 0x2bb26b6c24d135d 0x2bb617582e7012e 0x27b26b7c0610115)) (q (w 0x2e1414a8053183a 0x9cc6144c1d829e 0x85456b4d7193a6 0x308e0298c2295af) (w 0x226b9c4b90b49 0xdbc56a4d758186 0xdbc2894ad599d2 0x270255bcab71aef))) (q (q (w 0x93453849c182f2 0x1b8e37185469af3 0x204a6bdc1f90e31 0x1b446a7481389de) (w 0x9d414a4d7d8c4e 0x126c5034d7f84de 0x360e28783429b03 0x1afa47dc37b11f5)) (q (w 0xf644274d858282 0x351e08e8d469b0f 0x362624489391aad 0x1632492c1891249) (w 0x8644d74987930e 0x7426c5c2cd09fe 0x363e0fb8d8d80d6 0x222374c3e90dd1)))) (q (q (q (w 0x7943b84a219442 0x7a4033812f039a 0x364e28685909b23 0x91e3298665048d) (w 0x2362332c3050259 0x14344c34d958692 0x16ac2134d97844e 0x6f461b4d998b52)) (q (w 0x141c2744d9b8386 0x200c34188b49b3b 0x234c5928746916b 0x234c486874a8e8f) (w 0x243605e874491a7 0x792592c1990cd1 0x22a26cfc1411372 0xc0c0964da18b96))) (q (q (w 0xb140964da3860e 0xd4a6d2c297059e 0x36a609c8da78692 0x36ae39f82ab0e59) (w 0x36b6195832903ee 0x29d26d7c2ab13f1 0x1dfa53ac05b0a56 0x369e3c1877d1b4e)) (q (w 0x36be3b98daf0f09 0x313e09c8c4f176d 0x22de47c88b71715 0x1afa6d8c22f0ced) (w 0xa7c14d4db38292 0x36d60e9832d025e 0x358a6dbc1491555 0x8846b74a5b94b6))))))) (q (q (q (q (q (q (w 0x36e664b89ae9adf 0x3e26ddc061010d 0x4b26dec003000a 0x18c0814dbf84e6) (w 0x1e363c687e29b83 0x2bba443c60f110d 0x183c56e4aef86c6 0x370e597857e95bb)) (q (w 0x371614b80c31a61 0x13926bdc61d1af5 0x371e307817902d6 0x2d525cdc60f1735) (w 0xd244db4b558c1e 0x372e0628d749b93 0x4b221ac1390869 0x1e026e6c3050602))) (q (q (w 0x6245a94dcf83f2 0x365e3078d969ba3 0x8f46e9c3e90b49 0x1c460b687109bab) (w 0x375e2c681c31171 0x31a2502ca050f05 0x37663078533036e 0x2e4e11e8b931721)) (q (w 0x376e2d68d5f0b5d 0x31ba6eec23d0f05 0x39c3114ddf8b9e 0x173c2fa4de181ca) (w 0x11a61ef84689bc7 0x2f726f2c33d15f9 0xf8c3464bdd825e 0x37a60e1858c9bcf)))) (q (q (q (w 0x2e726f5c175117d 0x2e443ba4ded8272 0x231c2d04def8272 0x327c3d54df1847a) (w 0x20926f9c7a50f52 0x5a42724df59762 0x183c16b833702ea 0x31d663a87809bef)) (q (w 0x16ba6fcc65f03a6 0x37f61378dfb84f6 0x197c6ffc8250efd 0x31d43b88bb10c1a) (w 0x6243ef4e018ee2 0x8945b34e038f52 0x624583860c9c0b 0x4a4095822c9c0f))) (q (q (w 0x1e1c40d8780845b 0x6244684e098eea 0x2e265c487a891a3 0x163a705ccf1131d) (w 0x27d46ba4c019802 0x1c043ba4d75852e 0x141c67486be9c1b 0x15244b54e0f8292)) (q (w 0xb24161888c9c23 0x364e1128d929c27 0x2c6270acccf0ef9 0x4a40b481751556) (w 0xb244214e178592 0x386e6bf86be9c33 0x1f243e387c50bfd 0xa5c0a980cc8f8b))))) (q (q (q (q (w 0x1da270ec9af052a 0x27140964e1f9a72 0x2aac56882fb09c2 0x259a710c611059a) (w 0x28457a89570a5a 0x524066800712be 0x2aac6528611052e 0x1524634496784aa)) (q (w 0xc442628e238ac6 0x7c49d4e25940e 0x51c20080cc9c4f 0xb244dd82970b6a) (w 0x10c4014835a9c53 0x2d044ec40298536 0x16c420c882a9c57 0x106c4b14e2d87f6))) (q (q (w 0x26ea717c82b0682 0x130a644c1291912 0x24ec1668c8709c2 0x118a718c255052e) (w 0x25743f3446386ea 0x6243f24e338fd6 0x4a46d94e358f5a 0xb3417d8db89b67)) (q (w 0x38ce71987e89b73 0x38de16481291995 0x202a71cc5cb13a5 0xb245ac4e3b89de) (w 0x89428188b89c7b 0x9340964e3f824e 0x31d46fa4e41935e 0x33c41744df5838e)))) (q (q (q (w 0x1dec5bf8e289c87 0x263c4818cf1045e 0x39043bf81890626 0x71c18889b517fa) (w 0x2232714c6110eea 0x38dc6dc4e458592 0x9c216894a9c8f 0x39260c48b8e885b)) (q (w 0x15f24acc0c312b1 0x1bb45dc4dc39b86 0x49c18e46ed83f6 0x393613789ae9c97) (w 0xc72727cbb103a1 0xcdc4a182231ada 0x26bc62886be9adb 0x39460e38e4098a3))) (q (q (w 0x1f9c3ef8c9b1755 0x1f542dc8ba89ca7 0x1f663eb87dd0fb2 0x1e0272ac1490259) (w 0x5245b34e578e2a 0x17ee29e85fa9cb3 0x184417c84e116c5 0x262a72dc2551556)) (q (w 0x28ec549498b8236 0x2c6251dc3410706 0x18b46aa4e5d9636 0x1d9447d87689aab) (w 0xa742708bce9cbf 0x37a610f8de89cc3 0x1db43f68a370fa1 0x1cfa731c7ab0fe2)))))) (q (q (q (q (q (w 0x5ec01e4e6580d6 0x320e0e28c82807b 0x340a67fc1c519fd 0x15944c44d03838e) (w 0x2cae2b48b2a9313 0x34ba5dbc499176d 0x183c6cf4d2f8c3a 0x31c61638c709b3f)) (q (w 0x334a4e4c5691391 0x15b460e4cd38252 0x362e2868d8a983b 0x308a618c6191861) (w 0x339c71b4c238c1e 0x313613a8c4c9c6f 0x383a66fc25919bd 0x49c6cb4e0f85a2))) (q (q (w 0x340624a8d009b2f 0x2c626d4c4991b51 0x4a46454e67859a 0x126624c8da69917) (w 0x2a826d3c6131b85 0x125c5964aa18c3a 0x27762e889dc965b 0x1bda6e1c1291c1d)) (q (w 0x186c50f4495892a 0x27f630a89fc8def 0x28ea4a6c54f1299 0x394c3eb4a1f94da) (w 0xd045534a3b8fd2 0x2a9e5ef84050826 0x31b252ac40714a9 0x71c2b7422d845a)))) (q (q (q (w 0x6d60da81a69c1f 0x1da21b6c22306d9 0x394e481867701c6 0x17142e182bf1925) (w 0x17942f5857b0afe 0xf1427685929927 0x208c5db84d103d2 0x2eda734c06b0692)) (q (w 0x2ea43c346978d2e 0x1c4c46387810efe 0x271c3be4ba99006 0x2ea446387811356) (w 0x12625d4c7850f06 0x16841178295025e 0x1c7c37a877d113a 0x26d4402829f140e))) (q (q (w 0x1de43c18ba9118e 0x31d468644998f0a 0x2f1a5d4c7290f02 0x2f1a5d4cba9140e) (w 0x2ea65d4877f0336 0xa5c2d8847b1055 0x37c3bd822f08ca 0x6244588b6d05ce)) (q (w 0x1dfc3088e310eea 0x31d42778c929057 0x66c4da877d0f02 0x107c05a83df1056) (w 0x1b9c3818ba90846 0x183440186ad0c62 0x1d143948787103a 0x20ae3bc875b0f0a))))) (q (q (q (q (w 0x12625d4c331052d 0x47c09081191056 0x1ca47348c749057 0x310c29d8d8d1c63) (w 0x1a7c3bc8729113a 0x1b2c306865f103a 0x1dfc0c487210db2 0x39a65038df49b1b)) (q (w 0xbfc3ba8d8d0efa 0x1dfc306865f0242 0x323c3be4d8d9056 0x4b437382c91b66) (w 0xc3463a87811006 0x363418882ff1c4a 0x484394882b038e 0x11fc4544c8f8f0a))) (q (q (w 0x14ec2db89df0c12 0x31d43c08c311356 0x38961988e289b1b 0x1b9c261877d1b1a) (w 0x47c64782ff1006 0x39a441587850242 0x1dfc17f860d0cbe 0x2ee2415c82b0242)) (q (w 0x13bc63086978d2e 0x1df463a87811762 0x323c415819b136a 0x1de43c281210e52) (w 0x118412b8c3a9057 0x2ee2647c5b508ca 0x1e046c6c72918ea 0x397427687210c5a)))) (q (q (q (w 0x48416681c71c8e 0x14ec7184e299056 0x22740c48c43160e 0x2a5448a4e318efe) (w 0x1c4c51b877b1c62 0x1b2c36c86b70c62 0x1df43ad88530d3a 0x200c3c387830eea)) (q (w 0x38a4390881d0c1a 0x20ac0908119059a 0x1e042768d509c53 0x1e1c1668e5d18ea) (w 0x1c84316877f140e 0x38a44158121138e 0x31844204d518ef2 0x1df409087811762))) (q (q (w 0x35444158ce70ef2 0x38a617f8d509083 0x31d43bf8e490ee9 0x271c71486bf025e) (w 0x339c18682cd1082 0x21066a881211056 0x259e16689671c41 0x27141178e4b135d)) (q (w 0x1dfc3ba818905ce 0x71c261860d0c62 0x1a745db4d51859a 0x1df43c08cf918c2) (w 0x26d45d887790f0e 0x259c09081191aa2 0x71c41584491082 0x2c1c5038c749aa3)))))))) (q (q (q (q (q (q (q (w 0x18343bf87750312 0x4841668d51138e 0x20ac224884112ce 0x31d47034d51838e) (w 0x2452703c77f0eea 0x18247038e218a9e 0x354467385cb095e 0xb340e3884112ce)) (q (w 0x20ae41584490242 0x1c1a420ce1916cd 0x112a383c5eb078a 0x24f41ee896793c2) (w 0xcdc1168a469aa3 0x1dbe071876e845b 0x38a667c862d1b4d 0x38c62c9836f12cd))) (q (q (w 0x391e405895d18c9 0x1dec3c18cab1321 0x12d44078a929c93 0x351c23e89749c97) (w 0x39a62218a969cbb 0x6f417c8e170259 0x4a40ba8e669c2f 0x39b65ac831c9cd7)) (q (w 0x256c1d7807b010d 0x387400389151836 0x110422485f5007a 0x35fc4d78153059a) (w 0x291c736826f04f6 0x39ac70b81bd038e 0x126441582cd066e 0x9ec6c585f4807b)))) (q (q (q (w 0x314270ec2cd04de 0xf470e8e6709fe 0xb3419b8e171cd6 0xf641581c70932) (w 0x31b619b8c6d0259 0x108c55a83490f95 0xbfc1888c6c9cdb 0x384c415803d061a)) (q (w 0x3864446403d807a 0xcea737c30d1c27 0x1b54291813f0726 0x213209fc53d0312) (w 0x170c27d84f9079a 0x17a464989fd0b8a 0x1eb43d4872f0f4e 0x1c0c37387490f56))) (q (q (w 0x170c09f433b9006 0x319427d84ef09f2 0x200c373880b100a 0x1c84429898d11fa) (w 0x14f44908d069ce3 0x2e3c73887f10fb6 0x23f440186e70312 0x38ec3ea4921931a)) (q (w 0x2fca490c9210fc6 0x14f4683882f105a 0x20bc0358740905f 0x23f440187130dce) (w 0x214c41184c9131a 0x214c4118e650e42 0xf343294bf38e42 0x13ec27c81251b4e))))) (q (q (q (q (w 0x17a440585c50b86 0x2fcc3f187e50e72 0x1c0c373827d1242 0x33943ef43cd9006) (w 0x214c19d83cd0e76 0xf2c6d3433b8e42 0x13bc2e285c30e6e 0x200c373880b100a)) (q (w 0x2eda1e6c80b18ca 0x1f6c73289218796 0x341e3e38bf38e7e 0xf36390869d079a) (w 0x325240dc3cb1035 0x240c3ef4c959cb6 0xdb47034da78f52 0xf41978c951056))) (q (q (w 0x31ac3084e07838e 0x9ec6bf89af18d7 0x396e0de812d049a 0x39c60e3803d065e) (w 0x93413d8c6b1afd 0x381e7038e7098d7 0x1a5e03583cb0d2d 0x1ea439787a509de)) (q (w 0x31ea738c7a10f56 0xd761ae894508da 0x241c3805f00b9 0x1764cb897500ee) (w 0x1746a8835d1a0d 0x37c3898b0702fe 0x19dc401860d0d3a 0x57c4e381c719f2)))) (q (q (q (w 0x95c117882b06da 0x1a5c3ee405d807a 0x1743e4874118ca 0x26ec0de8129063a) (w 0x20ac1b68e7102d2 0xcbc64a8e07138e 0x1760f481c7007a 0xd2438f885f0845)) (q (w 0x2d402e87c30fae 0x271c19781690536 0x381c4e38e411c0e 0xf40e3832f037a) (w 0x17e17d8bf680bb 0x20ac02e83370eea 0xf141ae897c8d2f 0x170c4058e2909f6))) (q (q (w 0x1c4c38185e90b8a 0x165419d87851006 0x1e1c0e081ab053e 0xf402f82c917e2) (w 0x20ac02e83370596 0x20b4599433b8f02 0x14f4481818905d6 0x31ee23b860097ef)) (q (w 0x49427c8b2f0ca6 0x17a42e285c31016 0x1c4c3818bf71c3e 0x2cbe4c688471006) (w 0x240c17582671665 0x2cbc3f28e350bd2 0x9f40fa81ef0f0a 0xb2414f892b0b2a)))))) (q (q (q (q (q (w 0x263442388030e06 0xf4415833700be 0x202c0b28244965f 0xbac0d585c5012e) (w 0x380c6d3812d0bd2 0xcec59787e90fd6 0x200c4c68703108e 0x24ac2ca827d0d2e)) (q (w 0xcdc02f82c9053e 0x25e01e882b00ba 0x38aa19dc0e316ad 0x107c4db83df096e) (w 0x17ac38186a50d8e 0x1eac3d284ef0692 0x2c742f446978f42 0x15f42bf84fb09f2))) (q (q (w 0xdc61b8897c8d4b 0x1c0c1b883c50d49 0x1a9667c88030c5a 0x1a94632870706e1) (w 0x1c0411a89608d4b 0x13c403783810a8a 0x2edc1de854309e6 0x15f420488470afe)) (q (w 0x306c4c6862d0d3a 0xdc467c8349078a 0x1f1c3f8876d0fb6 0x70434b83cd0d4a) (w 0xb2414f8bf1061e 0x17419b805f0596 0x25c4e385191056 0xd746a84235807a)))) (q (q (q (w 0x49423b865286bb 0x20b41e6c6010703 0x13bc27c85730ece 0xdc460d84090bd6) (w 0x24ac671830f0382 0xcdc16582c9053e 0xd7440187130e06 0xcdc16588030e26)) (q (w 0xd74632880a86bb 0x7bc3c28337053e 0x20ac02e823503ea 0x1c920fac097138e) (w 0x11dc30f83f106fa 0x213405c80bb0c9e 0x108c20f81250c4a 0x13dc27a85c50b86))) (q (q (w 0x1dac405880510be 0x6ac18783490e3e 0x1ea409687530fae 0x7d43f487eb0f86) (w 0xb2c02f8097138e 0x24ac19b829f0592 0xf42ca882b00ba 0x386472d833680bb)) (q (w 0x71c01e805d1056 0x281c2618b40812f 0x4b40e18e311272 0x25c16182cb065e) (w 0x1744158e19136a 0xbfc3ba405d807a 0x1f320fac05d012f 0x217211ac9031ca6))))) (q (q (q (q (w 0x1a0428289e30b52 0x8d423f84b5128a 0x8bc189836d03ea 0xf419b81691376) (w 0x2234415805d0592 0x1f2a0fac05d061a 0x2a7c11ac76701c6 0x1c7c33b885f0ec6)) (q (w 0x35444a2847f06bb 0x16ac4a643f19ce2 0x320425a88e907ba 0x111c1ae847f1892) (w 0x95c05a83f1132e 0x39c44dd829b045e 0xcdc18981e902d2 0x20ac09382c906da))) (q (q (w 0xf40fa89c705fe 0x11fc25a403d80ba 0xc3401e888c83eb 0x1741868e1300ba) (w 0x15b43b8403d9056 0x5042b5887480bb 0xfc6129800886bb 0x317223bc4b91191)) (q (w 0x31da2a1c14f0ada 0x1dc2327c80b1c8e 0x157c4504681983a 0xf443987708abf) (w 0x1a962b585328d2f 0x4b2327c64f1c65 0x1dc410c87019256 0xbe45b147079c32)))) (q (q (q (w 0x9543b889310ec7 0x192c3b847c78c22 0xa540ec86109057 0x12643b8882b049a) (w 0xf3c329482b807a 0x324c10081250732 0x1dfc394890b12e6 0x1c4c38186e7057e)) (q (w 0x13bc2e187451006 0x1e1471d89ab04d2 0x4843be87810f0e 0x47c01e877117d2) (w 0xafe01e877114ae 0x20ae15f882b066d 0x38f4416cd3d066d 0x23261b68b5890eb))) (q (q (w 0x4b430081ab0701 0x17142e18767163a 0x17a471d84fb09f2 0xa7c16182c90bd6) (w 0x200c38987031056 0x216c208844a8703 0x11b464e85b7128a 0x1f8c29e86010bfa)) (q (w 0xafc5f483810f56 0x263442388030e26 0x126401e87c70ee2 0x23a614f8e3a8703) (w 0xe043f887dd1056 0xafc01e877110ea 0x23fc29f8c7a8703 0x17ac2e285c30356))))))) (q (q (q (q (q (q (w 0xb0c16485e9025a 0x1c0c3b5882b053e 0x1f5c3f588030e26 0xf43b88be90fbe) (w 0x1dc443a83810fd2 0x2f0a1c0c2bf007a 0x224c0a7856d00a6 0xcdc34786109057)) (q (w 0xafc41583810596 0xf43e3877117d2 0x32244d742bf8932 0x184412a8c870ace) (w 0xafa1c0c9b50986 0x1b9c6c642bf8d2e 0xa52347c8030933 0x13bc24c469793e2))) (q (q (w 0x1e043be87851006 0x12623e3c1210933 0x3632449c7c714ee 0x1e043c2877d09de) (w 0x1dc402f8892929b 0x1f5c0fd87369127 0x16e425c863293e3 0x14f427785791932)) (q (w 0x1e04664877c8c67 0x92454fc295025e 0x192e38f86c90c96 0x8bc51d86330efd) (w 0x263437986e7052a 0x347440187130fb2 0x192c19b82f90242 0x224c3c3878505f6)))) (q (q (q (w 0x9543b1405f80be 0x224c5f484c300be 0x18ce25c87e480bf 0xa440558a5309a9) (w 0x9bc35f8261025e 0x1b242778a9f0c97 0x4bc69547638e3e 0x8dc55d82950816)) (q (w 0x14fc2a084b9045e 0x28ec3d489910bfa 0x1d8c3f38c9b0fbe 0x1c4c37986c90fb2) (w 0x14fe401898d0e3e 0x1c7c364864b0d2d 0x1f943ee8c650972 0x213234bc7ef0fd6))) (q (q (w 0x4bc26984f309e2 0x16fc1ca81851c36 0x17f430085210b82 0x12e438986cb0db2) (w 0x1f8c4018cf90a7a 0x1fb43f487db0f56 0xafc02f86970a7e 0x14fc14f864e8a7f)) (q (w 0x103c2e0884c8d2f 0x13c430085fd072a 0x6ac25c853d09e6 0x33e436c88030e26) (w 0x1d8c53289728ec7 0x12e436586d90a3e 0x1f8c0968cf90a7a 0x1fb43f887e90fb6))))) (q (q (q (q (w 0x14fc16182c90d2e 0x1a3e090868e8a7f 0x6f4489848d0639 0x15fc1e2868f096a) (w 0x4a4728469783d2 0x1a3c19b81bd0d2e 0x1a3e40186e709de 0x198432983cf0411)) (q (w 0x38ec0b18641024a 0x25cc1cc831d0356 0x1714485840f09de 0xc8408c853d0bfa) (w 0xa5c50985b28413 0x16dc6508209049a 0x30c40f483370bfa 0x1e1c3bf82bf0a7a))) (q (q (w 0x200c37387130d1e 0x14fc02f84c3057e 0x16dc65042098efa 0x11cc2fe87cb079f) (w 0x62458345b38c02 0x8243c046418ee2 0x1d9a329c8e90413 0x200c38985b31a72)) (q (w 0x194c3ee87d50a7a 0xb0c29f84c3057e 0x8263c082090592 0x18042fe83cf1939) (w 0x20b40f48640879f 0x1eac3068119066e 0x200c38983cf1c7a 0x1fa43f1853d057e)))) (q (q (q (w 0x130c29f82090fe2 0x23544d7420980be 0x1b2c2778be90c96 0x82415f877d19f2) (w 0xc721e7c78100be 0x2fa46b68943125a 0x16ce090894c8a7f 0x14fc3c08cf90c5a)) (q (w 0x17c1e78be90ee2 0x264202fc7870412 0x2c741e6420988da 0x13ec27c85c30b8a) (w 0x200c389880b100a 0x38ec3b3812d0356 0xf3e0678912879b 0xa7c1e6453f87f6))) (q (q (w 0x1e0402f82c90586 0x4a46c2405f8f0e 0xf1464684b4879b 0x13bc67c862d0afe) (w 0x1e043be833703d2 0xafc02f8e3d0232 0x1ca202fc7850f0e 0x4843bf8c751a1a)) (q (w 0x1e1c3b8805f138e 0x37e430646418f02 0x194e0fd881a8c97 0x2d9a330c2c91b65) (w 0x1a3e4e382551912 0x31d439483cb1c11 0xcea34bcbb10efe 0x1dfc3ad877b08e6)))))) (q (q (q (q (q (w 0x137c218433b8eea 0x38b4717828f0b5a 0x295c320476387f6 0x39243c347d980be) (w 0x14f446389928fdb 0x1e043c3877f0f06 0x224e1e989129037 0x206e02f89c71035)) (q (w 0xc7219dc33b0f01 0x23a619b81bd18d6 0x29ea19dc33b0f0d 0x23a419d89c70ec6) (w 0x206c4e3868f0ee2 0x295c3ec805f057e 0x1d8e17e868f80be 0x1e023ecc37b119d))) (q (q (w 0x1dc44e386978d2e 0x1d8c32088c900be 0x17e02f8a570d1e 0x1fb423680f508c9) (w 0x32f406580091322 0xf7c1988783052e 0x22742d0859f045e 0x1bcc3be8783118e)) (q (w 0x17c15f89b5131a 0x17c42081190f0e 0x37c1ef84628c83 0x6244588abb0a4a) (w 0x23f430686310972 0x1dfc3f68209131a 0x1dc42dc87750efa 0x26d43c381190f06)))) (q (q (q (w 0x2a8a231c64100be 0x17c3c187870412 0x8263c282bf08c6 0x822231c1e916e1) (w 0x382a104c05f140e 0x1dd43bf877b0312 0xfec5418c8e8c83 0x26d426186410d1f)) (q (w 0x17c1c08771057e 0xafe08c82098412 0xafc70c8b590411 0x21cc02f8a0700be) (w 0x82617f805f80be 0x4bc0908bb10c95 0x8243b883311c36 0x4b41648c6c857f))) (q (q (w 0x17c188830d057e 0x11fc64742bf8412 0x190651689ae8703 0x1dc21c0c3fb0701) (w 0x88c720464b8f8e 0xafc19b89430932 0x1ca215fc7710c96 0x12663a2875b020e)) (q (w 0x17c1868e45057d 0x192e25c8dc8857f 0x2b9a3b1cc2d03c1 0xafc02f8311079a) (w 0x38ec3be47ed8412 0x1fb414f87810f0a 0xd242db8a9c8fdb 0x1ab43c2877d1356))))) (q (q (q (q (w 0x130c3c08779103a 0x206e15f87ed17d2 0x4b2420c211066d 0x233e18888b187ee) (w 0x22c6188830d1161 0x19dc474ccf10ef5 0x26ac2db85af045e 0xe043be87850eea)) (q (w 0x2fa426182090fda 0x46402f82bf1036 0x1e0402f82bf1162 0xadc056826a857f) (w 0xe5c37185bd046e 0x7cc0c48c430a4a 0x1d14394889d03da 0x37fc3ad87830efe))) (q (q (w 0x1dc42b885f71762 0x26d4090811f0232 0x1dd43be878511fa 0x7b6306898d0cbe) (w 0x17c0f6811f1c49 0x39bc1048771057e 0xafc43982bf00be 0x7b44e38e0083db)) (q (w 0x10c20f9c2090242 0x118426f805912a2 0xfec23f838108ca 0xc34330888c8413) (w 0x9ae02f81ed05fe 0x197215bc36d15d1 0x31d43bd83cb06f6 0x6245d887810e52)))) (q (q (q (w 0x18443ba82090efe 0x271c17f8771007a 0xadc02f826b03da 0x295c02f81f30626) (w 0xf60f68a0703da 0x348a0f6c2571979 0x2ed40e741f380e2 0x954493893a84d7)) (q (w 0xa740558870857f 0x1fe415e87448863 0x195632a832a89bf 0x1fb62b581a11a29) (w 0x255c0528d1d1579 0x22c612b8ac69037 0x35ca0f9c56b03e5 0x101c1ad492787d2))) (q (q (w 0x24b6447877e880f 0x16d24a6ca030685 0x23924a8c25712be 0x280e7118993836e) (w 0x17a2516c3a10715 0x5ac1704a53857a 0x38d448087e494cb 0x26f23f7c7dd0fde)) (q (w 0x257c5c349018156 0x26f62b3892892bf 0x1dfa541c0a718b5 0x12e45a94a9d965a) (w 0xfb61f68de6953f 0x1dea55ec9b50fc5 0x321c6524497892e 0x2c1e07f80f6958f)))))))))) (q (q (q (q (q (w 0x10cc2ef8bdf10ba 0xfec5c08ca112ae 0x215c5d980030926 0x2b262498ac8965f) (w 0xe8c25a8b071901 0x244c1a088f70752 0x215c5d9849308fe 0x1e02583c4c3165e)) (q (w 0x224c34b44df89be 0x124c26f8105096a 0x256c34b44df8876 0x1e1424984df0eee) (w 0x2dbc3b8877d1766 0x14583891308fa 0x130c59788570196 0x15bc1788ae489bf))) (q (q (w 0xd0447b83a31902 0x124c23f86111226 0x130c59788571766 0x245c51d44df89be) (w 0x2eaa48bc60b1936 0x2c1e3c1877f118e 0x245c48487030e36 0x2b9414d822f053e)) (q (w 0x1e140658ac9029a 0x2f2a48bc77d1766 0x2b260f281e702e2 0x2cbc42b84df122d) (w 0x1bcc58344df8986 0x74c14b8657045e 0xe8c2c981e9066a 0x4645d880f71902)))) (q (q (q (w 0x2a5c1e8877d12b6 0x244c23e8aa50682 0x51c5f5812f09be 0x130c59788711766) (w 0x215c24980050196 0x16e40c487e0922f 0x73c3f785e90eea 0x1a143fe86d30fee)) (q (w 0x164c0f4832d0d06 0xf4430583750746 0x1ce4314872e8fc3 0x45c5d888550e7a) (w 0x1df43f08c8101ee 0xd0423e8a97020a 0x245c3bb82bd0926 0x10ec3a28aa50f0a))) (q (q (w 0x4bc26f891308fa 0x2cbc438814717d6 0x2ecc06580050986 0x4b2314c77110ae) (w 0xcd41648c3d0ab2 0xbec67e47e1867a 0x1f8606582f90fc2 0x2a943c18b010f0d)) (q (w 0x1d143bb82bd08fa 0x6f42c947ef8f0a 0x18a43f087ee90ab 0xf442618b2f1766) (w 0x11f454b81050876 0x124c42b89130682 0x124c26f887309be 0x1594620829a89bf))))) (q (q (q (q (w 0xfec26384eb09ce 0x137c0a98a7f06aa 0x137e42b80cb0926 0x340c15e87ff03a5) (w 0x2ec43a28b590eee 0x4bc0a3843b09de 0x1df43c087850ee2 0x2efc07b8871143a)) (q (w 0x1430584931226 0x32c26f853f1766 0x154c55c40f790ae 0xb2417a812d0aa7) (w 0x18a614d829d0586 0xa5c65382f50aa5 0x6642a947e18196 0x51c5f887e08aa7))) (q (q (w 0xe0c2a98bbf0c52 0x137c42b80cb0a7e 0x2ae429d86ea8c53 0xa7414d82f5053e) (w 0x29243f042f58c16 0x1ddc0fc82f5028e 0x1dc427785530c52 0xe0c3be87810f0a)) (q (w 0x2ecc07b8913177e 0x215c06584df0a7e 0x21c40cf8bae81ef 0x3dc0a6856b1226) (w 0x137c29f84c5000a 0x2dda07bc8570196 0x3de26f80f70ac6 0x49c14c8cc104c1)))) (q (w 0x26d428b8c410252 0x54c1aa8bfb086e 0x32c26f853f01ee 0x2ecc002849310ae) (w 0xf7892e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(10,130868802688602808906743815),(20,69521425950599285541626006),(23,25390246351217788077613065),(24,1121502422369714342),(30,9150584965792367902814),(41,1071953480082833547),(46,16040910894),(47,76171477220687430374391902),(59,11678122127),(60,117659959230615),(75,16980123706),(89,116560246309013),(103,129207314825421),(104,1540294300586926150),(117,8966117539901095518355),(118,102814874558598),(123,12282028127),(137,106114617417881),(146,222104838832168),(153,31131758528153741401669642),(157,13651113095330943262802),(159,275403362341466700853890314268722080336439429663416360),(170,71939609680754869359984774),(185,4868293345967603203088656224075916),(199,17531343052985563827470346),(200,32038452888361113923944458),(205,16309379303),(217,15680218877804174196748),(218,1053939631262097546),(223,76171182144862937689759914),(246,1094492919300546707),(249,1058442681200550027),(250,1139532766213963936),(258,1842034374364004401),(260,42041764584036814272331208955467849884),(278,4908937393640095039091412451983504),(282,8486484144393913065499),(285,11437247068317056942099),(290,34456378341592113233592338),(291,282275719203508000156018958354),(293,828762948898177171),(309,11142698173774585741350),(312,8781492448984833335435),(320,1378133375638200343),(343,1842038771873669164),(345,11806492703664101392409),(347,1139516820879048849),(351,73450729886136376067539078),(352,36269877760486248263516184),(365,1121502421899804825),(366,7084382990303103352984),(370,7505387856700126030729720984199195),(413,76171182126839190646915119),(425,38689869460746878073749542),(429,8486502191235264069766),(430,8670811988390934077609),(434,1071983718934585510),(435,1094495120403939478),(438,869295344739156113),(440,62870636630567371377090700),(448,5132051336895465461074059339423900),(458,1630361895557636173),(469,435806883542358030672054009992),(486,8929061902373466005673),(487,129207314866386),(502,34759827421229969580310534),(504,842273747645841542),(506,596759038692839543301761269936),(507,869295345141883040),(515,599232500440088165882096926854),(518,921139219441970303187357696050),(522,134704335896755),(531,9187577560622870315190),(534,1630359),(535,9187577560622870315189),(536,8929174493463661822102),(538,13208337187767973240879),(558,10805780544),(561,1360184405452513294),(564,990912328102002771),(571,36574286205943719886905426),(577,1139544312226996437),(586,4243192539750297124886),(587,1785951),(588,85772108693537),(622,128106460790951),(625,8929296117045168758982),(642,131955691233424),(659,139100771745960),(671,133606435152087),(673,74962256293718160435437736),(674,37783101318056363772248104),(680,1103483076057931942),(687,5111781311226268831380319266767016),(705,139104396107985),(708,72846451542859436610936974),(721,1878064824006098994),(729,911198831170329078743144857647),(740,120960977617050),(746,1040432130981970062),(748,139104932995244),(750,138554908754100),(759,1139543212849234093),(765,38690238436166247341867100),(774,28992077918),(783,213856219643910),(784,4612194984015327526960),(785,222652312666118),(786,213308745809960),(787,224853617901608),(789,1085498366308745392),(790,3481969),(791,2810167),(792,3547451),(793,9298212923639857995875),(794,216057524879400),(795,3514649),(798,3318049),(799,3350817),(800,8486331036855090684078),(801,220455571390504),(802,3187043),(803,164380478373928),(804,218258695880776),(805,108203325485551235583762519),(806,1121528814004240556),(807,5111781311528574055189794104524856),(808,71939646596776408078729384),(809,37783101309035418944151566),(810,38688024520596339288227872),(813,20335034462),(814,28412708573288342992797710),(815,3547439),(816,8929264569304701395113),(817,3186995),(818,102816418168989),(819,136355885244595),(820,1085496717980573866),(821,3449143),(824,3547447),(825,128650578813027),(826,3383611),(827,576512433309761562),(830,2842939),(831,1711498159119638620),(832,1040432681274703918),(836,3547457),(837,1441220604597829680),(838,3099395317538511470598),(839,41875712506513727203578876721913847964),(840,8929296118144344219787),(841,224306009833544),(842,1139544862318362829),(843,9298240005715526811695),(844,2842959),(846,3481935),(847,3514703),(849,1544791853705740358),(850,1062978719843737770),(852,1364708341146238998),(854,3514711),(856,3121499),(857,3416411),(859,3514715),(862,7932924208295196156042),(863,8929061902373466046630),(864,8043744303020015943879),(867,3383655),(868,3449191),(869,3481959),(873,3383659),(874,13577366650333239574576),(876,3481963),(877,2974031),(881,37480832969660159670714408),(882,12322906983029065572432),(884,111830250545370408986271794),(885,38690090848700109802635312),(886,4722875446808451342353),(887,5111781311226268831380321414504648),(888,1135009373095297180),(889,3416435),(890,3449203),(891,4464535439940503601184),(896,869291496649851040),(899,8892199938872944361518),(900,14832853192),(903,1878071421747232876),(904,126455515504777),(906,4722929494952654913628),(907,1558304301049856026),(908,576512433712398368),(909,3383667),(910,824257699399393415),(911,28186771550),(912,28455207006),(913,576523981134979159),(914,38689094629935189449990173),(917,864786795631353905),(931,1116992773347090489),(945,71939720181063231424790694),(951,9297861642867312123931),(964,14228791500),(965,1080959577744744497),(966,9150639005139001606187),(994,940910601334199779887437021270),(995,614090803521097051254200975407),(1004,32644945142686766466457614),(1014,1058470171944280203),(1017,2941231),(1018,13208413754460270542886),(1019,3449209),(1020,36574175471409690399072288),(1021,1094503917638443206),(1022,3383599),(1024,1693419988130340967),(1025,27717009502),(1026,576527280542302264),(1027,9150670528687260426413),(1028,100617260703894),(1029,576527279736995896),(1030,74962256325246109491986630),(1031,14228791499),(1032,1139544862318485724),(1033,38690090848697360352673840),(1034,1058448728514674830),(1035,11142297321521979711530),(1036,828762948495417479),(1037,601707170301409581416318337171),(1038,28723642462),(1039,4722789852024635015190),(1040,129204092354606),(1041,11142315338119512449038),(1042,11142671185715952746510),(1043,1094477525801844870),(1044,11437526296992653131814),(1045,8634116664125348569263),(1046,869295894897623197),(1047,4237642543515028428393852329292736487647207468),(1048,109962371203209),(1049,1085496714558021771),(1050,11437765008663691845682),(1051,1139543212648366288),(1052,120407261946010),(1053,1139547611231568050),(1054,86319984803898),(1055,10537107520),(1056,869295894897696928),(1057,1085473625417785504),(1058,549711876443407393187007512634),(1059,3416379),(1060,76169447916704787734986908),(1061,74962293209729256948105416),(1062,3099395317540793450536),(1063,16980353224),(1064,8781690611216795689130),(1065,3481903),(1066,1085497268139327661),(1067,1753183),(1068,544999330948775968),(1069,777500098112332844917403041851),(1070,1139531116476776608),(1071,3449175),(1072,38689426680315922522431502),(1073,2810191),(1074,963814305420197902),(1075,1040432131183337622),(1076,139103053766856),(1077,3416445),(1078,869293696008708268),(1079,842269349062525062),(1080,8929061901822569136274),(1081,16175055023),(1082,869295345141809309),(1083,1062978718233223343),(1084,1139547611231699122),(1085,1646745),(1086,139104395960529),(1087,136352327803005),(1088,16644055105),(1089,16644571265),(1090,1117010363989803073),(1091,9335137991416534663313),(1092,119854485659731),(1093,1085494517078286505),(1094,139101174399144),(1095,576519582350270546),(1096,1544791853705510950),(1097,14430118033),(1098,14630608971),(1099,1044962120432017583),(1100,132505177284623),(1101,8929260079443331440723),(1102,133056611278947),(1103,8892402627796627202221),(1104,74962293218737005958398120),(1105,8781519474430888452238),(1106,1085498366912757936),(1107,15680308985534809243696),(1108,9003105606939157643476),(1109,130857655943341),(1110,1135039063399211180),(1111,37783396492999086157127754),(1112,1094498968963309715),(1113,1116994424628682904),(1114,38689094508318756245340177),(1115,35063091929836598069747738),(1116,76171219038350535755694252),(1117,623994626362167563072124059817),(1118,8486484158686758821927),(1119,98967926169768),(1120,102266796662930),(1121,1918659564040838266886),(1122,32340684347767820887670790),(1123,138555109056627),(1124,869295344135151761),(1125,11142315338119445266446),(1126,71939720181062681064751242),(1127,9334921796642510594208),(1128,3947868971642804027406),(1129,1116998270905163831),(1130,138550948733084),(1131,11585073224686030372890),(1132,13208332681418425950255),(1133,3121467),(1134,1071985919098314891),(1135,1071985919098437741),(1136,1071985919098216587),(1137,13872528070709923864632),(1138,1139543212648317098),(1139,105561236906039),(1140,119857236893723),(1141,136355885498548),(1142,8191345281055680061587),(1143,3984978645767281827866),(1144,139104060407989),(1145,130853629173902),(1146,1071952929991499918),(1147,9335169527061367455956),(1148,1414193508872806426),(1149,13355929156955450859567),(1150,3416427),(1151,36573880323514957748928556),(1152,116010826260627),(1153,4722848419710780194863),(1154,1121502422638207156),(1155,1080943079768596527),(1156,13872496541113814605880),(1157,1711436585461702748),(1158,83568722632727),(1159,111834567592453638510764082),(1160,74962293218737005958660296),(1161,1761484),(1162,2040012),(1164,1116998273120706712),(1165,38690238458685343312314418),(1166,8634112159971199967296),(1167,1914089222441615402),(1168,12322934004626560786446),(1169,1914056233065988110),(1170,3947868970543292301326),(1171,111829881547431942942285874),(1172,8486326530506415587462),(1173,106115020226720),(1174,1053912687723634770),(1175,15200693639618629337136),(1176,16040878255),(1177,17833685210871661313736710),(1178,138555110105300),(1179,16645005533),(1180,16174973137),(1181,1094477526070509718),(1182,136353804820632),(1183,1076481271449346208),(1184,1094477526070542490),(1185,106115221528736),(1186,122060556279968),(1187,15772475506),(1188,238048227246106),(1189,14362927238),(1190,626472622171621152805172674760),(1191,133605831188693),(1192,8966153571994233585811),(1193,999919527894032538),(1194,98416760938634),(1195,1094498968359362743),(1196,828762948898070675),(1197,999920077314203793),(1198,563016481593081912),(1199,599232500034115663481835536518),(1200,3357685765020355543046),(1201,8634076146574324023500),(1202,1441220604597829664),(1203,74961592134360418762358936),(1204,1135037413930541228),(1205,1085497268072095913),(1206,13356005721448725102666),(1207,9187564047074940551344),(1208,27506272503542194532073478),(1209,4612194984016132948048),(1210,1671321),(1211,1085498366039498801),(1212,7626978365444732941555842754543641),(1213,76171219038350535756062928),(1214,515043509127709532471063355532),(1215,9335124487216131956941),(1216,1099011914909311159),(1217,1085497818096238760),(1218,73753441177090922343121083),(1219,623997044324505297010300420268),(1220,1085494518957400233),(1221,869295894494912657),(1222,27918336094),(1223,576512433309696026),(1224,563016481593081948),(1225,1139543212648317101),(1226,71939757254709658328088714),(1227,100616656593031),(1228,869291496448458889),(1229,1855553423610380396),(1230,1071984816164249742),(1231,76171514199768713148104873),(1232,837765199746654355),(1233,38690090763120168722120729),(1234,106113609965617),(1235,1049444827861950624),(1236,109413756493959),(1237,544999334170386526),(1238,623996742240588306150480822446),(1239,8486331036855090659496),(1240,1540294301392265303),(1241,4722911475605470371865),(1242,16175161566),(1243,13208413754460270772294),(1244,824256049930616982),(1245,869295345343209638),(1246,72846599211377172497481862),(1247,1071985919098437707),(1248,8781690634856899731625),(1249,9187550532427431993513),(1250,1121529913046130869),(1251,15772475614),(1252,8966176093294126874824),(1253,8781695141208057888968),(1254,1121530463204548777),(1255,1139547611231781084),(1256,11806479192864816627729),(1257,9187577558973266985127),(1258,1121529911972389045),(1259,896342341883292443312474710090),(1260,9298276039463033012434),(1261,8781713157805590659276),(1262,9335147007963584700620),(1263,139104530301141),(1264,122060086575264),(1265,139104597409992),(1266,1053958323832209555),(1267,98417969029258),(1268,1949915),(1269,1040430481714544807),(1270,98416425255046),(1271,1121528814205984976),(1272,8855473062466562695215),(1273,96718234826095207838384153),(1274,101167352135815),(1275,563001634830286880),(1276,576512433712463904),(1277,576529479565557852),(1278,4612194984015461744688),(1279,132504104632497),(1280,4243215057748434173966),(1281,9335137998015013798062),(1282,124259109585010),(1283,16175128798),(1284,1135039612953878729),(1285,131957302051020),(1286,316950432973840415854866948125),(1287,74962256325246109491986503),(1288,3210111812980367835146),(1289,14631461015),(1290,1040432681274515591),(1291,8634098642579275219111),(1292,195164521971718),(1293,1085489570752209041),(1294,122059549286545),(1295,5111766455038992325608414159487181),(1296,6490886100053677720783442755985440),(1297,8458366497383761163935109322858522),(1298,1121524415823511724),(1299,13577380161132188532753),(1300,264944558653512676857186967592),(1301,75264635322574957228515506),(1302,121510666264714),(1303,8191345281055680241869),(1304,8523395679382683172999),(1305,73450877617735296687448268),(1306,136902151184556),(1307,63145348290971402350547985950191345693),(1308,1071985919097937995),(1309,7505115550093248009750285254524978),(1310,76171292834334579537576138),(1311,3357699280767241740306),(1312,4243237584543737929815),(1313,16175161563),(1314,106114416181405),(1315,72542670448848202592682128),(1316,12416549032),(1317,9335151511563212128460),(1318,999920078253867035),(1319,9335174027361386070216),(1320,3039579),(1321,13872528070710124879897),(1322,73148203422956718176460935),(1323,15503966383),(1324,16980476117),(1325,76473450479729097026371729),(1326,132503232192657),(1327,1139547061408858332),(1328,14832853207),(1329,1085498367919333552),(1330,9150449853405299269784),(1331,76171477315286115515269330),(1332,1540414696841625607),(1333,16443654365),(1334,1085496717980950733),(1335,106114214731921),(1336,1139544311555596466),(1337,1504253958830006342),(1338,15906463915),(1339,869297544769044625),(1340,1441220604597764128),(1341,15973703895),(1342,1085473625417711761),(1344,198465338834984),(1345,133605830647955),(1346,8670969634721742938251),(1347,70124486732194071539032209),(1348,1071983720075436198),(1349,8966180598543021744346),(1350,8929066404872709161106),(1351,139104396075209),(1352,15200693613226860347424),(1353,73148203431966121018425546),(1354,1090000317138518221),(1355,1085489570752659616),(1356,11806479223655571660841),(1357,1711436585998639196),(1358,1558374120105402394),(1359,13355960682153648021546),(1360,940931148534689195368192213057),(1361,132505916858528),(1362,9335169527061703000269),(1363,599233709365912283561411625098),(1364,599233709365916789913845137612),(1365,1094477526137757862),(1366,1099011913835569335),(1367,1071984270166999254),(1368,1810641),(1369,1085496718383546573),(1370,1540294300586926102),(1371,76473745650164369345388712),(1372,1090000867967975594),(1373,4722888963654916227154),(1374,1117025213638180970),(1375,1040428282691272873),(1376,1121498024323219628),(1377,1139543212648366292),(1378,14362927255),(1379,76171477315281164759916679),(1380,71937986182618902122774670),(1381,1067475172176052429),(1382,1914087023150121030),(1383,76473745663681218024734920),(1384,73450729886136926427529384),(1385,4206335084795594637352),(1386,76473745663680668939780273),(1387,9335137971074227364009),(1388,9187564044322335940742),(1389,921139219441970303187357958226),(1390,8892389112049942503569),(1391,9335174027361318961352),(1392,13651153627726985224245),(1393,9335169527061300281544),(1394,968374537145409671),(1395,139101174333608),(1396,16980123816),(1397,13208413748962376736809),(1398,777460801234050365134383431720),(1399,297140974715045566830726447156),(1400,139104396075212),(1401,1085498366040219821),(1402,1094477525197996179),(1403,9150666055327894225094),(1404,9335151511563212128465),(1405,11806479223652350337056),(1406,74962367014719950362837190),(1407,111225898316026437949849648),(1409,28413151371721600143802394),(1410,136905439797450),(1412,1121530463204679852),(1413,139104597410001),(1414,16980582621),(1415,1139547609822265504),(1416,1139544861915709645),(1417,72846562326917117336223944),(1418,14352084835742194417670),(1419,101167351849095),(1420,9298280542513306992820),(1421,136904768422069),(1422,37783396502006285545832488),(1423,104575551798932480008347677),(1424,4612109392530448465962),(1425,116009685147786),(1426,1085496717980688557),(1427,1058448728716075162),(1428,128453091245534903689412656),(1429,1094503917571096746),(1430,1558304301117038618),(1432,13577366650331427610672),(1434,111225640025577860217970735),(1435,114859759342597481028821024),(1436,1747432393037717551),(1437,14832697501),(1438,1819489987075645487),(1439,102816485294234),(1440,16309305557),(1441,8781442908838572466311),(1442,1071984270165958727),(1443,133606435250389),(1444,8892402596458196713614),(1445,119861130453138),(1446,999920078253801619),(1447,136905372819688),(1448,8781695141208057569449),(1449,1630361895557619754),(1450,8670987650769452613770),(1452,12953387165),(1453,596758433233548811791408177292),(1454,1049465169229701263),(1455,827016490277817630130642173966),(1456,1121529913046163637),(1457,9298276039463032750258),(1458,106115422847144),(1459,12953542824),(1460,1085498367919390893),(1461,11142342353119804006414),(1462,11585037213481465929757),(1463,73146875099735434166681735),(1465,9150670557827942441133),(1466,999919527893991578),(1467,1949791),(1468,8966135548799832473746),(1469,14020102025498824892461),(1470,69521425968616430548181126),(1471,1094498968963571890),(1473,73450582456316567458594962),(1474,1040432681274695830),(1475,599232499111764944048062873734),(1476,8855274904080005603375),(1477,111829918476942290041921591),(1478,1071985917487325227),(1479,4722789847626051567654),(1480,11437499272096421175334),(1481,777520040665255826518918438959),(1482,8781695141206178603177),(1483,71032730830600308289519770),(1484,136904768495797),(1485,8523413698179507732623),(1486,13208386729564038815782),(1487,71939831077705953421156518),(1488,1089992620221554834),(1489,9187564047074940698790),(1490,1414162722278776874),(1491,8634058074443668545626),(1492,869295345343144086),(1493,13651113095330943262770),(1494,9335174031210079281335),(1495,1071985919098724522),(1496,9664061455),(1497,2039903),(1498,105560699969583),(1499,1504258906229702670),(1500,13577380161131920097297),(1501,4722789847075960176654),(1502,14362140743),(1503,129207314784410),(1504,9298240007917839073450),(1506,55012618834602977764950150),(1507,15435751495),(1508,13577452226972899672112),(1510,824256600088977543),(1511,9298276039463032791218),(1512,1085464278964977830),(1513,102816283992218),(1514,8781690634858845749382),(1515,8966189605742276296870),(1516,1035945574924869696),(1517,1071958427885191337),(1518,1071983720074371111),(1519,8634076146023963771018),(1520,139104597278893),(1521,71937949244090909535092874),(1522,9335169526511208620205),(1523,1139539913509036205),(1524,15772401839),(1526,1085498367650988208),(1527,136355549880488),(1529,827018908129600988872463540271),(1530,1504261105521393734),(1532,8670987648018593210506),(1533,1058473471284658342),(1534,16175194339),(1535,8486321992267675230262),(1536,1032514839326225955247499485276),(1537,1135028616763613340),(1538,9298158932127147884700),(1539,1121502421899878560),(1540,128651249983597),(1541,623994626140594960057253593254),(1542,122609775304850),(1543,8781442908838773792903),(1544,71937986160098704962502801),(1545,96217066512527),(1546,720660611163987997),(1547,6494042137350181625991),(1548,788223404620783751),(1549,14228791441),(1550,1040432681274704047),(1551,1004399485672153223),(1552,130304208887976),(1553,8228076619823022727334),(1554,132503232192687),(1555,1085496717980590253),(1556,623997044361407791257462669479),(1557,1067475718978773158),(1559,13872496542763753201720),(1560,13577348635934797389872),(1561,119860794843274),(1562,1139543212648267957),(1563,1121528814205984944),(1564,1053963273782313164),(1565,914332989407846546),(1566,74962293209714411527602344),(1567,139104932995309),(1568,16108036281),(1569,13355929156955920621615),(1570,133606435250377),(1571,1761304),(1573,9187550532427431927977),(1574,12282405014),(1575,255044061059643067450268180494),(1576,599232499111769452597506064552),(1577,1135033558256771143),(1578,136899332292742),(1579,1540348728023244891),(1580,75264635363083714307678375),(1582,74962256325246109491724454),(1583,12953329680),(1584,106113677533265),(1585,96218878664810),(1586,9298276032309361516649),(1587,9003105606939359002838),(1588,71939794188743396533059756),(1591,1121530463808970936),(1592,1121523862846480534),(1593,134155989352568),(1594,131951059410991),(1596,7707632599821088320456614069469224),(1598,15503941807),(1599,8892389086209204658342),(1600,120960977551514),(1601,130302598029450),(1602,968375087236792473),(1605,623996742166819330510323900585),(1606,14832820381),(1608,13577366650333239312401),(1611,842273747646120104),(1612,1089950282312196177),(1615,113643749955257346237980728),(1616,1099011914909573335),(1617,6789226074074460078218),(1618,1094477526137757831),(1619,6899911046515666509959),(1620,10403111055),(1621,85770296336475),(1622,8781492450084345192587),(1623,8781474434036232470663),(1624,1071952930192801931),(1625,6899911046516069187731),(1626,1058470170803429546),(1627,8670987630975357599883),(1628,118209782145048),(1629,1826906),(1631,1040432681274720431),(1632,8523238036351483216022),(1633,122603935866909),(1634,601692661014597149105536589850),(1635,73448811159008440918695962),(1637,76171514204273958687506601),(1638,1040437628540108969),(1639,16309346410),(1640,15503081578),(1641,9298280542513239957673),(1642,8671010152272834715817),(1643,106114684625049),(1644,71939609680763665520124038),(1645,11437499272096421175318),(1646,136901614297260),(1647,9003105611335123452051),(1648,101716906573991),(1650,11142315338119512449041),(1651,139104932995265),(1652,1139547611231748280),(1653,75264524642109965081100456),(1654,16175194158),(1655,8633913996085943459883),(1656,85768014356507),(1657,9150620988537844391975),(1658,1085495069049110694),(1659,124809268355247),(1660,233104854622302),(1661,11806492730053185888288),(1663,138554573168781),(1664,100953940049925980071526414),(1665,1080969473349263407),(1666,8855301948225745174700),(1668,837769598330101899),(1669,1076485117055426698),(1670,4612194984015461482513),(1671,297140974715081595626671513649),(1672,69521278372144197561409710),(1673,98967926202513),(1675,6863017558368784269427),(1676,222109000056931),(1677,37783396502000237560561704),(1678,824257699600760999),(1679,7708226811946787259666526789640240),(1680,108203325476538538166509615),(1682,1914089222441812010),(1683,8781474434586323828871),(1684,1085498367919128721),(1686,122056328028305),(1687,1657386792259166225),(1688,8966135553199758000274),(1689,1396207697397170198),(1690,63145347830456800377844449370605707290),(1691,16712081617),(1693,4827792911429812183138106617438374),(1695,792729753094307879),(1696,9335137998015349260457),(1697,1121528813266370720),(1698,14027006097),(1699,122060555886737),(1700,4722884448507799199770),(1701,4612194976866689736736),(1702,1751926094778458122),(1703,891425031574052344718489354278),(1705,16711917787),(1706,128452980529038364334481425),(1707,1121518366965891229),(1708,61479310120983581885907971940762877992),(1709,9187577554022981533865),(1710,11142099159290017587238),(1711,950361788171845811),(1712,1085497268340654256),(1713,1139543212648169648),(1714,1089998668676251814),(1715,73451025250240728497700998),(1716,8781713157803979694253),(1717,1414189110826254383),(1719,72845455256526777952116878),(1720,623997044361407791257462661287),(1722,828762948696744074),(1723,131957033582760),(1724,1139544311555612853),(1725,508958439301832736),(1726,7261399777570449922909246547361830),(1727,12282405030),(1728,16175128795),(1729,1085495617529675945),(1731,139103053684881),(1732,9187564038278176047261),(1733,75264524651099022461124785),(1735,1360122824748253201),(1736,130845172359183),(1737,9187564047073396924585),(1738,13208332681419566800943),(1739,76171514199760463455395985),(1740,9187573052623585460403),(1741,136905372786861),(1742,9187550532425552830630),(1743,8228072111824878878862),(1744,76473745663672971553325268),(1745,16980074664),(1746,824256599887650966),(1748,38689869460746877603864623),(1749,9150404794861318774800),(1750,792356585258722914493996064800),(1751,9150404786067171975200),(1752,806214708352213018),(1753,8929264565456276480169),(1754,53175245572228331539964286925090848782),(1755,8966158054153451397289),(1756,75264118642582117221253288),(1757,62870525914072482363588744),(1758,119857237680263),(1759,134702188298408),(1760,66498483964537087903039633),(1761,9335174024610325127337),(1762,601707171445247327774319198361),(1763,1040455773703315625),(1765,100615582834826),(1766,12550733981),(1767,131945757810735),(1768,13355924648408021164079),(1769,13651108582384393183282),(1770,111829881506892948957519927),(1771,9298244511517399384240),(1772,8707921672963121168558),(1773,9003105606937009897652),(1774,133044866834483),(1775,9187573055923462537397),(1776,1824007880823758854),(1777,1121529913448792245),(1778,74962367014719950362878150),(1780,1085498367650832557),(1781,128105185681579),(1782,108203104088588605979025455),(1783,93698613726899766747914287),(1784,111834936590322284357967927),(1785,7626800101776549144912080545464376),(1786,11142914386695384031279),(1787,69823805015474982675021977),(1788,15975961310911032246286),(1789,133605830860978),(1790,16309305525),(1791,11142887365099632590862),(1794,132504104689841),(1798,1414232543683035165),(1799,1080995317913796655),(1800,9335137998015349399721),(1802,16308322406),(1803,9298280515572252205233),(1804,1085473625350676640),(1806,9187564022332707479729),(1808,139104932962539),(1811,8965959893569615552647),(1818,9298212957725321977899),(1819,9187568552321285021865),(1820,76473745663680668939780263),(1821,4722911480553876996152),(1823,76171219038350535688724649),(1825,1414216051008692274),(1829,73148203431966121018425504),(1830,8486331036855291986088),(1831,1360166255524700202),(1834,1040432131317530791),(1835,8855013684859546353756),(1836,1040437629345521831),(1838,122060488777873),(1839,896339318646545811890508259356),(1840,5111781311830768621140243849298070),(1841,4237612590693947591594695555934608930257174622),(1842,1116971880478531599),(1843,76171514204269011489185972),(1844,1085489570752233625),(1845,76171514204247570341306537),(1846,103371644061172647825432598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278a17ac00514a9 0xbda1aac33d0a9e 0x10f41a144df833a 0x124c4a98912887b) (w 0x10f4347451787f6 0x11841c0847d08f6 0x2428b805901de 0x3dc24988b112ae)) (q (w 0xf3c261438187f6 0x125c42b83fb0702 0x10f607b8008879f 0x10f428bc0c916f9) (w 0x125c42b80f70926 0x154e23f8560887b 0x10ac4898acb14bd 0x23da314c47f0926))) (q (q (w 0x11fc61c83f31416 0x215c5d986288d1f 0xc340914629879e 0x764418812d0112) (w 0x2ddc4af84310282 0x124c23f84b501ee 0x10ec07a805101de 0x156c1d883a91902)) (q (w 0x1a3c47b833d070a 0x18a41ad83f308fe 0xf3c21e80f70926 0x1182077cbb310ae) (w 0x124c2158913070a 0x1b4c44e896c83b3 0x182c29e85790dce 0x1c6c1ef813a8c53)))) (q (q (q (w 0x15e41ba86e708c2 0x124c27785b90c52 0x1e0c3bf853d0c16 0x10f40ec88568af3) (w 0x1e142dc84768c53 0xd6c1ef84778872 0x215c07b84930c52 0x1e0c07787870f02)) (q (w 0x29843be877f079e 0x7644af40ef90ae 0x11846408057196a 0x131407b8493150a) (w 0x10f407783cf0712 0x8ac044405790ae 0x215c530805681df 0x70c52f4057892e))) (q (q (w 0xe8c549422b88fe 0x3d423343898682 0x244c5c383cf870a 0x124c28b800903b2) (w 0x2ff41c0856701ee 0x298442b849700ae 0x15e5bb8857092e 0x29c0f682091cc1)) (q (w 0x16400480c901e6 0x124c1fd846508c2 0x32642b805701ee 0xc3417f86610259) (w 0x46406480570456 0x23b20ecc493096a 0x124c1e7800907fa 0x4840ec869683db))))) (q (q (q (q (w 0x15c2b687710ad2 0x124c48981ed096a 0x39520ecc0f710ae 0x10ac1fd8431189a) (w 0x15c3048acb0ab6 0x215c249891303da 0x2114064420981ee 0x170c3c1813f07f6)) (q (w 0x13e410487870b72 0x17a42f585b709f6 0x1ff436987f70c5a 0xcb434186850d0e) (w 0x7643bb81f9057a 0x12d421d81050e8a 0x3dc13e860b0926 0x1e0422688570992))) (q (q (w 0x1dfc2b687710f0a 0x2032064c0570ad2 0x4fe1fd8429098e 0x215a064c0c916ed) (w 0x215c21c80c914c2 0x124c50340c9892e 0x324104c05703b3 0x306c0f686968193)) (q (w 0x15a43b884331226 0x15c249861114ae 0x125c42b82090192 0xea452f405781ee) (w 0x15c07bc4391226 0x244a02bc8570192 0x15c1fd8461073e 0x125c42b80c90926)))) (q (q (q (w 0x11f423d878880af 0x15e064849700ae 0x1dca064c9c11b65 0x1c3c382405780ae) (w 0x10ec3a282b10bd2 0x1dfc29e805710ae 0x1e142dc860b0f02 0x4843bb42098f0e)) (q (w 0x214c3418df513e6 0x62446b867b0cea 0x1e04082805705c6 0x8400d80ee865b) (w 0x1bac27684e70296 0xbfc3bb812303f2 0xcb43ba81ed01e2 0x4fc06f856d0ee2))) (q (q (w 0x2b2c1d884670852 0x8ac47b853b0746 0x131c0ec87810412 0x12d43c1860b0efe) (w 0xac448984370866 0x1e14249843b0e8a 0x6e02b88570872 0x167c25b8a6d15ed)) (q (w 0x16e42f487030e36 0x33c3c383df0852 0x182c00d856915c6 0x244c21b84330f06) (w 0x1e1421d87450562 0x6e02b88570872 0x14942b388c50ee1 0x7b41ba86ef0016)))))) (q (q (q (q (q (w 0x8fc1ef877508c2 0x2eac09d8233047a 0x1b1c369871b15d6 0x1e1c2dc85e90e06) (w 0x244c21b860b154a 0x124c21d87450562 0x15c42b84390f0a 0x1df43c1877f0972)) (q (w 0x15e41da88ae8017 0x242438186c7136e 0x215c21d87450562 0x1e0c3bf84b900ae) (w 0x14ec1dc851e81df 0x26dc077878711ee 0x242438186c70da6 0x1dfc25c800b0f02))) (q (q (w 0x1d1415884330f06 0x215c21c87850876 0x2e00d877d00ae 0x1dc43fc85b30eed) (w 0x1c2c31686110ad6 0x2c53687811212 0xac400d877d098a 0x10ec48981050e8a)) (q (w 0x15c3058493096a 0x2e42b84390f0a 0x297c1ef891b0f0d 0x203c1d482b108c2) (w 0x10cc48987850e8a 0x182c24984390876 0x6e02b878310ae 0x3be2498a2f1871)))) (q (q (q (w 0x17a43b88d550e15 0x2bdc2dc82b10ada 0x10a43c287450efa 0x182c21c843b08ee) (w 0x1e041ef805710ae 0x131c3bf83c50f06 0xfcc60d87291272 0x4ee005885701de)) (q (w 0x4ec09fc0f70f0d 0x2daa09dc00b10ae 0x1c343b8865f1762 0x1dd42f4817f033e) (w 0xac43c087291572 0x306c1d4823d0b72 0x203c3c287451272 0x10ec21989130036))) (q (q (w 0x1e0c42b860b0872 0x6e09d800b00ae 0xac4155845d0e89 0x6c09f413b80ae) (w 0x782005c8570016 0x2c24b401b83d2 0x2405a8a308017 0x16c411780a7050e)) (q (w 0x19c43fb85e90b6e 0x182c24986dd0dae 0x15c21d87450562 0x25b40ec878080af) (w 0x118402c837500ae 0x124c00583fb08ca 0xd044ec84b70986 0x1dfc3c2878712c6))))) (q (q (q (q (w 0x215c249800b07f6 0x1dc40c4852480af 0xbfc67b84b70eea 0x1c0c3bb8b7f0da6) (w 0x3fc2f4885912aa 0x1824082813b0b6e 0x258c0778acb096a 0x15c305877f0f0a)) (q (w 0x1194230805906ea 0x15e249800b07f6 0x215a02cc90d0ef1 0x2a02bcbb300ae) (w 0x125c42b80570a7e 0x15e0908bb08017 0x125c42b8a610015 0x3be03586528017))) (q (q (w 0x28ca09dc1391051 0x81c513413f8682 0x364056802e8297 0x13fc557402f81ae) (w 0x33d40b4899e815b 0x1bc206bcceb09fe 0x276a06cc3371166 0x4243af41d98a92)) (q (w 0x2c40141ed8e92 0x8ae46987908413 0xcb630c86130fd5 0x163a1c0c76f0fa5) (w 0x2c6d743b5973e 0x184c30a87e88773 0xfce496877a879f 0x2c40e443187be)))) (q (q (q (w 0x113600589f6887b 0x117600580e31605 0x1db43a189b30eb9 0xdec22e44778016) (w 0x1d344d9879288bb 0x2c23b845d0fa2 0x1f4422e876c88f7 0x1f3a23dc47b0c26)) (q (w 0x11f600583cf0e2a 0x124e00586150e29 0x125e0058db11989 0x13041d6894f0921) (w 0x894603455b9516 0x2c09c8bba8af3 0x163c28689828b67 0x212a305c5630b22))) (q (q (w 0xeb442546298cfe 0x124c3b443a7874e 0x38c24b46538ed6 0x125e67884968ceb) (w 0x2cb2347c49d138d 0x1e0234bc90b0d62 0x15ac3b846b19812 0x1b7619687f08da7)) (q (w 0x125e21c887f092d 0x1d9415e810913f1 0x125c3e8874d0f62 0x10e443f843b08da) (w 0x194a24bcc8d0016 0x194e50383cf0cea 0x11ec2b284ed12f5 0x184c0c4803d08fa))))))) (q (q (q (q (q (q (w 0x156c32987d10f9a 0x10ec21c84ad08da 0x2c24b8a570ee2 0x1da42a08e5e88f7) (w 0x21cc42588ff0ee2 0x17a43b585c50b86 0x23f438182b109de 0x1d9c3a1875d08ee)) (q (w 0x19d44c688030eda 0x1f8a23bc00b007a 0x212c3c6876d08ba 0x11dc1e7861310e6) (w 0x15043e6447785c6 0x13d43e7884d1096 0x38ec2e285c309ee 0xac430085ff0bd6))) (q (q (w 0x200c3c9886b0e06 0x1f2c309803d131a 0xeb423b87d10e9a 0x3234489847b0722) (w 0x10e421d8437092e 0x11de005846d095a 0x23ea23dc211180d 0xb5c420447d8a7a)) (q (w 0x25b227bc12d092f 0x128423b45eb86f6 0x33c454e44778f0e 0x186c3d846538ef6) (w 0x158c4a646eb8fa2 0x1c160fc83268ddf 0x1c2e3f186190fbd 0x1c363e886190f9d)))) (q (q (q (w 0x1c3e3c286190f01 0x1df238ac21f0b25 0x10dc427471b936e 0x1c562ab87148e87) (w 0x130a23bc74308ed 0x301a3afc12d1ab6 0x2c38c47658446 0x1fc430d87bc8e33)) (q (w 0x9544d6476f90fe 0x10c44ec47899302 0x11b420b8a070986 0x17aa218c76f093a) (w 0x4243ad47e1896e 0x1dfa3f7c7770e8a 0x1fc600587871cae 0x223c47e85b713ad))) (q (q (w 0x1fe61bd898d0bf6 0x10c4236876f0fe1 0xe9e1d389128863 0xca23f8c4770ee9) (w 0x8ac71d47ff8e8e 0x1ffc3dd87b70f66 0x2c3b7860d0d12 0x284c6de89288edf)) (q (w 0x26b429685b11282 0x1dbc30882550f12 0x21dc1d3849d0876 0x12441d683a10fe2) (w 0x300c218855b0866 0x10c421d87ee8863 0xf7c3f085ac8863 0x1dbe00587f88a5b))))) (q (q (q (q (w 0xfcc3c4c6130f09 0x269c2c947e18f0e 0x1e243c347f1987a 0x27641ef87e08f13) (w 0x18442368bfd0866 0xf3c36e47e1893a 0x1dfc3b787808dbb 0x1f8423686dd0f0e)) (q (w 0x170c123476f8ef6 0xa2427a82670126 0x4e44058835100a 0x1d4c3eb87990562) (w 0x2c30686710fd2 0x13e427d8c788127 0x200c389880b100a 0x34843a742478016))) (q (q (w 0xf2c40942678562 0x99c11187950e5a 0x1c7c36484b7025a 0xbe44c2800b03d2) (w 0xa7c19b8943126e 0x1654049846d048e 0x1b743e3409390ee 0x24c3c342478016)) (q (w 0x11dc123843b0f0a 0xeb443b87710722 0x1b7402f84910742 0x11dc3ba800b093a) (w 0x10c460183a70866 0x1dda02fc76f0ab6 0x1ec2049c7870c2e 0x1e02123c7d30c2e)))) (q (q (q (w 0x4e439642678c2a 0x2c4fd43a78e6e 0x17e21c805e8863 0x2d0a23bc00b0cb5) (w 0x127452b455b82a2 0x15b40a28d9c8b87 0x1cb62b68c4a8cb7 0x1e1c3bf85eb0f01)) (q (w 0xeb41d088768e9f 0x17e646805e8edf 0x104e209841b1559 0x1f1e3eb81390f31) (w 0x17a38fc00b0e3d 0x2c37b405f8e86 0x1f8662283428def 0x1fe63ad810b0e51))) (q (q (w 0x2b523ffc8950efd 0x1af414e480382e2 0x107e005841e8d7b 0x115222bc00b08ad) (w 0x2c22944558016 0x108e005842288a7 0x1082212c00b0849 0x2c22c44218016)) (q (w 0xefe00583be88b3 0xef21e0c00b0781 0x2c1e143bd8016 0x1aa600586a88787) (w 0x207a40ec00b12b9 0x2c4d1481f8016 0x201600588049063 0x2632306c00b0c19)))))) (q (q (q (q (q (w 0x2c39048418016 0x21160058a368e43 0x29ca426c00b1419 0x2c5af48578016) (w 0x21fe0058b2090b3 0x2c7a392c00b0e49 0x2c4b948958016 0xd4e0058352915f)) (q (w 0x26aa459c00b1575 0x2c32e48d78016 0x23fe00589908cbb 0x343233bc00b0ced) (w 0x2c67c49098016 0x246e0058d34922f 0x27f2481c00b1205 0x2c6a549298016))) (q (q (w 0x24de0058a22925b 0x21824aac00b171d 0x2c62748618016 0x25ce005898e92bb) (w 0x35224bdc00b1af5 0x2c32749838016 0x26160058e3a8c9f 0x1bb22fdc00b0bf5)) (q (w 0x2c73646ed8016 0x263e0058e62931b 0xf2405c00b1015 0x2c45a403d8016) (w 0x204e0058812916b 0xa5a005c00b13f1 0x26460968c9704ea 0x26440a08bdb0535)))) (q (q (q (w 0x7c65749a38c1e 0x26ae3078cb0934f 0x1ac4d6c1e30ee1 0xb6458c49b380ce) (w 0x270667381290a1a 0x164a4ebc0e31249 0xb724ecc939187e 0x16445848cdd02e2)) (q (w 0x152c26184ff18de 0x24a16ecbfd0ab2 0x108a4f9c445159e 0x185c3c349f78d5a) (w 0xecc026853493f3 0x1e40158009070e 0x934128815700ee 0x86410f803f025a))) (q (q (w 0x14341ab89f30452 0x163c4f7858b0986 0x24e448a8bfd05ba 0x111421c85b10b5a) (w 0x1643b9402b8892 0xdd45e383c2807f 0x1a740e8817f0a6a 0x108435786ab0cbe)) (q (w 0x1dc401f87791762 0x10e411482191b16 0x1eba026c1e90892 0x107a02cc7c90c2e) (w 0x314c3ee80798d46 0x2f6403c87b282af 0x13402c81570c2e 0x2d3c2a584ed0b1e))))) (q (q (q (q (w 0x2ff425b84390986 0x91a026c9151272 0x1b6428f837b1b02 0x1e605e84210d56) (w 0x55e3a587b50f22 0x1f943ac80790f39 0x337402c81570c2e 0x130429d85591612)) (q (w 0x1344f784ff18de 0x12dc2d58939122a 0x111456784490872 0x2b2026c02b07be) (w 0x22a203cc4390aca 0x55e21c804d13d2 0xcd451a85590b25 0x19c4143877285bb))) (q (q (w 0x16401f84210d5e 0x24e425a891505ba 0x8bc224829f0be6 0x1e42143c4390936) (w 0x96a16ec79d0c2e 0xd5e137812d05f6 0xe1e3ee86170f65 0x2f622d5c891083d)) (q (w 0x4e42d58c530c2e 0xd5c02c82dd070e 0xa1c2fa84ed0a1a 0x1a741e142878872) (w 0x2f1c20f83578d56 0x7041d983750ef2 0x16044ad812d1762 0x17d449c89150a1a)))) (q (q (q (w 0xa1c1268093059a 0x1e40ab85670ee2 0x16bc45480ab0936 0x10e401583df009a) (w 0x91a015c445159e 0x2ec43da879f0fb2 0x8546cb82250ee2 0x173c503849b025a)) (q (w 0x2b3c45c81e90be2 0x24e42c5853b088a 0x1362b2802b0bda 0x2d405e82990f39) (w 0x148436b885f0846 0x62425b85a7068a 0x5a43b884e509d2 0x1d643d6812d042a))) (q (q (w 0xc8430b80590fca 0x173c2248439009a 0x111456788b90be2 0x17b449c858b0a76) (w 0xc92026c5650056 0xaa421186af0d12 0xd1416e810d017a 0x89c2748aab0e82)) (q (w 0x1643ac812d02d2 0x22e40f483210c2e 0x8943bb40598aca 0x13402c8079825a) (w 0x17c42e784490872 0x2b3c01585ed1172 0x245444f8565088a 0xac2f685651272)))))))) (q (q (q (q (q (q (q (w 0x15644fc8078809b 0x24e448a8bed0b16 0xafc4a880cc80b3 0xee01d817d02ba) (w 0x1b2c1e1851d1b29 0x4e435581d50d3a 0xfc3b984230d52 0xc74096803b194a)) (q (w 0x1dfc3be85930ab2 0x2f1c5d884c313fe 0x4643bc85670b9e 0x159c3b8860f12b6) (w 0x24e448a8a970126 0x10e402680590c1e 0x173c2228acf0892 0x2d3c01585f10bda))) (q (q (w 0x1e0c220802b0bda 0x5c44b485928057 0x250c096403b824e 0x15e445485cf0be2) (w 0x2c34049861117fa 0x12bc21c84410f06 0xac6a9802b0942 0x13619985928057)) (q (w 0x314202cc3570845 0x1e66dc89af04de 0xfc02ccbc700b1 0x1de42ca89c100f2) (w 0x392c5d8804d0be6 0xdd41d183d112b6 0x110421c8a931552 0x159c22487711aa6)))) (q (q (q (w 0xac2ca85630aca 0x23e2026c9e90936 0x1dcc3ba83df149a 0x1a6c318885f084a) (w 0x1e61a48bb70d42 0x1dca0abc02102b5 0x108c35586cb086a 0x16144ed415b8692)) (q (w 0x2d740f1415d87a2 0x13140ae424797a2 0x5762c78c370b1a 0xa1e1bd8d010f81) (w 0xa663e58bb70f7d 0xb3414b80b50841 0xba447c822f0ee6 0x1ae435a863110be))) (q (q (w 0xfa46788473112a 0x1dec3ad87870eea 0x134015811919ce 0x1de2026c4390ef2) (w 0x38dc5b242dd8872 0x27045b3432585f6 0x136026802b0b2a 0x1e1a133c2670f0d)) (q (w 0x7a434043578c2a 0x7ec3404387853e 0xe1c194451d83d2 0x7821c3c32b19f6) (w 0x145a2acc20b032e 0x159c5a44517893e 0xf360b883cc8b03 0x1616163855118dd))))) (q (q (q (q (w 0x16ae00180070199 0x102e20580990d19 0x2da2351c56512dd 0xb3c54346a98aae) (w 0x36d2355c1490a06 0xc9a3ecc6890cbe 0x61c31181250542 0x74409881370302)) (q (w 0x4c6344865f03a6 0x1c4a448c05100f5 0x2546300889f8412 0x1a0a4b7c3a91571) (w 0x82449749c18412 0x15ac0cf88f4925f 0x27a630d800a91eb 0xbda4f7cab50f61))) (q (q (w 0x32ca4f9c2530142 0xa3465649f984a6 0xefa4fdc60f1356 0x2945ef46998d32) (w 0x16e43de49fd81e6 0x283616882969417 0x288e5db88631361 0x17a2513c14f09d5)) (q (w 0xb1414b4a2f8b72 0xa2c5ee84249463 0x28ce307866b10be 0x57624d860f02b9) (w 0x183c28689cd0b21 0x2acc28186ee939b 0x1bbe19e834107a2 0x116251bcd831585)))) (q (q (q (w 0x7040474a4d87d2 0x18743c04a55837a 0x129c4e64a6d8eee 0x29ce2ec8784939b) (w 0x183c28684a70b15 0x2a1625c87e294ff 0x1ddc30d81c314e5 0x1284478812c950f)) (q (w 0xf441eb8a4e91e3 0x29fc47886a90946 0x2a1c3bb88810c1e 0x1e1c3bb861d0f02) (w 0x1dc2251c7770c2e 0x186c3da488183a6 0x23bc3b848f18fc6 0x221644287ae949f))) (q (q (w 0x1ecc30d89150fb5 0x1d2c05e87908c37 0x29fe22088828e97 0xbaa13bc2770aa1) (w 0x1d1c1154551835e 0x244c1b78aae8457 0x11fc5544a878686 0x297c23684529517)) (q (w 0xfa4353853b0d66 0x1bac1bd89b11482 0x244c30d88851516 0x128e47880930946) (w 0x2a1a30dc48b1549 0x2bc425184c70aca 0x1e0c53f80930c36 0x176230dc9150947)))))) (q (q (q (q (q (w 0x1a542f689d9037a 0x186c2458a7f0946 0xac44140938126 0x24e53680930b2a) (w 0x2a42251c4d90985 0xfa422a461b8412 0x220e1f484248dd7 0x22d2442c3e91165)) (q (w 0xe7c4ed48b5821a 0x1bd438f48f18a62 0x186c3bb49b18b42 0x29060a08c2293b3) (w 0x48419b4a6d85a2 0x22cc5a280d094ff 0x18b42bf84ed0bc6 0xfa421e87210d5a))) (q (q (w 0x11cc33a4a878c1e 0x23cc6fe89ea8ceb 0x2cac5aa8055196e 0x67c24d860f0982) (w 0x2e6c4ce84e493d7 0x2d524cec60f18ba 0x11cc49b4a9182fe 0x29fe1118a7e926f)) (q (w 0x245255dc6ad0849 0xe1a561c4a11622 0x7e430d49c19382 0xa1e14383be959f) (w 0x16c22d1c5a31081 0x1d256ac27b04de 0x228e451814100a6 0x1c8257bc0930e31)))) (q (q (q (w 0x2b1414d4b018d3a 0x2c0e0bc812c958b 0x1c8244fc89f1215 0x37044ba491f923e) (w 0x12346e04b078942 0x21ec59d8e68891b 0x2c46049843c9613 0x2c7e28185650b21)) (q (w 0xf5603183d5011d 0x378a58dc2751635 0x8c1ac42d585aa 0x2cae36c87209643) (w 0x14f430a82091335 0x78c0ab81e09337 0x97e055825e82af 0x213a567c61d159d))) (q (q (w 0x1832597cd47088e 0x2cce11782850ce2 0x256c09f89450685 0x14045f64b438242) (w 0x2c22280c84f090e 0x9fc6a74b09822a 0x2d261588804968b 0x2d9a2eec5dd18dd)) (q (w 0xdec48f4b578af2 0x2d761ba83be923f 0x93e1278bfd1bf5 0x222c0f283651641) (w 0x1c5a1b2c12d142e 0x1dec3bf878307d2 0x222e4db87b28e2f 0x25e2372cb010dc9))))) (q (q (q (q (w 0x1a4a4bcc6830e06 0x1e4a1e3c3c9078e 0x42c57b4b5f956a 0x27dc21e4af78642) (w 0x1e4a5b4c34916cb 0x250c0494b6b96a6 0x2dc62608b549287 0x11862308c3b08c9)) (q (w 0x1b725bbc3df1165 0x21025bec093059a 0x11cc3b44b818126 0x2cac2924b8f8fca) (w 0x1eac155879e9657 0x276604989d8973f 0x4bc5d5c47703a5 0x70c30389689767))) (q (q (w 0x2eee3658d9492d3 0x2f0e09385571141 0x7425e5c1f9039d 0xcda5eec65f18ea) (w 0x10f25f5c2cd1c2e 0x18bc66d4bf18c2a 0x171a5fbc0bd0846 0x1c4c4a885fd081e)) (q (w 0x131450145c78412 0x3cc4f28bde9807 0x5d441b49e5800e 0x24400048379ac6) (w 0x2afc2628bf88123 0x23d40cf821300e2 0x30b602a8c329813 0x30de221844715c5)))) (q (q (q (w 0x92412a8d771631 0x26c625c89b09877 0x183c1f882ef134d 0x2e04379890e987f) (w 0xcf448a490f8f06 0x1de45b4877c988b 0x270c625c0931893 0x141c6b249c3898e)) (q (w 0x153c1778533098a 0x270c56185d70686 0x924183812d05fe 0x9c0658291016a) (w 0x393a4e1c2550c1e 0x22b44784c4d9a06 0x12a404648ad8c1e 0x5fc32f8c4d115a))) (q (q (w 0x14342628b550c1a 0x126c09381750a0e 0x24c12482551632 0x22143bd48ad8ee2) (w 0x1e02442c7790f06 0x1c843168bc99792 0x313e2768d030126 0x21461981c51571)) (q (w 0x177462784a9011a 0x4b40cc8b55098a 0x1dc458b8019115a 0x30fc62289c31632) (w 0xfc4147849b0492 0x22b409681bd04aa 0x31144e18019162e 0x92414783f1187e))))))) (q (q (q (q (q (q (w 0x7142548bea838b 0x7161f88c451386 0x1f5c39b89f11211 0x1bb2456c7d50fba) (w 0x1dc4394878106ae 0x312c1928beb0242 0x13b40e284c709d6 0x92412a89c31632)) (q (w 0x9c0658291016a 0x30fc147860f07e2 0x104420241c5988a 0x270e2b68c4a880b) (w 0x1e1c55a86ad17e1 0x1e0c3bc877b0f02 0x1014178851116ea 0xbec17f812d1cce))) (q (q (w 0x9240658325016a 0x9541f881c504a6 0x101650e8914864b 0x1e043c386b10af5) (w 0x220e1a4888293e3 0x6e604481b9034d 0x15ec0fc89c30ee1 0x1e1c39086b10c5a)) (q (w 0x32c05a87810eee 0x13b41f883250126 0x92414782551632 0x1eba4e1c1c50c22) (w 0x149a4f7c7b913de 0x270c6258d650a0e 0xa4405a824904aa 0xfc419280270196)))) (q (q (q (w 0x1ddc51081228a4f 0x1fbc1cf893f074a 0xbbc18486891572 0xd04245854f0c1a) (w 0x2f2249fc093122a 0x2ae24e1c0931a06 0x270a1d2ccff074a 0xe7c4b749c38112)) (q (w 0x1c621cfc3a51386 0x10143f787771b9e 0x18b41cf817f189a 0x24c30687210cbe) (w 0x30ec0ba84ed0ee2 0x271c308893f1632 0xc942938291102a 0x2c5c0628019038a))) (q (q (w 0x924147825507e2 0x1774625439f922a 0x32c05a824904aa 0xe7c1f88325051e) (w 0x164c1138122851f 0x2c3c2f6812d0612 0x213c2aa8695060e 0x184422289150b06)) (q (w 0x714192839f051e 0x48e12483f1018a 0x1cca0e2c5651745 0x1082147c73716d2) (w 0x1de4192cb691136 0x24c38f885f073f 0x149e356898c874b 0x1e022c1c00318a9))))) (q (q (q (q (w 0x24fe3bb889b92f6 0x48e12985830245 0x160e30781a31781 0x177614d85dd02b1) (w 0x1dda4b7c2d11995 0x288604989c38016 0xa7c16686650fde 0xc4b785dd05a6)) (q (w 0x177612482550246 0x83c0e18d370b1d 0x48c2ee819d1346 0x53c61445dd8c1e) (w 0x6744d189ab13f6 0x1996091824904aa 0x48c1248ac10535 0x26ae6608d709347))) (q (q (w 0x48c12a89a3051a 0x1e040fc89f09347 0x1b9c3bb87710126 0x2c6404984ed0412) (w 0x160c17d824904aa 0xa340ac8b1909b6 0x49c001824904aa 0x5662ee86651346)) (q (w 0x1fbc5be829f1385 0xa6c16982cd060a 0x48c2ee89a302b2 0x25bc4d5829a82b3) (w 0x92412a812d05a2 0x67c35245838246 0x183c53d805e8bbb 0x16b422d88a88ccb)))) (q (q (q (w 0xb24611445b929e 0x28c2352c2110282 0x200c35f496f849a 0xc443c349a382d2) (w 0x270e2628c689357 0xf024fdc2d11b6d 0x45c0464a318796 0x29260b58a4894f7)) (q (w 0xcda560c2c71bbd 0x108a58cc121042e 0xbfc5f54b7d817a 0x4b40a087629747) (w 0xade09082b697d7 0x291e19b8169148d 0xa6a15bc2b70db9 0xf7c20f41238246))) (q (q (w 0x847134c3b868a 0x31160db89f2987f 0x312e66789290f0d 0x313e4a081b71491) (w 0x2946228d0b12ad 0xa72622c00713e6 0x313e12a8297189e 0x2a0c49884e1057d)) (q (w 0x14622829d189e 0x249c3d84c4584aa 0x1ed43d987af0f72 0x1ecc4d887b88f5f) (w 0x2fb23dcc0930f6a 0x48c14a49b19b06 0x314624d8b2e8247 0x316e0a382d10245)))))) (q (q (q (q (q (w 0x7d420c80f71c95 0x36e06d81f481ef 0x2aca635c7f90eed 0x172c2d64ab38682) (w 0x136026809298db 0x24a22dc66508b5 0xd044ee42b7856e 0x27762b28e3e8ccb)) (q (w 0x26f24acc2c512b1 0x121455249bd8aca 0x145e002851698ef 0x156a63cc61d19f5) (w 0x89c355455b8ada 0x7d624d81f48d57 0x2d42246c1170919 0x126c06d4b518ada))) (q (q (w 0xe261d6838881b7 0x28ba22ec47308b9 0x1c4fe4a2f8c26 0x31ee0e185dc93fb) (w 0x287a41bc83714b5 0x65440d497f92fe 0x91e2b382469037 0x140201dc1790075)) (q (w 0xac45fb45018aca 0x296e2248c36943f 0x204a2fdc6150bf5 0x159c1da48138c32) (w 0xe1e30e8386876b 0xba196c32d0c9d 0x24c195402f820e 0x10b427341078642)))) (q (q (q (w 0x141c0a482d10536 0x67c2b581e289cf 0x193e5b380928c3b 0x7624c2c6191309) (w 0x185c4a841d98ac6 0x35e2b280d697ef 0x2d0a545c49b1515 0x8444514b438936)) (q (w 0xcb62f0832c9147 0x130a4c3c4ff130d 0x3d426f4c378a0e 0x321e2838da289bf) (w 0x33a2473c8e70ee5 0x10445454b95972a 0x31dc23f89631226 0x8bc4dd4a8b8bc2))) (q (q (w 0x18c40ea8d6b025e 0x39344244c778cbe 0x323e3c4803c9913 0x126c01e847f0f11) (w 0x325628785929927 0xbfc647c49b191d 0x1cfc30c873a9937 0x258c4588aa4993b)) (q (w 0x2bc461c48b188c2 0x126c54b83d10822 0x199c14a496383ea 0xb241fb8609148e) (w 0x141409683a910ba 0x25144b182b707ba 0xf40fa8311061a 0x2176649849b191e))))) (q (q (q (q (w 0x4b420f8c770d5d 0x1c545e3806b0312 0x1de4225877106de 0xfec1ef88731272) (w 0x2a2c4588d79027e 0x281c52184c30efe 0x326c3c287750e1e 0x47c08c81210e52)) (q (w 0xf46498c8f10ba 0x199c5d4413f8936 0x4fc50989130d2a 0x2ac4de86108d5f) (w 0x10443578403000a 0xf43c4813f1426 0x2f941868bea8d5f 0x315a38ac2190ace))) (q (q (w 0x2d4c36b885f1226 0x1e245528783113a 0x2d4a36bc1890a32 0x1b640ea83c3099e) (w 0xbb433d88530d3a 0x62436b85b5045e 0x38c38a877100d6 0x1df401e878905c6)) (q (w 0x130c09f877b06f6 0x1e2404b8a070a32 0x26d43bf4097807a 0x1d6c62f86af012e) (w 0x27fc6b140978232 0x3832357c30d099f 0x4bc14a82f9045e 0x183432f863103a6)))) (q (q (q (w 0x8644ff877100d6 0x254219ac1e9066a 0xcd46b0853b08e6 0x1dec35787890f0e) (w 0x4643ad8c5f027e 0xcd460046af8956 0x1e243c3884108e6 0x183c08c875b18be)) (q (w 0xcd609f877b0956 0x1dc43ba80e311dd 0x4b429d86a505fe 0x183c18685ef0b1e) (w 0x1dfc19a833306f6 0x1dec04b84ab0d5e 0x25e08c875b027e 0x213c2c9850f1119))) (q (q (w 0x1e2419984b1061a 0x181c04b84a5007a 0x25c252803d0f12 0x1dc463a892e812f) (w 0x14ec188812d0d4a 0x26ea199c30d0f02 0x19dc3be822f0292 0x16dc071812d11ae)) (q (w 0xbfc30487750622 0x1dec090830d0666 0x318408c875b027e 0x1c3c01e84a50f02) (w 0x1e0a199c785012e 0x1df44028c4b150e 0x13ec27784f9163a 0x1de43c2857d1772))))))))) (q (q (q (q (q (q (q (q (w 0xcd63c387210c5a 0x4b40f085eb18c5 0x150c0a782c3096e 0x23f430787810a3a) (w 0x7a409f877b1082 0x1296387803d0d4a 0x2f1c4908d910fe9 0x31d43b884a50efa)) (q (w 0x1c8434e86cb066a 0x12743bc83330f0e 0x1e0401e8c610c1e 0x1dec62f80970e1e) (w 0x25e090813f0f0a 0xcce3e886130fa5 0xcd63a086130e7d 0x4b2143c2870531))) (q (q (w 0x8a4045892b0382 0xadc1b6829987b6 0x2b9c19a44a5812e 0x19c252870700d6) (w 0x1dc2255c0971c32 0xcd403581b70b02 0x19c25284ab0622 0xc3446787708957)) (q (w 0x12ac64e86dd00d6 0x12960338097094a 0x1e043be8bc70fe9 0x1b2c255c7790f0a) (w 0x35fc097814f0e42 0x1dc41fb849d025a 0x25c252803d1762 0x2ec43b888f30e0e)))) (q (q (q (w 0xf43078067012e 0x23cc38044fb894a 0xf43078067042e 0x25c27d836d094a) (w 0x66c47f87828a1f 0xcec644878708e6 0xc2c1868a770eb6 0x25c27d836d0586)) (q (w 0x143c3b8877b0f0a 0xdd439242c3827e 0x1dd43c384731156 0xbec188875b0676) (w 0x183c161812d061e 0x1dec04b84fb06da 0xf409f850f0ee2 0x13ec1b68299094a))) (q (q (w 0x2d6a14cc09700ce 0x3012161c1c10386 0xc3c2c787f10c1e 0x129610f81c30622) (w 0x13ee3d586130f59 0x201a287c69908ad 0x184c3b64607843e 0xe0619980e30702)) (q (w 0xbac0c489b5171d 0xefc28786a10c62 0xccc25283c50532 0x13ec1c086070ee2) (w 0xc3c188803d05f6 0x2af21c0c13f012e 0xccc1c0837b0c26 0x143e09f8311007a))))) (q (q (q (q (w 0xdec28789b50fc9 0xc4401e83330702 0x202c3f14381827e 0x1dec1ba837b1156) (w 0x13b43c48b01077e 0xf141c0860f1bd2 0xbec424829f094a 0x4fc095830f0622)) (q (w 0x2eca1c0c0970532 0xc7419b8d7f03d2 0xe0438382990de2 0x25c70c8b67012e) (w 0xe0470c8ae70f12 0x25c70c8a45012e 0x1ba43c243818702 0x1e0c3bc850f8ef6))) (q (q (w 0x8bc42086f30f0e 0x1b7401e849d052a 0xfdc52382ff1556 0xbec09682c906da) (w 0xe0404b813f05f2 0xe0404b822c8c0f 0x231c2f4422d8c0e 0x17dc38f87f70f0a)) (q (w 0x8b414f8381079e 0x1f2a34cc783038e 0x312c3be46a59242 0x1e0463a83cb1026) (w 0xe0434c87290f0a 0x25c43a46998bee 0x1dd433a875a8d5f 0x1f3a36bc3cf0ef6)))) (q (q (q (w 0x1a963df87350d4a 0x1dac39389210ecd 0x181c1c086d68dd3 0x1a643b886af027e) (w 0x1e045e38a308daf 0x1cbc422873c8de3 0x1a943bc86e90de2 0x211c359886b0d3a)) (q (w 0x4b2374c8410e42 0x20ac0a78d7f0ab2 0xfdc35786d70dd2 0x25c09f86990ee2) (w 0x127430786070532 0x263a2acc381079e 0x21ac3598847065a 0xcb62fb83cf1082))) (q (q (w 0x30b41c5833d12f9 0xcb45b184c31156 0x784038814f051a 0xa7c16581b711e6) (w 0x1abc495831d0382 0xe0430782171632 0xdb409f86070bee 0x1ea165c0970ab2)) (q (w 0x2954045801700aa 0x22ac1ba83bf078a 0x1562196c21d0382 0x35fa34cc0971192) (w 0xa6404b892b08c6 0x4b4196833a88c7 0x1c84429869d08c6 0xdb416587710d32)))))) (q (q (q (q (q (w 0x4fc2fb83cf0ab2 0x181c1c08299012e 0x8b2165c7870c1e 0x8b604b82c906da) (w 0x8b4164cae90595 0x15d447d422d838e 0xefc3ba8781104a 0x4fc3bd81c706f6)) (q (w 0x23f430383810532 0x1c8434e88531082 0x18643b5413f8efe 0x1c3c09f42cb8eda) (w 0x5fc4df413f8702 0xf2c409877c8677 0x1e143c08ccf18ea 0x4fc28c822d0702))) (q (q (w 0x118c096422d8e52 0x183434f865f065a 0x183c0e38299087a 0x25c1b68381056e) (w 0xb2209fc13f045a 0x25c09f877107ee 0x1ea430c87aa812f 0xf41c0870e827f)) (q (w 0x18544d5403d812e 0xf455b812c812f 0xb344d1422d8992 0x108a14cc129007a) (w 0xf4166829b016a 0x1dc42bb81d2856f 0xadc097814109aa 0x197c42f86c9045a)))) (q (q (q (w 0x31845db86a10d36 0xa64096422d8692 0x8b45d18337061a 0xd5c264803d059a) (w 0x5043b84097812e 0x141c6748660845b 0xbfc096877d056f 0xada164c03d059a)) (q (w 0xb2215bc03d059a 0xadc14c432d861a 0xcdc186812d0533 0x25c19683568703) (w 0x25e30a87870622 0xf2196c2ff0f0d 0x25e04b87790872 0xd540d481df0add))) (q (q (w 0x24540018b170c22 0x28c2e58c550952 0xb34018829b0d7e 0xc44186812d056e) (w 0x2ec41164357807a 0xf3e14c812106ae 0x1dc455b826f197d 0x4841e78bb1025a)) (q (w 0x1e1c188803d059a 0xf41668380879f 0xb341e789430f0e 0x25c1968615007a) (w 0x1ac39d40978c2a 0x25e04b8780865b 0xe0649088630845 0x229a1e7c3ed0841))))) (q (q (q (q (w 0x1de45b28721076e 0x2d427681e9012e 0x2c6c21c826f052e 0xb3419b81bd025a) (w 0x31643b88bab007a 0x4b46bf812f04f6 0xb3419b81e9037a 0xf3a1dbc097007a)) (q (w 0xd2c1a386ad030e 0xe445b2843d12aa 0x1ea43f383430f86 0x136c3b889c5076e) (w 0xdbc05a84390882 0x4bc14b89d318b2 0x35fc137827b1636 0x7a45d18097025a))) (q (q (w 0xf41668337037a 0x1f0c5b487d6876f 0xefc2288420879f 0x10f433b869d0d5a) (w 0x1f5406787cb122e 0x1ac07783cb122a 0xf45b487dd0e6e 0xfdc3b8836d0ef2)) (q (w 0x139c1e78415045e 0xc40ba85f50b4e 0x5a414d80b51cd6 0xedc21c82cd066e) (w 0xfb604b803d1746 0x1e8403583490701 0xf3c1f6872f0f4a 0x17d405a85a709ce)))) (q (q (q (w 0x1dc421c80310536 0xfdc0b48e6b02ea 0x2e8c19b83b706da 0xc604b803d059a) (w 0xf421c80971891 0x1e1c33a877a86db 0x95c2d484610eb6 0xa5c14d8d7113a6)) (q (w 0x12bc254836d016a 0x46401e8097059a 0x271a1b6c7750062 0x24a43bf43818952) (w 0xb343c3851d0702 0xf2c1b68031007a 0xdb60188c5f0f02 0x48a1c0c19916a9))) (q (q (w 0xf4166836d1cb2 0x31546228610876f 0x160c61482970952 0xedc17d82f9194e) (w 0xb34018836d0246 0x28043bd4031807a 0x14dc1ba82c90ef2 0x2c8c0d280a116ea)) (q (w 0x51c2d58c550f06 0x2ec42228603098a 0x10e43b881210892 0x12a4308856f1c72) (w 0xc44096814113a6 0xbfc19b8357061a 0x69601e82cd0062 0x29c5ba88e90ced))))))) (q (q (q (q (q (q (w 0xa5c5c3895f045e 0x11142548775034a 0x4b471c8141028e 0xc3417f831106ae) (w 0xc4c04b82cd066e 0x223204bc03d0062 0xbfc01e8299156e 0x4b204bc031012e)) (q (w 0xc3417f8311056e 0x274a018c031012e 0x2c04490409784f6 0xa665808286834b) (w 0x138a15bcd9b130d 0x362c2b28ac1085a 0xf416682970c82 0xc410f8225025a))) (q (q (w 0x70c259858e8593 0xcdc2b3826f025a 0xf416680310432 0xd5c62a829686af) (w 0x2c644518075000e 0xb3458b80310ace 0x48453e4357807a 0x6f470e812c86db)) (q (w 0xf41668579066e 0x2d3c16443b78062 0xc410c803d1b16 0x161421c8c488593) (w 0xf402680b50522 0xedc112821f025a 0xa6a148c2c90062 0x1dc45d882911766)))) (q (q (q (w 0xb341b681e90432 0xc41db803d009a 0xc41ab85808523 0xf1430542c9836e) (w 0x1de40c48bb70efe 0x197c3be81d50eea 0x2ec421e860d0d3e 0x339c18e82c90ee2)) (q (w 0x46402682cd06da 0xa441378031076e 0xbec2c143cf807a 0xfb601e803119ce) (w 0x4bc14d80b51891 0xb340268439079e 0xf401883b707da 0x9bc1f6831d1b36))) (q (q (w 0xedc08c803119ce 0x159415b43cf807a 0xc746228590856f 0x2c6c73384b318aa) (w 0xedc08c803119ce 0xa5c14a80250522 0xfb601e82cd079e 0x315400389b50351)) (q (w 0x159c1ab81e30952 0xfb42868ad916ce 0x9414883b70062 0xb341e78297052a) (w 0xb244d74357807a 0xf3c15b8357024e 0xb340188ce70522 0x27443944031807a))))) (q (q (q (q (w 0x107a148c787007b 0x17c45442c9978e 0xd5e0188772859b 0xede5fc88e111e9) (w 0x309c096850316a1 0x2dc46848b62879f 0x150c0cb8c7b17ce 0xf3e26083cf025a)) (q (w 0x83c2c78c330a69 0xfb62a681971066 0x162a1fbc56113b5 0x152c478858f1bd6) (w 0xe3c1d94415975e 0x10b60cb8b70871f 0x4b4228c19702ad 0x316c09644618c1e))) (q (q (w 0xffc12c85b488c7 0xffe0b489b884b3 0x1d6002800700e9 0x1e02259c7190eed) (w 0x239c38f87f7193e 0x1e12271c77d0f0a 0x2e7c3c744e791ce 0x1edc15587e88a1b)) (q (w 0x327c3c2451d8f32 0x139c3c085378efa 0x158667889728ab3 0x1dfa20ac41503b1) (w 0x177a2bac77b123e 0x130423044198832 0x15de0e189ce88c3 0xefa2c1c37b0a3d)))) (q (q (q (w 0x374466745858db6 0x7ca2d4c77b0eea 0x81c3944607841a 0x19063bb86198f02) (w 0x1986109860f181d 0x35842c88529048d 0x5c455542478c1e 0x162a34cc14106ba)) (q (w 0x1a6e307858f02ea 0x1a863bb80930771 0x183c2618a171a75 0x1afe10886af824e) (w 0x244a36bc349083d 0x2e8423546db8d2a 0x308429c46e988ce 0x18bc21246f18a62))) (q (q (w 0x8bc43347018516 0x165425b84c50b4a 0xb144ac8ca28e0f 0x105c5588b128e2b) (w 0x1c9e1ef84208e4b 0x1c62217c5cf085d 0x2da43d9473b8f16 0x6c4312473d8126)) (q (w 0xca40b18601166e 0x6b40c847a18656 0x6b617482e7008e 0x1f0e3a282bd0f09) (w 0x29023ebc29f190a 0x12f42d447e7842a 0xafa25ec5950efa 0xc243f747e9994a)))))) (q (q (q (q (q (w 0x3c441c47f185fe 0x3741798bda900f 0x183c01a80a1013a 0xbbc5ed80dc813b) (w 0x2f1a050c0a3013e 0x1a7c25b83c317aa 0x19c0ed843d1656 0xeaa409c17f0ef2)) (q (w 0x1dfc1bd88130612 0x2740508b2705ee 0x12743308c11000e 0x2cbc049877b0c1e) (w 0x49c6898cd718a2 0x28608287f1006a 0x1e043bf846d113d 0x183c2b3856b1a8e))) (q (q (w 0x24c05087871027 0x2c1a412c105092e 0xc7c69680e9015e 0x344c6088497024e) (w 0x2860508105104a 0x11b42398b430ef5 0x231c43587831216 0x1e1c3bf899b1082)) (q (w 0x2f6a057c7810f12 0x302c05788210ad6 0x4b416c816b02f2 0xbec10b8b190eb6) (w 0xb8c0e382f905fa 0xaa45998b26815f 0x7843b980ed025e 0x20842b5835d00e6)))) (q (q (q (w 0x1ce17181c70c3a 0x22e461488c716ed 0x2bd43c1889d06b6 0x3a66898c110efa) (w 0x22741ed86b10a41 0x5fc0ed8259011a 0x1e1c60880ed01d2 0x344c50b816b0efe)) (q (w 0x5bc0b68143060a 0x5143be884111fa 0x2bc04983011b9a 0x224c04640e9893a) (w 0x2d401f80e903ba 0xaa438f866b0512 0x4bc0a0816d0ee6 0x37341808d1300e6))) (q (q (w 0x1d1405780930eee 0x1c441385ae81d3 0x17ac60c81df113a 0x247c47e85b702fe) (w 0x1dec3bf88411336 0x201c3c086b10efa 0x50e49885670ada 0x12dc3c085eb0ef5)) (q (w 0x1e1c396899f100e 0x30ec27441dd8efe 0x1e0c2db84ed0b62 0x1de451785e91016) (w 0x824381843d0d5a 0x1e1415e85c30f0a 0x210447e878703ba 0xd7640e878283bb))))) (q (q (q (q (w 0x170e3bc803f16d1 0xaf41ae82591036 0x247c3bd42598e8a 0x1e144cf88070d62) (w 0x7743be84c304b2 0x30440f0817f05de 0x1cc3bf80e90286 0x1fbc1808dcd1a26)) (q (w 0x1e1c05780930eee 0x1ce3a281050fe2 0x2be1e98063071d 0x1182074c49716cd) (w 0x1dbc3c18d47155a 0x1e143bf88ff0bba 0x11244ba86970bbe 0x2a43bd84730886))) (q (q (w 0x30443c380df01e6 0x11243c241438f02 0x305457a878311fe 0x30443c381950286) (w 0xc1c0e18d29025a 0xc1c3c38813025a 0x3a43ad8093025a 0x1e120a1c10500e6)) (q (w 0x7763c1846d11fe 0x14ec69488770d61 0x28b4420886b0c02 0x351c223846d0e12) (w 0x2c9c1f9425984e2 0x16c449b83df01be 0x1e1442088ff0f06 0x126c66184490ef6)))) (q (q (q (w 0x24c409878704b2 0x9ec181878701d2 0x1cc3ad814304de 0x4a40504143820a) (w 0x1c2425a40a180e6 0x351412cc49b088e 0xbcc60a889e84f7 0xd7618187870126)) (q (w 0xe3e2368cc31a8d 0x1a5c1e282590ef5 0xbdc06f838f0c42 0x1e040f480e906ba) (w 0xc0c3c3877f04de 0x32ea12cc21b1a26 0x23fc3c18611198e 0x11241c780930f0a))) (q (q (w 0x9642b58b2701be 0x344c13783030f0e 0x1cc074875b0286 0x2846e680a1020a) (w 0x28650e891280e7 0x50e01a83d512e9 0x1e2212cc6190e31 0x1fbc4b2435d8056)) (q (w 0x21ac5c043d58eee 0x1e1c23687811216 0x15943924461909e 0x1fbc4e045dd89fe) (w 0xc43bb80930892 0x18762ee87811676 0x18863c288ff0f0d 0x307465f824d1849)))))))) (q (q (q (q (q (q (w 0x9543eb84028d2f 0x1dd466f8aad0826 0x211c2ff8b6d0b6e 0x1dc41048b810e26) (w 0x24c3bd829f0d2e 0x66c3c3875b0eee 0x18843c18ccf08c2 0x1c244278b3b0c3a)) (q (w 0x1fe2201c03108da 0xca429d81e91a52 0x21ac3418601064e 0x1c960498b810412) (w 0x11842b287870eee 0x18743108783199e 0xc4236884f1676 0x16dc63744038806))) (q (q (w 0x21ac14f84e70bfe 0x11842b28b810e4a 0x1e1c23683210c2e 0x333c2018b3b109e) (w 0x1c4c359891a8807 0x33c410488410ac2 0xd744ee8b670eea 0x1e1c384877b08da)) (q (w 0x333c2ca8b3b109e 0x100e20187770336 0x16dc47e852d07e5 0x1e0430a85fb1082) (w 0x11b4667819b0806 0x213c3c387090ef6 0xfcc2cb85ea8807 0x23f43bf86150ef6)))) (q (q (q (w 0x11b43bf85fb1082 0x185420187830e12 0x118642787870f02 0x33c444a867d11f1) (w 0x213c0ee87868a5b 0x118425089c68b2f 0x100c2ee81dc88c3 0x776427878708c2)) (q (w 0x1d1408f8e05066d 0x1dcc14f84e70562 0x16dc21844038f0a 0x1de2230c46d0863) (w 0x1c243bd84390e46 0x165c3c181dd0efa 0x17ee01880930bbb 0x1de430bc3e90591))) (q (q (w 0x1e045f886ad0872 0x213c3c387090ef6 0x18762cb81dd0f06 0xfa42968b570ee9) (w 0x177402684390ef2 0x1d6c384877b08da 0x1dcc2cb87831676 0x114a296c61d0bf6)) (q (w 0x1acc2b186011472 0x82442083f30e26 0x11b421c877907d2 0x13143c187090ef6) (w 0x1874049859703ba 0x14b642787870a5a 0x1c822eec4c31151 0x13b45e384b7159a))))) (q (q (q (q (w 0x17742b18ab30a62 0x1c241a083ad0742 0x1654427835d0efa 0x77421c87790a5a) (w 0x1e1c2368431122a 0x14b42ca884f06ba 0x15845c686008743 0x158c3b885890eea)) (q (w 0x1dfc033806b06ea 0x1b945db83bd0e52 0x18a4218c3c507b6 0x1c4c390869d178e) (w 0xe8402f87790412 0x1df4296859506ba 0x1dec427878703ba 0x16262368b3b0e12))) (q (q (w 0x29a41c884f512e1 0xd0c4c084031016 0x33c407089e10eea 0xfcc54e837b08b6) (w 0x10c42c4877f0986 0x1acc34e86ad178e 0x1c8421e87790e26 0x11b402f82091082)) (q (w 0x1d6c3c387090ef6 0x213c1ae877d1676 0xe843c2852d0b2a 0x11b433f40e183ba) (w 0xd7410487130f0e 0xfce2968595109e 0xfcc4888bfd18cd 0x1c2407084b100be)))) (q (q (q (w 0x3861d0852d03ba 0x93c1f9c6750ee9 0xd0c49c83ad1222 0xe84070841b0bbe) (w 0x1e1c384877b06ba 0x77459d875b109e 0x1182070c52d0b2a 0x213c3c387810c2a)) (q (w 0x1c2402f435d81c2 0x12dc21343a18a5a 0xeb63fa84d70f0a 0x3442201c27d0272) (w 0x1dcc1f98aad0826 0x1c243bd81c70806 0x7743be8b3b0eb6 0x1e0430a87210d96))) (q (q (w 0xd74070884f0f0e 0x104c1a143f38a5a 0x100e33a87750ede 0xf1c1be80911825) (w 0x6941e083c30e52 0x20541a180670812 0x12449940918ede 0x390c300855108ae)) (q (w 0x2443ba8cf10ac2 0xeb40978135027a 0xfcc3b884030ee6 0x11b41d08779178e) (w 0x2cec3ad87090ef6 0x1df45f886b70d3e 0x18c4104871303ba 0x185439086cb0c1a)))))) (q (q (q (q (q (w 0x38442787870f02 0x1842024c35d0a5a 0x77402484c308b6 0xb32024c35d0a5a) (w 0xd740ee84c3129e 0xfca048c52d0e12 0x17c3b88779178e 0x77438480910ad6)) (q (w 0x3682024c0490a5a 0x3442a787830986 0x1de43bd8441122a 0xc84049800a8123) (w 0xc4424b8ae681c3 0x1ca41e5878083bb 0x1ac0fd895c859b 0x1ecc57f87ba86bb))) (q (q (w 0x1cc41e580930f6e 0xdec1df43a18f6e 0xfce2e1877c875b 0x100e21e86b70e2d) (w 0x10262db84b71165 0x104e39481f715ed 0x7842ec814f0771 0x7a430c817f0bde)) (q (w 0x1dc4307871912e6 0x31ac04987750826 0x1dd424d877b19e2 0x64220dc75b0eee) (w 0xad41e1837d06f6 0x17bc19489b314e6 0x80c34f868902fe 0x25cc0f4861903fa)))) (q (q (q (w 0x2f1c57b843d0c1a 0x31ac39484130836 0x24c24e87790c1e 0x1dd424d877b19e2) (w 0x25e20c8c7770eb6 0x25d43f787450412 0x183c2f7888714e6 0x6441ed87770126)) (q (w 0x80e0c4897283fb 0x29743b88c350efe 0x24c25081fd0436 0x1dd424d877b19e2) (w 0x2c543c141fd8322 0x2da40e984bd00de 0x189405a812f0c8a 0x139c15d8297052a))) (q (q (w 0xa7c13284490f0a 0x8bc0c38181064e 0x1fbc344865f0db2 0x1834390867712e6) (w 0x24c24e877912f6 0x1dd424d877b19e2 0x7f43c0877703f2 0xf0c20e82888827)) (q (w 0x53c033877309ce 0x344c0f081e3025e 0xf7c41d85b10ba6 0x183c667837b08b2) (w 0x19c421e86b70d3e 0x344a0f1c0930c1a 0x4bc25b81e114e2 0x1e043c284ab136e))))) (q (q (q (w 0x2444e7441b8efa 0x183c0f18bc70836 0x1ab40fe81910ef2 0x8bc38f86c9087a) (w 0x33c44b9817f0cee 0x1dc404987750ef6 0x127424d84a10826 0x1fbc0388dca83c7)) (q (w 0x131438383870baa 0x11643b983750a72 0x1e0c38b83e91306 0x1bd40bf877103c6) (w 0x25cc20986b70d12 0x1e0421e860d0e3e 0x24c3bc860f03fa 0x1ddc3ba877b19e2))) (w 0x1c624e849b0322 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,70373106712608),(10,130868802688602808906743815),(13,1071952929991475249),(20,69521425950599285541626006),(21,136905371951218),(23,5679282685920724468779951402958865),(24,1581239),(29,76171219020328988810092713),(30,11806564794244293582880),(31,117659959230487),(36,1810632),(38,136905372213377),(41,1071953480082833547),(43,106113676992527),(44,1035875748017258510),(46,16040910894),(47,133605495619799),(56,1139533314157658268),(57,102816082436129),(58,9866182799),(59,11678122127),(60,302207300037985712646679497921454776958990),(72,846827460616836761603813326918),(73,1572993),(75,9187559539074112331943),(78,4523440384085755565061152330375313),(80,122060220375185),(86,9187564047074940698838),(87,584378428820696235420555550858),(89,116560246309013),(100,73148793777319922036564137),(103,129207314825421),(104,1540294300586926150),(107,623997044324487282064853745838),(108,5111781296717240300404234865836184),(109,1139531116207874199),(112,4362534944),(116,869297544165064857),(117,8966117539901095518355),(118,102814874558598),(119,4612194984013112664081),(123,76473598085214583360544928),(131,175926222913568),(137,106114617417881),(145,1121499123901980838),(146,222104838832168),(152,8782600290678451883182326737420302),(153,31131758528153741401669642),(157,93696215596106098189680687),(159,1117024661466521658),(161,72844274646891662031397009),(165,13577380161132188672017),(170,71939609680754869359984774),(171,71939572589096243238879400),(172,76171514118675878886400139),(173,6715083273822211006486),(174,75264561580639609889218736),(185,4868293345967603203088656224075916),(199,17531343052985563827470346),(205,16309379303),(210,4722875446258225520654),(214,777458383382388615679209488424),(217,15680218877804174196748),(218,1053939631262097546),(220,4746598883509989897574609851596936),(223,76171182144862937689759914),(226,1121528813870399654),(236,9335137998015014060236),(238,1139516820342177945),(246,6862891440529069260833),(249,1058442681200550027),(250,139102919458976),(257,576519580135317530),(258,1842034374364004401),(260,3383424),(277,1116998272919207993),(278,100616656707630),(282,8486484144393913065499),(285,11437247068317056942099),(290,34456378341592113233592338),(291,4888642615820127154968210158518447),(293,828762948898177171),(295,1094507216642728117),(300,1080943083996586016),(303,1089987120515678387),(307,16913399937),(309,11142698173774585741350),(312,8781492448984833335435),(315,134702456807590),(317,120407261913233),(320,1378133375638200343),(323,100953940049995807582715918),(327,8486466123400078344208),(328,11807051193449410060320),(332,70730646931632088215584782),(343,1842038771873669164),(345,11806492703664101392409),(347,9298280541963484070064),(351,73450729886136376067539078),(352,36269877760486248263516184),(353,72845455270044723861192849),(356,188031924101202),(357,1117024659453255708),(358,16107307089),(362,1121529913448865973),(365,1121502421899804825),(366,2039894),(370,7505387856700126030729720984199195),(378,8929224050653896237191),(402,103372086837130239513649174),(406,1080943082922696719),(409,1135043460169998426),(410,1135043455203942416),(413,1071985919097659435),(425,4722884455657577693222),(426,139104597401805),(427,1581110),(429,8486502191235264069766),(430,34155954825249610090799121),(434,328071750991315124192989145659971424608428),(435,1094495120403939478),(438,132504104665233),(440,62870636630567371377090700),(448,71032730835103356953141386),(451,11806956639300933394464),(452,8929291606847599067341),(455,689130465970069533),(458,1630361895557636173),(463,103372086837130245285347350),(464,911198831170329078192247668784),(466,8929260079450848493590),(467,8486322008206566809616),(469,435806883542358030672054009992),(470,1504261105521393678),(474,72846414644858892733243558),(475,71939757254718454488228009),(476,1116992771736477728),(478,183623811153990),(479,183623811153934),(480,183623811121166),(481,183623408467982),(483,224307956056145),(486,8929061901823307538601),(487,5030639291597622262496612872216744),(490,11806780984074676707384),(502,8892402629446565486765),(504,842273747645841542),(505,1035945574254444672),(506,596759038692839543301761269936),(507,623994324130717185557264957612),(511,100617193595030),(513,8929278093843585753114),(514,136904097112209),(515,599232500440088165882096926854),(516,1103506711866400850),(517,28110587807869520008265734),(518,921139219441970303187357696050),(522,76473450493254742402875572),(524,138555110105268),(527,188022327492678),(528,188022327492630),(529,188022327394326),(530,1540278906820018198),(531,9187577560622870315190),(534,601709892007997357694217724042),(535,1121529913650462901),(538,13208337187767973240879),(542,3506304),(550,68723839205408),(552,589330491578065396123341004968),(553,1558296054712647754),(554,1558296054712647706),(556,1558295504352788506),(558,4612167953619255377949),(561,9187320822455069933703),(564,990912328102002771),(571,2482304),(573,1121502421832769696),(574,109412398870107955571154991),(577,1139544312226996437),(582,923324245609709713),(585,68727060914268),(586,4243192539750297124886),(587,869290946692645017),(588,85772108693537),(593,131407344902371),(594,74962293128649617765146784),(597,13208985781440458965030),(601,105561706594336),(615,9335137998013805895860),(622,128106460790951),(623,986391134678147211),(625,74962256289195869042901108),(627,136352328237113),(635,7121253956603625078937),(637,1135043458022514746),(640,1139543212379840688),(642,131955691233424),(646,9150449853955188408377),(647,111834788881267204559659058),(651,1035948325248360595),(654,9150666030035837517881),(659,15828342363011576160278),(662,16242155720),(667,113648177664733993184927800),(671,133606435152087),(673,74962256293718160435437736),(674,37783101318056363772248104),(681,8855504630003004965036),(684,931005871798895162593184317556),(685,1040428282691068039),(687,5111781311226268831380319266767016),(688,702631916721365034),(698,1053962168162943018),(699,1139547611231649965),(700,1121528811319795872),(704,1085463729074946190),(705,1630362445917470811),(706,199566729756686),(715,136355683999944),(721,576524531696025650),(724,109416752833195136326058031),(725,117657945956491),(729,4722830383870988599310),(737,963870386017009767),(739,112434824153659314663161908),(740,120960977617050),(748,139104932995244),(757,13356005721448725102683),(759,1139543212849234093),(771,1058442131310518411),(773,9187564045424129376432),(774,3539072),(779,1540357524116168791),(780,131951059542065),(781,576496490189815840),(783,213856219643910),(785,222652312666118),(786,213308745809960),(787,224853617901608),(789,1085498366308745392),(790,3481969),(791,2810167),(792,3547451),(793,9298212923639857995875),(794,216057524879400),(795,3514649),(798,3318049),(799,3350817),(800,131954281414705),(801,220455571390504),(802,3187043),(803,164380478373928),(804,218258695880776),(805,108203325485551235583762519),(806,1121528814004240556),(807,12550733953),(808,71939646596776408078729384),(809,12766200861177051578427),(810,38688024520596339288227872),(813,1121523314097250473),(814,2951812344557387202574),(815,3547439),(816,1004398935513636999),(817,3186995),(818,1139544312495554773),(819,136355885244595),(820,1085496717980573866),(821,3449143),(824,3547447),(825,128650578813027),(826,8965694149300729634845),(827,70372704010266),(832,1040432681274703918),(836,3547457),(837,1441220604597829680),(838,3099395317538511470598),(839,15772475607),(840,8929296118144344219787),(841,224306009833544),(842,1139544862318362829),(843,8966203114338980913327),(844,8966176068551893704873),(845,1085497267535347881),(846,3481935),(847,3514703),(848,136352328237088),(849,1121528813870252208),(850,827016490278295077665666449422),(852,1139543212849496237),(853,8892371075658583056529),(854,3514711),(855,579424553153906724231464738985),(856,131957099831405),(857,3416411),(859,3514715),(862,7932924208295196278922),(863,579424553153938252727659651241),(864,8043744303020015943879),(867,3383655),(868,3449191),(869,3481959),(873,16040943662),(874,13577366650333239574576),(875,188023401275474),(876,3481963),(877,1139544862318362839),(878,138555110064257),(881,37480832969660159670714408),(882,4722848424660730306640),(884,73148203427459771806204050),(885,12765664863547799822362),(886,576522881690099729),(887,9335169526511544410281),(888,8781708649256550039720),(889,3416435),(890,3449203),(891,544971292731113504),(896,26297162157928486757777430),(898,11806492730053185962031),(900,14832853192),(901,1117024664687747178),(902,1117024663614005338),(903,16644964481),(904,126455515504777),(906,824258249356419210),(907,12766236898774324273178),(908,70373106647072),(909,13208904651218371756102),(910,824257699399393415),(911,3440768),(912,3473536),(913,576523981134979159),(914,596759037106072717509261795384),(915,188030649032726),(917,864786795631353905),(925,8855220860889174908960),(926,1035933473250476054),(929,16980353239),(931,1116992773347090489),(933,7084369463005371957271),(935,13356577748428912345179),(943,75264635336085756714582188),(945,71939720181063231424790694),(946,1121502421430042769),(964,16913465473),(965,1080959577744744497),(966,9150639005139001606187),(976,960756330244811219745385226272),(983,7505090787060779112545626662371378),(988,73148646198845036336513074),(993,136349642924089),(994,940910601334199779887437021270),(995,8855473083357954695207),(1003,9150553435097082110009),(1004,8782736489774992637541603795533838),(1008,1094503917571178700),(1011,8892335047412259610793),(1012,73450729886136926427529366),(1014,1058470171944280203),(1015,105563586494497),(1016,139100771516449),(1017,2941231),(1019,3449209),(1021,1094503917638443206),(1022,3383599),(1023,15705260107),(1024,1693419988130340967),(1025,76473745663680668939722921),(1026,70376865300536),(1027,120409073909917),(1028,100617260703894),(1029,70376865202232),(1030,74962256325246109491986630),(1031,14228791499),(1032,1139544862318485724),(1034,1058448728514674830),(1035,11142297321521979711530),(1036,828762948495417479),(1038,68727597850680),(1039,576491542320398358),(1041,11142315338119512449038),(1043,1094477525801844870),(1044,11437526296992653131814),(1046,869295894897623197),(1047,4237642543515028428393852329292736487647207468),(1048,4722911466257004249113),(1049,1085496714558021771),(1050,11437765008663691845682),(1051,9335137998013805789329),(1053,1139547611231568050),(1054,86319984803898),(1055,10537107520),(1056,3408000),(1057,1085473625417785504),(1058,7708172398800220013494626989596701),(1059,3416379),(1061,74962293209729256948105416),(1062,38690238400125353480118301),(1063,16980353224),(1064,8781690611216795689130),(1065,3481903),(1066,1085497268139327661),(1067,183624683593798),(1068,100954161410866409458188302),(1069,777500098112332844917403041851),(1071,3449175),(1072,4722830383871055749134),(1074,963814305420197902),(1075,1040432131183337622),(1076,139103053766856),(1077,3416445),(1078,869293696008708268),(1079,842269349062525062),(1080,8929061901822569136274),(1081,16175055023),(1084,1139547611231699122),(1085,1646745),(1086,139104395960529),(1087,562985691509047338),(1088,1360182748199043086),(1089,12618090917005437362198),(1090,8929206034050524807266),(1092,119854485659731),(1093,886434588447054839993682411584),(1094,139101174399144),(1095,576519582350270546),(1096,95667914662022),(1097,14430118033),(1099,1044962120432017583),(1100,132505177284623),(1101,131945757794336),(1102,133056611278947),(1104,74962293218737005958398120),(1106,1085498366912757936),(1108,9003105606939157643476),(1110,76171182126845784897667119),(1111,563012083009781840),(1113,576524531696156754),(1114,4722659247634904195089),(1115,35063091929836598069747738),(1116,76171219038350535755694252),(1117,623994626362167563072124059817),(1118,8486484158686758821927),(1119,98967926169768),(1120,102266796662930),(1121,1918659564040838266886),(1122,32340684347767820887670790),(1123,138555109056627),(1125,11142315338119445266446),(1126,71939720181062681064751242),(1128,3947868971642804027406),(1129,1116998270905163831),(1130,138550948733084),(1131,66528239034471),(1132,13208332681418425950255),(1133,3121467),(1134,1071985919098314891),(1135,1071985919098437741),(1136,1071985919098216587),(1137,13872528070709923864632),(1138,1139543212648317098),(1139,105565331071033),(1140,119857236893723),(1141,136355885498548),(1142,8191345281055680061587),(1146,1058448728514699406),(1147,9335169527061367455956),(1148,1414193508872806426),(1149,13355929156955450859567),(1150,3416427),(1151,68727597850716),(1152,116010826260627),(1153,576519580135342127),(1154,1121502422638207156),(1155,1080943079768596527),(1156,563012083009323025),(1157,1711436585461702748),(1158,83568722632727),(1159,8929278100444950724658),(1160,74962293218737005958660296),(1161,1761484),(1162,2040012),(1163,28455182449),(1164,1116998273120706712),(1165,7708172342585058639872490431930394),(1166,8634112159971199967296),(1167,576520133112717354),(1168,12322934004626560786446),(1169,1914056233065988110),(1170,3947868970543292301326),(1171,111829881547431942942285874),(1172,563012083009585200),(1173,106115020226720),(1174,563012080190742560),(1176,16040878255),(1177,17833685210871661313736710),(1178,138555110105300),(1180,16174973137),(1181,1094477526070509718),(1182,136353804820632),(1183,131954280620064),(1184,1094477526070542490),(1186,122060556279968),(1187,15772475506),(1188,238048227246106),(1189,14362927238),(1190,626472622171621152805172674760),(1193,999919527894032538),(1194,576487143736950822),(1195,1094498968359362743),(1197,999920077314203793),(1200,3357685765020355543046),(1201,1139543211641626784),(1202,1441220604597829664),(1203,74961592134360418762358936),(1204,15906717917),(1205,1085497268072095913),(1206,13356005721448725102666),(1207,1094475326912929942),(1209,70372703944730),(1210,1671321),(1211,1085498366039498801),(1212,1020135438933372122257709858841),(1213,62126769430560),(1214,515043509127709532471063355532),(1215,599234918771378773706835411149),(1216,1099011914909311159),(1217,576523978181894170),(1218,66528037625912),(1220,1085494518957400233),(1221,869295894494912657),(1222,12618608894186114179094),(1224,842273747176325270),(1225,1139543212648317101),(1226,71939757254709658328088714),(1227,100616656593031),(1228,869291496448458889),(1229,68727262290027),(1230,614090803558139192279955792038),(1231,76171514199768713148104873),(1232,837765199746654355),(1234,106113609965617),(1235,8781474434036232544391),(1236,109413756493959),(1238,1071953479747092526),(1239,8486331036855090659496),(1240,8892402616801242251433),(1242,16175161566),(1249,599234918808312798646732439724),(1250,1121529913046130869),(1251,15772475614),(1252,8966176093294126874824),(1253,8781695141208057888968),(1254,1121530463808905385),(1255,1139547611231781084),(1256,11806479192864816627729),(1258,1121529911972389045),(1259,32342123247851515010064398),(1260,105556874756128),(1261,8781713157805590659276),(1262,9298244509318174482601),(1263,139104530301141),(1265,139104597409992),(1266,8634076146022420430995),(1267,98417969029258),(1268,66524816015392),(1269,8966176092743833968815),(1270,98416425255046),(1271,103372086783084849256726550),(1272,111230473644551595707138096),(1273,842273747041968275),(1274,101167352135815),(1275,235851083202582),(1276,842274297670353043),(1277,9187573050422951600297),(1278,8634076146022420242579),(1279,132504104632497),(1281,9335137998015013798062),(1282,124259109585010),(1283,16175128798),(1284,1135039612953878729),(1285,9298023770806375309376),(1286,1121496924475957398),(1287,74962256325246109491986503),(1288,3210111812980367835146),(1289,14631461015),(1290,1040432681274515591),(1292,195164521971718),(1293,1085489570752209041),(1294,122059549286545),(1295,36574249186331140179812377),(1296,12885360672),(1297,4243215057748434223118),(1298,1121524415823511724),(1299,8781690634857772146863),(1300,264944558653512676857186967592),(1301,75264635322574957228515506),(1303,1693422187489157176),(1304,1504264402646474766),(1305,8539466439748039542110470267093014),(1306,136902151184556),(1307,9335137998014074421417),(1309,7505115550093248009750285254524978),(1310,76171292834334579537576138),(1311,3357699280767241740306),(1316,12416549031),(1317,9335151511563212128460),(1318,12765664862997775466522),(1319,6419953385239518601242),(1320,3039579),(1321,13872528070710124879897),(1322,936843840987472008),(1323,15503966383),(1324,16980476117),(1325,139104463184025),(1326,132503232192657),(1327,1139547061408858332),(1328,14832853207),(1329,1085498367919333552),(1330,9150449853405299269784),(1331,76171477315286115515269330),(1332,1540414696841625607),(1333,16443654365),(1334,9187482952041386860713),(1335,106114214731921),(1337,139104395559032),(1338,15906463915),(1339,869297544769044625),(1340,1441220604597764128),(1341,7674638254518985408648),(1343,106115221495953),(1344,198465338834984),(1345,133605830647955),(1346,9150638968851158327395),(1348,1071983720075436198),(1350,8929066404872709161106),(1351,139104396075209),(1352,8670987650769452351531),(1353,73148203431966121018425546),(1354,1090000317138518221),(1355,1085489570752659616),(1356,11806479223655571660841),(1357,1711436585998639196),(1358,1558374120105402394),(1359,13355960682153648021546),(1360,940931148534689195368192213057),(1361,132505916858528),(1362,9335169527061703000269),(1363,599233709365912283561411625098),(1364,599233709365916789913845137612),(1365,1094477526137757862),(1366,1099011913835569335),(1367,1071984270166999254),(1368,1810641),(1369,132506923630797),(1370,1540294300586926102),(1372,1090000867967975594),(1373,1932092074401251350),(1375,1040428282691272873),(1377,1139547611298881759),(1378,963879734013780134),(1379,76171477315281164759916679),(1380,71937986182618902122774670),(1381,1067475172176052429),(1383,508942495779250208),(1384,73450729886136926427529384),(1385,4206335084795594637352),(1386,16309174453),(1387,9335137971074227364009),(1389,921139219441970303187357958226),(1390,8892389112049942503569),(1391,9335174027361318961352),(1392,13651153627726985224245),(1393,9335169527061300281544),(1394,968374537145409671),(1395,139101174333608),(1396,16980123816),(1397,13208413748962376736809),(1398,777460801234050365134383431720),(1399,297140974715045566830726447156),(1400,139104396075212),(1401,1085498366040219821),(1404,9335151511563212128465),(1405,11806479223652350337056),(1406,74962367014719950362837190),(1408,2744448),(1409,128105521250476),(1410,136905439797450),(1412,132506050601113),(1413,139104597410001),(1414,16980582621),(1415,1139547609822265504),(1416,3506368),(1419,101167351849095),(1421,16712007861),(1423,1085494517749383337),(1424,117661167575183),(1426,1085496717980688557),(1427,1058448728716075162),(1428,128453091245534903689412656),(1429,576519582752784426),(1430,1558304301117038618),(1431,139103120334993),(1432,13577366650331427610672),(1434,111225640025577860217970735),(1436,1747432393037717551),(1438,1819489987075645487),(1439,102816485294234),(1440,16309305557),(1441,8966171583096624259217),(1442,59822521210098784730594229708680224808),(1443,133606435250389),(1444,576527280541982745),(1445,119861130453138),(1446,999920078253801619),(1449,1630361895557619754),(1450,8670987650769452613770),(1451,1121528811319943328),(1452,12953387165),(1454,183632065593358),(1455,103371201177185291740823574),(1456,1121529913046163637),(1457,9298276039463032750258),(1458,70374583222294),(1459,12953542824),(1460,70375657103382),(1461,109415830275254040306040874),(1462,11585037213481465929757),(1463,73146875099735434166681735),(1465,9150670557827942441133),(1466,999919527893991578),(1468,8966135548799832473746),(1469,14020102025498824892461),(1470,1540278906014588953),(1471,1094498968963571890),(1472,3408064),(1473,73450582456316567458594962),(1474,1040432681274695830),(1476,8855274904080005603375),(1477,111829918476942290041921591),(1480,11437499272096421175334),(1481,777520040665255826518918438959),(1482,626472924476863033858091172009),(1483,71032730830600308289519770),(1484,136904768495797),(1485,8523413698179507732623),(1486,13208386729564038815782),(1490,1414162722278776874),(1491,8634058074443668545626),(1494,9335174031210079281335),(1495,1071985919098724522),(1496,9664061455),(1498,105560699969583),(1499,1504258906229702670),(1501,15680196387296646717487),(1502,14362140743),(1503,129207314784410),(1504,9298240007917839073450),(1505,76473708761184222754242733),(1506,55012618834602977764950150),(1507,15435751495),(1508,13577884581334226894896),(1509,11142342363015744405542),(1510,824256600088977543),(1511,9298276039463032791218),(1512,1085464278964977830),(1513,102816283992218),(1514,8781690634858845749382),(1515,8966189605742276296870),(1516,1035945574924869696),(1518,15975961310911032279054),(1519,8634076146023963771018),(1520,139104597278893),(1521,71937949244090909535092874),(1522,9335169526511208620205),(1524,15772401839),(1525,589330187723301519778324537516),(1526,1085498367650988208),(1527,136355549880488),(1528,28723617905),(1529,827018908129600988872463540271),(1530,1504261105521393734),(1531,68726725247041),(1532,8670987648018593210506),(1533,1058473471284658342),(1534,16175194339),(1535,8486321992267675230262),(1537,76473487400253688972263598),(1538,9298158932127147884700),(1539,1121502421899878560),(1540,73148683038287243408384145),(1542,122609775304850),(1545,96217066512527),(1547,6494042137350181625991),(1549,14228791441),(1550,1040432681274704047),(1551,1004399485672153223),(1552,130304208887976),(1553,8228076619823022727334),(1554,132503232192687),(1555,1085496717980590253),(1557,1067475718978773158),(1559,13872496542763753201720),(1560,13577348635934797389872),(1562,1139543212648267957),(1563,1121524965713928361),(1564,1053963273782313164),(1566,74962293209714411527602344),(1567,1094477526070321287),(1568,16108036281),(1569,13355929156955920621615),(1570,1094506113641406611),(1571,1761304),(1574,11142914389993918423082),(1575,1094477526070411414),(1577,1135033558256771143),(1578,136899332292742),(1581,1121499123834757255),(1582,74962256325246109491724454),(1583,12953329680),(1584,106113677533265),(1586,9298276032309361516649),(1588,71939794188743396533059756),(1589,105563586428961),(1590,1139547611231699154),(1592,1121523862846480534),(1593,134155989352568),(1594,131951059410991),(1596,1441214007527989280),(1598,15503941807),(1599,8892389086209204658342),(1600,120960977551514),(1601,130302598029450),(1602,968375087236792473),(1603,1139547610560651451),(1605,623996742166819330510323900585),(1606,14832820381),(1608,13577366650333239312401),(1610,8892393607402762928297),(1611,842273747646120104),(1612,1089950282312196177),(1616,1099011914909573335),(1618,1094477526137757831),(1619,6899911046515666509959),(1620,10403111055),(1621,85770296336475),(1628,118209782145048),(1629,1826906),(1631,1040432681274720431),(1632,8523238036351483216022),(1638,1040437628540108969),(1639,16309346410),(1640,15503081578),(1641,9298280542513239957673),(1642,8671010152272834715817),(1643,106114684625049),(1644,71939609680763665520124038),(1645,11437499272096421175318),(1646,136901614297260),(1648,101716906573991),(1650,11142315338119512449041),(1651,139104932995265),(1652,1139547611231748280),(1654,16175194158),(1655,8633913996085943459883),(1656,85768014356507),(1657,9150620988537844391975),(1665,1080969473349263407),(1666,8855301948225745174700),(1671,297140974715081595626671513649),(1673,98967926202513),(1675,6863017558368784269427),(1676,222109000056931),(1677,37783396502000237560561704),(1678,824257699600760999),(1679,7708226811946787259666526789640240),(1682,1914089222441812010),(1683,8781474434586323828871),(1684,1085498367919128721),(1686,122056328028305),(1687,1657386792259166225),(1688,8966135553199758000274),(1689,1396207697397170198),(1691,16712081617),(1695,792729753094307879),(1696,9335137998015349260457),(1697,1121528813266370720),(1699,122060555886737),(1702,1751926094778458122),(1703,891425031574052344718489354278),(1705,16711917787),(1707,1121518366965891229),(1708,61479310120983581885907971940762877992),(1710,11142099159290017587238),(1711,950361788171845811),(1714,1089998668676251814),(1715,73451025250240728497700998),(1716,8781713157803979694253),(1717,1414189110826254383),(1719,72845455256526777952116878),(1720,623997044361407791257462661287),(1722,828762948696744074),(1724,1139544311555612853),(1726,7261399777570449922909246547361830),(1727,12282405030),(1731,139103053684881),(1732,9187564038278176047261),(1735,1360122824748253201),(1736,130845172359183),(1737,9187564047073396924585),(1738,13208332681419566800943),(1740,9187573052623585460403),(1741,136905372786861),(1743,8228072111824878878862),(1744,76473745663672971553325268),(1745,16980074664),(1746,824256599887650966),(1748,38689869460746877603864623),(1749,9150404794861318774800),(1750,792356585258722914493996064800),(1755,8966158054153451397289),(1757,62870525914072482363588744),(1758,119857237680263),(1759,134702188298408),(1761,9335174024610325127337),(1762,601707171445247327774319198361),(1763,1040455773703315625),(1765,100615582834826),(1766,12550733981),(1769,13651108582384393183282),(1770,111829881506892948957519927),(1771,9298244511517399384240),(1772,8707921672963121168558),(1773,9003105606937009897652),(1774,133044866834483),(1776,1824007880823758854),(1778,74962367014719950362878150),(1782,108203104088588605979025455),(1783,93698613726899766747914287),(1784,111834936590322284357967927),(1785,7626800101776549144912080545464376),(1787,69823805015474982675021977),(1788,15975961310911032246286),(1790,16309305525),(1791,11142887365099632590862),(1799,1080995317913796655),(1800,9335137998015349399721),(1802,16308322406),(1808,139104932962539),(1818,9298212957725321977899),(1825,1414216051008692274),(1838,122060488777873),(1842,1116971880478531599),(1844,1085489570752233625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c38b89490d71 0x1e0c11e849d0ef2 0x64601887730eea 0xc341888df70259) (w 0xcec22c41e3823e 0x28cc33c86b505da 0xc430781e3007e 0x8f424e877907d2)) (q (w 0x37544a486f883c7 0x1dec0c881e3096e 0x8f424e87790936 0xc43b987750f06) (w 0x2e2c2db8ac28323 0x10943c286a70de6 0xfa43a2803f143e 0x12743bc849b0ef6))) (q (q (w 0xc452d87730eea 0x33c40c88bc70f06 0x1c424d877b0eea 0x249a0f1c49d0ef2) (w 0x1dec3bf871714a2 0x6443be81e30f06 0x12743bc8783047a 0x33c403880310ee6)) (q (w 0x64624d877b0eea 0x30d44ef8939099d 0x235a0f1c4a10a92 0x25d43c283550b6e) (w 0x1e040cd877d0892 0x200c60341fd83c6 0x2da4188870f025a 0x7f401f87790952)))) (q (q (q (w 0xc40cd877d03c6 0x1afc52741e3893a 0x2f846ed853b025a 0xc343ba80310c12) (w 0x24e434d41fd8efe 0x614534893285db 0x25cc34f86ad031a 0xbb4387843d0cee)) (q (w 0xc44301812d02be 0x1dcc24e87750ef2 0x1dec3bf837b0062 0x7f42e585d10936) (w 0xc340f1877f06f6 0x1dec3ba8cf10322 0x1c603884a10936 0x130463481451339))) (q (q (w 0x89458f41918c1e 0x7f625d88b283c7 0x1b0c23c840f0e46 0xdf430f86230d76) (w 0xfa422c845506ee 0x4b219dc0bb0172 0x1e1414b82751b86 0x169434985bb045e)) (q (w 0x1df425d83470b3e 0x24c1f4872301a2 0x9d453244138062 0x8bc2f08297053a) (w 0xd2425d85a515b6 0xce41bb845310ae 0x436186fd0826 0xc5c19d80e71bc2))))) (q (q (q (q (w 0xfa403880fb0bee 0x2d4049849b0ef6 0x1de43a280bb0172 0x1adc356869f093a) (w 0x60188b810de6 0xd1447d8a270ee1 0xc9a13ac857073a 0x219c14f8771167a)) (q (w 0x168c1178237052e 0x1aec13a8479081e 0x378425c861f0efa 0x1c5c26382e501ce) (w 0x428c837b111e 0x183447e86f30d12 0x3ec30785f71702 0x126c3bd83e900e2))) (q (q (w 0xc43bb80930f06 0x1d1405d80b9016a 0x1adc34f849d0ef2 0x43568ab48003) (w 0x1e0c0188093087a 0x1de424d877b0ee6 0xaf44024001893a 0x15dc2db82378f0a)) (q (w 0x172c11b427597c2 0x2f1c21242378b6e 0x16b433283df1312 0x12dc24d849d1152) (w 0x1dec3bf837b0a3e 0xc45c088fd0936 0xb9625086090a76 0xb940cd8bc70845)))) (q (q (q (w 0x1e1415e88e285cb 0xd543be8781122a 0xce6250819b1022 0x1dfc5f588fb0ee1) (w 0xb9405a83ff0672 0x4b411b86090a76 0x1c7c35687f704ea 0x24c3bb88fd087a)) (q (w 0x1dcc3a280311702 0x1de424d860f0ef6 0x1c40008315093a 0xc5c03840018942) (w 0x1fdc2f48784846f 0x9d604988d30e3e 0x9d42db87270b61 0x1ab4469881f045e))) (q (q (w 0x9d64868093087a 0x108c28383451729 0x9d42e58ddb0986 0x9f4307843d0d5a) (w 0x273a13ac093121a 0x28da172c4a11c42 0xfca19cc54913be 0x1c4189827d0126)) (q (w 0x9d40cd849d0002 0xc541898237025a 0x12743bc800100e2 0x24c6ee881e846f) (w 0xcee154875484eb 0xdde3a682a90f61 0xddc4f78ab50675 0x24c21e82750d5a)))))) (q (q (q (q (q (w 0x448682370626 0x1c424e87790936 0xc4c03840018eea 0x9d609784aa846f) (w 0x5d40b48b2109d1 0x22a4043808f0986 0xcf41a083a90762 0x183c30189750677)) (q (w 0x1c408a849b093a 0xeca1bbc001006a 0x18c057808700aa 0xddc4ef89751836) (w 0x1c408a84a10936 0x138a057c001006a 0x154109807b132e 0x16dc1d9808f010e))) (q (q (w 0x153c03183d30322 0x127425086ef06aa 0x8dc0498071022a 0x2bc4ba8001006a) (w 0x2be03883170002 0x186439083cb1651 0x1e143c087290efa 0x1dc20c8c0930eee)) (q (w 0x1ac47384ed112e 0xefc1938bc9068a 0x1a7c344862d077a 0x183439083cb06f6) (w 0x1ca46678619087a 0x1dec3bb87850f02 0x8dc049849b0322 0xee403f83268323)))) (q (q (q (w 0x1dc456b87e709ce 0x1fe3bb809300d6 0xdde1d68bb71c29 0x434d855512e9) (w 0x1a2403f83be873b 0x10f4306837b0d3e 0x24c3bd87290efe 0xf141e8833900ff)) (q (w 0x4b40578191073a 0x1c418b82370936 0x20442048414815f 0x1dec3c1807f07d2) (w 0x8dc04984a10c1e 0x12743bc80af0936 0x2c7c033829880ff 0xf6c1138837011a))) (q (q (w 0x45424e807f006a 0x8dc04980710002 0xf141ce407f8936 0x1c418b812d00fe) (w 0x2bc52d800080ff 0x29c04f81028323 0x283c5b2409f84c2 0x40e21e86ad064a)) (q (w 0x2e2c06085bd1185 0x394073891f030a 0x1e1438b877f0ee6 0x20243bd87750f06) (w 0xec404f8103016a 0x23dc525853b067a 0x454250860f0bb6 0x1fc04980710002))))) (q (q (q (q (w 0x126c5c086f30d66 0x57c24e8779046e 0x110c0578191098e 0x1c418b812d0002) (w 0x1c618a807080ff 0x4038844900fd 0x1dec55a87828003 0x2762038c43d0d5a)) (q (w 0x8c0f287711a06 0xcec26184e906b2 0x1c46d0891505ca 0x27343bc803f0fe2) (w 0x5e40bb816b0c12 0xa7c2f882d102e2 0x128424d849d0c1e 0x12a400082ff0126))) (q (q (w 0x1c622284410892 0x33a45618c870985 0x126c24e85cb1b42 0x1ab4192407f8002) (w 0x48c21e8779007e 0x24204fc50702de 0x10f43568779178e 0x126c00082ff0126)) (q (w 0x153c2634091893a 0x183c04889cb122a 0x110403f809f088a 0xbfc049844900e2) (w 0x24624e849b0002 0x11144e584b71109 0x243a057c449013e 0x283411782ef0a66)))) (q (q (q (w 0x1ab41cf80b5007e 0x24405784c5087a 0x183c04f85f50b6e 0x417f8093093a) (w 0x1104038807f0892 0x4181812d0936 0x1e04518872880e3 0x10f46b2869f068a)) (q (w 0x51455f809302ea 0x23d4262806719aa 0x183c0cf8c09076e 0x24663c877680ff) (w 0x153c4ba87710fe2 0xf0c1ba809f8a6a 0x1a0c588869f0c1e 0x1fc03380930412))) (q (q (w 0x1312057c49b0002 0x51c5aa81791aca 0x27a072c003162e 0xd14072807b00aa) (w 0x403f860f015e 0x126c04982090d06 0x2b8c22185aa813f 0x40bc85091982)) (q (w 0x252a057c49d00e2 0x27e400440e5893a 0x5245fd8179015e 0x12a404340af8002) (w 0x1c641d04037806e 0x8243738d0318d6 0xf6401b416b8126 0x5ce2548172806f))))))) (q (q (q (q (q (q (w 0x15f41de81f917b1 0xc240b58173078a 0x14e429d8375009e 0x2bc262853316aa) (w 0x2c4434f860f01ca 0x824373807f0ee2 0x27c24e80710126 0x13e24d8001025a)) (q (w 0x2be0498bb50af9 0x224046811700c9 0x1ccc6e98734811b 0xffc117808d1932) (w 0x127400e80271012 0x3961e280030936 0x5ec2bd808d1a05 0x3945fd84ed02ea))) (q (q (w 0x14ec05783c50796 0x24c307838b0a6a 0x12dc0a38b810de6 0x126c0018b55098a) (w 0xcf41a08ae2811b 0x1dc404f804f011a 0x1b9c000812d00fe 0x1c424d80930412)) (q (w 0x146de8a8c809f 0x27e6358090811b 0x27c0b983c5015d 0x14446e86910a76) (w 0x183c54680f90096 0x24c10486e70d06 0x1fc3b8804f0612 0x12e24d8001025a)))) (q (q (q (w 0xd0403284a702e5 0xda057c0010612 0x2bc47b8ae31906 0x1fc3b884a1013e) (w 0x1c404982090d06 0x126c00380010612 0x234025800700f6 0x4b403f804f0612)) (q (w 0xbfc3c0849b0002 0x2cd43be404b8002 0xa7c14a84e6809f 0x1ddc04981f9064e) (w 0xbbc3c0826b025e 0x18343b886830cbe 0x4b403f80930412 0x5fc24d800100e2))) (q (q (w 0xc0c00082ff0096 0x24c2ba404b8002 0x22741c3877c80ff 0x82434187810772) (w 0xbdc0bf8b530eee 0x23f4049840301be 0x224417b409f9702 0x36940bf8213011a)) (q (w 0x2d403f8087011e 0x111c081853b0762 0xd42538a5f12ea 0x27c08287ef18d6) (w 0x131c307877f0ef2 0xc24181812d0ef6 0x12c04984a10002 0x1fe24e849b00e2))))) (q (q (q (q (w 0x3744e580b50749 0xd4047817102ea 0x9643bb408d898e 0x2cc0468c6b013f) (w 0xcf41a083b10896 0x129c2548a5f0aba 0xc24181812d0c1e 0x12c04984a10002)) (q (w 0x1fc24e849b00e2 0x1fe049809e8097 0x12a046c93f0ee1 0x1d32025c00105fe) (w 0x24c3d887d114a6 0x2be4ba87ee813f 0x1df41e18d9106a5 0xee438c8989178e))) (q (q (w 0x1ddc3bf80af06f6 0x1a7c263860f0f06 0x12743bc8093087a 0xbfc184812d0ef6) (w 0x2a9424d80010606 0x2ce03884a10096 0x2bc6a081e90965 0x24c09684c50612)) (q (w 0x2cc17f81d9186a 0x128424d804b154a 0xee2025c0710002 0x7a44d885d11302) (w 0x183c05780930e32 0x1c40258303025a 0x1ddc00082ff0612 0x36b2059c00105fe)))) (q (q (q (w 0xf6c1b287711b6e 0x7a41948b1f053e 0x130c30687190d12 0xce405780b30eee) (w 0x12c038849d0c1e 0x24c181812d0612 0xbb2059c00105fe 0x4b405983410aaa)) (q (w 0xbda059c0010606 0x2441381db013a 0x47413886610756 0x81c63c8dab0ee2) (w 0xca4195851d0456 0xc2402580710c1e 0x5b405982ff0126 0x4181812d02d2))) (q (q (w 0xca463c851c813b 0x1fdc2ac40dd8126 0x39604980dd0d0a 0x201414f8db709cd) (w 0x1df207cc0930f0a 0x1fdc3c287811002 0x1c404980f90e3e 0xbfc181812d0096)) (q (w 0x18242db80b30002 0x160c66740f98942 0x130c3bd87210db2 0x153c30188a9096e) (w 0x12741a080f90a76 0xbfc049849b0096 0x284c55640f98002 0x40e24d82551012)))))) (q (q (q (q (q (w 0x1e143c08ccf009d 0x13e06e86870c5a 0x1e1406ecbc70e35 0x5ae363811d8f02) (w 0x1a0c195809d0035 0x67c1db84b702d6 0x183c027877113d6 0x40c3bc85190a76)) (q (w 0x2cc30180f90aba 0xc0c09682ff0126 0x4038804b0936 0xbfc18480af093a) (w 0x8aa00dc0f90002 0x13e14f890112ea 0xe46ba809d02f9 0xa7c38c81e90686))) (q (q (w 0x4b430686890652 0x277c05780930606 0xc2407c804b0036 0x1d1a01cc00105fe) (w 0x130c28480391b6e 0x209c004804f0b6a 0x1a24194829f0686 0x1c4181812d0c1a)) (q (w 0x6c4ef80af0126 0xbfc18480f90096 0x95440440398002 0xe44ba87470b56) (w 0x4b430686890652 0x24c24e80710606 0xc2407c804b015e 0xee201cc00105fe)))) (q (q (q (w 0xca414f8039194a 0x2bc049860d0d12 0x418482ff01f2 0x1cea01cc0710096) (w 0x1dc40728c3f006e 0xc6de8065164e 0x3132027c0930936 0xca401b86830ffa)) (q (w 0x1e2a04ec093053e 0x2aac0978655006e 0x19403d817f013a 0x1dc406685ab13e6) (w 0x24c24e86991012 0xca40b58682806f 0x24c01b87790456 0x169c4ba849d009e))) (q (q (w 0xe44ed84b70982 0x277c2db80af0686 0x1c4307801b0c12 0xc0c09683090096) (w 0x417f849b0942 0xbfc3bb80f90166 0x600083070002 0x1f2a00dc1f90af9)) (q (w 0x1f443e687bf0c96 0xe61698a14806f 0x1edc3988d031921 0xd3c09e84d68097) (w 0x1d5c597873e809f 0x25ca038c1090216 0x3574312409d81c6 0x2be15082a71672))))) (q (q (q (q (w 0x2ce0c3806d0b65 0x147a066c0bf0475 0x134a072c3930736 0x1a2a07cc16702c2) (w 0x240c4aa868304fe 0xc62081c1890412 0x42e6bc8577175a 0x5863d384b90f49)) (q (w 0xf0a0b5cbff0f2d 0x15a45eb416d8d3e 0x11c1a6868c82e7 0xd7c1f783e516a6) (w 0x12e459683c301ca 0x1a741bd83ad111e 0x10f435b87210db2 0x1b14157880a81cb))) (q (q (w 0x1c8436584d3097e 0x61e5a387e082f7 0x2c600382790161 0x6463db8d030da9) (w 0x1e1a0dcc1b50371 0x231c29b41d98a1e 0x1cdc493873883b7 0x8de493877e844f)) (q (w 0x108211dc77d0ef6 0x145b742598d5a 0x2a40528c4e84c3 0x29612a89571a62) (w 0x5340ca820f17a1 0x9c622488c68153 0x3172157c001165d 0xc9a172c4e502f2)))) (q (q (q (w 0x17f2176c2090d06 0x1e0218ac3270ae6 0x7f218cc787115e 0x188c4b086c30b7e) (w 0x34c20fec37d06f6 0xbec5814325849a 0x171a195c3371256 0x8142cc833b8dfe)) (q (w 0x14f45d2852110fe 0x183431889170db2 0x81419d435f9336 0x1664577857a8677) (w 0x2e94290887f06be 0x18c448b86d90c5a 0xe644cd840f0c1a 0x28a21afc53d17ee))) (q (q (w 0xa9c1cc835f06c6 0x18b434589290af6 0x103c3068689122e 0xd7e29e8bf71336) (w 0x223a1b1c1851a35 0x24521b2c46f07c2 0x1c24734437d92b6 0x350a1c3c49b10f6)) (q (w 0x12d21c9c49b1aa6 0x7c40a4399914a 0xac4144439b804a 0xe7e1368866873b) (w 0x2c121d0c2bd13d1 0x178c00543a586ea 0x1dda1d8c3210126 0x30c48c43b38062)))))))) (q (q (q (q (q (q (q (w 0x30e01881a90012 0x1d821dbc5691acd 0xf9c2d243c381c6 0x1b8430f86490472) (w 0x15cc2a386e30dbe 0x11400881b102ca 0x2e740ea895506c2 0x1c84365860d0cbe)) (q (w 0x2cac1cb88410de6 0x3f454d41b18972 0x1e0c1fd885a8473 0xf4e281812c872f) (w 0x2b421ecc5b91335 0x2c045fa43e59916 0xfbe25c85ea87cf 0x23fc4c1844f0b45))) (q (q (w 0x1e0a1f9c5b9047a 0x2dfc3c1417382e6 0x102600086108807 0x2a8a209cbc710c9) (w 0x11fc4b144158e86 0x1dfc0c487748837 0x2a8a20ec09305fe 0x177c2618ca100be)) (q (w 0x1b7424e82f9140e 0x165c55144318126 0x10dc21986dd0862 0x24a218c41d0872) (w 0xec19b445585f2 0xbec22a812d044a 0x115e25680930dba 0x99c22dc9ff0125)))) (q (q (q (w 0x118620e8093066e 0x107422b89050125 0x115e04982f908c2 0xf143ee806b1445) (w 0x399451187da88c3 0x1e0c19984610c26 0x10445a083351872 0x2a5c49e83c507b6)) (q (w 0x130c45c860f096a 0x277411282d702f2 0x1de436e82fb025a 0x2eec33641798126) (w 0x115448281788667 0x1074049843108ae 0x11544ff8266866b 0x24c19a8337083a))) (q (q (w 0xd3c00a86cc866b 0x1cbc034802d009e 0xab411f836d118a 0xa24145829f0546) (w 0x62404980bd0666 0x11243a440158272 0x1e9427d802b002a 0x35c0b082dd0312)) (q (w 0x1ea40158595098e 0x33bc71a84fb0c2a 0x24c018841d066a 0x563bf8189038e) (w 0x99c016c2ff0125 0x13e3bf81890eea 0x1343ba82ff0f11 0x62400a804f0126))))) (q (q (q (q (w 0x1fcc6f640158efe 0x184c3cd404f902e 0x1343c440698f3a 0x5f400e83588547) (w 0x33a461b8c6c803b 0xcc4156c70f02fb 0x2304055826f04ba 0xcce049803105fe)) (q (w 0x4b41998c070e1d 0x9bc04982670622 0x2ac156812c8667 0xc417f88c104ba) (w 0x6f4049832f04de 0x99a156c2670666 0x2d5c12e432f8002 0xc4026802b0b2a))) (q (q (w 0x1e24156826f0126 0x24c018806884bb 0xcce23f85c880d3 0x226440b8b1f0ef9) (w 0x33c433d892510a6 0x1dd4096877b05ce 0x116c11787730efe 0x5415683130622)) (q (w 0x29c055826f0666 0x24c01882ff1182 0xabc5d8433584ba 0x73414282b10e8a) (w 0x73604980310ee6 0x1df40f183c50759 0x19ac0e688d10272 0xb9c33d86790d3a)))) (q (q (q (w 0x29cc3ba812d0ef6 0xc4411787730efe 0x9bc1998015055a 0xbfc46080a70156) (w 0xcd412e80930062 0x205c4d28b90814f 0x19ec33c88530cd6 0x4e4049823d05ce)) (q (w 0x9765e78782839b 0x29c00a8069039a 0x1e4a034c4c90986 0x2d641c9875d08ba) (w 0xb643bf81cd0f3a 0x5401880690056 0x1dd4034c0930662 0x7361518093066e))) (q (q (w 0x73419b82d916cd 0x7363c480930546 0x27743ee86130fb5 0x4b2156c0930c9e) (w 0xbe4156804d0af2 0x24a156c09305f6 0x164a19ac04d1256 0x14ec1e2830f0c9a)) (q (w 0x117447d83ad0ece 0x1a7436c833500d6 0x8f43e582e70cf6 0x1e943ca87d50726) (w 0x131c06b87dd0e6e 0xc4026802b0b2a 0x73415680150126 0x1f720e6c789038e)))))) (q (q (q (q (q (w 0x20f409689dd00d2 0xcdc4958321061e 0xc3e04981cd0242 0xec18e8aa302f1) (w 0xe1c252403b824e 0xc401d812d05be 0xb0c09641798126 0xc3c0bc82db0af2)) (q (w 0x24c090892b066e 0x24aa0bcc1cd07b6 0x145216fc0930242 0x164c1b9856505b6) (w 0x70c1618a551a52 0xf6c0498121025a 0xea0e1c1cd05be 0x24c09083370af2))) (q (q (w 0x70c0e682df07b6 0x1f6c03487aa8077 0x73409083370af2 0x70c4ee81790c26) (w 0xee049803b05fa 0x1e94185845d0ecd 0x89409687dd0faa 0x35c00a803b043e)) (q (w 0xc40158595098e 0xbe4034c1c70126 0x8940968393117a 0x131c06b82a3043e) (w 0x71c018802b0b2a 0x1d720bcc0930076 0xbe4185878f08ba 0x27fc3ce8393117a)))) (q (q (q (w 0xa8c0bc81390f2e 0x131c06b80150076 0x24c018802b0b2a 0xe4c5b54179838e) (w 0x24c018879702d6 0x2e64049416b8056 0xac02784ed025a 0x1f2c1568068809f)) (q (w 0x5ac3bf804f0726 0x5e40e7865711fa 0xac2ca84c701ae 0x87c11281c70062) (w 0x24c01d81e90546 0x16d43c1403b802a 0xee01d8788809f 0xea034c5850a45))) (q (q (w 0x32520b5c09315d2 0x121c4b4884f1272 0x24c01d816b044a 0xfc3ff805882f3) (w 0x25d4219877900b3 0x70e049803103c6 0xf143bf87ff00d1 0x317c25a40698386)) (q (w 0x70e049806b1132 0x15943bc897500b1 0x70c034862b0db6 0x89400080150062) (w 0x14ec34a809302d6 0x16601d81790c12 0x24c01881390ee5 0x1dd447482ea80d3))))) (q (q (q (q (w 0x1df20e6c657108e 0x540e681d500d2 0x16430181c312d6 0x5ac04982ff0626) (w 0x16601d800102f2 0x1a609c8a070ef9 0x37c05a8367007d 0x19ac3c182eb0512)) (q (w 0x195c32c823d108e 0xac403481d511a2 0x1dfc3ba87850e8a 0x339c00a80310ee6) (w 0x106c0e1811f05fe 0x40bc809300b2 0x166133803b8076 0xf7c25b859d009d))) (q (q (w 0x38c233870c80d3 0x12b4407892501be 0xb2c66b81e90886 0x1124385813f025a) (w 0xc4c17f860f0076 0x24c02c830d0622 0x1c340f489d682d7 0xb2c08f81f519ae)) (q (w 0x24c385813f025a 0x128c674413f8076 0x112409f417990f2 0xc4418982ff02d6) (w 0x4fe0498059061a 0x4bc0f4801d1ac9 0x24a00ec1d503a2 0x1e0c173823d06ae)))) (q (q (q (w 0xf2c1d2865c82d7 0x2ad43978b890f46 0x1d2448a80bd12b6 0x217c0b587a90f1e) (w 0x7432b8659108e 0x11143c186050ef2 0xb640bc85f50872 0xec05380150062)) (q (w 0x24c02c82ff0c1e 0xc34188812d027e 0x1f1a00ac09300b2 0x7540e883a703f6) (w 0x71c00a856e803b 0xec70740158076 0xc341888015144a 0x1c3a00ac09300b2))) (q (q (w 0x5600a80598076 0x24c00a82231761 0x29c02b8336814f 0x16400a809305b2) (w 0x545738092802b 0x24a00ac03b04ce 0xec00a82670622 0x361c1be40158812)) (q (w 0x15e0008121161e 0x16643c85cb0ebd 0x5601d801504cd 0x2f41a483e90e01) (w 0xfc5d884128077 0x271c01884390ef2 0xf140498057002a 0x29e1338001161e))))))) (q (q (q (q (q (q (w 0x57209fc4a11369 0x270a0aec21f0a9a 0xbe458d84ff0b0e 0x71c0ae812d1256) (w 0x24c2bc80150ac6 0x350a015c02b0b2a 0x54053802b027e 0x29e4e380148057)) (q (w 0xee09c803b0ef5 0xec03c8c610f01 0x2ec404980310efa 0x99c4e78783047a) (w 0xc401f87790eea 0x56c3be403b8126 0xec30185f509da 0xb40188779007e))) (q (q (w 0x29c13384af0662 0x24c090804d0e8a 0xc43b984390056 0xac026832f0126) (w 0xac00087888057 0xee0158788805b 0x1e601d830d0125 0x271a053c3df04b1)) (q (w 0xe62016c015005a 0x1c3a09fc22907b6 0x2234049415b8056 0x1e6015878900f2) (w 0x1bbc19c82ff1805 0x1e401d802d02b6 0x540e380930056 0xb600089c68057)))) (q (q (q (w 0x47c734403b802a 0xee01d878880f3 0x25d20adc22519ad 0x5443d85151566) (w 0xac387815b0076 0x5601584490126 0x26d2015c83b0f05 0x34cc275403b893e)) (q (w 0x1dc40008be882bb 0x21b43b8416b802a 0x24c1868311002a 0x70e574809282f3) (w 0xc4c47488b70ef5 0x2f1c1de41cd8126 0x19ec3c0869d18c2 0x1c020eac09311f2))) (q (q (w 0xd2403a83df1a7e 0x37c3be8aa712a6 0xdd41c281a903aa 0x1de401f8a931552) (w 0x5ac17f83110062 0x12bc2b6812119ce 0x5e460380010892 0x102422080150ee2)) (q (w 0x1e0c11e80930386 0xb7203ac5cb0872 0x172c3c18075039a 0x1ffc0ea40758b6e) (w 0xc4c3c1838911d2 0x339c0b58a4b0ada 0x10e43bc84af0c12 0x5e4603840900ea))))) (q (q (q (q (w 0x400a87710386 0x2ac46040758126 0xb6403a817d00b2 0xc3418880310386) (w 0x1660b5809305fe 0x402c88730e1d 0x149202cc0150ee2 0x1dca03ac18d06fe)) (q (w 0x1dd4049803100b2 0x375a02cc09305fe 0x2d8c3c140ab8656 0x5e62d7878282d7) (w 0x99a0bec0590f11 0x24c00a87710432 0x164133418d80b2 0x28d46cd815680b3))) (q (q (w 0x24c01883370af2 0x1642b3818d02fa 0x16402680150ee2 0x6dc51a418d82fa) (w 0x8640c6817d066e 0x13400a87710126 0x2da400ac17d00b2 0x1661e5835c809b)) (q (w 0x147c44785f91165 0x541bd87210db2 0x1ed41ec87b68127 0x18644ec417d8f7a) (w 0x41413d418d8eee 0x1fba0d4c7ef18d6 0xc8c40541c38892 0x73627c83c90afe)))) (q (q (q (w 0x1a0c37387131542 0xabc3c3838f0412 0x1d6c3bb87810f0a 0x540e187ef18d6) (w 0x82437381cc83ab 0x151468f41cd802a 0x5419382b50576 0x87e349820503c7)) (q (w 0x89643d80491a8d 0x29455584db15a1 0x1dd414f84e70436 0x19d43928d290b16) (w 0x1c4c300853b0d36 0x1dec21d83db0412 0xabc3c3838f070e 0x754112860f0eb6))) (q (q (w 0x540828c6b0fde 0x7563bb87ef0892 0x163c5568d370771 0x17fc3c0853b0b6e) (w 0x7a41ef890b0c02 0x1c6444787750e26 0x1dfc23986750412 0x7543ad877b0f0e)) (q (w 0x424d87770c1e 0xec46394229802a 0x16dc25f84d109da 0xa7c3d085ff0c8a) (w 0x2c36486830e26 0x1df45e3871f0412 0x1dec3c3819b08e6 0x7542ca875b0ef2)))))) (q (q (q (q (q (w 0x424d8777093a 0x2e00a82290a32 0x20344ed85871789 0xcfc1a081a111c2) (w 0x9cc12888a90012 0x514260860f079e 0x51624e83b709ba 0x13043078de507ed)) (q (w 0x37f459283d28337 0x93468941a18982 0x1e1a114ccbf183a 0x1a0c133c7770d16) (w 0x214213dc0150412 0x5438242a38c1e 0xc1417d800a855b 0xb2e00a843c8587))) (q (q (w 0x436394810d0e89 0x541f485b91165 0xc3e44587b685bf 0x6b218eca3f077d) (w 0x6b60b1823d0542 0x10ba195c20f18fd 0xfec3c1432f8982 0x93612687828663)) (q (w 0x1e0a128c2510f05 0x16b43c143358b9e 0xd5e2d887828673 0x176a1acc4c10f05) (w 0x209c3c1435d8b2a 0xdce2ca84c686db 0xc9a1bdc5a70f05 0x172c3c14327802a)))) (q (q (q (w 0xe1600a85e486ff 0x1e0a1c4c0150bcd 0x542be438f8802 0xe9e00a8600874b) (w 0x17fa1d6c0150bf9 0x9543c143b1802a 0xede2e6878284ab 0xca212bc2570f05)) (q (w 0x542bf4329802a 0xef62ca84c48773 0x1e0a1e4c59511d5 0x5440f43cf92ae) (w 0xfde49d878287a7 0x1e0a1fdc0151061 0x277c3c1440193aa 0x107633287828827))) (q (q (w 0x23da217ca670f05 0x1fec3c144318b2a 0x82600a8208887b 0x1832221c0151009) (w 0x5438f4455802a 0x116e00a884088af 0x1e0a22ec0150e41 0x5442244618906)) (q (w 0x11e600a884c88cf 0x1e0a241c5951551 0x165454a44879152 0x128600a8722893f) (w 0x297a251c59515c5 0x2bf43c144a58b2a 0x12be5a08782895b 0x1e0a159c0150565))))) (q (q (q (q (w 0x2e0c3c140eb81d6 0x12f62ca88708963 0x1e0a213c4270f05 0x2d843c144c1947a) (w 0x131e2ca8a6a898b 0x22ca1a9c01506a5 0x21e43c144cf802a 0x13764e4878289b7)) (q (w 0x1e0a271cca50f05 0x2aac3c144f59302 0x140e645878289f7 0x1e0a284c59519a5) (w 0x2de43c1450f99d2 0xd9e1b387828a3b 0x246a291c5951571 0x544814533802a))) (q (q (w 0x14de00a87188a6b 0x1e0a2a2c9c50f05 0x16546b845479a62 0x154600a89548a9f) (w 0x25ca2aac01510c1 0x546d44559802a 0x165400a87c48abb 0x15d600a8df28adf)) (q (w 0x1e0a2bdcdc50f05 0x544c1457d9bfa 0x160e00a86ec8aff 0x28ea29fc53f0f05) (w 0x5440545858b2a 0x16262ca897e8b0f 0xbd215fc2bf0f05 0x165420342f58b2a)))) (q (q (q (w 0x165e5638782880f 0x1e0a064c5950191 0x17c3c145999506 0x167600a85b280bf) (w 0x167e3c180150ce9 0x35922d3cd990f05 0x25043c145ab8b2a 0xf362ca83cc8b5b)) (q (w 0x186a2d7c595154d 0x543ec45b1802a 0x4c600a81308b67 0x1e0a2dacda10f05) (w 0x5445a45bb98da 0x16fe4f587828b7b 0x11da2e3cb430f05 0xb543c14477802a))) (q (q (w 0x172600a8b2a85ab 0x1e0a2e5c015123d 0x2b543c1424f849e 0x173e2ca87168b9b) (w 0xa3a2e8c0150dc9 0x27ec3c1428f802a 0x17562ca87ae8ba7 0x2f222edc5950f71)) (q (w 0x544f845dd802a 0x17962ca8a8c8bbf 0x296a07bc59501ed 0x165448745e78b2a) (w 0x17c662287828bd3 0x6922d1c0150b45 0x30fc3c141a5802a 0x17ee00a8b7a8bf3))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a2fec5950dd1 0x5414c45778aee 0x10b621687828533 0x2722d4c5a90f05) (w 0x542e1409d802a 0x52e00a814a8b87 0x12ca2ffc0151691 0xddc3c144b3802a)) (q (w 0x14b62ca852c86ef 0x1582300c7e90f05 0x540594561802a 0xc9619287828167) (w 0x1e0a101c0150405 0x540724187830e 0xd7e00a835e81cb 0x76a130c59504c1))) (q (q (w 0x5418a41db802a 0x6e00a801a862b 0x7f2176c01505d9 0x165412f41fd802a) (w 0x40e00a810284bf 0xcea085c10b0f05 0x2943c1433b802a 0xd9600a8364814b)) (q (w 0x1e0a0bdc01502f5 0x540d845958d2e 0xf961f287828363 0x347a1f3c01507cd) (w 0x541f94603802a 0xfce4b78782802b 0x1e0a0eac1d50f05 0x66c3c14145828a)))) (q (q (q (w 0x6860d087828337 0x1e0a005c00b0f05 0xb0c3c142298452 0xcbe19787828587) (w 0xada306c72b1101 0x2aa15bcce70432 0x22ea055c5670432 0xaa40704613824e)) (q (w 0x11cc29982ea8c2b 0x12e469242eb81c6 0x236c1d6453388ba 0x1e9c1a987a48c33) (w 0x1dfc3398c428c37 0x13bc5ce461d8efa 0x18a635682ca8c43 0x110a315c6fb0819))) (q (q (w 0xfa326c3570b6e 0xf643cc464f8892 0x195e3148ab48cab 0x21e043806312e9) (w 0x8bc1ab4035806a 0x19761ef83388cb3 0xd1425b856d1019 0x11f41f385eb0ee2)) (q (w 0x17ae240805e87cf 0x199607082ab0f09 0x1172336c00114ad 0x166423246758d96) (w 0x2f6420f46778a3a 0x217c3bc84430556 0x3534057467988ae 0x2cc06680710652))))) (q (q (q (q (w 0x33cc3dd87ab1196 0x9f43b687e30fb6 0x1154338865f0d12 0x2f943b887790cf2) (w 0x2ff433b83df0662 0xc5c5e1860f0ac6 0xc1c5f085b70622 0x1c623f81bd04fa)) (q (w 0x1c42b289390d51 0x164a038c55708c2 0x2b7c230c50b1616 0x15dc1bf8485037a) (w 0x21a2038c55700e2 0x11860de855708c2 0x1182242c06b0aa9 0x17b45f044618c0a))) (q (q (w 0x24e42c9450b88c2 0x2f840de85d70a16 0x106a230c55708c2 0x1e7c28680e1020a) (w 0x1ed409d87d48a17 0x8f417385350f1a 0x115433886310a16 0xef45f28a030ee2)) (q (w 0x1184183831104fa 0x15942f7407180e2 0x2152038c1bd00e2 0x105c245834306de) (w 0xf245f085571562 0xdbc2c9413b8256 0x49c2098939187a 0x4ec1b7c1bd0aae)))) (q (q (q (w 0x350c43e8b0e8277 0x4ee09d8001020a 0x15421e4c3e90b45 0x2d1420644138272) (w 0x190c31386fb0da2 0x384206c2a1054e 0x4ec0d585f70ae2 0x118622b86f50d92)) (q (w 0x49c2b3819502ad 0x118418381608a17 0x11861de89930bc2 0xc4423083070f3d) (w 0x1434070879e88c3 0x11843be45d7860e 0xc4409d827d0bae 0x8d611a857e88c3))) (q (q (w 0x5fc4728ba70819 0x23e417382ab01c6 0x6ac2fb85710652 0x1a2411e83bd0276) (w 0x1bd436484550c62 0xc5c230823508ae 0x38c2bf45d780e2 0x1c418885d70f62)) (q (w 0x12e43b440e388c2 0x38447282ab081a 0x8d40718761036e 0x118422b86c90dea) (w 0x6ac2fb8571077a 0x1c418883170276 0xaac1e187b081c7 0x213c5f085b70712)))))) (q (q (q (q (q (w 0x163453184ed0f0a 0x155c6cd81bd11f2 0x18c40718565062e 0x1c422b87f708aa) (w 0x140430440718622 0x1a143fb83890b6e 0x1eac286879f0652 0x1c42b2858d09da)) (q (w 0x38c6cd8307037a 0x9f42ab813b0622 0x38e101877080e3 0xdbc09dcb0d0aed) (w 0x184047407180e2 0x14ec29141b78442 0x166405183668443 0x196211ac4b10806))) (q (q (w 0xac440e43118b6e 0x195c3e987d1062f 0x67c1b94367817a 0xdbe0b88dc7157e) (w 0x7940cf83731735 0xca21e1c60f03c2 0x5f43dd44038556 0x118623986ea82fb)) (q (w 0x64a258c53d0a65 0x32c1304193835e 0x140655d82ca8197 0x2b3a044c1c10111) (w 0x7063c0877709ce 0x210a291c29f0529 0x1343be455785ae 0x163611e85348aef)))) (q (q (q (w 0x2aa1cec0bd0739 0x184c2af40ab85fe 0x14dc2078d0e8baf 0x17be4cd849301c2) (w 0x8bc21083df0055 0x2f416583d30d5a 0xc7618e83c08057 0x133427684e90ef9)) (q (w 0x2df42c3812f068a 0x19c43a282b1073a 0x133616586ad08aa 0x18163bb8641020d) (w 0x13da266c4cd0ef1 0x329c09146138616 0x29e2095c12b058e 0x35a20d6c965035a))) (q (q (w 0x12bc24346278a9a 0x46e08d82da8cb3 0x96a095c12b08c5 0x96e1398dbf0586) (w 0x12b41c581a11329 0x96c243833f0682 0x15a4308849d0a8e 0x54c21e816f06b2)) (q (w 0xc002817302a2 0x5442f6842682a3 0x5cc0a9843d06b2 0xd6452b815482a3) (w 0x12740d0c1510ad2 0x151c2d3814484b7 0x66a0a2c3590a3a 0x9441978a0507ea))))) (q (q (q (q (w 0x10b45aa812d03ae 0x42df8145000e 0x55412d81a1094e 0x10f40b783590ad2) (w 0x37620a2c15102e6 0x2944ca8b550a56 0x19a45e04151893a 0xc94378812d00b6)) (q (w 0x12740008151000e 0x10f40b783590ad2 0x271c0b98145029e 0x15a45d78186828b) (w 0x10a4360415186b2 0x10e42f684dc82ab 0xd640aa8339085e 0xcf40aac02d028a))) (q (q (w 0x5ce1ac856913b6 0x15a40b9834113b5 0xd64257417386b2 0x26820aac155030f) (w 0x36fc3288547014a 0x2fb4243816903ae 0x2a241b483510982 0x5141ac8569067a)) (q (w 0x5cc0dd852b005a 0xb60aa818702a2 0x382050c49d0141 0x5dc04283b3021a) (w 0x4b414f82cf02e2 0xc1407685f909c6 0x21607f81010602 0x114207fc20d182d)))) (q (q (q (w 0xf2c1474101824e 0x258418e84e910b2 0xf841a2834b068e 0x1a74210842307d6) (w 0x2ec422b845d10be 0x5a40ba8771007e 0x15e419b822308f6 0x1dec307803105b2)) (q (w 0x51624e8779020a 0xbb20a8c10d0eed 0xc6c09187730552 0x5a40f481270eee) (w 0x1d14000812902e2 0x144058848c82ab 0x23c045803300f6 0x554220891500c6))) (q (q (w 0x414253800b02a2 0xfc2bb4051828a 0x19844a5865b14da 0x12743bc81510426) (w 0x1462248051028a 0x18e05a829b007d 0xc6a047c6410bb9 0x4a424e803f014a)) (q (w 0x15dc058c001024e 0x127422484c30ef2 0x116c47e874e828b 0x52456284e882ab) (w 0x526283860f05a2 0x2abc0b9c4b702a9 0x141c3078001133e 0x5de3bd8145093a))))))) (q (q (q (q (q (q (w 0x5dc16c84a9066d 0x134456877082ef 0x5143bc822308f6 0x11240b480630002) (w 0x5dc0b884a9093a 0x5140b984e4828b 0x5a430780010ef6 0x12ca0a2c17702ea)) (q (w 0x7a425481450af2 0x1de2028c05102ee 0xdec05841458aee 0xb44031816f0bea) (w 0x15dc05a803f141a 0x1274028802d0892 0x1ca2031c49d0ef2 0x1a743be87811242))) (q (q (w 0x11ea058cbb108ba 0x364c05841698952 0x29fc3bc81690ee2 0x144016806305b2) (w 0x14624e860f094e 0x2fa2031c49d0cb1 0x42419440b18936 0x1bc036861e82d3)) (q (w 0x5be53a843080db 0x83c2c08c210b1d 0x16dc0bc41738c1e 0x183c1f64175845e) (w 0xd0c1db835682ef 0x228453183bd04ae 0x117c0a7814d0012 0xcac10781770706)))) (q (q (q (w 0x49c4198627184e 0x39720bbc60f0a9a 0x58c57641878936 0x1a2431881070652) (w 0x68614f80e08337 0x6ee3ef84771045 0xc420ebc1390739 0x17c4308425187be)) (q (w 0x244c24584b484b7 0x2142d642738002 0x110c18883d2810b 0xb0e0008944851f) (w 0x1aba16dc001161d 0xc408541298252 0xc166c48d428217 0x15ea080c56b0201))) (q (q (w 0x91c2614311893a 0x36601880d8848f 0x113218ec1530979 0xc96394878703ee) (w 0x15fc3c8432b8ee2 0x23fc3f1432f8f3e 0xd0e19884648683 0xb1c1a5c9011695)) (q (w 0x19d45ce43518802 0xb2c2cd825886b3 0xac405e85ff07a6 0x183c62084e884b3) (w 0xda60108b170046 0x6dc03b820f0769 0x129c170811506d2 0x2c5c14e826d002e))))) (q (q (q (q (w 0x7c01084bd0016 0x17cc0938031000a 0x8c30784c309d2 0x632093c021162e) (w 0x45c52a41b782a2 0x7a41da81b685c3 0x1dc0a887770b62 0xa620dbc4a705c2)) (q (w 0x1dc6158b73059a 0x6dc08a82d314aa 0x129c307812709d6 0x8c033849b093a) (w 0x2c58b829f002e 0x1400f8021097a 0xddc35240238062 0xb2c34f8779059a))) (q (q (w 0xb4170807702ee 0x126c24e84a70046 0x12f4005801700ce 0xc4002801f0042) (w 0x2c5c14e826d0636 0x40188021003e 0x8e4c2877c802f 0x21a03bc7810f0a)) (q (w 0x349c3b84087822e 0xc413d81e903f2 0x1ecc4c287ba824f 0xa7c0188781024e) (w 0x49e00080170c1e 0x127406282750535 0x1de3e1807682ef 0x49c22e86cb02ee)))) (q (q (q (w 0xb2093c0310eee 0x267446684b705be 0x12743bc849b0c1e 0xa7c50a87c282ef) (w 0x5dc3418771055a 0x1e143bd87810412 0x49c0a983b30f0e 0x5c000849b0006)) (q (w 0x5cc6b58770824f 0xa740968cd1045e 0x285406282c5063a 0x5c2538005132e) (w 0x25dc345417382a6 0x5cc0bbc7c30b0e 0x82422d8683108e 0x49c253860f0f0a))) (q (q (w 0x1dd400083b30f0e 0x1a0c0bb878482e7 0x12dc24341778412 0x134419f85b70b72) (w 0x14ec2768515075a 0x82438988a10b22 0x2ec20dbc45d0d96 0x1dc472181d3010e)) (q (w 0x2064117812f0e22 0x99c14f89f50536 0x265c06281b703d2 0x1a0c429884702ee) (w 0x1df4104845d08b6 0x1ddc5e387850ef6 0x129c30780310f0e 0x12743bc80010936)))))) (q (q (q (q (q (w 0x1dd40b98127002e 0xf2093c449010f 0x31c409682e102a2 0x2f1c3be84d509da) (w 0x12743bc84a70f0e 0x1b2c1048683010e 0xc4097814708ba 0x156201ec1270002)) (q (w 0x23a41de85cf1522 0x1dd435b80030016 0x1de424d80311622 0x1c4401e4173893a) (w 0x54201ec77102e6 0x25943c081051ade 0x4b4136c787055a 0xa6c14f82d1058e))) (q (q (w 0x8243418173007a 0x425380310ee2 0xf60938087002e 0x98414e824d0259) (w 0xc0a68be31b3e 0x1a0c13642618c1e 0x2c14f8cdd0412 0xf40a9831d0536)) (q (w 0x1401882610ee2 0x21c00b8001094e 0x195c2d4403d824e 0x1dc465d845d0db2) (w 0x2d424e87790936 0x9c30784eb096e 0x1dea130c03d004a 0x33744fa822f092a)))) (q (q (q (w 0x9844668be3005a 0x183c00184eb096e 0x5c24e87790936 0x9401380b5010e) (w 0xf340284261807a 0x2f8c60f8d7f025a 0x5c24d860f0006 0x345a00bc025010e)) (q (w 0x126c096805105a2 0x5441954087810e 0x5cc6bf808705c2 0x640128261002e) (w 0x42538031007a 0x5e0188777024e 0x401ec8c70791 0xe4062829d045e))) (q (q (w 0x45c6dd403982a6 0xf543c287290256 0x6400f8a2f0b7a 0xc414a829d053e) (w 0x1e1c0a98017094e 0x1c0c34180010766 0x1392043c7450412 0x169409184b70be6)) (q (w 0x1bd4043822f007a 0x54c00b860f08ae 0x1de4000803907d2 0xe624d877b093a) (w 0xf61cd837309d5 0x21e0a98b851352 0x9e0a980270079 0x9c14e81bd192d))))) (q (q (q (q (w 0x1dc41e1808706de 0x5c24e860f0072 0x35fc564402782a6 0x54c27d85f90c1e) (w 0x16c201cc027002e 0x2464351878b02a2 0xe40d381b50372 0x21400c80c5053e)) (q (w 0x13ec2fc800b005a 0x54c1d9802707ee 0x129c24d80030062 0x26343bc4027802e) (w 0xf616586ad0073 0xf2043c4c3014a 0x30341ab403d816a 0x22fc4258277067e))) (q (q (w 0x129c0188d0502e2 0x2ec45ee8454824f 0x4ac093858f14f6 0x2140bf81990a52) (w 0x13ec12a80a50016 0x9400f8087007a 0x1401880b50032 0x1274253849b0c1e)) (q (w 0x6601381c7002e 0x7a4135858f0f01 0x14a422a85510cbe 0x21409784c302fe) (w 0xc41fb80a50016 0x1274253849b0c1e 0x9600c8027002e 0x71c00189e70539)))) (q (q (q (w 0x2924653403d8032 0x5c0018b55007a 0x9c24d8025077a 0x175c0ed8584807b) (w 0x202414d822f053e 0xf44c883ff028e 0x6400b80010c1e 0x115c37a82090e06)) (q (w 0x1de201ec025004e 0xa7411780878476 0x127422b86f50032 0x9c24d80250033) (w 0x74c0448bb0824f 0x51e22a865f094e 0x1dfa044c4a70111 0x340c2c884ed06b2))) (q (q (w 0x840de81470112 0x1df4093812f0e22 0x71c253860f0062 0xe0401e8027004a) (w 0x5c24d8003007a 0xf60138025077a 0xf409583810031 0x5c0138025077a)) (q (w 0x135200cc0030936 0x340c2c884ed177a 0x840de81470112 0x1df400c812f0e22) (w 0x1174365803d0256 0x129c3078031038e 0x660138017093a 0x8bc1e582270ef1)))))))) (q (q (q (q (q (q (w 0x19c14e86a5050e 0x1e040f389a701fe 0x53430780a9032a 0xb2c34f80190ee2) (w 0x130c05284570dea 0x126c013849d002e 0xa7411782368043 0x960a68883016a)) (q (w 0x943e483ef0f81 0x643b88781006e 0x1b2c16586ad0efa 0x115c37a845d0db2) (w 0x9c24e84c3014a 0x8409580010936 0x2d401c4025802e 0x79410a8c97053a))) (q (q (w 0x53416586ad0c1e 0x175c1248c24806f 0xdc00f8b17053a 0x294010812b004a) (w 0x126c000860f0986 0x5340138017093a 0x17e200fc0190ee2 0x7c5fc8815077a)) (q (w 0x9c00c8771029a 0xe001849b002e 0x78200bc56b0c22 0x197200cc56b037e) (w 0x7e40086d70b6e 0x86173804705d1 0xb2a012c1b10a65 0x1d12013c34902da)))) (q (q (q (w 0x1f0c4f44037887e 0x1a0c083403d8f0a 0x22626585a0808f 0xa12054c39f1709) (w 0x2f4a083c29f025e 0x2cf4340412781be 0x2ff40b5414783d2 0x5ae65588fe82a7)) (q (w 0x28410b843901b1 0x9ca06cc10500e6 0x36608280d91126 0x1df43bd83e719a1) (w 0xf143c08985072e 0x251425a8aa30832 0x207431886d90bd6 0x1e1414f845508ba))) (q (q (w 0x1dd41088c07066e 0x20fc5ac83130616 0x127406c849905fa 0x256a06cc321020a) (w 0x127421b89130092 0x5b4646849882db 0x146c2d58cd082e3 0xefc1a2877d025e)) (q (w 0x26140e881d3074a 0x1ca43c08c751462 0x13b4373869f0cbe 0x161c10482cb08aa) (w 0xf143c282b11762 0x5c425a8aa30872 0x1d1406c877102da 0xc43b98105093a))))) (q (q (q (q (w 0xf7c02740d98876 0x5ce24e82f482e3 0x12320d3c0a102a1 0x69c3f741b584f2) (w 0x6e60ed8780834f 0x15fa06cc0d9034d 0x77c3b841a791d2 0x36621d80d8837f)) (q (w 0xe220e8c21b0ee1 0x9fc17341db862a 0x1b431280af0302 0xc8c15382a10262) (w 0x441a941318cbe 0x8f41e4400f801e 0x5660ac83f08023 0x1de20cac1950ee1))) (q (q (w 0x8bc03441df893a 0x4e46ca828b00d3 0xfc12c8b5e83cf 0x84616586ad0f0a) (w 0x29e16580a7051d 0x86e3c282178562 0x1f4c38185b9013d 0x84432b82090062)) (q (w 0x1ddc3e1881c813f 0x1e143b980310f0e 0x1343ca42118002 0x1a0c4b28786844f) (w 0x1cf415e80010412 0x89c24d802d0062 0x1e02113c49b005a 0x1ddc4bc82bd130a)))) (q (q (q (w 0xfc3be80310412 0x8440168785044e 0x129c24d849d0c1e 0x126c1b3421183be) (w 0x86c0ef82110002 0x8460ef8211017a 0x1e1c04f80d51039 0x126c24e87790002)) (q (w 0x5dc3c0409f8f0a 0x3543be8777130a 0x183c01887870aee 0x27c0168785094e) (w 0x424e82110ef2 0xfc0a240d58936 0x1dca10dc49d028b 0x1e1406a803f042e))) (q (q (w 0x12741088779013e 0x734238821e813f 0x5dc358878117ee 0x1dfc1b284a70c1e) (w 0x1c4c37386830ef6 0x38422185c50412 0x1e143c38777057a 0x126c000809f03be)) (q (w 0x183c2668772813f 0x1e1404f8031093a 0xd2c200409f8e8a 0x14424e812d19ba) (w 0x15141268a2a81ab 0x84666e812d066a 0x1e0210bc49d06a1 0x2a427f8771125a)))))) (q (q (q (q (w 0x2d401f878718e2 0x27c3bd86570002 0x2a624d849d0ef2 0x51c0fe8de11499) (w 0xfc05d8347053e 0xacc4b28a790172 0x195c000878701a2 0x1ab435b868307d2)) (q (w 0x126c16582090ef6 0x12743bc84c90eea 0x4b40938a4c828f 0xc0a481fd02b2) (w 0xfc05d8787068e 0x1ab435b841f0172 0xb2c1f486570002 0x1de4264809f0ef6))) (q (q (w 0x18543b94127893a 0x51c24d81268293 0x1dea054c7770152 0x51e3bc877d0942) (w 0x2a624d849d0152 0x52604f82170291 0x4b46cd85ef0f01 0x1ddc00087870292)) (q (w 0x2a402885e119a2 0x188a0a4c49b013e 0xae409282450042 0x38434188470566) (w 0x116c3ba80b90176 0x2c6e6804d0412 0x5243bc87770efa 0x85c09681ab04fa)))) (q (q (w 0x2a404f8051093a 0x52410d40a98936 0x49c3ba40a98152 0x284448a80e7036a) (w 0x114c06f847108de 0x3441a381fd149a 0x4359885f0f0e 0x116c22b80b90176)) (q (w 0xfa432b87ef02a2 0x132424e8779013e 0x173205cc0a90ef6 0x115c42f842107be) (w 0x1de40968211007e 0x2ee04f8051093a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072799),(1,14966775943),(5,122608432676978),(7,517972787932028935),(8,4280162589091381600311),(10,4612231017210325721143),(11,129204898619527),(12,76171182131347187582714022),(13,13577312604387119996975),(14,747788327763868571996120236046),(15,931034281038656337069954883671),(16,172627285393419),(17,126451958292536),(18,307043890308155370335036063782),(19,56630687907854),(20,69521425950599285541626006),(21,76473745082632192691462169),(22,129208120197234),(23,5679282685920724468779951402958865),(24,1581239),(26,62870378340119893224071310),(27,16711868440),(28,12618608894192758186006),(29,132506923524311),(30,136349642924064),(31,117659959230487),(35,226503757791264),(36,1810632),(37,911196411547415071453704880175),(38,6912925718),(39,124258908258418),(40,1121518917392867442),(41,1071953480082833547),(43,139104932602001),(44,4169428079252425007121),(46,16040910894),(47,121510666362994),(49,1099002568859402354),(52,6644457523),(54,213858165866511),(56,139104395567159),(57,102816082436129),(58,1630361895557357579),(59,1117024664419500097),(60,1085489570752503961),(63,131954281414688),(66,842273747042017394),(67,111834272426527470155358258),(68,111829918476949987696984103),(70,131954281660448),(71,1657456617153757288),(72,1441257441458511904),(73,4612203991214985011282),(75,9187559539074112331943),(78,50031738830877),(79,16644825240),(80,14429692049),(82,8338910223695779127410),(83,4464625524027746082838),(84,1004408280220696601),(85,8892384591956231446688),(86,9187564047074940698838),(87,960732746783178471124440047654),(88,15772377263),(89,463903200903553035),(92,69823694312491991383826457),(93,8523400184629027864690),(97,5030616993865876554747850454548614),(100,71939609680748272357286003),(101,7932937721842857205875),(102,11437373171306787553299),(103,129207314825421),(106,9187482971283310084210),(107,623997044324487282064853745838),(108,1761313),(109,1139531116207874199),(110,13208904651218371756119),(112,4362534944),(113,95664692748314),(114,4243233078744349106190),(116,869297544165064857),(117,8191345281052122964082),(118,102814874558598),(119,4612194984013112664081),(123,76473597995141491233914995),(124,1612345298024603689),(127,6457139642003507781767),(128,8671005642625155195053),(129,37782879758955350617096239),(131,1396217600518053938),(133,76473745587108477003858034),(134,83572547919905),(137,106114617417881),(141,1121502421899747473),(142,13208985781440458014807),(145,1121499123901980838),(146,222104838832168),(148,70730536273670254154342569),(149,1121499123834781831),(152,8783060804373066053655636757192722),(153,31131758528153741401669642),(157,139104932438130),(159,8892402622298062061713),(161,72844274646891662031397009),(162,126458199982232),(163,126458468679795),(165,1657386792527601681),(168,105563317993505),(169,76171477306281111860953202),(170,1135039063196975195),(171,71939572589096243238879400),(173,132504104542361),(174,767594763966616525298293162006),(176,8634112156672665083962),(180,1441187618644795417),(181,702630269467648091),(182,14429986961),(183,76473708666594335116320883),(184,124256760250451),(185,981902925864427635),(186,124252666609715),(187,74962293218721607560699969),(188,134155586650226),(189,299615947804099218073278840870),(190,76171477301774764259303488),(195,14698094737),(198,1080969473349320736),(199,17531343052985563827470346),(200,7464521003396424265348751452274735),(201,10994750418568285085706),(202,102815948431406),(205,1072090530805340806644144357408),(208,12415672352),(210,508963388580306958),(211,981870488391737399),(212,120409409421345),(214,53175488817531951890326901203159859232),(216,2515303550009019421672902249234470),(217,15680218877804174196748),(219,22655962942412451207953098313147777386540270673990),(220,113648325319812956455591992),(221,72544182757539843632652302),(223,792727004046802990),(224,9150666030035836985376),(225,136902083837985),(226,1121528813870399654),(230,544997682218278945),(232,132503030603822),(234,105563586183201),(235,93696215596118192817561625),(236,111834936590378910347878450),(237,7708246677015855167254775164575800),(238,1139516820342177945),(239,1826902),(241,63145794518837056316774199828863787056),(243,886458763679773548573985464342),(246,6862891440529069260833),(249,1058442681200550027),(250,139102919458976),(257,58827831894042),(258,1842034374364004401),(260,413),(267,9187482971283310157938),(269,126458803962008),(272,1058456974515921005),(274,14899421329),(276,8523224525002308198514),(277,1116998272919207993),(278,100616656707630),(282,8338914727845095194738),(284,114852565094406978030247963),(285,111834272426527463511351346),(291,596756620546007360221388079279),(293,828762948898177171),(294,100617462112370),(295,1085498914386649202),(296,64329081315379),(298,102816619585650),(299,100617327632498),(300,544998782669348889),(301,999901933895573618),(302,9298276030114432434290),(303,950359589014364275),(307,1441290432109019184),(312,138548733714547),(313,139102651023520),(320,1378133375638200343),(328,11807051193449410060320),(337,8523400165387843002538),(342,1441214007528063023),(343,16979796113),(345,1441187618443493401),(347,9187564043224099520687),(351,69520134534379144305754226),(352,36269877760486248263516184),(353,139102986510496),(356,188031924101202),(357,428),(362,1121523863517569138),(365,139104932724896),(366,2039894),(367,4612231017210795745367),(370,74962256325246109491863718),(373,940939013525403961419945697309),(374,4362534960),(386,1121528813265879197),(391,886437612163876186140134916160),(392,559616303415044578916955267186),(395,563016481592762393),(396,1135039054674198608),(402,1134986275297026080),(403,175926222979120),(404,175926222979104),(405,1135002773273190432),(406,1080943082922696719),(407,7084387493898434904090),(408,120410953375858),(409,139102919475354),(412,134155586912370),(413,309521281802300122541683277873),(416,9150638971599937421404),(417,8191345281056015335538),(425,517972787932479526),(426,139104597401805),(427,134154512908402),(428,517972787999858726),(429,8486502191235264069766),(430,1117027411990839411),(431,2535598340221989594370845293576240),(433,2535600817310994151401200980156456),(438,842271545871089778),(440,62870636630567371377090700),(441,15705333875),(446,1121518367771467921),(447,139104933027954),(450,206716307144808),(451,132505849299097),(452,1693419988130267192),(455,120410684416114),(457,136905372688544),(458,1630361895557636173),(460,8892402622299068825760),(464,66524815818777),(466,1657386792527724592),(467,208915598770268),(469,435806883542358030672054009992),(470,208915598835820),(472,208915598835804),(473,1499200),(474,72846414644858892733243558),(476,1657386792259289136),(478,15436898419),(479,183623811153934),(480,183623811121166),(483,224307956056145),(487,1017928977057505394),(489,30790016974870),(492,563016481593237611),(498,5111781309110353287455068074131570),(503,109412398879118454434881627),(504,842273747645841542),(505,824258247879999602),(507,842273746773524594),(509,544983387359035417),(511,100617193595030),(513,1441218405574565920),(514,136904097112209),(515,569519521498012310903213572211),(516,2072814),(517,28110587807869520008265734),(518,4126125166683064173642484422395012804478689324),(521,463901001410535466),(522,139104395911328),(524,138555110105268),(525,139104395944096),(526,1139542662825287794),(527,188022327492678),(528,188022327492630),(529,188022327394326),(530,1540278906820018198),(538,13208337187767973240879),(545,8121122872),(550,68723839205408),(554,432),(555,420),(556,1558295504352788506),(557,416),(558,424),(560,104576695600647841765367834),(563,940939013525403965817992208413),(564,990912328102002771),(571,303),(572,4612172457219889520669),(573,1121502421832769696),(574,109412398870107955571154991),(577,579423041886100378984556101747),(578,463901001410535441),(579,9003029041347177382002),(585,68727060914268),(587,869290946692645017),(588,85772108693537),(591,1058466323318284403),(593,9335169523211465982067),(594,1139547061006073971),(597,13208985781440458965030),(600,4612203994514123972650),(606,6863013045421294633075),(610,1121520564580032626),(611,16443482227),(614,1071974369259888695),(615,63779392733266),(621,1139547610090455154),(623,986391134678147211),(625,842274297670066290),(627,136352328237113),(634,1099002566443196530),(635,7121253956603625078937),(640,47834259308566),(641,623996741834566266351730892914),(642,131955691233424),(644,9298280536463375671411),(645,72846266976328511858794669),(646,9150449853955188408377),(647,1139547610493157490),(651,1035948325248360595),(657,100617260679225),(659,15828342363011576160278),(662,14832697459),(665,517973337956999210),(666,58827831918639),(667,4362469408),(671,129207314866290),(673,74962256293718160435437736),(679,623997044287575753677247668339),(680,26391433527334),(681,8855504630003004965036),(682,463901001410535438),(683,1085473624411078809),(685,1040428282691068039),(686,4243233078744013266991),(687,5111781311226268831380319266767016),(688,85768014356522),(695,114857251139413284261429334),(698,931005871798895159290219675704),(702,15168086130),(703,63225878470682),(705,62129386676241),(706,7505115550093174195750185911320626),(707,8121024568),(708,589330491430671611160876916851),(710,517972784979566639),(714,8892371076209278574706),(715,76171477238698530349047922),(716,124255217016946),(718,463901001343385614),(719,563012631691485213),(721,63779392602162),(724,109416310052772975123120175),(725,1044962120431878259),(726,842273747041992818),(727,579423041849184339849221587059),(728,35737886392352),(729,1072111387911702669827462397966),(730,76473745587107379573063794),(733,1139547610090717298),(737,117659959230567),(739,8634067138823568105586),(740,58830449360938),(741,59380809293866),(742,14094344306),(744,481941791085092944),(745,9187518983037898793074),(746,7505070978810781986962331767668786),(748,139104932995244),(749,70730646814484620961644594),(750,1657456613932204080),(751,13577938677313427013680),(754,6899902032168378056819),(755,139103992750195),(756,8634112159971267207218),(759,37783359595007339110342688),(764,842273745229897842),(765,1711436585663029293),(766,67103463626397585247453299),(767,66528238559257),(768,69520134538887693346193522),(769,940945655644524570919362306096),(770,1441283835039973408),(771,1058442131310518411),(773,9187564045424129376432),(774,91280983714334314741415950),(777,7121231436955415453849),(778,35737819152409),(779,1540357524116168791),(780,173181470933100),(781,70730646787462470421659686),(782,109416420787241579843117103),(783,213856219643910),(784,108203325485551235583762470),(785,222652312666118),(786,213308745809960),(788,343),(789,990463861641951598581708652594),(790,3481969),(791,2810167),(792,3547451),(793,9298212923639857995875),(794,216057524879400),(795,3514649),(798,3318049),(799,3350817),(800,131954281414705),(801,220455571390504),(802,3187043),(803,164380478373928),(804,218258695880776),(805,108203325485551235583762519),(806,945853786403782712),(807,136903560445975),(808,71939646596776408078729384),(809,12766200861177051578427),(810,72542264354737062352347190),(811,63228026216470),(815,3547439),(817,3186995),(818,136343804370976),(819,136355885244595),(821,3449143),(822,16980435119),(824,3547447),(825,128650578813027),(836,3547457),(837,1441220604597829680),(839,15772475607),(841,224306009833544),(846,3481935),(847,3514703),(848,136352328237088),(850,827016490278295077665666449422),(853,8892371075658583056529),(854,3514711),(856,131957099831405),(857,3416411),(859,3514715),(862,7932924208295196278922),(868,3449191),(869,3481959),(873,16040943662),(876,3481963),(881,37480832969660159670714408),(889,3416435),(890,3449203),(891,544971292731113504),(900,14832853192),(906,824258249356419210),(910,824257699399393415),(915,188030649032726),(933,7084369463005371957271),(935,13356577748428912345179),(945,71939720181063231424790694),(946,1121502421430042769),(993,136349642924089),(995,8855473083357954695207),(1003,9150553435097082110009),(1014,1058470171944280203),(1015,105563586494497),(1023,15705260107),(1024,1693419988130340967),(1027,120409073909917),(1035,11142297321521979711530),(1036,828762948495417479),(1038,68727597850680),(1041,11142315338119512449038),(1044,11437526296992653131814),(1046,869295894897623197),(1047,4237642543515028428393852329292736487647207468),(1050,11437765008663691845682),(1059,3416379),(1065,3481903),(1071,3449175),(1075,1040432131183337622),(1077,3416445),(1079,842269349062525062),(1081,16175055023),(1085,1646745),(1087,562985691509047338),(1089,12618090917005437362198),(1092,119854485659731),(1100,132505177284623),(1101,131945757794336),(1121,1918659564040838266886),(1122,32340684347767820887670790),(1123,138555109056627),(1130,138550948733084),(1132,13208332681418425950255),(1135,1071985919098437741),(1139,105565331071033),(1140,119857236893723),(1142,8191345281055680061587),(1150,3416427),(1151,68727597850716),(1152,116010826260627),(1155,1080943079768596527),(1156,563012083009323025),(1157,1711436585461702748),(1160,74962293218737005958660296),(1161,1761484),(1162,2040012),(1163,28455182449),(1166,8634112159971199967296),(1168,12322934004626560786446),(1169,1914056233065988110),(1171,111829881547431942942285874),(1172,563012083009585200),(1173,106115020226720),(1174,563012080190742560),(1176,16040878255),(1178,138555110105300),(1180,16174973137),(1183,131954280620064),(1186,122060556279968),(1187,15772475506),(1190,626472622171621152805172674760),(1197,999920077314203793),(1202,1441220604597829664),(1203,74961592134360418762358936),(1206,13356005721448725102666),(1210,1671321),(1213,62126769430560),(1214,515043509127709532471063355532),(1218,66528037625912),(1221,869295894494912657),(1222,12618608894186114179094),(1228,869291496448458889),(1229,68727262290027),(1231,76171514199768713148104873),(1238,1071953479747092526),(1239,8486331036855090659496),(1242,16175161566),(1251,15772475614),(1253,8781695141208057888968),(1256,11806479192864816627729),(1262,9298244509318174482601),(1265,139104597409992),(1266,8634076146022420430995),(1270,98416425255046),(1275,235851083202582),(1278,8634076146022420242579),(1279,132504104632497),(1281,9335137998015013798062),(1282,124259109585010),(1283,16175128798),(1284,1135039612953878729),(1285,9298023770806375309376),(1292,195164521971718),(1293,1085489570752209041),(1294,122059549286545),(1296,12885360672),(1303,1693422187489157176),(1306,136902151184556),(1317,9335151511563212128460),(1323,15503966383),(1324,16980476117),(1326,132503232192657),(1328,14832853207),(1332,1540414696841625607),(1335,106114214731921),(1337,139104395559032),(1338,15906463915),(1339,869297544769044625),(1344,198465338834984),(1346,9150638968851158327395),(1351,139104396075209),(1356,11806479223655571660841),(1358,1558374120105402394),(1359,13355960682153648021546),(1361,132505916858528),(1367,1071984270166999254),(1381,1067475172176052429),(1383,508942495779250208),(1385,4206335084795594637352),(1390,8892389112049942503569),(1392,13651153627726985224245),(1394,968374537145409671),(1395,139101174333608),(1396,16980123816),(1397,13208413748962376736809),(1400,139104396075212),(1401,1085498366040219821),(1404,9335151511563212128465),(1405,11806479223652350337056),(1412,132506050601113),(1416,3506368),(1419,101167351849095),(1426,1085496717980688557),(1432,13577366650331427610672),(1436,1747432393037717551),(1438,1819489987075645487),(1439,102816485294234),(1446,999920078253801619),(1452,12953387165),(1454,183632065593358),(1459,12953542824),(1462,11585037213481465929757),(1466,999919527893991578),(1470,1540278906014588953),(1472,3408064),(1476,8855274904080005603375),(1477,111829918476942290041921591),(1480,11437499272096421175334),(1481,777520040665255826518918438959),(1483,71032730830600308289519770),(1486,13208386729564038815782),(1496,9664061455),(1499,1504258906229702670),(1503,129207314784410),(1504,9298240007917839073450),(1507,15435751495),(1509,11142342363015744405542),(1510,824256600088977543),(1513,102816283992218),(1514,8781690634858845749382),(1516,1035945574924869696),(1519,8634076146023963771018),(1524,15772401839),(1527,136355549880488),(1528,28723617905),(1529,827018908129600988872463540271),(1534,16175194339),(1538,9298158932127147884700),(1539,1121502421899878560),(1545,96217066512527),(1549,14228791441),(1553,8228076619823022727334),(1554,132503232192687),(1559,13872496542763753201720),(1560,13577348635934797389872),(1569,13355929156955920621615),(1571,1761304),(1577,1135033558256771143),(1578,136899332292742),(1581,1121499123834757255),(1583,12953329680),(1584,106113677533265),(1586,9298276032309361516649),(1589,105563586428961),(1594,131951059410991),(1598,15503941807),(1600,120960977551514),(1602,968375087236792473),(1611,842273747646120104),(1620,10403111055),(1628,118209782145048),(1629,1826906),(1638,1040437628540108969),(1640,15503081578),(1644,71939609680763665520124038),(1645,11437499272096421175318),(1648,101716906573991),(1650,11142315338119512449041),(1651,139104932995265),(1654,16175194158),(1665,1080969473349263407),(1673,98967926202513),(1676,222109000056931),(1677,37783396502000237560561704),(1678,824257699600760999),(1686,122056328028305),(1687,1657386792259166225),(1697,1121528813266370720),(1703,891425031574052344718489354278),(1705,16711917787),(1707,1121518366965891229),(1708,61479310120983581885907971940762877992),(1711,950361788171845811),(1719,72845455256526777952116878),(1722,828762948696744074),(1726,7261399777570449922909246547361830),(1727,12282405030),(1735,1360122824748253201),(1736,130845172359183),(1738,13208332681419566800943),(1741,136905372786861),(1745,16980074664),(1765,100615582834826),(1766,12550733981),(1776,1824007880823758854),(1782,108203104088588605979025455),(1783,93698613726899766747914287),(1784,111834936590322284357967927),(1787,69823805015474982675021977),(1788,15975961310911032246286),(1791,11142887365099632590862),(1799,1080995317913796655),(1800,9335137998015349399721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18422281bd12f9 0x54425380bb00c3 0x14405481050fde 0x2e624d809f0172) (w 0x14410b80610259 0x86c3f78151028e 0x1274082809f094e 0x18605c80a90936)) (q (w 0x183c25b806902b9 0x2a61dd896c80d3 0x1dcc03481550ef5 0xf7c2e6812d1b36) (w 0x217c2118421068a 0xb422a84570ce2 0x127401f80010ef2 0x1a602880610062))) (q (q (w 0x32ea05cc20b0201 0x1de43b980bd0cae 0x2ee24e80610062 0x1a205cc0310171) (w 0x1a604f849b0176 0x86a04fc60f15e5 0x1d14030803100d2 0x1a6064854280c3)) (q (w 0x133a05dc20f0a15 0x12dc000806104e2 0xc307814f17aa 0x126c0ef8889093a) (w 0x41488776817b 0x2f43b882090d06 0x34659c85368193 0xfa426784bb0c8a)))) (q (q (q (w 0x11243bb877b118e 0x2b74355812d04c6 0x425380610192 0x2f43b884c90a32) (w 0x1dc449f81df0936 0x126c24e8147017a 0x231c1c28784817b 0x272c27682090e06)) (q (w 0x12743078a09015a 0x2b605e83730002 0x1e1c3bf83e90125 0x24e3bc86730ef6) (w 0x127405680c98efa 0x2b605e849b0002 0x232048c0910f01 0x12743078bd5029e))) (q (q (w 0x2b405e83730006 0x424e80bd0192 0x1a0c0d6408d8936 0x2b622d88470412) (w 0xca405ec44909cd 0x82434180610eee 0x8e4230408d811a 0x1ac0fb81d281cf)) (q (w 0x2f54097814f0ee2 0x40624e860f0006 0x43c08084e71039 0x12ec361863d01ce) (w 0x11243c282df096e 0x1c4c03080d30992 0x197c16586b70412 0x1274046877908aa))))) (q (q (q (q (w 0x1e1c24d877b0eee 0x12740a385190002 0x1124030408d8936 0x231c276838481cf) (w 0x1df40738aaf0f0a 0x1c0c04683730126 0x424e860f0412 0xc66c408d8936)) (q (w 0x4b2049c49d0c1e 0x129c030815b013e 0x182073c08d013f 0x1de2080c00104e2) (w 0x126c3bd849d0022 0x40404680310ee6 0x1ca402c877c8023 0x125c4c58df70ee2))) (q (q (w 0x12dc17d812d05ae 0xbe40738781099e 0xfa408080110eea 0x126c08f877b0ee6) (w 0x127404680310ef2 0x93414a401180c2 0x44030814f058a 0x30c12b8866811b)) (q (w 0x308c151855b0012 0x53c096820d00a6 0x2592029c0110c1e 0x30e3c3877709ce) (w 0xd7a073c4550d12 0x95c6ba41018676 0x206400886070012 0x8bc0b8412780c2)))) (q (q (q (w 0x1fc14f85948293 0x1fe1d9801101c2 0x1fc02982130251 0x126c0168093011a) (w 0x407340538022 0x66a029c05300ff 0x62422a809383d6 0x1e1c3ba8cd1089a)) (q (w 0x1dc43bb800104fa 0x112403f801100a6 0x286425f405380c2 0x49c38a8d1c81cf) (w 0x7a414f81f31846 0x49e030844d12ca 0x308c3028141036d 0x126c24e860f024e))) (q (q (w 0x1a243be8785094e 0xa7c22681e908aa 0x1ddc000878701c2 0x1e040a181b6824f) (w 0x49c3b8832b125a 0x2f1c3c3844d03d2 0x183c3bb87850efa 0x2c08a8779094e)) (q (w 0x126c24e805300c2 0xc4208ac0110002 0x126c008806104ba 0x19c4d641278002) (w 0x9c0bf818903d2 0x1dfc3ff887f089a 0x1dd43bb877d0f0e 0x4542618127045e)))))) (q (q (q (q (q (w 0x127402987790c1e 0x112403f849b0002 0x11f43c0405380c2 0x1dec008809f19a2) (w 0x1fe00087870936 0x129c30789ff0b21 0x4a622484aa822b 0x10d409c84ed022a)) (q (w 0x44c3b8807f0efa 0x1e1c2cf875b0616 0x1b243bd87750ee6 0xc422d845711fa) (w 0x18424e877900a6 0x14e000849b0022 0x373406a82cf0a05 0xc12a80ed17a6))) (q (q (w 0x126c016800100c2 0xb3c6ba40038022 0x21426181a31b9a 0x18424e80a504aa) (w 0x4b206ac49b0022 0x129c05d8247042a 0x18408f80e88177 0xe00180d481d3)) (q (w 0x1a8205dc3010175 0x44029800b0006 0x3540288dcc81ab 0x126c00880530016) (w 0x19442248bee80a3 0xb43a784b71bee 0x27c074877b0c1e 0x14c030811f05f2)))) (q (q (q (w 0x144018845b11fa 0x356008849b0002 0x3543be81390251 0x1dc422b809f0d92) (w 0xc4074877305f2 0x18424e805300a2 0x183c2a5891080a3 0x1842238975094e)) (q (w 0x18e20c806280a7 0x126c0088127049a 0x15f403140d58002 0x18e000849b0022) (w 0x3094133808d09cd 0x422a868903d2 0x53c2738586811b 0x2342c883b509da))) (q (q (w 0x126c01687850c1e 0x3462046c4a70022 0x1dc410185a91bc2 0x1dec3bc8a69011a) (w 0x1ab434f8b8111fa 0x13243ba849d0596 0x4401687ff19a2 0xd8c2e5408d8936)) (q (w 0x1d3c3588a991336 0xb4668808d0f02 0x23f43c2877b0992 0x4422a86891702) (w 0x43c387750936 0x14e029808d8eee 0x7a401a8d6f0abd 0x19c04082670e52))))) (q (q (q (q (w 0x3542e8802709ce 0x14c261877f0ffe 0x41425380610c1e 0x1dec00580510ef2) (w 0x4424e84550d12 0x2343be849b0002 0x47425b801e806b 0x1df401a8781003f)) (q (w 0x1ab43c28779011a 0x1b2410487030596 0xd6008849d08ae 0x14ec2c584ed0b0d) (w 0x33443ff874f0a3e 0x44253860f005a 0x14e24d80010ef6 0x4746ca80bb0ee1))) (q (q (w 0x139c25b80530efa 0xd400180630ee6 0x2e0422b88fd0d92 0x2c24e87790f0a) (w 0xe03084490022 0x1fc23e84bf01b9 0x27c3b886450f02 0x44418581130c72)) (q (w 0x1e143ba859f0eb6 0x23f4364877b0f0e 0x184069845b08ae 0xc84000849b0022) (w 0x127402887790006 0x37dc5f786508017 0x183c016874f096e 0xbe404f80e90022)))) (q (q (q (w 0x1dec08280610016 0x126c000845b11fa 0x602880030062 0x43be81390955) (w 0x1dc404f84570d92 0x1dcc00580e905f2 0x112424e80030062 0xaf40b4400180c2)) (q (w 0x2e0008a068007 0x21ca008c00117d1 0xd63b8802d8002 0x1132028c0011369) (w 0x271a029c4550126 0x35fc68940618002 0x18e0a7856d03ca 0x1842033c0110ee1))) (q (q (w 0x1a43b8407f8002 0x2360c282e680d3 0x1dc4049c00114ad 0x148425b8178813f) (w 0x6142fd85410b6e 0x3dc57c81f48177 0x356000847f0836 0x240406ec29f1309)) (q (w 0x4065835b080e 0x3a612081328197 0x3b60c285410a41 0x23fa07bc0011435) (w 0xb0c4b3411188da 0xabc05081171836 0x292a089c001091e 0x37401441158746))))))) (q (q (q (q (q (q (w 0x76a014c0010662 0xee206ec2b50b8a 0x12d41e289850646 0x42778105091e) (w 0x49e48e830e822f 0x16dc06f861905d1 0x13c19c8465045e 0x2b43f241298002)) (q (w 0x292c56586088267 0x16842d285b707be 0x50e08f83868283 0x2a8a058c0b10ee1) (w 0xd142d541558232 0xdf20acc12f09da 0xf720aec0011aa6 0x5a600084b5128a))) (q (q (w 0x18a43d288830f45 0x4fe000813e82e3 0x12e409c81b111b1 0x115c364877d0c3a) (w 0x6160c4845b11fa 0x20bc411807d0365 0x66e7088ae880fb 0x14020d6c0b909ed)) (q (w 0x33407380c103ce 0x4e41a48d950166 0x1b2422a86710a32 0x18bc5be40b388ae) (w 0xac3a241b183ae 0x170c2ab8ae68057 0x5020d9c0310efa 0x357c2dd41418002)))) (q (q (q (w 0x178c5c841b589b6 0x8643b1812f173a 0x19cc11e87710b42 0x19c43be8775030a) (w 0x115c37a86c908aa 0x33b40388a730bee 0x425a41858b1a 0x76e000846a836f)) (q (w 0x28720efc00112b5 0x424141e58002 0x7d600088ec83e7 0x2d32075c00101d5) (w 0x45ba41fd8002 0x8360008b968417 0x3012107c00106b5 0x45ef42118002))) (q (q (w 0x8560008d568427 0x162210bc0011a59 0x4203421b8002 0x89e00085ae843f) (w 0x2c2211bc00113f9 0x44f242398002 0x91600085fc8483 0xdf2123c0010809)) (q (w 0x46a142498002 0x1e60008078849b 0xe62112c0010449 0x418242578002) (w 0x96e000825a84c3 0x55a000c0010685 0x159c10c803111aa 0x9ae0bf81890ee2))))) (q (q (q (q (w 0x35c0e28107056d 0x35e0188373047a 0x16e45c880890711 0xac44c24089847a) (w 0x7743b841078e8a 0x41c15787290b06 0x41a0e2c77d09de 0x1df43c281c5023e)) (q (w 0x2ec42aa41078f02 0x15c03381c598ea 0x8f40a041dd8efa 0x11fc18681b50ce6) (w 0xb720a0c7750062 0x5043bd83cb0ba2 0x1df43bf80570e52 0x115c37a84c30f02))) (q (q (w 0x776083814183ba 0x1c0c3c288c71001 0x9b63c0877d0412 0x17742b58d911241) (w 0x10d40c387710e52 0xc43bc85c30956 0x1e043be878509de 0x1a74316826d0a7e)) (q (w 0x1e043c389170d96 0xac4623877884db 0x1dd446381b91716 0x1bd410487030f0a) (w 0x2840e241b988ae 0x442cf87710eb6 0x184c0bf856084e3 0x12dc3b880b90032)))) (q (q (q (w 0x47421a811f025e 0x9c43bc85c30956 0x1b2c136877b0372 0x1e1c3c2891709de) (w 0xc43ba87810efa 0x19cc6f8401983ba 0x170a08ec7750efa 0x1ca4024816d088e)) (q (w 0xf1463083cb036e 0x1e143bf84ef0632 0x6e601887810efa 0x167a00cc1dd0032) (w 0x2c20d3c77b034e 0x1df40ae80b1838a 0x2e451a882c84db 0x1d6c12381c50ee2))) (q (q (w 0x1dec3c3877d08ce 0x2cc3b840b984da 0x2e413880110ef2 0x1adc3ba826d0ef6) (w 0x1154318878717e2 0x1e043be82090e26 0x2e60d3875a8023 0x4408c81210162)) (q (w 0x463ba877d0f0e 0x2c63978b890909 0xebc096821d06e1 0x144c60d849105aa) (w 0x9243b28211082e 0xba0d3c449048e 0xe4421c840f007e 0x2d640b4899b0eb6)))))) (q (q (q (q (q (w 0xcdc603846d053e 0x24240f482011216 0x1d143c080310e52 0x5742368652805f) (w 0x112401782470492 0x11a2017c7870efe 0x25b42d280df06ea 0x1bd4339823d0afe)) (q (w 0x1dfc22d88fd08ae 0x1de41ef82c88403 0x11b410082350252 0x1d6c17583a70ef6) (w 0x1dfc358802f0232 0x1dd43c0877d0f0e 0x1ab431b84c30062 0x115431882cb0d6e))) (q (q (w 0x4600882090e26 0x6ca00cc1dd0032 0x6143ba402f882a 0x52441a41298efe) (w 0x1ffc474802d08b2 0xac409482350ef6 0x47c08c87450b86 0x115435b8671005e)) (q (w 0x1dd43be87850596 0x144261803100e2 0x2a8c2e1402f8032 0x24ac1eb81ad0092) (w 0x158c018821904ae 0x2a8c3bc41298efa 0xf141eb8bb70092 0x2ec42aa81e904ae)))) (q (q (q (w 0x158c09f81290ee2 0x4a6165869f0efa 0x22401d859f0ef5 0x1d142e1875b0562) (w 0x1bd4094811f0232 0x82422b86710e06 0x1df43c3878508aa 0xbc00c80310eea)) (q (w 0x50c11a85c28077 0x17c0aa41298062 0xbac3ad82390b86 0x1bd408e81290ef6) (w 0x115c35b86310e26 0x1dfc16584550412 0xc43ba877d0f0e 0xbc00c803b0986))) (q (q (w 0xe4c1088048805f 0xb9a01dc261049a 0x18c43bf823d04d6 0x1dc2024c77508aa) (w 0xb45e3850103ce 0x12411a8779007e 0x1b243ad82eb0ef6 0x1adc33886310e26)) (q (w 0x82422b811f0232 0x1dfc01d82cb08aa 0xc43ba877d0f0e 0xb602884c319ce) (w 0x128a00cc019005e 0x9cc0b6836b0a0a 0x179c266402f928e 0x251c2b48785005e))))) (q (q (q (q (w 0x61c0888168805f 0x244c3bc83fb0e8a 0x8f42d183df019e 0x1dea024c775128e) (w 0x1e1c4638049002a 0x251c3c28775005e 0xfec3478778805f 0x1d143ba8947047a)) (q (w 0xbe3c2802f023e 0x2ec46ff40498032 0x171c02fc77118ea 0x33e06a847f18fa) (w 0x4460778c7d0ee1 0x96421082510bfd 0x1de401f874507f6 0x444394816d030e))) (q (q (w 0x1e043ba80cf0f0e 0xb2c356877f0f0a 0x33e01884550cbe 0xc4c04988e901c5) (w 0x24e3ba877f019e 0x1d6c0bf8ccd16b1 0x11f417585cb0ee2 0x1dec04987870d62)) (q (w 0x1dfc3c08775019e 0x115431882cb0d6e 0x116c47e82090e26 0x197c63e805e8127) (w 0x33e049812108aa 0xbac3c3866d00bd 0x4843ad80cf0ef6 0x18c438980930232)))) (q (q (q (w 0x115410486b70cbe 0x1dd4024877f0596 0x65c3b840498032 0x33e0cf87708127) (w 0x1dc2071c14d0ee1 0x6743b8411983c2 0x4a60a78770823f 0x1dc203dc1c700f5)) (q (w 0x2f343b8413f9262 0x53657287708293 0xafa0a7c1c7135d 0x71c5014155838e) (w 0x65e3f68770830b 0x1dc20cec6bd0ee1 0x71c120415782ae 0x6b626f8770833f))) (q (q (w 0x1dc2039c0730ee1 0x71c30041b39826 0x7860e383e483bb 0x1832100c2290ee1) (w 0x21bc3b84219838e 0x2ae0558770843b 0x1dc2114c66d0ee1 0x5c3b840ff81fe)) (q (w 0x32e0658770802f 0x1dc2031c0630ee1 0x71c02f423588f6 0x71e06c877880bf) (w 0x206041808103a5 0x14d2041c58d0efd 0x2ee41780bb045e 0xba083c051020d)))))))) (q (q (q (q (q (q (q (w 0x1d12083c1070336 0x543bd8143062e 0x1e1c00c8947005e 0x563ba8785020e) (w 0x5467380610281 0x1840168010805f 0x12200ac02f002a 0x17a00cc0190016)) (q (w 0x504114801508ee 0x1ca2017c01900ae 0x2d62024c15d0222 0x91c39480ef046a) (w 0x1dec3ff84790eb6 0x1ac43c0877f0092 0x3bc04f40498f0e 0x1e043c3804918be))) (q (q (w 0x4400a87750efe 0x4b2008c019005e 0xbe27f8d9b05aa 0x115433880d70ee9) (w 0xb467389dd005e 0x1dcc00c80150022 0x7bc0e740118062 0x11540bd865f0302)) (q (w 0x4c200ac13909de 0x443504019819a 0xf444a6402d84fa 0x15245478af114b2) (w 0xbe3be89850f02 0x7541ed82390219 0x19c40f4808904ae 0x115417686f30e06)))) (q (q (q (w 0x1260828b810412 0xbc3c380230f02 0x9f427387770efa 0x443ba802d0da6) (w 0x75411c8780805f 0xa245c8803f002a 0x4e413e84550ce2 0x139c017802d01b2)) (q (w 0x146413e87750efa 0x5d414240158022 0x1c0c6178b91005f 0x12dc22a86710412) (w 0x1b24277813909a6 0x16e42ba405788ae 0x543c240898f5a 0x35e6f7877c802b))) (q (q (w 0x2e42077c0110eed 0x1fba00cc7c70032 0x41e48a815103ca 0x4449f410d8892) (w 0x1cc20a0c0670223 0x1de402c874b055e 0x1edc09c828b0872 0x1154338827d0f66)) (q (w 0x110460d4143847a 0x19c3d282db0162 0x2c60a08105002a 0x334145800d0c3d) (w 0x356431281390aaa 0xa8401082e70302 0x71c0fc82ad054e 0x2c40a18019047a))))) (q (q (q (q (w 0x9f40088141038e 0x1a0c2fb85e10a32 0x115431886710412 0x5403384570dea) (w 0xdfc1aa8914801b 0x1e1a006c015001a 0x3428c80ef015a 0x24b43c340158eea)) (q (w 0x3407780198f02 0x5fc5e04015802a 0x1e1c369877710fe 0x340088775047a) (w 0x4c407740ad877a 0x1dd406b8139019a 0x19c400a81c70efa 0x5605684550c62))) (q (q (w 0x304056c0210c3d 0x61c3a240b1819a 0x443bb86150c0a 0x1d1206bc2090d06) (w 0x2e430a8605042e 0x1dd406b87770f0e 0x3400882090d06 0x6600c8776801b)) (q (w 0x543be80b30ee9 0x36033800d038e 0x3200acd950f49 0x8e43a2400d80a2) (w 0x36030800c8167 0x19c43188b930d15 0x4dc14540b98d12 0x19c401740c18182)))) (q (q (q (w 0xf02017c4550886 0x21a098c1d302b2 0x10e422b86f5047a 0x3406b8775005a) (w 0x1ec41f787b4810f 0x35e3d987bd0f6e 0xd2449382830c35 0x1e943d387a302e2)) (q (w 0x8ec0e34137801a 0x8f400684570dea 0x115c37a80d5026e 0x21c0e38105001a) (w 0x1eac286808881ab 0x91c0f640898022 0x2240a5872f0892 0x1e7c3d487ad0a7a))) (q (q (w 0x1b9c13e80110f4e 0x21c00682090e06 0x1bd408e408981aa 0x13c4205413788ae) (w 0x15fc4858379027a 0x1d44b6835309a2 0x12e42d28787178e 0x23f436482090e26)) (q (w 0x1bd411e81c708b6 0x1dfc3be878108ae 0x1f740d287408283 0x3540a080888287) (w 0x18aa043c00d010e 0x2264628643047e 0x702043c09f010d 0x7e402340d58022)))))) (q (q (q (q (q (w 0x5064bd80ee808f 0x20a025c2470095 0x20e0438775001a 0x9f426d826f0369) (w 0x27c26140878106 0x3ac3ff414b810e 0x5660fd8ce481d7 0x154462185730709)) (q (w 0xd5c13f84b70b6e 0x824381864d009e 0x8bc0c4845b11fa 0x5d6006814a82e3) (w 0x52e006814b0059 0x1e1c3c085ef0efd 0xb40c0c5e102f7 0x3404180ef0296))) (q (q (w 0xb413e80d4805b 0x1de414f802a81ab 0x136421c84490a1e 0x20c20480870986) (w 0x4400c80d5001a 0x5643984019805a 0x1f2016c2af0057 0x340c39881911862)) (q (w 0x2ea03ec53d0312 0x1ec40c3822b00ae 0x278a02bc07d08fa 0x6dc0b485b70752) (w 0x123c08984430586 0x4140ea84e70f0a 0x34041841d0032 0x1f6008817504fa)))) (q (q (q (w 0xe5434984f90b0d 0x266c102840f1a36 0x37448584c903fe 0x1e1c01182671532) (w 0x1e143bb87810efe 0x21ac47e827d09ce 0x1c0c34180111702 0xf4a011c00d0412)) (q (w 0x40413482310c9e 0x1e1c3bf853d1336 0x8c2f087810eee 0x1dd4041827d0022) (w 0x3403e801901b2 0xf4c393817080fb 0x1eec016822b0e96 0x1ed43db877504fa))) (q (q (w 0x115432f8b110d5a 0x1f400c81c70022 0xaa016c083001a 0x107401682db1836) (w 0x1edc08287750106 0x4422a865f0f6a 0xae006807d0032 0x117413e80570f75)) (q (w 0x197c10487130dce 0x116c47e87b708aa 0x80c07e8492805b 0x12c00887bd0ec2) (w 0x1b9c01587bd005a 0x443db87b50412 0x1f400c87750106 0x44c0ea402b801a))))) (q (q (q (q (w 0x44041805f083a 0x3400c84550cbe 0x14ec4f1402d80fa 0xb6c1e2801b088a) (w 0x414041802d06fe 0x6410486e70056 0x4243b5402d80fa 0x12e15781130ea6)) (q (w 0x15e681832d0375 0x15c60d82db0095 0x34008841d005a 0x6408287750106) (w 0x8c016c02b00fa 0x1e1c081877e8047 0x34016877503f2 0x1f3a025c02b00fa))) (q (q (w 0x4245b68753030e 0x40c48382470ed6 0x8c02587eb0fbe 0xac01684550c62) (w 0x343ba801900fa 0x3da011c0350033 0x363c394875b091e 0x41420d877b013a)) (q (w 0x1154341865f0652 0x139c3bf81890412 0x44006827d0eea 0x8e01180ef0032) (w 0x13f200ac1610029 0x7ac40b402b9502 0x1c42ec402d8306 0x12e4046840c8097)))) (q (q (q (w 0x8f436484550c62 0x6202bc4570dea 0x2b2011c0230096 0x2c43bc404b819a) (w 0xa2c3a880af087e 0x19c432f81390b1a 0xaa411e84550c62 0x1eec50585da80fb)) (q (w 0x3401181368107 0x15e02b87dc810f 0x7a40bf899f02ad 0x15e02b844d10fe) (w 0x4d404a80751185 0x3b45c88cdb027a 0x8c00887b50f7a 0x264311408d801a))) (q (q (w 0x8f413e832f0042 0x1b3c6a7813d0022 0x23407c81250c6a 0x1ef42e080ed0b4a) (w 0x1ed42ed87b3123a 0x115431886710ae2 0x178422d88fd0d92 0x1dd422b86f5047a)) (q (w 0x3400c8023010e 0x15c07040218022 0x1dd411e80210266 0x642b8827d19da) (w 0x21c2f0800d0046 0xa841538d7c8043 0x1e9409c802d01c2 0x443d3879f02c2))))))) (q (q (q (q (q (q (w 0x115432f80190ae2 0xb600684570d92 0x15e11e85350f69 0x1f943ea807d0171) (w 0x8401680570b1a 0x4422a80870bc2 0x472016c00d0046 0x6401d800d0046)) (q (w 0x41401184570dea 0x1b2400a40218042 0x71c010800d08ae 0x12c0574015805a) (w 0x1f943ea80b90272 0x8f402b80c10b1a 0x8401681c7002a 0x115432f86710c62))) (q (q (w 0x3600680230022 0x199430a84490e89 0x1243be401581de 0x4427387850f0e) (w 0x64676802304fa 0x98400a877501de 0x414006801103aa 0x95a010c019002a)) (q (w 0x8e67683db03a2 0x1e143be81d70165 0x71c22a86710032 0x4400a81d50042) (w 0x440ea8261001a 0x54082800d0032 0x5611c8c6a801b 0x3600c800b0019)))) (q (q (q (w 0x31ac32081170bbd 0x663c084ef0eee 0x1e1a010c37300d1 0x343b9402d82ee) (w 0x14c42a981fc8077 0x464013809306ea 0x4bc36981e91b22 0x1de4255849f0a6e)) (q (w 0x5c0cb80090a2e 0x443be8777077a 0x5e01d845d0d96 0x1de409785170979) (w 0x5c3bf864b06b2 0x1e043be878509de 0x9e01d845d0d96 0xec01380cb028d))) (q (q (w 0x9e3c0877d0f0a 0x192c3bc83a11971 0x1ddc3c280170efe 0x1b2c008877d0f02) (w 0x5e013803b08ba 0x32e400180a10eb5 0x9c05a80170072 0x1b9c3568d2f0e52)) (q (w 0x82416584ef0d06 0x1df43c287770f02 0xe21c803b0022 0x13200bc1a10535) (w 0xd4c0978017016a 0xec033877f0692 0x1df4001877901de 0xa4063803c8007))))) (q (q (q (q (w 0x7c3bc40178f0a 0x1b2c38186ad002e 0x1ddc22e82090596 0xc01d80110f0a) (w 0x5ec23f810a802f 0x3bc2f0803b048e 0x4422a86890c0a 0x5c03f8067027e)) (q (w 0x38c14a40178006 0x1e0400b877c803f 0x1e143e18984802f 0x1ca4014c225004f) (w 0x1174277862d1a5e 0x443c287770f02 0xee20e85b48073 0x10e401d818101dd))) (q (q (w 0x5c01c80670986 0x27c088877d0006 0x1dda001c7810282 0x5e008877d0052) (w 0x82400b86e7011d 0x443c2877d09de 0x3aa014c061002f 0x242c25b851f08da)) (q (w 0x1e1c17281b30d62 0x754114820100c6 0x1dcc02e81290042 0x117436c877f001a) (w 0x44001845b10d6 0x1ddc3e183268043 0xe600882090d06 0x1e1c13386b10c05)))) (q (q (q (w 0x840fc8039055e 0x824316886b0d06 0x1e14014845d08b6 0x8600b80110eee) (w 0x1174429805f013d 0x1e0400b80210052 0x314071829a802f 0xa612381c28043)) (q (w 0x5c008844902a1 0x5c00880290006 0x5e00580038006 0xa014c03d0eed) (w 0x8943944039806a 0x1ddc29b81f70077 0x1ddc07087c30022 0x5201ec0110072))) (q (q (w 0xf40088003044a 0x16dc5fe84868093 0x51c3c3844302ee 0xf6c2408489091e) (w 0x5443f787c301ee 0x1ddc3c280030092 0x12e008803d01b2 0x3dc1ed848f0059)) (q (w 0x159402481510fde 0x443bb803d0096 0x994371402d8006 0x3e429283790a6a) (w 0x19cc30e818901c2 0x17640c281ab0efe 0x1dd400185710bee 0x2e0447e877d0eee)))))) (q (q (q (q (q (w 0xef422e86cb0022 0x12621c802c807b 0x14d41a9807501d1 0x158c10d89148097) (w 0x1dfc339804a809b 0x119c159877b009a 0x91c112875b0e8a 0x11344e881eb0e52)) (q (w 0xc1de803d0f0e 0x2f1c3be87770eea 0x82438986830ef2 0x23f435984550c62) (w 0xb400880491702 0x4ec2ec403d8072 0xacc56984d68097 0x7ac0f881890392))) (q (q (w 0x89422680530e8a 0xf402583250f0e 0x117434186cb0072 0x1243bc8bc70412) (w 0x443ba87770efa 0x5c0168003001a 0xb4008810c8007 0x314c1a940038006)) (q (w 0xa006c7dd0fca 0xbfc001401185c6 0xb61848002802f 0x1e1a01cc2fd0005) (w 0xbe4001403d8962 0x12e18180028093 0xa026c1990005 0x33c00140538346)))) (q (q (q (w 0x1761b6800280af 0xa02fc0f50005 0x3c4001406381e6 0x1d6178800280d3) (w 0x90a03ec2f70005 0x95400140878022 0x23e0ca8002811b 0xa049c11f0005)) (q (w 0x94c001409585f6 0x27617780028133 0xa050c3070005 0xf3c00140ad85e6) (w 0x2c61fb8002815f 0xa059c1f50005 0x4414040b9898a 0x30664b80028177))) (q (q (w 0x63a062c4f50005 0x140c00140cb8022 0x33e5b38002819b 0xa06acdcd0005) (w 0x55400140dd94ee 0x3ae2cb800281d3 0xa076c5ad0005 0x67c00140ef846e)) (q (w 0x3ce127800281e3 0xa07ac1ad0005 0x174c00140f79b46 0x3f662d800281f3) (w 0xa080c1230005 0x2c9400141038bca 0x42e2fc80028213 0xa039c0730005))))) (q (q (q (q (w 0x774001410d900e 0x29605280028223 0xa089cb3f0005 0x784001411789c6) (w 0x47610e80028233 0xa008c0110325 0xfc400140ab8156 0x48e0958002823f)) (q (w 0xa042c0850005 0xe3c027400384b6 0x402027c11d00ba 0x92a02ec2d1045a) (w 0x47409682c7012e 0x25e02e808f0246 0x6fa091c54f0201 0x240de80e30216))) (q (q (w 0x49654287da8217 0x4942dc86330fb9 0x1df454f877a824b 0x1bdc3bb41298efe) (w 0xff4109412b8ee6 0x320202bc057023a 0x2099c47f02de 0x24c027400194c2)) (q (w 0x4d649a8178809f 0xd430481151901 0xf43bf411588fe 0x4a201ec7810efa) (w 0x6e209bc45d0db2 0x4ac3c2413b802e 0x4f604e81348257 0x1a8209fc0170d41)))) (q (q (q (w 0xd4033813f0372 0x1e5c32a879c8283 0x2ac09d41478f36 0x540a840ab820a) (w 0x49a00ac1050046 0x1a40d4402397b2 0x1e140398018824f 0x82437380198efa)) (q (w 0x19c0a080ab002a 0x1ce21c80c8802b 0x5421c84490289 0x1fbc0ef8498802b) (w 0x111422489150e12 0x1262055c105021a 0x1d1209dc15d0892 0x38414f82bd190a))) (q (q (w 0x153a0a0c03102fa 0x4942d14145851a 0x5341ef822f0b4a 0x24c02b81330426) (w 0x422b86f50866 0xaf46234057802a 0x8bc08a808301c2 0x1e14089807d06ba)) (q (w 0x364000843300ae 0x112a000c0150062 0xcf404e804f0292 0x29d41c68411094a) (w 0x130c00a847f1902 0x15e04982130002 0xb043a083d90e71 0xd02041c0d3030e))))))))) (q (q (q (q (q (q (q (w 0x11b42b7800d1216 0x20c225833d03e6 0x4bc116812d04c6 0x58c0ff82070526) (w 0x9f40708537053e 0x410487130f02 0xfe4077811f011e 0x5f40498213023a)) (q (w 0x13c02b80150062 0x4340d4400d8986 0xc4006804f820a 0x3aa006c067002a) (w 0x15c0068005044e 0x426180150126 0x199c08a400180ce 0xf643a8400d8666))) (q (q (w 0x7fc10380830eb2 0x14dc15d82bd056a 0x340be804f01c2 0x4076878500fa) (w 0x1e04033803104fa 0x148c0704001802a 0x67409b80a4801b 0x274025812d045a)) (q (w 0x403380150986 0x13e049808f02fe 0x13c0bf80670079 0x234502813c80af) (w 0x19c261801500ae 0x38c004404f809e 0xc4063802880af 0x5cc0df402981b2)))) (q (q (q (w 0x8b4014821f07fe 0x7fc06581288053 0x1b640708537056a 0xc400c408388ba) (w 0x27b2047c01500ce 0x20c14d8b170082 0x14dc14f81e9037e 0xa42ea808f01c2)) (q (w 0x264060815f045a 0xc4050807d045e 0x1b9c3c280010f02 0x3b422b86f50412) (w 0xa60338015009e 0x1d1401080c7043d 0x264070829f057a 0x35c3c280d90282))) (q (q (w 0xc4076845d0db2 0x13c07680290192 0x600a80670002 0x6fa010c0970029) (w 0x9141138055028a 0x30405081bd0872 0x3b402e807d0132 0x284060807c8053)) (q (w 0x84076802900e6 0x19c00a800100ba 0x8c3dd4001806a 0xa60a680088047) (w 0xca414f801f0011 0x1a2401880290046 0x5422e86cb08aa 0x402f806300ce))))) (q (q (q (q (w 0xc40068776803f 0x12c096822d011e 0x410486e700ea 0x7a006c0150142) (w 0x540008031024e 0xca43eb80c8803f 0x7c06b84550d12 0x19c22e86d9001a)) (q (w 0xc400c80150062 0x19c00a82090dce 0x7e46385e88033 0x540188019045e) (w 0x4d200cc00d00ce 0x3400c808d140a 0xd403384c3002a 0x3da00cc021001b))) (q (q (w 0x6f40df402180ba 0x35fc14e831f1952 0x1a4031805f00ae 0x8400080730062) (w 0x19c00a800d0032 0x3d421c80a48043 0x2142cc831f0216 0xc401080b909b6)) (q (w 0x3400080670986 0x632010c019002a 0x17c055811f01fe 0xa7c00080190062) (w 0x3040508123051a 0x54006808d00ba 0x30405080730042 0x1740338021011a)))) (q (q (q (w 0x27c01a8015001a 0x1d6c2398a9c8003 0x72006c7870ef6 0x5622e88531762) (w 0x6609089990755 0x765df89130489 0xb2c3bc803f0a4d 0x4841d5801d02e6)) (q (w 0x14c00480390066 0x5453782230a5e 0x134096800102fe 0x1ec00c401d80fe) (w 0x88c00e80050072 0x14c026812d002a 0x1fc707817f0002 0x4843b240158002))) (q (q (w 0x82c1b5808a8033 0x263410680650242 0x2541de82cb0d5a 0x29bc111803f0072) (w 0x1de4000800700f6 0x1403e80a3041e 0x23fc0a140078206 0x1e040598bf308da)) (q (w 0x1a7c37a81d91762 0x1de400382cb08ae 0x8bc12f80a3041e 0x40c03e812d000a) (w 0x5400b8001012a 0xf640b587cc800f 0x1f946328dec803b 0x16143c2801d0fba)))))) (q (q (q (q (q (w 0x1f4078822f028e 0x1b2c00b80390206 0x1c22b86f508ba 0x82a003c0150002) (w 0x2cc26385f50a22 0x1ab430b86a4803b 0x2ec400e82cb0d3e 0xb6410787790032)) (q (w 0x4b4002825f0146 0x1c04a810300fa 0x1ddc002c001002a 0x42003c00112f6) (w 0x1e02008c1af0c8e 0xa841424007800e 0x20401d40158466 0x10c3a280110036))) (q (q (w 0x2f2c0e982a9054e 0x4e415681f9002a 0x1dcc28c877d0eee 0x82437386830f02) (w 0x115c335845d10a6 0x2f1c1a940118002 0x443be877f0272 0x1c3b981c70002)) (q (w 0x1e0288005800a 0x17843b9807114e5 0xa12008c005027e 0x230a00cc233054a) (w 0x17240078541008a 0x231200dc59d0a66 0x6411f801b069a 0x4e457588d90b42)))) (q (q (q (w 0x1e143bf87870ce6 0x1174365877d118e 0x422b86f50cd6 0x1e00880070ee6) (w 0x182c29c83c516b9 0x15542ce81e902fe 0x182a00cc77d0ac6 0x2ec452e801b9132)) (q (w 0x1c165869f0032 0x7600083bd000a 0x16740b281830055 0x22642c940218aaa) (w 0x29741dd851f0a76 0xd8457080211762 0x19cc6f688d909da 0x1bd43be877f0f0e))) (q (q (w 0x117422b86cb0db2 0x442b88001003a 0x1dcc00280070bc2 0x4614f8a2e800f) (w 0x1df4028855d0efd 0x400381c70ee6 0x1e0248005800a 0x117200ec17f0225)) (q (w 0x7420940239246 0x1de2014c001003b 0xa2c05f80b7006e 0x5fc2ce806d047e) (w 0x98c0148b390226 0x115c3358139000a 0x1c3bb80010efa 0x82434180070186))))) (q (q (q (q (w 0x1e3b980050096 0xa62d882a9006d 0x1dcc000801d0ef9 0x89401f401d800a) (w 0x115c394866b0512 0x1ddc09c81f70646 0x1400080490efa 0x74003877301b2)) (q (w 0x1dcc00d8018800b 0x237c1d6400793fe 0x1e1c00388c7015a 0xb2c104869f0e26) (w 0x1242b180050002 0x1d942554005877a 0x4b40e2812102da 0x4e422e86cb012a))) (q (q (w 0x14024877d0ee6 0x79c21240058002 0x1a0c0028090800f 0x1600080510412) (w 0x100c5394019802e 0x1a0c4bd87810212 0x400c87770412 0x163b98005077a)) (q (w 0x168400cc23f1189 0x167401085b915d6 0xd8422b86f515c2 0x1b2c6f6813906a6) (w 0x64145401b88ba 0xd4c3bc803f069e 0x7a408d816d0272 0x19ac22a85551bf2)))) (q (q (q (w 0xf409c86210f0a 0x1bd43c3867315c2 0x37b43c084f308ae 0x1422e86cb0efe) (w 0x2ec200cc0010efa 0xd342b8801b02da 0x76000813906a6 0x743c080a90031)) (q (w 0x117436c8bc70ef2 0x1dfc1a987870ce6 0x43be8139000a 0x239c00982888033) (w 0x2b8433580210036 0xd4c1b084570dea 0x11743658ded0272 0x72c014812a8037))) (q (q (w 0x2f1c1dd87790a4a 0x19cc36c85710036 0x1dfc1a9845d0f0e 0x6e3bb877d0272) (w 0x7e44b683bb0aa9 0x643bb801b0f02 0x19cc3c3813906a6 0x117436c877d0efe)) (q (w 0xd4a00cc001000a 0x59c044401b804a 0x3c0e586f70b62 0x115c3648ded0dea) (w 0x4e400a801b0306 0x188a007c4550ce2 0x20a4144823f0026 0x7e459e80210556))))))) (q (q (q (q (q (q (w 0x197c00a800f03a6 0x6c0c584550ce2 0x115c3648ded06c2 0x1dda007c13906a6) (w 0x19cc0078013802e 0x642fb877d0efe 0x163b980050002 0x82400980470001)) (q (w 0x2c002400f8f02 0x184002400f801e 0x48400880dc8027 0x1e443d852c8023) (w 0x6604a812c802b 0x1e043948c751211 0x3c28480ce8037 0x443c2401d800a))) (q (q (w 0x25ec3bb801b003a 0x410487030f02 0x3c3c380130efe 0x2002c0050016) (w 0xc43bb800f92f6 0x862009c781000a 0x404123812f1762 0x4a00ec0310002)) (q (w 0x14400940218016 0xa605085d8804b 0x84c0ed805b00f9 0x1dec22780e48057) (w 0xf7c3bf80df0056 0x259414f814e8067 0xac02f800901fa 0x26018877701e2)))) (q (q (q (w 0xcc00482470019 0x17a4267822f07be 0x115434482cb0d6e 0x1e1c29b81f70e52) (w 0x843be86730052 0x1ddc000801300a2 0x402006c0050062 0x1b3c6a7812f0342)) (q (w 0x1b242f085c10c6a 0x14dc0f881eb08ae 0x72c00481288057 0x133c006822f07be) (w 0x1e1c29b802b0bd2 0x116c34488fd0052 0x15c4028867308aa 0x1401887770026))) (q (q (w 0x26010877d0002 0x1ca415783a10e89 0x1e14018877703ee 0x14dc00080050012) (w 0x1e1c00280310eee 0x21c33180d0801b 0x2bec00f84cf0136 0x1a2400685f70b72)) (q (w 0x1e1401284550ce6 0x1ddc010877d0012 0x14018827d0002 0x741698150800b) (w 0x260188781048e 0x3640e802d0f0d 0x4e3f7822518d5 0x2ec42ee83c50261))))) (q (q (q (q (w 0x4140098247042a 0xb2c34f877703f2 0x82437384550cbe 0x7600280010f02) (w 0x231c1d8847503c5 0x31ac3ad82af0f0e 0x1a243bb81f90fde 0x82438986e708aa)) (q (w 0x7e3c280050002 0x863c287c3145d 0x18ec32483c71661 0x2ec21040258c7e) (w 0x941f1881d0b46 0xb2c35686390cc6 0x34ba012c2090dce 0x43c03583cb0262))) (q (q (w 0x231c01080d3004a 0x7c07d802d0f0e 0x7e400e8785039a 0x197c165869f0eee) (w 0x82438186e708aa 0x140e380010f02 0x240e28772803b 0x260008013048e)) (q (w 0x1e1c4638025021d 0x160c00f82af01f6 0x13bc0e680d30bba 0x7e40048785004e) (w 0x1b9c22a865f0eee 0x71c00087810412 0x2600e877d000a 0x8e43c287c30019)))) (q (q (q (w 0x1ddc004801304c2 0x922004c005020a 0x4ec24c82110a5a 0x41400480170892) (w 0x360048039000a 0xe940bf83750441 0xf2c01183bf0efe 0xb2c34f8bb10036)) (q (w 0x1ca43c082090dce 0x824381801118ea 0x2400080170f0e 0x22008c00d0f0a) (w 0x1d12008c011002a 0x343c2801104b2 0x71c00480310ee6 0xd240034005800a))) (q (q (w 0x1d141548772800f 0x19ba004c7771442 0x4e41a4828913ee 0xfc123822b0efa) (w 0x71c0ea877302a2 0x4030800901b2 0x2b3c0004009800a 0x460288780801b)) (q (w 0xc62a400d801a 0xa7c3e18111022e 0x1840008777001a 0x1dda001c0050012) (w 0x7540a8824700ee 0x1403080510006 0x1dcc30a87448007 0x1ab4393864c8013)))))) (q (q (q (q (q (w 0x1e141fd82cb045e 0x7540a8803f048e 0xaa400480d9038e 0x143a287770ee6) (w 0x2c438e80e88013 0x10e421581530142 0x2c5fe80f3015e 0x14046800100fe)) (q (w 0x10e43eb8ace801b 0x36400687810eee 0x24002808d0002 0x5644d80008027) (w 0xb2c1ef86ad083d 0x2c5fe8bc7015e 0x1403f8107002a 0x4c3bc87770012))) (q (q (w 0x2c4270807e802b 0xf7c2618421016a 0x16dc3568357018a 0x1e143e184430596) (w 0x4c3bb8779002a 0x140018009011a 0x712004c0170007 0x1dcc000877d02da)) (q (w 0x184001803100a2 0x1e00380008027 0x1ca462f815d034d 0x43be878100b2) (w 0x4c3bc80610012 0x1dcc001800500a2 0x1e1200ac0030062 0x1d145e3877d0362)))) (q (q (q (w 0x4c3bc80610002 0xc0188773002a 0x4843b280ce8027 0x43bf87870036) (w 0x1fc2b280130012 0xfc00340158006 0x217c36484390ef2 0x1dcc3be84570cd6)) (q (w 0x560018031002a 0x5b43bc803f014d 0x1dfc3c382b10036 0x2c3a287730f0a) (w 0x240018031000a 0x2600a80010026 0x1e1409c82b1005d 0x130c3a287730efa))) (q (q (w 0x400980150012 0xe0018031000a 0xc3bb80bd01c1 0x4028893e8013) (w 0x1bc05f80e68027 0x1400080071b2a 0x7e45e585550086 0x440008139038e)) (q (w 0x19ac42f86c910a6 0x1dcc28c845708ba 0x251c3be87770026 0x372c0014007800a) (w 0xa5c1f98ce08023 0x14c02680110162 0xc002808d010a 0x1400981d5000e))))) (q (q (q (w 0x3e416780cc800f 0xbb2008c003000a 0x24a41e2821509ce 0x1dfc3c3878103f2) (w 0x75411c802d0eee 0x140008009020a 0xa004c0070006 0x4406a40138892)) (q (w 0x1e0400781d5005a 0x1c00480050016 0x36c2d9400b8eee 0x294079815303ee) (w 0x3403f87291762 0x3c3c082251272 0x11540468a050006 0x462006c001000a))) (q (q (w 0x340ea802d04ba 0x4c3bb800b0986 0x40038009011a 0x8940014007800a) (w 0x1240ad80188013 0x3342001c003000e 0x1400b87871212 0xc63a8781000e)) (q (w 0x1600487290002 0x1dcc00281c50ef9 0x1c00480310002 0x6) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h108 h112 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1198,Z2109,(R (R Z3201 u30 30) u61 61)⟩,⟨Z362,Z1344,(R u112 Z2359 112),Z3613⟩,⟨(R u94 Z705 94),(R u94 Z1532 94),Z2679,Z3854⟩,⟨Z1025,(R Z1877 u33 33),Z2886,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),Z1224,(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨(R u65 Z443 65),Z1395,(R u112 (R u108 Z2462 108) 112),Z3688⟩,⟨(R u112 Z823 112),Z1606,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z1065,(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4054⟩⟩,⟨⟨Z194,Z1254,(R u112 (R u108 Z2261 108) 112),Z3488⟩,⟨Z532,Z1418,Z2525,Z3765⟩,⟨Z948,(R u98 Z1739 98),Z2762,Z3917⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R u39 Z1983 39) u55 55),Z2972,Z4119⟩⟩,⟨⟨Z287,(R Z1286 u81 81),(R Z2323 u125 125),Z3547⟩,⟨Z627,Z1446,Z2633,Z3813⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R Z2805 u114 114),Z3946⟩,⟨(R Z1177 u95 95),Z2065,Z3071,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1203,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),(R u112 Z2368 112),Z3619⟩,⟨Z789,(R u94 Z1536 94),Z2683,Z3861⟩,⟨Z1038,Z1898,Z2901,Z4019⟩⟩,⟨⟨(R u65 Z130 65),Z1228,(R u108 Z2198 108),Z3331⟩,⟨(R u65 Z450 65),Z1400,(R u112 (R u108 Z2468 108) 112),Z3719⟩,⟨(R u82 Z907 82),(R (R Z1629 u30 30) u31 31),Z2733,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),(R u98 Z1943 98),Z2948,Z4061⟩⟩,⟨⟨(R u1 Z213 1),Z1262,(R u112 (R u108 Z2268 108) 112),Z3495⟩,⟨Z554,Z1425,Z2594,Z3787⟩,⟨Z952,(R u39 Z1763 39),Z2781,Z3924⟩,⟨Z1130,(R u39 Z2017 39),(R Z2991 u50 50),Z4123⟩⟩,⟨⟨Z306,(R u18 Z1303 18),(R Z2327 u125 125),Z3572⟩,⟨Z650,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2645 u123 123),Z3827⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),(R u127 Z2843 127),Z3956⟩,⟨Z1182,Z2076,(R (R Z3094 u44 44) u59 59),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1213,(R u108 (R u98 Z2145 98) 108),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z406,Z1381,Z2380,Z3639⟩,⟨(R (R Z800 u15 15) u48 48),(R u94 Z1541 94),Z2693,Z3868⟩,⟨(R Z1046 u17 17),Z1905,(R Z2910 u128 128),Z4035⟩⟩,⟨⟨Z159,Z1236,(R Z2222 u123 123),Z3339⟩,⟨(R Z509 u66 66),Z1404,(R u112 Z2476 112),Z3733⟩,⟨Z922,(R u94 Z1644 94),(R Z2747 u125 125),Z3903⟩,⟨(R u18 Z1089 18),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z4069⟩⟩,⟨⟨(R u65 Z231 65),Z1271,Z2294,Z3521⟩,⟨(R Z563 u79 79),Z1429,(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z962,Z1780,Z2788,Z3935⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2051 112),Z2997,Z4131⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2337,Z3579⟩,⟨Z654,(R u94 Z1479 94),Z2653,Z3833⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z1840 98) 108),Z2859,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1187,(R Z2089 u33 33),(R u108 Z3113 108),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1217,(R u108 (R u98 Z2157 98) 108),(R u63 Z3269 63)⟩,⟨(R u1 Z424 1),(R Z1391 u123 123),(R u63 (R u39 Z2399 39) 63),Z3682⟩,⟨(R u112 Z819 112),(R u94 Z1547 94),Z2700,Z3880⟩,⟨Z1058,(R u34 Z1916 34),Z2921,Z4046⟩⟩,⟨⟨Z187,Z1245,(R u112 (R u108 Z2255 108) 112),Z3469⟩,⟨Z516,Z1411,Z2499,Z3741⟩,⟨Z935,(R u34 Z1723 34),(R Z2752 u125 125),Z3913⟩,⟨(R u82 Z1108 82),(R u39 Z1969 39),Z2966,Z4076⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R Z2302 u61 61),Z3539⟩,⟨(R Z590 u44 44),Z1438,Z2621,Z3806⟩,⟨(R Z966 u81 81),(R (R Z1794 u97 97) u103 103),Z2795,Z3939⟩,⟨Z1162,(R u112 Z2055 112),Z3004,Z4155⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u94 (R u82 Z1331 82) 94),(R Z2355 u48 48),Z3593⟩,⟨(R Z666 u79 79),(R u94 Z1527 94),Z2664,Z3841⟩,⟨(R u82 Z1011 82),(R u39 Z1855 39),(R Z2880 u55 55),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1191,Z2097,Z3194,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,(R Z2112 u97 97),(R u94 Z3221 94)⟩,⟨Z373,Z1355,Z2361,Z3614⟩,⟨Z719,(R u94 Z1533 94),Z2680,Z3858⟩,⟨Z1027,Z1886,Z2888,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),Z1225,(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨(R u65 Z446 65),Z1397,(R u112 Z2463 112),Z3704⟩,⟨(R Z824 u79 79),Z1623,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨Z1069,(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z4055⟩⟩,⟨⟨(R u1 Z206 1),(R Z1256 u17 17),(R u112 (R u108 Z2262 108) 112),Z3489⟩,⟨Z541,Z1421,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨Z949,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2767,Z3918⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R u39 Z1984 39) u55 55),Z2977,Z4120⟩⟩,⟨⟨Z288,Z1288,Z2324,Z3553⟩,⟨Z628,Z1447,(R Z2641 u123 123),Z3817⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),(R u127 Z2834 127),Z3950⟩,⟨(R Z1179 u95 95),Z2067,Z3086,Z4160⟩⟩⟩,⟨⟨⟨Z88,Z1210,(R u34 Z2122 34),(R u63 Z3235 63)⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),(R u112 Z2369 112),Z3620⟩,⟨Z791,(R u94 Z1538 94),Z2690,Z3862⟩,⟨Z1039,(R (R Z1900 u97 97) u103 103),(R Z2906 u128 128),Z4030⟩⟩,⟨⟨Z139,Z1230,(R u108 Z2200 108),Z3333⟩,⟨(R u65 Z452 65),Z1401,(R u112 Z2470 112),Z3721⟩,⟨(R u82 Z910 82),(R (R Z1630 u30 30) u31 31),Z2736,Z3900⟩,⟨Z1076,(R u98 Z1944 98),Z2958,Z4063⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R u108 Z2273 108),Z3496⟩,⟨Z558,Z1426,Z2598,Z3789⟩,⟨Z953,(R u39 Z1764 39),Z2782,Z3925⟩,⟨Z1132,(R u39 Z2021 39),Z2992,Z4127⟩⟩,⟨⟨(R u39 Z310 39),(R Z1311 u30 30),(R Z2328 u125 125),Z3575⟩,⟨Z651,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2646 u123 123),Z3828⟩,⟨(R u82 Z998 82),(R u108 (R u98 Z1836 98) 108),(R u127 Z2847 127),Z3957⟩,⟨Z1184,Z2077,(R (R Z3096 u44 44) u59 59),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),Z2382,Z3641⟩,⟨Z815,(R u94 Z1542 94),(R Z2696 u114 114),Z3873⟩,⟨(R Z1048 u17 17),(R u34 Z1906 34),(R Z2911 u128 128),Z4040⟩⟩,⟨⟨Z173,Z1239,(R u112 (R u108 Z2250 108) 112),Z3341⟩,⟨(R Z510 u66 66),Z1406,(R u112 (R u108 Z2479 108) 112),Z3735⟩,⟨Z924,(R u94 Z1646 94),(R Z2748 u125 125),Z3907⟩,⟨(R Z1100 u30 30),Z1955,(R Z2962 u123 123),Z4073⟩⟩,⟨⟨(R u65 Z232 65),Z1273,(R Z2297 u61 61),Z3531⟩,⟨Z565,Z1430,(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨Z963,Z1782,Z2789,Z3936⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2052 112),Z2998,Z4132⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2339,Z3582⟩,⟨Z663,(R u94 Z1481 94),Z2654,Z3835⟩,⟨(R u82 Z1008 82),(R u98 Z1841 98),Z2872,(R (R Z3964 u15 15) u79 79)⟩,⟨Z1188,Z2091,(R u108 Z3117 108),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,(R u98 Z2160 98),(R u63 Z3271 63)⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R u127 (R u112 Z2411 112) 127),Z3683⟩,⟨Z820,(R u94 Z1548 94),Z2710,Z3881⟩,⟨Z1059,(R u34 Z1917 34),Z2922,Z4048⟩⟩,⟨⟨(R Z189 u66 66),Z1247,(R u112 (R u108 Z2256 108) 112),Z3471⟩,⟨Z521,Z1412,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3742⟩,⟨Z936,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z3914⟩,⟨(R u82 Z1109 82),(R u39 Z1971 39),Z2968,Z4077⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),Z2303,Z3540⟩,⟨(R u108 Z598 108),Z1439,Z2624,Z3808⟩,⟨(R Z967 u81 81),(R (R Z1795 u97 97) u103 103),Z2799,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1167,(R u112 Z2057 112),(R Z3015 u114 114),Z4156⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 (R u82 Z1332 82) 94),(R u112 Z2356 112),Z3594⟩,⟨Z671,(R u94 Z1528 94),Z2665,Z3847⟩,⟨(R u82 Z1012 82),(R u39 Z1866 39),(R Z2881 u55 55),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1192,Z2102,(R Z3198 u61 61),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,(R Z2114 u97 97),(R u94 Z3222 94)⟩,⟨Z400,(R (R Z1363 u31 31) u59 59),Z2363,Z3616⟩,⟨Z777,(R u94 Z1534 94),Z2681,Z3859⟩,⟨Z1032,Z1887,Z2897,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1226,(R Z2196 u59 59),Z3327⟩,⟨(R u65 Z447 65),Z1398,(R u112 Z2465 112),Z3716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1627 u30 30) u31 31),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R Z1070 u81 81),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),Z4059⟩⟩,⟨⟨(R u1 Z207 1),(R Z1259 u17 17),(R u112 (R u108 Z2266 108) 112),Z3491⟩,⟨Z546,Z1423,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨Z950,Z1746,Z2768,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z1121 82),Z2011,Z2978,Z4121⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),(R Z2325 u125 125),Z3560⟩,⟨Z637,Z1464,(R Z2642 u123 123),Z3823⟩,⟨(R u18 Z983 18),(R u98 Z1826 98),(R u127 Z2837 127),Z3951⟩,⟨(R Z1180 u95 95),Z2070,(R (R Z3092 u44 44) u59 59),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z404,Z1369,(R u112 Z2370 112),Z3632⟩,⟨Z794,(R u94 Z1539 94),Z2691,Z3864⟩,⟨Z1043,(R (R Z1901 u97 97) u103 103),(R Z2907 u128 128),Z4032⟩⟩,⟨⟨Z146,Z1231,(R u108 Z2205 108),Z3335⟩,⟨Z471,Z1402,(R u112 (R u108 Z2472 108) 112),Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1631 u31 31),Z2739,Z3901⟩,⟨(R u18 Z1077 18),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u65 Z226 65),Z1265,Z2276,Z3506⟩,⟨(R Z560 u79 79),Z1427,Z2604,Z3792⟩,⟨Z960,(R u39 Z1765 39),Z2783,Z3930⟩,⟨Z1135,Z2027,Z2994,Z4128⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1316 82),Z2329,Z3577⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),Z2647,Z3829⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),(R u127 Z2850 127),Z3959⟩,⟨Z1185,Z2080,(R u108 Z3111 108),Z4165⟩⟩⟩,⟨⟨⟨Z113,Z1215,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3661⟩,⟨(R u112 Z816 112),(R u94 Z1545 94),(R Z2697 u114 114),Z3874⟩,⟨Z1051,(R u34 Z1910 34),Z2912,Z4044⟩⟩,⟨⟨Z184,Z1241,(R u108 Z2252 108),Z3349⟩,⟨Z512,Z1407,(R (R u112 Z2485 112) u128 128),Z3737⟩,⟨Z926,Z1649,(R Z2750 u125 125),Z3908⟩,⟨(R u82 Z1103 82),(R u39 Z1959 39),(R (R Z2964 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R Z2299 u61 61),Z3536⟩,⟨Z571,Z1433,(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨(R Z964 u81 81),Z1792,Z2793,Z3937⟩,⟨(R (R Z1155 u31 31) u55 55),Z2053,Z3001,Z4153⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u94 (R u82 Z1325 82) 94),Z2348,Z3589⟩,⟨Z664,Z1490,Z2655,Z3837⟩,⟨(R u82 Z1009 82),Z1852,Z2875,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1189,Z2093,(R (R Z3119 u123 123) u128 128),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1222,Z2185,(R u63 Z3273 63)⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R u127 (R u112 Z2414 112) 127),Z3684⟩,⟨(R u112 Z821 112),(R u94 Z1551 94),Z2719,Z3882⟩,⟨Z1063,(R u34 Z1922 34),Z2932,Z4049⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R u108 Z2257 108),Z3473⟩,⟨Z522,Z1413,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨Z937,(R u98 Z1735 98),Z2755,Z3915⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u39 Z1979 39) u55 55),Z2969,Z4078⟩⟩,⟨⟨Z244,(R Z1283 u81 81),Z2307,Z3542⟩,⟨Z612,Z1441,Z2630,Z3809⟩,⟨(R Z969 u81 81),Z1799,(R Z2802 u114 114),Z3944⟩,⟨Z1174,(R Z2060 u103 103),(R Z3016 u114 114),Z4157⟩⟩,⟨⟨Z357,Z1341,(R u112 Z2357 112),Z3595⟩,⟨Z675,(R u94 Z1529 94),(R Z2673 u50 50),Z3848⟩,⟨Z1021,(R u39 Z1867 39),(R Z2883 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1196,Z2103,(R (R Z3199 u30 30) u61 61),Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1202,(R Z2115 u97 97),(R u94 Z3223 94)⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),(R u112 Z2367 112),Z3617⟩,⟨Z788,(R u94 Z1535 94),Z2682,Z3860⟩,⟨Z1037,Z1888,Z2898,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R u108 Z2197 108),Z3328⟩,⟨(R u65 Z449 65),Z1399,(R u112 (R u108 Z2466 108) 112),Z3718⟩,⟨(R u82 Z906 82),(R (R Z1628 u30 30) u31 31),Z2729,Z3896⟩,⟨(R Z1072 u81 81),(R u98 Z1942 98),Z2947,Z4060⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),(R u112 (R u108 Z2267 108) 112),Z3493⟩,⟨Z548,Z1424,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨Z951,(R u39 Z1751 39),(R Z2779 u50 50),Z3923⟩,⟨Z1129,(R u39 Z2014 39),(R Z2989 u50 50),Z4122⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R Z2326 u125 125),Z3564⟩,⟨Z638,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2644 u123 123),Z3826⟩,⟨(R u18 Z985 18),(R u108 (R u98 Z1827 98) 108),(R u127 Z2841 127),Z3955⟩,⟨(R Z1181 u95 95),Z2074,(R Z3093 u59 59),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,(R u34 Z2134 34),(R u127 Z3260 127)⟩,⟨Z405,Z1370,(R u112 Z2371 112),Z3635⟩,⟨(R (R Z799 u15 15) u48 48),(R u94 Z1540 94),Z2692,Z3866⟩,⟨(R Z1044 u17 17),(R (R Z1904 u97 97) u103 103),(R Z2909 u128 128),Z4034⟩⟩,⟨⟨Z158,Z1235,Z2211,Z3337⟩,⟨Z486,Z1403,(R u112 (R u108 Z2474 108) 112),Z3724⟩,⟨Z917,(R u94 Z1643 94),Z2742,Z3902⟩,⟨(R u18 Z1083 18),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z4068⟩⟩,⟨⟨(R u65 Z227 65),Z1268,Z2283,Z3517⟩,⟨(R Z561 u79 79),Z1428,Z2610,Z3794⟩,⟨Z961,Z1766,Z2787,Z3934⟩,⟨(R (R Z1151 u31 31) u55 55),Z2030,Z2995,Z4129⟩⟩,⟨⟨(R u39 Z319 39),(R u94 (R u82 Z1319 82) 94),Z2335,Z3578⟩,⟨Z653,(R u94 Z1478 94),Z2652,Z3830⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z1839 98) 108),(R Z2855 u103 103),Z3960⟩,⟨Z1186,Z2083,Z3112,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,(R u108 (R u98 Z2154 98) 108),(R u63 Z3268 63)⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R u63 (R u39 Z2396 39) 63),Z3680⟩,⟨(R u112 Z818 112),(R u94 Z1546 94),(R Z2699 u114 114),Z3875⟩,⟨Z1053,(R u34 Z1911 34),Z2920,Z4045⟩⟩,⟨⟨Z186,Z1242,(R u112 (R u108 Z2254 108) 112),Z3437⟩,⟨Z515,Z1410,Z2488,Z3739⟩,⟨Z934,(R (R Z1657 u95 95) u128 128),(R Z2751 u125 125),Z3912⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u39 Z1965 39),Z2965,Z4075⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R Z2300 u61 61),Z3538⟩,⟨(R Z588 u44 44),Z1437,(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨(R Z965 u81 81),(R (R Z1793 u97 97) u103 103),Z2794,Z3938⟩,⟨Z1156,(R u112 Z2054 112),Z3003,Z4154⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u82 Z1329 82),Z2349,Z3591⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2656,Z3840⟩,⟨(R u82 Z1010 82),(R u39 Z1854 39),Z2877,(R (R Z3966 u15 15) u79 79)⟩,⟨Z1190,Z2096,Z3177,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨(R u65 Z440 65),Z1394,(R u127 Z2420 127),Z3686⟩,⟨(R u112 Z822 112),(R u94 Z1552 94),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z1064,(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z4050⟩⟩,⟨⟨(R Z193 u66 66),Z1251,(R u108 Z2259 108),Z3475⟩,⟨Z528,Z1414,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763⟩,⟨(R Z941 u17 17),(R u98 Z1736 98),Z2761,Z3916⟩,⟨(R u82 Z1115 82),(R (R u39 Z1982 39) u55 55),Z2971,Z4114⟩⟩,⟨⟨Z282,(R Z1285 u81 81),Z2313,Z3543⟩,⟨Z618,Z1444,Z2632,Z3810⟩,⟨Z970,(R u34 Z1800 34),(R Z2804 u114 114),Z3945⟩,⟨(R Z1176 u95 95),Z2064,(R Z3017 u114 114),Z4158⟩⟩,⟨⟨Z361,Z1343,(R u112 Z2358 112),Z3596⟩,⟨(R u94 Z700 94),(R u94 Z1530 94),Z2678,Z3849⟩,⟨Z1023,(R u39 Z1868 39),(R Z2884 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1197,Z2106,(R (R Z3200 u30 30) u61 61),Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
