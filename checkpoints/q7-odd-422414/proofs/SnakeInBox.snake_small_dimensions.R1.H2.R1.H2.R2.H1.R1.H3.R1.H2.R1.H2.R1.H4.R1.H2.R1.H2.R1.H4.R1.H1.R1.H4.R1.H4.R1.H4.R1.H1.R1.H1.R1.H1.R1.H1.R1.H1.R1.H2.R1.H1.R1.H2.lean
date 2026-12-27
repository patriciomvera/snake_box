import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2387094 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953558569) (lf 13577380161132188991536) (lf 141838208024582)) (node (lf 14161436819) (lf 14564270279) (lf 3490065) (lf 14161436819)) (node (lf 106113677893777) (lf 16443482325) (lf 3178861) (lf 106113677893777)) (node (lf 96768768688294) (lf 14832803997) (lf 136351656640566) (lf 96768768688294))) (node (node (lf 13356032135) (lf 4362575925) (lf 203416228479026) (lf 13356032135)) (node (lf 100615582834823) (lf 15906611405) (lf 3408183) (lf 100615582834823)) (node (lf 30239724216359) (lf 118211594469526) (lf 3539321) (lf 30239724216359)) (node (lf 62126769446953) (lf 1013430876934635680) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 24740957921293) (lf 11806208974138999439392) (lf 13872528070709319761976) (lf 24740957921293)) (node (lf 1269787) (lf 62127843385361) (lf 3342661) (lf 1269787)) (node (lf 127005875298439) (lf 123709622509769) (lf 123154966773776) (lf 127005875298439)) (node (lf 132503030800529) (lf 66527500754985) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114910844690577) (lf 5839069255) (lf 8658034785) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 5839151123) (lf 3490139) (lf 8117414155484147122316)) (node (lf 385067) (lf 6241804315) (lf 126454307012636) (lf 385067)) (node (lf 12685058197) (lf 24294293602) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 9799024774) (lf 35737953542169) (lf 132507057856689) (lf 9799024774)) (node (lf 117108525703317) (lf 14027399305) (lf 3178789) (lf 117108525703317)) (node (lf 123705863905425) (lf 48934106587159) (lf 3375473) (lf 123705863905425)) (node (lf 1450033) (lf 70925010313297) (lf 131954281152576) (lf 1450033))) (node (node (lf 92919001391241) (lf 106115557138589) (lf 7852433461) (lf 92919001391241)) (node (lf 118209782145159) (lf 183623811121166) (lf 3391803) (lf 118209782145159)) (node (lf 56628540203047) (lf 66526963769431) (lf 3359103) (lf 56628540203047)) (node (lf 132503030849709) (lf 1612345848116297798) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 112710479126669) (lf 11806492703664302850080) (lf 16712106200) (lf 112710479126669)) (node (lf 221195) (lf 132505178579089) (lf 3457359) (lf 221195)) (node (lf 3288670247) (lf 119311441666201) (lf 1245208) (lf 3288670247)) (node (lf 434227) (lf 136905372803303) (lf 434227) (lf 434227))) (node (node (lf 1204243) (lf 6912794631) (lf 8657838145) (lf 1204243)) (node (lf 35736342732825) (lf 14228807826) (lf 3490145) (lf 35736342732825)) (node (lf 7315365933) (lf 23220338714) (lf 1572928) (lf 7315365933)) (node (lf 31339772796967) (lf 1941613) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 2617434119) (lf 66524279021593) (lf 132506990739632) (lf 2617434119)) (node (lf 47830433718291) (lf 1663114) (lf 3326245) (lf 47830433718291)) (node (lf 1008894837687255184) (lf 1540279456911376406) (lf 3424627) (lf 1008894837687255184)) (node (lf 35737416622121) (lf 12987084341976047943712) (lf 131955757547606) (lf 35737416622121))) (node (node (lf 1812062219) (lf 12953559197) (lf 136355885252788) (lf 1812062219)) (node (lf 119307280507017) (lf 5436448785) (lf 3375425) (lf 119307280507017)) (node (lf 10847144912192706764806) (lf 53332287332377) (lf 3473791) (lf 10847144912192706764806)) (node (lf 106114751783057) (lf 128108608413863) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 3154239499) (lf 106115489988768) (lf 2007261) (lf 3154239499)) (node (lf 1286173) (lf 132506252353681) (lf 3424599) (lf 1286173)) (node (lf 11879653543) (lf 136903762026649) (lf 123155503644696) (lf 11879653543)) (node (lf 12081062034) (lf 136904835915945) (lf 12081062034) (lf 12081062034))) (node (node (lf 82814444134824463330082835) (lf 117661167575174) (lf 3260675) (lf 82814444134824463330082835)) (node (lf 53330676293661) (lf 7852499029) (lf 3457383) (lf 53330676293661)) (node (lf 15906250925) (lf 6510321693) (lf 1966192) (lf 15906250925)) (node (lf 1396146124410372118) (lf 16175177933) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 11208351879) (lf 172627352502298) (lf 6644457523) (lf 11208351879)) (node (lf 10256632912558071889926) (lf 7315628109) (lf 3440943) (lf 10256632912558071889926)) (node (lf 1482921) (lf 118761685926086) (lf 3252619) (lf 1482921)) (node (lf 62125695688721) (lf 123709823844560) (lf 136354475212896) (lf 62125695688721))) (node (node (lf 10403045515) (lf 35738222010417) (lf 66527500640313) (lf 10403045515)) (node (lf 972865490711134356) (lf 6510223377) (lf 3178821) (lf 972865490711134356)) (node (lf 127005875314855) (lf 103972048106303450790821912) (lf 1179664) (lf 127005875314855)) (node (lf 132504104607917) (lf 15503769766) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 82209907429036952849072140) (lf 1745097) (lf 1810621) (lf 82209907429036952849072140)) (node (lf 6936696433977169445004) (lf 1728595) (lf 3359067) (lf 6936696433977169445004)) (node (lf 1044931881915957384) (lf 136903761928345) (lf 1277980) (lf 1044931881915957384)) (node (lf 7852204085) (lf 1080992019110232232) (lf 7852204085) (lf 7852204085))) (node (node (lf 12013723795) (lf 5973286983) (lf 3482023) (lf 12013723795)) (node (lf 53330676293649) (lf 14295916693) (lf 3441003) (lf 53330676293649)) (node (lf 1360113478899417102) (lf 123709890928797) (lf 136351119769646) (lf 1360113478899417102)) (node (lf 100617260679318) (lf 1974385) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 35737953558553) (lf 13577380161132188794928) (lf 1138823)) (node (lf 15944596496403) (lf 15638012103) (lf 3391763) (lf 15944596496403)) (node (lf 123705863938193) (lf 14832803989) (lf 3244397) (lf 123705863938193)) (node (lf 96768768688270) (lf 14832738461) (lf 117660629778496) (lf 96768768688270))) (node (node (lf 22541666230281) (lf 4362575917) (lf 2007157) (lf 22541666230281)) (node (lf 118207768879239) (lf 8707854109071898132620) (lf 3424567) (lf 118207768879239)) (node (lf 56628003282983) (lf 1777753) (lf 3187075) (lf 56628003282983)) (node (lf 62126769446929) (lf 843875) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 42333143965709) (lf 11806492703664571351088) (lf 136905641238745) (lf 42333143965709)) (node (lf 1946378259) (lf 62128917192721) (lf 3162439) (lf 1946378259)) (node (lf 819750800968704134) (lf 136904298930391) (lf 126453501706256) (lf 819750800968704134)) (node (lf 132504104607889) (lf 66528037642281) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 6493974569610265067656) (lf 6912811079) (lf 8658034753) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 679955) (lf 3539291) (lf 8117414157133615890572)) (node (lf 352267) (lf 23220420690) (lf 136349911810076) (lf 352267)) (node (lf 16443220149) (lf 199018853187626) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1105927) (lf 66524816023605) (lf 132507057660081) (lf 1105927)) (node (lf 117110136348821) (lf 15638143177) (lf 3195173) (lf 117110136348821)) (node (lf 123708011454617) (lf 47834326425623) (lf 3457393) (lf 123708011454617)) (node (lf 35737416622125) (lf 53332555735073) (lf 136352327729216) (lf 35737416622125))) (node (node (lf 110511187435657) (lf 12953559221) (lf 1675405039931916340) (lf 110511187435657)) (node (lf 1253401) (lf 22414934030) (lf 3473723) (lf 1253401)) (node (lf 56628003266567) (lf 53332287348761) (lf 3383707) (lf 56628003266567)) (node (lf 106114751783081) (lf 1612345848116297766) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1171471) (lf 106115557105825) (lf 136905574121688) (lf 1171471)) (node (lf 10470252690) (lf 132506252353737) (lf 3490127) (lf 10470252690)) (node (lf 3825541159) (lf 136903762043033) (lf 100065759117336) (lf 3825541159)) (node (lf 450611) (lf 132506789404873) (lf 450611) (lf 450611))) (node (node (lf 1812127763) (lf 12027736550504451858438) (lf 3162371) (lf 1812127763)) (node (lf 53328528777241) (lf 6241820755) (lf 3514795) (lf 53328528777241)) (node (lf 11879686315) (lf 1810525) (lf 1753174) (lf 11879686315)) (node (lf 1396146674501828646) (lf 7584194637) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 4764917767) (lf 4094058539) (lf 132506990543024) (lf 4764917767)) (node (lf 47832447000599) (lf 1679437) (lf 3162407) (lf 47832447000599)) (node (lf 1008911880453062800) (lf 1540278906820018198) (lf 3228021) (lf 1008911880453062800)) (node (lf 26941189333009) (lf 123709890961617) (lf 136353804124246) (lf 26941189333009))) (node (node (lf 2885902347) (lf 12685058205) (lf 2039929) (lf 2885902347)) (node (lf 119307280490633) (lf 6510223433) (lf 3506497) (lf 119307280490633)) (node (lf 100617059377319) (lf 66526963769417) (lf 3506559) (lf 100617059377319)) (node (lf 132504104607919) (lf 15571148998) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96216999387275) (lf 12953452704) (lf 2007229) (lf 96216999387275)) (node (lf 33537319477275) (lf 1080987069898653896) (lf 3473751) (lf 33537319477275)) (node (lf 15637749927) (lf 136904298930377) (lf 126454038577176) (lf 15637749927)) (node (lf 1482805) (lf 136905372803273) (lf 1482805) (lf 1482805))) (node (node (lf 10134659219) (lf 126457260597382) (lf 3326211) (lf 10134659219)) (node (lf 35736342700049) (lf 14564368595) (lf 3506535) (lf 35736342700049)) (node (lf 1433647) (lf 53332555767837) (lf 2031736) (lf 1433647)) (node (lf 100617260679318) (lf 16175177901) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355835527) (lf 172627352436762) (lf 203417436569682) (lf 13355835527)) (node (lf 10256777027746147745798) (lf 14832771277) (lf 3457327) (lf 10256777027746147745798)) (node (lf 1482925) (lf 972895731106496662) (lf 3375481) (lf 1482925)) (node (lf 35737416605713) (lf 123709823844512) (lf 131956831289446) (lf 35737416605713))) (node (node (lf 11476787339) (lf 35738222010401) (lf 13872528070710125199448) (lf 11476787339)) (node (lf 972861642219094152) (lf 7583965201) (lf 3195205) (lf 972861642219094152)) (node (lf 100617059360903) (lf 123709622509781) (lf 95667175669776) (lf 100617059360903)) (node (lf 132503030833297) (lf 1908841) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 82209907429036952849072136) (lf 1745101) (lf 134156258083004) (lf 82209907429036952849072136)) (node (lf 8117288054694580748428) (lf 5839167571) (lf 3391835) (lf 8117288054694580748428)) (node (lf 1400875) (lf 9150593986187843240136) (lf 100066027552796) (lf 1400875)) (node (lf 12685058227) (lf 1117020816129196200) (lf 12685058227) (lf 12685058227))) (node (node (lf 14161207443) (lf 7047028807) (lf 3514795) (lf 14161207443)) (node (lf 88521223381137) (lf 14832836821) (lf 3457387) (lf 88521223381137)) (node (lf 1360113478899384334) (lf 15101305037) (lf 105565330604086) (lf 1360113478899384334)) (node (lf 12282282134) (lf 70926084153393) (lf 12282282134) (lf 12282282134))))) (node (node (node (node (lf 1204359) (lf 66524816023607) (lf 13577380161131920359472) (lf 1204359)) (node (lf 86321931657363) (lf 14564335817) (lf 3162391) (lf 86321931657363)) (node (lf 123708011454621) (lf 16443416725) (lf 3342701) (lf 123708011454621)) (node (lf 96768768655502) (lf 1843297) (lf 123158187999296) (lf 96768768655502))) (node (node (lf 84122371432583) (lf 4362575901) (lf 8121131093) (lf 84122371432583)) (node (lf 118209782161559) (lf 22415016006) (lf 3506487) (lf 118209782161559)) (node (lf 56628540153895) (lf 53332287348821) (lf 3219847) (lf 56628540153895)) (node (lf 106114751783085) (lf 1892455) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 86321394720907) (lf 11806492703664571351072) (lf 136905574121688) (lf 86321394720907)) (node (lf 237595) (lf 132506252353741) (lf 3408207) (lf 237595)) (node (lf 1035923583082487942) (lf 123709622509721) (lf 136349106503696) (lf 1035923583082487942)) (node (lf 8855234388183685070992) (lf 13282196222757367775272) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674566190327676371080) (lf 6912925767) (lf 8657969249) (lf 7674566190327676371080)) (node (lf 1318945) (lf 118211795902611) (lf 3318163) (lf 1318945)) (node (lf 11544125578) (lf 190221686292506) (lf 1425454) (lf 11544125578)) (node (lf 1098981675319574676) (lf 24294293546) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 2617368583) (lf 66524816023593) (lf 132506789224625) (lf 2617368583)) (node (lf 954862087519248530) (lf 14564270217) (lf 3260709) (lf 954862087519248530)) (node (lf 123708011454609) (lf 1540279456911474758) (lf 3482023) (lf 123708011454609)) (node (lf 26941189365777) (lf 12987084341976316444704) (lf 123159664394326) (lf 26941189365777))) (node (node (lf 900812294115631238) (lf 106115557073053) (lf 16712114389) (lf 900812294115631238)) (node (lf 48932092911641) (lf 1712209) (lf 3522875) (lf 48932092911641)) (node (lf 10846928735012546469894) (lf 66526426882073) (lf 3408255) (lf 10846928735012546469894)) (node (lf 97318524493969) (lf 1612345848116068390) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 25839664226315) (lf 12953551024) (lf 16712007896) (lf 25839664226315)) (node (lf 10470252682) (lf 123709085524113) (lf 3539279) (lf 10470252682)) (node (lf 7046832169) (lf 136904298930389) (lf 105563317338136) (lf 7046832169)) (node (lf 417811) (lf 132506789404841) (lf 417811) (lf 417811))) (node (node (lf 5570224147) (lf 127008023060679) (lf 3187075) (lf 5570224147)) (node (lf 35736342732817) (lf 7852433491) (lf 3408231) (lf 35736342732817)) (node (lf 12684992683) (lf 6510321749) (lf 1835104) (lf 12684992683)) (node (lf 1396146674501828630) (lf 7584194605) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 4765048839) (lf 3422904347) (lf 132506722107568) (lf 4765048839)) (node (lf 47832446984211) (lf 6241787981) (lf 3211559) (lf 47832446984211)) (node (lf 160532187676712) (lf 119311441649815) (lf 3277173) (lf 160532187676712)) (node (lf 35737416622097) (lf 123709890961569) (lf 126458870415456) (lf 35737416622097))) (node (node (lf 9597722763) (lf 12684992669) (lf 66528306077753) (lf 9597722763)) (node (lf 720660063086346376) (lf 5436416017) (lf 3522881) (lf 720660063086346376)) (node (lf 127005338443943) (lf 53332287234073) (lf 3539327) (lf 127005338443943)) (node (lf 132503030849681) (lf 15571148966) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 178126521466952) (lf 1941725) (lf 96216999387271)) (node (lf 121506572181645) (lf 1008921229187940496) (lf 3490135) (lf 121506572181645)) (node (lf 15637815465) (lf 123709622395033) (lf 131951596797976) (lf 15637815465)) (node (lf 7852171315) (lf 136905372803241) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403094675) (lf 1646665) (lf 3350935) (lf 10403094675)) (node (lf 53328528744465) (lf 14832804051) (lf 3342697) (lf 53328528744465)) (node (lf 26941189316623) (lf 53332555702301) (lf 105564793733166) (lf 26941189316623)) (node (lf 12282380454) (lf 132507057627309) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 11208417415) (lf 172626681348122) (lf 203417436569650) (lf 11208417415)) (node (lf 100615582834835) (lf 15906513101) (lf 3506479) (lf 100615582834835)) (node (lf 12081004712) (lf 118761685926038) (lf 3424633) (lf 12081004712)) (node (lf 62126769446957) (lf 123709823778976) (lf 136354877866086) (lf 62126769446957))) (node (node (lf 13624270987) (lf 35738221944865) (lf 13872528070710125068344) (lf 13624270987)) (node (lf 972865490711134344) (lf 62127843418129) (lf 3227973) (lf 972865490711134344)) (node (lf 127005875364007) (lf 136903762043093) (lf 105562780467216) (lf 127005875364007)) (node (lf 106114751733905) (lf 66528037642343) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114909770817679) (lf 14228750536) (lf 3129472) (lf 114909770817679)) (node (lf 8117414157133615939732) (lf 696403) (lf 3440987) (lf 8117414157133615939732)) (node (lf 3154485291) (lf 8265118743802991411352) (lf 105563585773596) (lf 3154485291)) (node (lf 12148170901) (lf 1117024664621220008) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013756563) (lf 7047159881) (lf 3547567) (lf 12013756563)) (node (lf 106113677893785) (lf 16443449557) (lf 3506539) (lf 106113677893785)) (node (lf 1360112928808026126) (lf 123709890863261) (lf 123157516910646) (lf 1360112928808026126)) (node (lf 100617260679318) (lf 62129454063665) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204363) (lf 66524279136281) (lf 132507057856721) (lf 1204363)) (node (lf 99516339658901) (lf 15638077641) (lf 3277079) (lf 99516339658901)) (node (lf 106113677861009) (lf 1761367) (lf 3285391) (lf 106113677861009)) (node (lf 96218677297294) (lf 53332555800657) (lf 126456722931776) (lf 96218677297294))) (node (node (lf 110511187370119) (lf 4094009373) (lf 8121131061) (lf 110511187370119)) (node (lf 118209782145171) (lf 22415015950) (lf 3522871) (lf 118209782145171)) (node (lf 30239724199943) (lf 53332287348809) (lf 3416479) (lf 30239724199943)) (node (lf 97318524526737) (lf 57731273252903) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 95118293082253) (lf 11806492703664571285536) (lf 16712106216) (lf 95118293082253)) (node (lf 221203) (lf 123709085556881) (lf 3440975) (lf 221203)) (node (lf 1035927981128999046) (lf 136903762043081) (lf 85772107743256) (lf 1035927981128999046)) (node (lf 1466419) (lf 13282196226605859799080) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 5839052807) (lf 8657969217) (lf 7674638256168252850312)) (node (lf 18143888220177) (lf 14363033811) (lf 3375457) (lf 18143888220177)) (node (lf 1417261) (lf 23220420634) (lf 1490998) (lf 1417261)) (node (lf 1499191) (lf 24294211626) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4764852231) (lf 66524816023577) (lf 132506990739664) (lf 4764852231)) (node (lf 1237015) (lf 15638012041) (lf 3309861) (lf 1237015)) (node (lf 864779649611399312) (lf 1540279456911474710) (lf 3391859) (lf 864779649611399312)) (node (lf 62125695688749) (lf 12987084341976316379168) (lf 126458199326806) (lf 62125695688749))) (node (node (lf 1138699) (lf 12953559213) (lf 16712114357) (lf 1138699)) (node (lf 119307280507029) (lf 6510223437) (lf 3350935) (lf 119307280507029)) (node (lf 10847144907794660253702) (lf 66526963769429) (lf 3441023) (lf 10847144907794660253702)) (node (lf 132503030849705) (lf 1612345298024710182) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 3154255887) (lf 12953551008) (lf 2007277) (lf 3154255887)) (node (lf 10403070090) (lf 132505178546321) (lf 3408215) (lf 10403070090)) (node (lf 7046897705) (lf 123709622493337) (lf 117657945423896) (lf 7046897705)) (node (lf 100617462112403) (lf 136904835915977) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 5570256915) (lf 127008023044231) (lf 3195139) (lf 5570256915)) (node (lf 53328528777233) (lf 6241853525) (lf 3424615) (lf 53328528777233)) (node (lf 12685025453) (lf 6510321741) (lf 1884262) (lf 12685025453)) (node (lf 1396146674501730326) (lf 1639371844329504812) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 10134610055) (lf 172627352502314) (lf 1085497268139327664) (lf 10134610055)) (node (lf 47832446984199) (lf 7315529805) (lf 3408175) (lf 47832446984199)) (node (lf 1417385) (lf 118211661586583) (lf 3342709) (lf 1417385)) (node (lf 62126769446959) (lf 123709622460577) (lf 131956428636256) (lf 62126769446959))) (node (node (lf 10403029131) (lf 1581121) (lf 70926621024313) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 7584096337) (lf 3547567) (lf 7969714099905612644488)) (node (lf 100616656707719) (lf 66526963769369) (lf 85771570872336) (lf 100616656707719)) (node (lf 106114751766673) (lf 127558852591782) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 79174434898054) (lf 1679561) (lf 1941693) (lf 79174434898054)) (node (lf 121508719730837) (lf 1080978823225868432) (lf 3211609) (lf 121508719730837)) (node (lf 15637749897) (lf 136904298930329) (lf 136349643374616) (lf 15637749897)) (node (lf 4094107701) (lf 132506789159081) (lf 4094107701) (lf 4094107701))) (node (node (lf 10403111059) (lf 5436416071) (lf 3449251) (lf 10403111059)) (node (lf 53330676293657) (lf 16443416787) (lf 3391851) (lf 53330676293657)) (node (lf 1360113478899417126) (lf 15101305045) (lf 123156980039726) (lf 1360113478899417126)) (node (lf 12282380438) (lf 131957301805228) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 13355901063) (lf 1548349) (lf 203417436438578) (lf 13355901063)) (node (lf 118207768879251) (lf 14027432077) (lf 3522863) (lf 118207768879251)) (node (lf 1368103) (lf 118761685827734) (lf 3449251) (lf 1368103)) (node (lf 35737416572945) (lf 123709555343520) (lf 136355548954736) (lf 35737416572945))) (node (node (lf 15944059559947) (lf 35737953509409) (lf 13872496542763149099064) (lf 15944059559947)) (node (lf 972865490711117960) (lf 62128917192777) (lf 3293509) (lf 972865490711117960)) (node (lf 127005338427527) (lf 119311441764505) (lf 117657408552976) (lf 127005338427527)) (node (lf 132504104607913) (lf 66527500755017) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 114909770817673) (lf 1630279) (lf 8658034801) (lf 114909770817673)) (node (lf 8117414157133615939724) (lf 712787) (lf 3473755) (lf 8117414157133615939724)) (node (lf 368683) (lf 9150562459341049888920) (lf 123155772080156) (lf 368683)) (node (lf 16443154611) (lf 7315677227) (lf 16443154611) (lf 16443154611))) (node (node (lf 14161240211) (lf 14027399367) (lf 3383707) (lf 14161240211)) (node (lf 123705863938201) (lf 14564368533) (lf 3539307) (lf 123705863938201)) (node (lf 792729753094504590) (lf 15101304989) (lf 126456051843126) (lf 792729753094504590)) (node (lf 35737953558581) (lf 13577380161132188991568) (lf 35737953558581) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15de2a081990aed 0x15d60cc81a30ae9 0x15d429d81970a79 0x15d615b82a48a77) (w 0x12622d0c28504b9 0x169627785a38a3e 0x169e2ca83bd0b31 0x12c22d4c3370aa5)) (q (w 0xcdc2aa45ab8a56 0x12d22d6c59f0b2e 0x16a42ca44b588fa 0x147c28e45a98b3a) (w 0x16be1a4825c8a3b 0x11722d8c3bd0875 0x14a223fc47f0a52 0x117427385b38a56))) (q (q (w 0x150a2dbc3910b6b 0x14e22a1c59b0586 0x13c22dcc5710586 0x16ee1d784f188f2) (w 0x11742d9c5b30a35 0x16fe0a983dc8b7b 0x1014294852b0a11 0x13ac24045c188ba)) (q (w 0x170e09481768903 0x14d22e2c53308b9 0x7da2e3c45d08fa 0x5840bc45c9811e) (w 0x10122e6c5650b97 0x142412483910872 0x7aa2e7c4b109ce 0xa7420845d1840a)))) (q (q (q (w 0x4f41da45d3882a 0x175e1a5844c8bab 0x12cc274c4eb09d1 0x176628684c88967) (w 0xe7a2edc1bf04a5 0x11a42b445dd8596 0x13ac26545df8ada 0xaa42f0c49d0997)) (q (w 0x11dc25145e382f6 0x139c29584d888ef 0x14ae29384a889b3 0x124412a84750981) (w 0x14be297845c8bcb 0x9722e3c5c7094d 0x16ba2f3c37b06ee 0x11e424d45af867e))) (q (q (w 0x33400380ca8bd3 0x33623d84a48197 0x14c223dc51f09a1 0x126e22e849b0a1a) (w 0x11f424f44d182f6 0x17ae23d84c6893f 0x17b611781a504a1 0x16622f7c34b0891)) (q (w 0x17c62be8585040a 0x9522f9c1ab0239 0x11d424845f58972 0x12cc1234475822a) (w 0x12ce16585e68923 0x133c2fbc52709b5 0x15a423185728bf3 0x17f623185928bf7))))) (q (q (q (q (w 0x17fe2b684610ae5 0x180622f84650b31 0x180e2c284610b15 0x180c23484630b31) (w 0x15f423085808c07 0x128e2d184a28c0b 0x11340f181550239 0x9420f1c16f0892)) (q (w 0x78a2d1c22f0372 0x42c127825306ae 0xc0c06b808c83c7 0x76c0fa408d83c2) (w 0x1ce039808c81af 0x14a2046c51f098d 0x78622e82470b56 0xc72181c3bd0759))) (q (q (w 0xf6a172c33f05ca 0x14a62098411050e 0x14ca2d5c1df03a1 0x11842cf453389d6) (w 0x10522cfc6010b2e 0x142a300c2850516 0x654124447988f2 0x182628f85108c0f)) (q (w 0x1282305c3e90821 0x148c235460d8a4e 0x45400084890c1f 0x184e293850e8c23) (w 0x230ac16102f9 0x592235c46d08d6 0x149c24b416b82d6 0x80c102855688db)))) (q (q (q (w 0x15e60b085788c2f 0x12b218dc25f0635 0xb0c202447d88fa 0x8142b444ad877a) (w 0x186e17e84308c33 0x13ea287c46d0a1d 0x187e255861d8a1a 0x18860b6816f0305)) (q (w 0x86a311c16107c9 0x149c27b461f8c3e 0xfda250c4a10c4b 0x147c27c440b8816) (w 0x144620d83e10a22 0x103a313c47d042d 0x11b427b46298796 0x13de103858a88db))) (q (q (w 0xf6a28fc51f09dd 0x18ae207841302aa 0x97217ec2fd04b9 0x972316c33b0682) (w 0x183426d462f86a6 0x18361d1858689b7 0x5e2318c61d07c9 0x12e2319c4ab0bd2)) (q (w 0x12e612a80010c1e 0x183e18e82f50735 0xe6a165c2cb04b9 0x111a31ac39f0536) (w 0x179408a46378776 0x94c0b7824e8bcb 0xe74142839a8c73 0x18f614082708c77)))))) (q (q (q (q (q (w 0xe42248c4910719 0x73c0fb42c38586 0x434163839c8c7f 0x11742d9843c8c83) (w 0xe362da838c887b 0x11741b185f70a59 0xd9426d81ec8b67 0xb5a26dc2df0396)) (q (w 0x9641cc839b0206 0x854210464384b6 0xf2420a464587ce 0x192607e824e8c8f) (w 0x1434298c53108b9 0xd541a7825c8c97 0x193e1dd84148c9b 0x83c12484410312))) (q (q (w 0x18be1a6862e8ca3 0x137a165c2c50595 0xf9c1b184fb0a1a 0x10441fa825c89bf) (w 0xadc20144fb8c02 0x143615b838e8807 0x13522e3c5c703d9 0x1322066c1ed019a)) (q (w 0x194e15584c98c96 0xe4232ac2b707fd 0x8c412746578566 0x14b6296845c8cb3) (w 0x14cc26a465b8a4e 0x4dc0fd453388ba 0x13062608254826f 0xe7a26ac4eb09a9)))) (q (q (q (w 0x11f429a465d8212 0xc6232fc45d043a 0x12dc253466184e6 0x24c10385c6894f) (w 0xc6400f831c896f 0x1996085824e8cc7 0x142a330c6630cc1 0xd0c1cc450b8c96)) (q (w 0x198e2de85b08c97 0x7d40fb801d0289 0x19a6132830c8ccf 0xea22dec5bd0881) (w 0x1ec0fb466b877a 0x12f625e82548cdb 0xecc1da802104e1 0xecc2df83b88cdf))) (q (q (w 0x12a632d84a88b7f 0xf24222465b8436 0x19ce1a186608ce3 0xe7a33ac02500c9) (w 0x54c1ec467781ca 0x12fe25f82548cf3 0x13822dac5b5071d 0x12a410c44e189d6)) (q (w 0x23604684ee8953 0x103a275c2650549 0x80c12444ef8792 0x16c622f85b08cf7) (w 0x4da172c09f05c9 0x119416141378142 0x190e1bc86428587 0x173a248c4690921))))) (q (q (q (q (w 0x11cc00045cf88c6 0x11be237800088e7 0x1c2000c4710001 0x122408a40718906) (w 0x120e245811488e3 0x452244c48d0229 0x12ec12a4115891e 0x117629a845c84ab)) (q (w 0x130a038c52700e1 0x148c242448b8a46 0x12362918492890b 0x120a237c52508dd) (w 0x149412a44838a4a 0x123e28c851284ab 0x2249c5190979 0x141c24440018a0e))) (q (q (w 0x12ee27284be8913 0x102a239c4af08e5 0x79408e440b853a 0x12f61128244895f) (w 0xefe1df83c10bc9 0x18aa25fc47f0961 0x17e41b444c387e2 0x141e30e853089cb)) (q (w 0x144e13382610971 0xa9a28cc14103f5 0x40c1ce45238992 0x149e1be82c70a4b) (w 0x47225fc4bf0491 0x47c1db45358372 0x19fe25a82448cfb 0xea41b184e109e5)))) (q (q (q (w 0x108c20d468184ca 0xf8430e84d28d07 0xb7c13283a3061a 0x1a1e16b83988d0b) (w 0x1012344c2290239 0x1a2e21a82530312 0x94c127816f0389 0x146c34584408d1b)) (q (w 0x1a2e28d843b0a12 0x19b2347c3c90cdd 0x182426e466d8102 0x1a4e00d83208d23) (w 0x124234ac3bb081d 0x3c135449181e2 0x1a5e08f83b484d7 0xe0e1c0838304b9))) (q (q (w 0x912282c4750a09 0xb6418c469981ee 0x1ec174469b84be 0xeca34ec31f0632) (w 0x70c128469f8796 0xa0c13f840e8d43 0x104c14384108d47 0xa9c13582a48d4b)) (q (w 0x1a9e0e1841484d7 0xa92354c0a5063d 0x28c19046ab852a 0x1abe14c83e08d5b) (w 0x562358c47509e9 0xa0c1da41598052 0x1a541d446b38772 0x124611284908d2b))))))) (q (q (q (q (q (q (w 0xe7235ac26f063d 0xf7c10b46b78596 0x2f403980be87bf 0xcec1cd4073849e) (w 0x9fc34e40bf8d6e 0x9b434e46b984b2 0x624305426d84b2 0xecc01081428c17)) (q (w 0xc8c2244021876a 0x1aee1e9825c8287 0x1af61a3833d04b9 0x1afe1d982810cdd) (w 0xd461ac835104b9 0xd6617d829b0b41 0x7ea2d0c3d30899 0x294226831f0762))) (q (q (w 0x1b0e21784468d83 0x1b1629786090835 0x1132363c3bb0765 0x8d408e46c987aa) (w 0xb7c33446cb8466 0x105a367c5330d9b 0x28428c46d18376 0x1b4e02380628a33)) (q (w 0x112236ac15507b1 0xbdc12e46d7885a 0x10840ea842a8db3 0x10b412e41d58836) (w 0x1b76115811c8db7 0x68423a46df845e 0x4941d5419d833a 0x40412743c18782)))) (q (q (q (w 0x95c12d835a8dc3 0x1b8e17982e886b7 0x16fe1d9828b0b7d 0xfda372c3d10899) (w 0xff412446e784b6 0x147425883910882 0x1714297847f09d2 0x1ba616f830e87fb)) (q (w 0x7d2375c2df0619 0x1b7c12746ed838e 0x1bc621784488ddf 0xe7c1ce83530bcd) (w 0x1bce26584fc86a7 0xeca26dc09309b5 0x110c20746f58792 0x1be606283648def))) (q (q (w 0x160237dc345063d 0xde412e46fd841e 0x82412246ff86fa 0x5ac0c342098442) (w 0x6d40c2416b830a 0xb7c27286cc8e03 0xda42fc830c89cb 0x8a6114824e8e07)) (q (w 0x38a116c22d0d11 0x104a03ac0df00ea 0xd2c2a8470582de 0x61a2f8c2030be2) (w 0x3bc2ac4707823e 0x1a5627886948e13 0x1c2e27c851f0755 0x14a230fc61f07cd))))) (q (q (q (q (w 0x5e2386c1170352 0x47c385470f893e 0x1c46371831e8e17 0x9ca389c0790011) (w 0x1c56190831d0502 0x15f238bc13d03f5 0x11b41f245f18be2 0x4ac091861087cb)) (q (w 0x4ae0e5841e8247 0x5da236c613083d 0x72c0f54719893e 0x19ee0cb867a8e37) (w 0x1c761458283063d 0xee238fc04f02f5 0x1bb2390c0190036 0x11f40bb8217023e))) (q (q (w 0xab432746ed893e 0xfc02086108c9f 0x1c8e1e9840e8083 0xaa2392c04f0a71) (w 0xaec202472784ca 0x19ee233867a8e53 0x117232ac4650ca9 0x9942b746278c4e)) (q (w 0x1cb615d85388e57 0xee2138c6b304e1 0x9c05b472f84be 0x1cc61f9870c804f) (w 0x1052399c25b05a9 0x4ec0fe47358596 0x1cde1d1857e83fb 0x1ce6390813f0309)))) (q (q (q (w 0x1cee02a80530011 0x97239ec3570735 0x61239fc2c7059a 0x47200ec017003a) (w 0xa2c33c47418352 0x1cca3a1c4470892 0xef4200473384b2 0x6ec0e0811c8803)) (q (w 0x2de01580b68e8b 0xc3618685eb0549 0x10823a3c3c90821 0x1d26234852f0c12) (w 0xe623a5c4690b6d 0x1bc408e474d8596 0x58430f46c98d92 0x43c06281b50aca))) (q (q (w 0x8ac35b84130ab2 0x116c1d1821f0466 0xd342f382c507e2 0xe32087c62f06ae) (w 0xdc430fc46901e2 0x8cc11585590ad2 0xb7c3a4474f88b6 0x9340f28569038e)) (q (w 0x15ac17f84570746 0xfc420486bd04ba 0x43c2b683230e9e 0xf242b7844307a6) (w 0x1a0616f868083cb 0x93c088834b0ad6 0x62424885690386 0x15bc19184130746)))))) (q (q (q (q (q (w 0x15a2248c5590ada 0xfc4248822b0c3e 0xd6417d855904ba 0x15b40f2836b0706) (w 0x110c08e856f021e 0xeec1ea83d30792 0x111a087c6c90646 0x1d2a0f2c40f089e)) (q (w 0x10b4165856d01f2 0x6fc29c8569088e 0x79415683230e8a 0x97421684468923) (w 0xa14248841107e2 0x43c364811d03ca 0x972087c10f0d86 0x1413941e5859e))) (q (q (w 0xf8a248c2e90d3a 0xf441da43e382c2 0x1b262f0817a8c3f 0x116a3a2c44d0ae5) (w 0x12fa3a4c383046a 0x1d2e07b84690406 0x16ee1d185bb0a61 0xf723a7c2df0df1)) (q (w 0xcb42a84751850e 0xcac2cc47538652 0x153a3aac7530aae 0x15223abc58d066e) (w 0x6ac1294759866e 0x77c04081d08eb7 0x1d7613283ac8103 0xb5e12c825b05ad)))) (q (q (q (w 0x1d7e174825904e5 0x164e3aa87570b25 0x19823aac0a70011 0x9323b0c3190506) (w 0x6023b1c1a5045e 0x1e40e8403b8076 0x116a03cc1fb03ea 0xfde12d837707ee)) (q (w 0xda2139c273063d 0xec0c2469b8d36 0x95c32685dc8077 0x14d60df853484af) (w 0x15b23b2c2d10e49 0xe7a3b3c53901f2 0x5c420547698c5a 0x1d9e3b385688817))) (q (q (w 0x1d5a114c0fd0451 0x2a40fe47538ea6 0x1ae614286b883fb 0x14322f8c2370be1) (w 0x11a434c450d88ca 0x198e22f86628d33 0x1942345c45f0d15 0x8940f0465188c6)) (q (w 0x1a4e00b86928eaf 0xeaa3b5c13b03f5 0x8ac126476d8746 0x1dc600b80568edf) (w 0x1dce025811f0309 0x1e40e880050289 0x15a3bbc1db0eeb 0x4cc294405d80ba))))) (q (q (q (q (w 0x4f43a14779827a 0xf723bec1fb0ef7 0x14e21eec3b50d66 0xaec359c56d021a) (w 0xbd4343477f856e 0xf12343c25904b6 0x9c41dc43c58d62 0x61401d877084e3)) (q (w 0x1dc605281f68d63 0x1d523c0c1ab0499 0xa1422641fd83fa 0x1dc0fb4755850e) (w 0x1e0e052854880ef 0x14e23c2c6130839 0x1cb420247878332 0xe8c1de83aa8e5b))) (q (q (w 0x14ce29986e88f13 0x7d23c5c1cb03d9 0xe8c34041cf839e 0x9340dc810e8d03) (w 0x5841f285ca8f1b 0x1e3e1e4802087cb 0x143e20e850f02ed 0x111a3c8c6df0f19)) (q (w 0x1e341ea879388a6 0x179c1cd478d8f22 0xf8c25081ea8f23 0x12860e583a30252) (w 0x1e560b0804f02f9 0x141a3cbc4610b69 0xe8c25083e30c0a 0x141e23085b68943)))) (q (q (q (w 0x60a250c4a10b29 0x1816001801902ca 0x10423ccc0c50ab1 0x128c38d445788ae) (w 0x584251c12902ee 0x1284305857d0b2a 0x115e22b824c8943 0x147c29884370755)) (q (w 0x5dc21bc4990bd2 0x16541d181290942 0x840b085990afa 0x93a250c56502e6) (w 0x474085857d8456 0x10dc0b081768c17 0x1e6410e44378252 0x125c127852b020a))) (q (q (w 0x4740e581770456 0x4a41d184370af2 0x15e636e824e886f 0x1674103860b0aa5) (w 0x128c2b74437886e 0x18cc10d44a382c2 0x5e42f082a68c17 0x159421b84a28c67)) (q (w 0x6240df81b90366 0x12842b3878d08ae 0x6fc0c4878d0042 0x172a21bc4570366) (w 0x12ac2f484a18e4a 0x6240b08799043a 0x115c0d985650386 0x71c3bb824f020a)))))))) (q (q (q (q (q (q (q (w 0x115c0df81b30cce 0x14ac0b0821c8947 0x1e64392817b092e 0x15941da811f020a) (w 0x115c0c481c30366 0x115c0df81b90af2 0x6fc0dc86dc8957 0x1d942f146dd88ae)) (q (w 0xbfc25745e3855a 0xe64140831506be 0x178c2078455089e 0x7dc36e824f0216) (w 0x47c12f84ab038e 0x1e3425183b50766 0x6cc2b281b90312 0x10dc2b68457037e))) (q (q (w 0xd7e38c845c8503 0x48c32f806f0841 0x1bb40fa8169038e 0x4a41d1856707c6) (w 0x14d41da81d30ade 0x172c0bb804d023e 0x14bc304818902c2 0x117424f852d0c4a)) (q (w 0x15cc23081c30a72 0x115c0d982810aca 0xb7c095404d8f1a 0x48e211814280df) (w 0x1a62095c205097d 0x6b408e4143841e 0xccc32b4169834e 0xecc13f866e834f)))) (q (q (q (w 0x5e400681308503 0x44097413182ee 0x113e02280d8886f 0x4c6238848d0261) (w 0x16da22bc3570891 0x4d430f44a3856e 0x12ae1688412826b 0x14fa257c1a30e51)) (q (w 0x1cfc1cf44ad895a 0x10ae176842a8bc7 0x1cf230fc48d08e1 0xd341cd465781fe) (w 0xbfc071466f8d6e 0xe741a7873e85ff 0x72c25446998736 0xe74205845a8953))) (q (q (w 0x1b761b885b48817 0xeac1d7827b078d 0x1804150825c84f7 0x58431342a18826) (w 0xe7c1be862e875f 0x10ac21043c7873a 0xb44292442b883a 0xa8617d82a08a4b)) (q (w 0xce2313c37f0cad 0x1aea12ac25509ae 0xce6209841507ea 0xce40f2c2c903c9) (w 0xfd60b082168673 0x7d401d801d0e25 0x108200ec13d0e2e 0x5940c044d78746))))) (q (q (q (q (w 0x87c22d46578076 0xa2c22446bb86d6 0x1c66361842f07b2 0xfba314c2cf0c51) (w 0xb3c20a45058a0a 0x65c0f0473d8796 0x1e6e1de85c08eef 0x1e76296862507cd)) (q (w 0xf5c12e479f8746 0x1e86099807887af 0x179a3d1c62f0735 0x42434c47a5859a) (w 0x182e0b0860a8d33 0x93c12981bd0dbd 0x65402781788f4f 0x156e102855a8f53))) (q (q (w 0x47c0ba81850ac9 0xb20bac1890096 0x12c4303402d851e 0xa2c1ae428f88fe) (w 0x181e224844705f6 0x152e30b86fd0a95 0x13de30b84f70a99 0x8230bc0930a91)) (q (w 0x16e42db46fd82a2 0x100e0cb84028f57 0x15a23d6c04f0a79 0x11ac28047af832e) (w 0xdd41b984c08a03 0x1634234858286e7 0x163608f875c86eb 0x7ea3aec13900f1)))) (q (q (q (w 0x11c06f47b1823e 0x1ed602480da8f67 0x2d23d9c2350f65 0x54c03c47b7810e) (w 0x118c0cb812a8f73 0x2d414683828f77 0x119c3bb428d8172 0x3c407c85368eef)) (q (w 0x814194844081f3 0x156c2b1444188d2 0x156e04480b88a6f 0x1ef60e582df0841) (w 0x1b1e12f86c70ca9 0x12e2397c11f0e5d 0x4a43b642db85b6 0x12860c484a08973))) (q (q (w 0x11723c3c7870ae1 0x7123dfc1610dda 0x14e23e0c1190236 0x6e412647098e12) (w 0x1f1607b85488f87 0x15623e3c2330239 0x128a075c54901d6 0x40412947c98646)) (q (w 0x3d42a44101837a 0x1e23e5c539037b 0x8c437040d781ae 0x1d7608c875c8dc3) (w 0x1f0a3e6c3b10d39 0x102402647c3845e 0x9340ef845b0f9f 0xef42de41df8456)))))) (q (q (q (q (q (w 0x199c00281d08fa3 0x10bc03c8153028a 0x8b20a2c44d0892 0x6f429c824f0202) (w 0x1732080c0e501d6 0x6f60b987870e4a 0xdc4116c79906cd 0x15c408084a28fa7)) (q (w 0x1e23eac0ab0f1a 0x15ac217842d0f9a 0xc8c195844d0892 0x1e6410c47cd8faa) (w 0x1f343e481448fab 0x5cc3c681010ae2 0x108c22d41458156 0x8ac126843b0812))) (q (q (w 0x1f0c026811d0776 0x10ee15b85708813 0xe441c6836b0812 0x146c2e284e9066e) (w 0x1d740a2857308fe 0x199a204c0ab0202 0x77e3e1811d03be 0x4640df87b9082d)) (q (w 0xe8c1f183e903be 0x1bb20dfc56f02e6 0x15640ae818f044e 0x84425d86e1022a) (w 0x16f421284270a72 0xef433182c3057e 0xdac14a81bf0ae2 0xcdc283838d055a)))) (q (q (q (w 0x189423f84e708ba 0x15cc204856f0a5a 0x5160558101028a 0x7e00f83150c79) (w 0x18fa0aec1710389 0x142c394418f813a 0x199a0ccc199037f 0x5142a441df8eea)) (q (w 0x15620a2c2310c92 0x171427081450fa6 0xa5608387a6828b 0x151205dc2f90175) (w 0x119c25742c3809e 0xc5622f840085f3 0x69a1f1c2f30d0d 0x119c20141a788c2))) (q (q (w 0x4ae231812a8803 0x15b219cc1bb0671 0x6c38844038216 0xfcc20944098d26) (w 0x8ac3e0824c882f 0x142e0a2856c895f 0x1efa31ec32d0a91 0xbfc1cd463f8f0e)) (q (w 0x6dc12942ff86f2 0x1926326839e86f3 0xe6c1a7c34f0d6d 0xe6c30d840a8ccf) (w 0x1a1e2d1811c8817 0x16f2349c57d0bb6 0x1582376c7530b4e 0x4f41ee4711818a))))) (q (q (q (q (w 0x1d4e00e856487bb 0x94a384c7090ad9 0x1ee62b287758366 0x1a2225dc2c10975) (w 0x94c12781ab034a 0x1efe0d882528d13 0x15ba0a9c1530cad 0x1f2608f85710f12)) (q (w 0x1f3603c815103bd 0x45608a82bd0975 0x1e8215ec7c10f99 0x18b430744bb8232) (w 0x1592163c2c70e7e 0x1284128450b8a16 0x15a250c21f0d42 0x4342b6460f8e42))) (q (q (w 0x15940a282bd0f43 0xaf42be87cc857b 0x1db23e0c24d057b 0x1f362cb85950b4e) (w 0x147c3e6810d0c7d 0x87c06b852f023e 0x94c2b281450f82 0x39c29c42bd857a)) (q (w 0x452073c5490ab2 0x1014212811587da 0x169c33183150422 0x16642a886ed0a82) (w 0x14c423c87ab0b2a 0x1eac2cb463f8b26 0x8c412681890c7e 0x164c08e81d30222)))) (q (q (q (w 0xaf407287630976 0x8ac0d8824c8c7f 0x1d8c25d811d0c7e 0xb042f2463f857a) (w 0x10940a581148583 0x198c3e88315080a 0x165429884790b4e 0x1f342a085970b32)) (q (w 0x8ac12681890f56 0x14bc28f811d03a6 0x45615e87630976 0x164419484ad0b1d) (w 0x6242b685730652 0x45408e822b049a 0x11e4072863f020e 0xaf43b184bb0a62))) (q (q (w 0x12b626a86e8822b 0x12b404787c903f5 0x10941f682c08b1f 0x15c4108858f0a7e) (w 0x151a0ecc29703b2 0xdac0ec854f0e9e 0xc5420283e908b6 0x43427081890496)) (q (w 0x4142b8856f077a 0x16c43e884230216 0x934297851f0a3a 0x11e42b884bb0dbe) (w 0x7662e2856f0a62 0x76431e87290a7d 0xef436f824d0312 0x4342b885730ade))))))) (q (q (q (q (q (q (w 0xaf425d81150216 0x47208ac53108f2 0xaf42f681d98eb6 0x76208ac1150afa) (w 0x4720ecc5ed0afa 0x169c0df42c18ec6 0x6c40c484a30a82 0x39425d82c10ede)) (q (w 0x6c43d541bf857a 0x165c3b1811d0ede 0x39415e84bb037e 0xc0a0dfc2bd03b2) (w 0xc7c0fd825f023e 0xcdc1918549014a 0x1582160c52f0a3e 0x41c07e85430dba))) (q (q (w 0x3940df82c10b52 0xb062b9856d022a 0xdc428684d906cd 0x47c2dd44d9818a) (w 0x29418f81fb04be 0x14fe191859b0b5a 0x6fc29f82c103b1 0xea20dfc2bd022a)) (q (w 0x1a72160c3bd0746 0xb0422d825f072a 0xfdc0c4831507d2 0x1d8c08e822b0ede) (w 0x198c28f84790846 0x15bc25d852f0a62 0x15cc15e8115037e 0x1e6434d866a8583)))) (q (q (q (w 0x14bc270851f0746 0xc8c0df81050b8a 0x15bc2b981150582 0x4562b882bd03b2) (w 0xf9a0dfc57d0d0d 0x18942b283a302c2 0x4720ecc52d0ade 0x1cc43b782bd8976)) (q (w 0x45608a81d90366 0x7662b2849b0379 0x942160c50b021a 0x9461bf82310816) (w 0x1d7408e837903b1 0x76608a82c10afa 0x764160c4bb07b9 0x141431141d9822a))) (q (q (w 0x64c0c681c90c4a 0x1c3c32f852d0562 0x14e4062852308ba 0x1c941fc81610ab2) (w 0x15942858105021a 0x7643ae81bf03b2 0x6c02e418d822a 0xec0c285a3082e)) (q (w 0x4f43b7811d0772 0x7643ae818d0366 0xadc3934115822a 0x64e3e28568831b) (w 0xc0a0dfc7af02ed 0x14cc2b541d98f62 0x1ecc3e380dc8563 0xae014802b0706))))) (q (q (q (q (w 0xc0e04280fb0169 0xc8c194831d0ad5 0x97c0ec856e862b 0xcdc2b58783063e) (w 0x147c25183230652 0x3c42ac41d98a5e 0x39422783798ad2 0xf760e881db03ba)) (q (w 0x7ca158c3290561 0x172415841f38b1a 0xe143b3856b07ba 0x2941ee81f68817) (w 0xe143b381930816 0xac18141f78012 0xe143b380850057 0x3940c9809d06f2))) (q (q (w 0x76408a81f7022a 0x15ac04782b0813b 0x77414680e283ef 0x3940f981d103b6) (w 0x15ac1bc8193000e 0x14bc28f83bd03ee 0xc8416c836883bb 0x7ec08f83ad04be)) (q (w 0x147c0ee8193014a 0xef42e2852f09c2 0x77606080370ade 0x774004807d00ed) (w 0x1de0ec8115013a 0x8242de8223077d 0x11fc258820f0286 0x15cc03b857080fb)))) (q (q (q (w 0x15ac19486ce80ef 0xbcc139409d8ade 0xc7a0a1c2e904b2 0xb7c26b41d98ebe) (w 0x15a403e854883bb 0x1e0c0ec831480fb 0x1c520ecc323066e 0x1f42b741438286)) (q (w 0xe341b7836d014a 0x76404e80070286 0x1f608a809d000e 0x1c520ecc4c304b9) (w 0x7ce00480a70cda 0x1b3c2c386510131 0x4c13b85f5090a 0xab40f386e90dd6))) (q (q (w 0xdb41b7800900d2 0x16dc258851b09aa 0x1dc23f85c5071a 0x45403e856b0652) (w 0x50a009c07d03e6 0xb7c1b44069814a 0x7ce03f871480fb 0x64a0fbc2fb0cc1)) (q (w 0x294015406980d2 0xde404e8069010a 0xe1408a81930ece 0x1a2015c01301ca) (w 0x64c04e80a503e6 0x4e00981150056 0x14f2015c3a307cd 0x1a607c855d01de)))))) (q (q (q (q (q (w 0xbe204ec2e105b5 0x1420440ef8776 0x7ce38b856481f3 0x1afa139c6170ad5) (w 0x9fc18c42778792 0xa3627b857a84ff 0xac600d8017063d 0x152216dc7250ac9)) (q (w 0x1f2c2b640f381e6 0xbce166839e85c3 0x1972158c2b10ce9 0xde42b64303859a) (w 0xde61058470862b 0xf7623284690b11 0x10262b9845f0ae1 0x179a179c10d05e5))) (q (q (w 0x3a42ac440b8682 0xc6a227c5690a92 0x4fc1dc431b85b2 0xbd40fb413f84de) (w 0x1564076853883ef 0x19840fb84908937 0x130e26a831083ef 0x135e2b781290acd)) (q (w 0xc3a139c2730acd 0x6cc2b240cd819a 0x33604980cc861f 0x113200cc019028d) (w 0xbdc22441478c5e 0x5c07c44f785d2 0xcc419a84c0802f 0xcc60b0863281f3)))) (q (q (q (w 0xe7a285c1890ea5 0xf4c36c42a18542 0xe3a299c44d0892 0xf621c7c2af06de) (w 0xadc1c8453d8e3a 0x14fe0a581768723 0x5622a1c3f30e09 0x19c209cc139079a)) (q (w 0x5c43234159885a 0x53c1e2454789de 0x14fe29f8130878b 0xda22a7c1610cbd) (w 0x1b322b0c4210d22 0x15ca2c6c7270bd6 0x14041f7458f821e 0x16460bd85648a03))) (q (q (w 0xf742cb84670b09 0x1654234858687bb 0xfcc0b6845a8b4f 0xb7c062870282db) (w 0x15c423385688b53 0x16c62fe85828b5b 0x1b341f4869509a5 0x134e1d182650d0a)) (q (w 0xe2424982b50a81 0x8541b3836905d6 0x123c08e81d30856 0x159428181b50352) (w 0xf9c0af816107de 0x13843128613054a 0xea427984ed0996 0xf741fc86030866))))) (q (q (q (q (w 0x7342b042158746 0x57c28042b585c6 0x1aec1b3415f82c6 0x11f427082e38436) (w 0x57c1f384ff09fa 0xbc420d42eb856a 0xb7427c84df0c12 0x11ac0af85f507ce)) (q (w 0x9a417580c9018e 0xf741fc821504c6 0xbc4288415f8746 0x13e4304836103aa) (w 0x58c17141d587c2 0x31c15a42158192 0xda40ea836284d3 0x11cc28b84c105ba))) (q (q (w 0x54131821504d2 0x147c27083ab0752 0x13fc27c84fd08fa 0x110c1ea815f07c2) (w 0xfc4209840f0776 0x134c1ba86bd0526 0x10cc1ee83230746 0x1afa00ac5a70c06)) (q (w 0xf2427783f10d7a 0x561ee8603002a 0x57e09481cb0a1d 0x13c3d684690a81) (w 0x624156833083ab 0x16342d34215802a 0xab41ee86030e8e 0x1314312862284d3)))) (q (q (q (w 0x9a41f482ad054e 0x180c0f2833d06ea 0x541ee8323042a 0x116c22185d284d3) (w 0xa9c37983e6856b 0x1d1c2d383a302c2 0x85413482d5053a 0xa1415683dd0c06)) (q (w 0x1bd42d34215802a 0xb7c186825f04ca 0xcf41ba82ad0646 0xf7400a81e50c06) (w 0x75610a81d504d3 0x1d1c09a86c30e81 0x4d61ee86030792 0x6bc10ac6c30239))) (q (q (w 0xf74301840d0352 0xa9c04683aa835f 0x12e0c0804b023e 0x60a046c16d0c42) (w 0x1c2c01d404b8096 0x12c0ad816507ce 0xeec22183a3011a 0x169c0d782b50822)) (q (w 0x9a416a829d026a 0xd6414281d50aca 0x180c1ee8015055a 0xeac3b982a6802b) (w 0x13e427e851f0996 0x12a046c3a307ce 0x12e1d1808d02b6 0x161c231862f0b39))))))))) (q (q (q (q (q (q (q (q (w 0xab4025408d802a 0x3360e580cc8097 0x118c2a585810aae 0x153414680cc826b) (w 0xee43bc81350af6 0x15ac16f830d04be 0x2341e4862d0c9a 0xc8c20883bb0096)) (q (w 0x12e00a82c5055a 0x1afc18682650119 0xc8c316856b05be 0x103400a82c5055a) (w 0xb14317404b8096 0x101c35f40cd802a 0x54162804b0c5a 0x23434285b0826b))) (q (q (w 0xfa4066862d026a 0x5416283230096 0x65436482a68097 0x33623185450586) (w 0x1eb415385e102f9 0xee408f8161019a 0xc3412f8265011a 0xcec1a685b105be)) (q (w 0xb4416282ad0646 0x12e00a804b0aca 0x541c983970d6d 0x24c2bd404b8096) (w 0x152c146408d8a9a 0x5431785fa819b 0x15fc1018240826b 0x1ba20b6c5870aa6)))) (q (q (q (w 0x12d423d816d0b92 0x1c441b484e309ba 0x47416f823303b6 0x116c2a184d3043e) (w 0x3940c481550886 0xfc41a98413081e 0x15ac09a827706f6 0xc8c2fd834306ae)) (q (w 0x562d6804b002a 0x12e1bf81030735 0x1e4209ac4510889 0x1244173416d8bba) (w 0x1d242168338835f 0x542d041d587e6 0x11220edc5ad0bf6 0x8ce00a85fb08a6))) (q (q (w 0x8cc22d842d0e99 0xfcc2ef85fb002a 0x177c0ed85e70b5a 0x562d685fb021e) (w 0x14ba0edc2df0625 0x12fa119c41d0c12 0x11b42964241832e 0xa3633f845c84d3)) (q (w 0x199a14ec6310a61 0x171215ac2570dfe 0xf3420a42c3802a 0xb7604280da85ab) (w 0x15642b684d90ae1 0x60c00c818085c7 0x60623382408033 0x9062f383550605))))) (q (q (q (q (w 0x10641b442e78d32 0xa0420a42eb87ce 0xddc1e587348607 0x3fc15a430d8bce) (w 0x7a60f4827a856b 0x98e23a82630981 0x1302135c48b04d5 0x13aa13dc325064e)) (q (w 0x130c2e243138992 0x67c1bc432584ca 0x66e12382450336 0x7da0cfc6390029) (w 0x14b20fbc64b0686 0x12fc2b44339802a 0xfcc2944355802a 0x72c32f4361822e))) (q (q (w 0x5de0cb817686c7 0x2da1bac16106bd 0x190c16940b781f6 0x8ce1d1823285a7) (w 0x15c41bcc4650ad9 0xf2e39685708713 0x1e8a0c9c1930ad9 0xf5637f85270206)) (q (w 0x1b5a1eec6e309ed 0x18c3b3434d869a 0x1e1419c43ef81ca 0x1e220cc56f0746) (w 0x17fc0a2415182a2 0x106e2b2878d0ada 0x5aa228c2bb0551 0x4f413880030e42)))) (q (q (q (w 0x118e08687be82d7 0x195a188c0930621 0x1e9a233c11d0266 0x30406d446b821a) (w 0x8bc0db824c88db 0x122e24f85cc88f7 0x122c3cc84e306c9 0x19e21b2c56b05be)) (q (w 0x7742c143b18762 0x8cc2c3448f8b0e 0xf5c39a4233802a 0x974300874c87af) (w 0x124e24d85688923 0x5209cc1c10271 0x11941c844b58d26 0x4e23080128723))) (q (q (w 0xb4a230c45f0f35 0x11a41fe42d384b2 0x946082825087fb 0x8de11b8015048d) (w 0x1f42009c4330025 0x1194251424788be 0xb4e12d82d288bf 0x167a234c6190acd)) (q (w 0x17220dc1150836 0x5ac0c2803b027e 0x119c20b8731027a 0x12d420d81b30ede) (w 0x10fa02ec1150b3e 0x89c29085050422 0x584305870f07ca 0x15940e98423009e)))))) (q (q (q (q (q (w 0x92c0d9853508b6 0xa4c1f884130312 0x15241c286b304ba 0xeec2b983f90216) (w 0xc8c0828559018a 0x174026828b072e 0x4f43ca8564827f 0x97c24f83b9023e)) (q (w 0x13942d484e30ade 0x4fc19d856b00fa 0x3141c286b30646 0x4fe02e81050ab2) (w 0x17dc31282eb0439 0xa9c26684c508fa 0x6120b5c04f02c2 0x1de4294803b0c1e))) (q (q (w 0x10340b585650976 0x4fc1cc82ad080e 0x1acc086804d018a 0x1740828559070a) (w 0x1a8c34e8364827f 0x6cc2b2804f08aa 0xe1435981050312 0xddc2f3839506d6)) (q (w 0x14a20b5c05d027e 0xdec1bb845507ae 0x17409f816b061a 0x174204811480bb) (w 0x15e209fc5a300bb 0x102402e813f0bb6 0x1d8c0ef405d822a 0xe9408d8117022b)))) (q (q (q (w 0x17438c811c827f 0x4640a8416b874a 0x15941fd817a82a3 0x1e408f8133075a) (w 0x127c28f816b0232 0x1dfc39384cd098e 0x54408e416b84ca 0x5ac0c2c2530afa)) (q (w 0x4cc2b2413f827e 0x4743ae856e8267 0xd74373845a82d7 0x17408681070c0e) (w 0x7e00f83b883a7 0x12bc108c77d0ef6 0x8ac38c83cf03a6 0x46421786c30de2))) (q (q (w 0x614183805d02d6 0x100c088413f827e 0x10a420f411188ca 0x11cc02084c10392) (w 0x1c2020c03f0086 0x2440618083039a 0x10c01f809d0082 0x16413382610046)) (q (w 0x1dfc35982a900b6 0x132c08881e30a92 0x125c24e86130902 0x62403c811f02f6) (w 0x8bc3b1824d0aca 0x46c23280d108f6 0x17409f819f01ca 0x1a7414183b08047))))) (q (q (q (q (w 0xd0c22686f100f2 0x8c2b5805d069a 0x1dbc03c402386f2 0x1d8c23d82da807f) (w 0xfc39281328083 0x1c62021c151021a 0x159421786f10422 0x4340218725023a)) (q (w 0x106020856d00ba 0x104021c19f0309 0xaf2011c02308ca 0x114c3a140418ec6) (w 0x8e011857080b3 0x10c01181050ab1 0x8e2b884650ada 0x1c62021c11b00f1))) (q (q (w 0x7ec08c86f1003e 0x16401f401f80ba 0x47201fc05d049a 0x1740a88719022a) (w 0x134201fc03f00b3 0x624011810d0e4a 0x1e9c346405b8aca 0x16e0a8811f00b6)) (q (w 0x16c021846b0389 0x7c08e404382a2 0x10c00fc763027a 0x472021c03f02a2) (w 0x9343b7822f0eba 0x1c7a01fc03f0086 0x17a43d085410aee 0x51408f85970a62)))) (q (q (q (w 0x94c011856500f2 0x1dbc020876f007e 0x1640a8801e807f 0x1e84257401f807e) (w 0x7c2b281450afa 0x47c1ba40418046 0x7c2b2804100f2 0x7e01f81890046)) (q (w 0x7dc33982c50a65 0x1743c6801e8047 0xb0c26582a6803f 0xb7c134403f8e4a) (w 0x32c01b80e28083 0xe40674037819e 0x10e01e82908073 0x16607280df0629))) (q (q (w 0x14e202dc4690ae5 0x15a402ec5710346 0xd401c80e080e3 0xde01b80dc806b) (w 0x20e17082290e11 0x157c2c280ed0a81 0x83c2b9406980d2 0x8943ea40918a92)) (q (w 0xb341ea40c38ab2 0x9436940cb878e 0xb4416940d180aa 0x149c3b4862d0e7e) (w 0x12c31d82fc81bb 0x1bdc22d40e186fe 0x45622a840e8223 0x542b487570ab1))))))) (q (q (q (q (q (q (w 0x15c2099c0e50312 0xeec2988479080a 0x10c41568189089a 0x116c00a811b04b6) (w 0x4fe0b781710732 0x6942b287250661 0x1841568189027e 0x1d4209fc3990736)) (q (w 0x51608b82870db6 0xe641cd806105ad 0x5440a3843082a3 0xe6409f81450236) (w 0x4fe0b7817108b6 0x6a40dc803f0ac9 0xe6c03082ad027e 0xf3c2f3803f8732))) (q (q (w 0xeec340856e80c3 0x18601f836b00c2 0xa0c030869d0ad5 0x4d401f83770bce) (w 0x138c1b34061807e 0xdac392848b0f32 0x6dc1bf81890aca 0x4ca09ac03f034a)) (q (w 0x179c35c839f06fe 0x76a01fc03f026a 0x18741f041338e56 0x15ca09ac0150a62) (w 0x17e437c413f8c7a 0x16620a2c2df0dd2 0x3c42ab854505ce 0x196a076c0e901da)))) (q (q (q (w 0xf820a3c0c5044a 0x52c1d54151852e 0xca42db414b829e 0x5ae0b085c2829f) (w 0x16da016c1570059 0x15ba07ac2b901ea 0x11842b7415783ba 0x5c62b88573032e)) (q (w 0x124c07282c7073d 0x61618a844f068a 0xe7a0cfc0a10ed5 0x9fc33041a38686) (w 0x37608180dc836f 0x38417f804707ed 0xdfc1ce85270e7e 0xe6c320862e81c3))) (q (q (w 0xdb415984c08373 0xe3c07c838d0b6e 0xe7207cc5c509d2 0x81c0f741c98542) (w 0x74e1968310839b 0x1b720a9c11702a5 0x4f400940f181e2 0x42c324413b8276)) (q (w 0x77626482a483b7 0xd9a0f1c37f0735 0x17d20f7c2a50716 0x15420fbc36d06de) (w 0x141c2b642118f8a 0x102c05f421d8ae6 0x179c1a7422782da 0x452125c25702da))))) (q (q (q (q (w 0x169425c42618516 0x17fa133c6370b86 0x159a13fc0150f1a 0xc72141c015003e) (w 0x93400a40818102 0xa4600a87cf050f 0xa5e00a810d0d41 0x54026840d050d)) (q (w 0x125c2fb822c8543 0xdac0b0872502f2 0x62414b827f06fe 0xa44150827f0826) (w 0x15cc103843e8553 0x5e424c851d0506 0x42c19185490e4a 0x116c1ce83990846))) (q (q (w 0x104c1dd81890552 0xa4414b82a1009a 0x9fc00a878d02c2 0xa4600a86df02f3) (w 0x13c3b286b30739 0x86a027c385002a 0x86e24b852b0f32 0x13c10d84d702f9)) (q (w 0x58400f804d079a 0x8c410f829104fe 0x13e0bc8459002a 0xe8c0af842304cd) (w 0x5e637e83b482bf 0x116a0bec04f0711 0x184221824f072a 0x5e41e8815d038a)))) (q (q (q (w 0x15ba030c015003e 0x6240b0806102be 0x1860be8173009e 0x5f4030810d049d) (w 0x1e1c0af4061802a 0x57602781610ade 0x18600a80610499 0x4341a987a50371)) (q (w 0x7c0308566821b 0xf443c94061802a 0x8ac117811d02ba 0x186141801500c2) (w 0x5f4030810d0029 0x722027c04f0812 0x1022030c1c305a2 0x13c2b282870366))) (q (q (w 0x1e341c4415d802a 0x520afc01502ba 0x5e602785650ec6 0x1ba426785f700f9) (w 0xd0c3cc856b04e6 0x93c37881050646 0x19943c0801f023a 0x13c2b2815d02be)) (q (w 0x15920aec179002a 0x8ac117804f0be6 0x5720afc01502ba 0x1e4a0bcc0150dbe) (w 0x57c0bc815d02a6 0x1320aec04f0aca 0x5e4027856502a6 0x574204801502be)))))) (q (q (q (q (q (w 0x1360b183e6802b 0xd52027c0150649 0x1a6202ec56900ba 0x2320aec2570bce) (w 0x1702046c0930422 0x542e2415f802a 0x3ce079853882c7 0x9220bcc7590ae5)) (q (w 0x54121417d802a 0x70e00a83fe8373 0x10120e2c0150489 0x541c64211802a) (w 0x8ae00a85c68437 0x11fa121c015096d 0x5421e4245802a 0x93600a845c8493))) (q (q (w 0x14b212bc0150a5d 0x542984267802a 0x9fe00a85b284e7 0x822141c0150d9d) (w 0x542db4209802a 0xa4600a8522850f 0x1b1214bc0150b75 0x542da42a1802a)) (q (w 0xace00a86528553 0x78215ec015075d 0x5436e41e1802a 0xb1e00a879e858b) (w 0x12a2169c01506bd 0x540cc42db802a 0xbae00a85bc8333 0x1da147c015051d)))) (q (q (q (w 0x5425f4077802a 0xbfe00a836285fb 0x66a186c0150979 0x543ce419b802a) (w 0xa7600a829c8623 0xf2a189c0150625 0x541344325802a 0x51e00a814684d3)) (q (w 0x153a146c0150519 0x54020432d802a 0x3e600a80f88083 0x3c207ac01501e9) (w 0x540a740f1802a 0x5600a81dc829f 0x2020eec53b0b21 0x17bc3b880a50696))) (q (q (w 0xcee23b82568103 0x112a1a6c3e305d1 0x152c17e434f8646 0xd760e5822a86ab) (w 0xa760ad83e90539 0xb4a1afc1af0cc1 0x9142584363823e 0x1d406780de86cb)) (q (w 0x54e0aa8152819f 0x97c18583210ad5 0x1c620aac08f05b2 0x13540b1430b8232) (w 0xee412f86eb06cf 0xf621b6c56b0646 0x1cda0a9c28b02a6 0x1e415080410396))))) (q (q (q (q (w 0xa8616f8423085e 0x72c12b860902ad 0xb1a1b7c56b0e6e 0xdbc3de857f02c2) (w 0x1e42b582570c12 0x54c1ec85650232 0xdb415084470516 0x1b543c941538ad6)) (q (w 0x8ca150c24f04a6 0x64a119c57b0396 0xd2c1a380e50542 0x117c2b842a18686) (w 0xd0c150836d8ada 0x16e2150c32302a6 0x86c1b885590dc2 0x1bba1b7c56d050e))) (q (q (w 0xdb21b7c36f01ca 0xed41e8836f0326 0x54c1a583430542 0x72c19641538646) (w 0xd6e1bd835a8543 0x1ba21b6c2090339 0x2cc032436786ce 0xdbe1b281b88167)) (q (w 0x1b421b8c4f104e5 0x23c1ae42cf859e 0x12921bbc0b906eb 0x164c046878b095a) (w 0x79c2b580e506ee 0x236072816d0b46 0x1a941bbc1bb0ecd 0x3942d183f306f3)))) (q (q (q (w 0xb240dd8412870b 0x10c412e874900d2 0x3942d183f30236 0x162c076856280d3) (w 0xc240e5826881db 0x1d24076824906ba 0x2341c28069060a 0x5b42d1856b07e6)) (q (w 0x1d2418a408d81ca 0x3940b685a307e6 0x5b41bc808d0846 0x23607285a307e6) (w 0xa2c142811508b5 0x186c1f98749046a 0x98412e41158236 0x5b61ac82fb06b6))) (q (q (w 0x5bc20883bb05d5 0x454076816d08b6 0x46c04683230c36 0x23607285a307e6) (w 0x89c11782350629 0x39411340ed81ca 0x1a8c34e416d811a 0x11c03a8036844f)) (q (w 0x116c1828733062a 0xe0418a407581ca 0x105c352806900ea 0x5b42d183f306ee) (w 0x16c072808d01da 0x1a60f380e50b46 0x39433784b306a5 0x1a43c6831480eb)))))))) (q (q (q (q (q (q (q (w 0x7541e982ce811b 0x1e34046876707e6 0x1a6034807500d2 0x10b416581110e99) (w 0x8d41f9837f08b6 0x127c0b5859480eb 0x1594010824d050e 0x13ec15681890352)) (q (w 0x79c19184430222 0x116c2168069022e 0x1ae41af402187e6 0x1060e58040811b) (w 0x1e3a046c08d0ad6 0x3b608b87470352 0x18241af806f0ad5 0x3b404682570e46))) (q (q (w 0x116c211842d0042 0x1d411a83f303ce 0xfcc39183828043 0xaa42b6408d8042) (w 0x1a404682ad06d6 0x454010c02100ea 0xe0c351869e80eb 0x11a4115408d87e6)) (q (w 0xc7404781cb03ce 0x116c21180408223 0x1061f98235011a 0x1f0c02081110ad5) (w 0x46c21882f700ea 0x8d4046845b0042 0x106010857307e6 0x161a03ac16b0b39)))) (q (q (q (w 0x127c03a812b02d6 0xd842b28189049a 0x1a43e180410e62 0x2ec18e40218042) (w 0x23c0f285af0083 0x104c02f82c906ba 0x841f981130376 0xb4020405f8f86)) (q (w 0x104416583750d6a 0xfc25583610826 0xb61f9805f068a 0x8401fc7990541) (w 0xcec38d40418aca 0x1c3439c8271023e 0x10401683f30352 0xb60f387c300b6))) (q (q (w 0x15942ae80c50541 0x79c0c481a906aa 0x17e12f80148083 0x33438d811f0772) (w 0xab412684a703ce 0xfcc02083610826 0xb4010804180d2 0x1f0c020402d8f86)) (q (w 0x5d414840418042 0x93417e84a70e36 0x92c162858480eb 0x3c42cc408d8aba) (w 0x1d410285370496 0x8403481e7011a 0xb6020802d0f86 0xfe0d4803f0ac9))))) (q (q (q (q (w 0xfc20982ad0059 0x1c42016c02107e6 0x9cc17f861d0056 0x8408b801902b6) (w 0xfcc0f3802d01da 0x1c4428f84b88033 0x642b282a104ae 0x3b401084110776)) (q (w 0x660f383f3005a 0x584388812905a5 0x6240d485650542 0xb407680210032) (w 0x10aa00cc1e707e6 0x11d428a84f503d2 0x860ff82010912 0xb60f6843703d5))) (q (q (w 0x93a01fc0830ecd 0x362020c23101ca 0x1040c940698182 0x20e227807586fe) (w 0x24c26d80ad0289 0xb343b4856b018a 0x179c2a480e70ab2 0x1d41b580e506f6)) (q (w 0x20e041801f0ace 0x20c046c0eb0ad9 0xa24039407580ea 0xe4c249807501ca) (w 0x124c2f381db0e12 0x1ce03a870906f6 0x1ce039824100e9 0x168203ac2050389)))) (q (q (q (w 0x1daa041c68f04ee 0x16c0c040a98152 0x732056c5710ad2 0xedc2b740938126) (w 0x47c12f83a70776 0x81c04981d305d6 0x135412684a70a92 0x10cc2b5813f02c6)) (q (w 0x9a409183668127 0xea418d84208177 0x3360798568818b 0x159206cc0710649) (w 0x3a418640eb8cae 0x3b60a7857281d3 0xe1c0fb82790029 0x3ce0e7807881e3))) (q (q (w 0x2141a280ff0171 0x1da41bd839c8173 0x446302865681ff 0x1db2003c0070069) (w 0x4cc2b5403586e2 0x15602a87008227 0xce10b80330431 0x11e023823501c5)) (q (w 0x11f43c5823b042d 0x72c12b824d08ee 0x45e13282b2822b 0x173c19183bb0e89) (w 0x46e122845f02be 0xe440eb827d0789 0x12c4273823702fa 0x132c15782a68247)))))) (q (q (q (q (q (w 0x70416a412982c6 0x51601280bc8267 0x5ae1cf86b90dfd 0x394231868901cd) (w 0x15b20b6c1010ada 0x1902080c0dd0202 0x5d61a0862d0bce 0x5d41cd82f30bcd)) (q (w 0x394080808d02eb 0xdf435c8768811b 0xb8407380e50dfe 0x19f42b740e7811a) (w 0x1144123817b04be 0x127c29c85710f0e 0x58c12683bb0996 0x15cc103872505d6))) (q (q (w 0xe6c05f83230686 0x159404682e101ce 0x159c072854902da 0x5ac1cd408d803e) (w 0x1cc1cd40bf868a 0x23405f834500e7 0x11c08e40bf81ca 0xa540464047810a)) (q (w 0xd240518026811b 0x2340208708804f 0x121c04d408d817e 0xa7c03140bf8002) (w 0x374066406380ce 0x39e07282b080cf 0x394073839f0ecd 0xe7c0c940e7811a)))) (q (q (q (w 0x23407280e70203 0x234072810081cf 0x1bfc06a80268203 0x5143b340278742) (w 0x39c08080a3004e 0xc52013c08d01ca 0x2340728027073e 0x9400b8064804f)) (q (w 0xc542d7804901ca 0x9c1a2808d0ece 0x113c0338192802f 0x5e0468017004f) (w 0x124c1a286ff0735 0x23407280cd0ece 0x113a06ac0170512 0x940c980e781ba))) (q (q (w 0x113a06ac08d01aa 0x2f2033c08d00ce 0x39403380a3068a 0x28c05e406781aa) (w 0x394046819301aa 0x5c42b440bd80ce 0x21c08e81ad0aca 0xc540c980e5016a)) (q (w 0x9bc031816f0ece 0x35415680e50036 0x7942d7834b0146 0x1d9c0c980bd067e) (w 0x6e046801700ce 0x23403386ad0325 0x2f4002801b0dc6 0xd642d7829f019e))))) (q (q (q (q (w 0x19c0c98315017a 0x2340728003002e 0xb9c04680e6802f 0xb6c11d835c8037) (w 0xd1407281e280c7 0x23400d80cd0926 0xa7c16e82e88037 0xba2033c25b0536)) (q (w 0x17a033c06700fe 0x19c190405f855a 0x16bc19f831501ca 0xfba033c08d0326) (w 0x87c01c836f0312 0x159c01b80db040a 0x2c4052809f015e 0x17c18a80e500ce))) (q (q (w 0xa7c1ac834b0ae6 0x23400d81930b5e 0xbd4236806280cf 0x39418f8319011e) (w 0x5fc2b240a38112 0x17c033869c815f 0x5c00480450146 0x1aa42b38767062a)) (q (w 0x6c0c9805f00ce 0x27c18f40a3811a 0x64c02f80670146 0x2342b4808d0036) (w 0x19e046856880bf 0x89a013c08d004d 0x1c1a051c62b04b2 0x15c415187890086)))) (q (q (q (w 0x16bc0ec83830092 0x22021c33f0692 0x61c18f8053013e 0x1e24335811f04be) (w 0x159402180a30ae2 0xf840ad816107d2 0xc5400b83a30056 0xce431285730ece)) (q (w 0x2342b782570a3e 0x6e013805f0036 0xd2c1ee87610bad 0x1c5405b81ae804f) (w 0x9c04f808505ca 0xd2c3b38315002e 0x1ed2013c08d0326 0xb9418e825d00fe))) (q (q (w 0x9a015c09f010a 0x17c00d80e50346 0x9e1a480b68037 0x132c27081ef0ad9) (w 0x1fc190825f02c6 0xac06d83450182 0x9c12e83830092 0x214172809f01ca)) (q (w 0x9c05c8766804f 0x27c0c2809f011a 0x17c33b4027811a 0x6c13683828057) (w 0x10e046802b062a 0x38c18e808905d1 0xb6c031821f011e 0x1b2c06f404981ca))))))) (q (q (q (q (q (q (w 0x159c03380490182 0x11407286e50d82 0xc5400b80270012 0x23401580430ece) (w 0x4405f401b8036 0x1242e8878b018e 0x159c03381cb040a 0x11401780ab060e)) (q (w 0xc5400b80270012 0x93425380430ece 0xba2017c08d0056 0x394052831d0ab6) (w 0x234013802b062a 0x6c01785728057 0x6d42b2401b8056 0x38c01c80b28057))) (q (q (w 0x1d9c18a80e500b2 0x1141a4805f0706 0xc5400b80270012 0x23400d83450ece) (w 0xe61c18314805f 0xe415183e90c45 0xc5402283390c4a 0xf402985650ece)) (q (w 0xcfc1a4825d00be 0x1d9c00b80270012 0xe6046801b068a 0xe403280290d95) (w 0x1d9c0048045005e 0x9c00d8345062a 0x17c00b808d01ca 0x5c07f8192802f)))) (q (q (q (w 0x5e04680e500be 0xc8c2f8845f0aa9 0x6e00b844d0bae 0x9e143864f05d5) (w 0x36006800f052d 0x8da007c2230a7d 0xa0c2b740298446 0x624013402f8ad6)) (q (w 0x16c1fe85708073 0xa1a01ec5690ae6 0x187c0164043857e 0x12610780e8805b) (w 0x72029c32f0981 0x48c108401d836a 0x159202cc509056e 0x684016405f8582))) (q (q (w 0x162031c2230442 0x7ea014c4b10052 0x1b1c3554059862e 0x18c03a40658532) (w 0x1594054801280c7 0x1fe0a7856a80cf 0x2a438a866d0285 0x8143dd8062810b)) (q (w 0x166c2bf81cb0256 0x95c23b82450962 0x10ac109831080c7 0x88411184750a2e) (w 0xd2046c2570c12 0xbf4046814d0292 0x13a01ac3a3051a 0xea409684390022))))) (q (q (q (q (w 0x2361d18265052e 0x60c168800700ad 0x22c1ed829d082a 0x4641bf849104b2) (w 0x40c070400787e2 0x5441f581c280af 0x151c09982148117 0xcf40ac409f8792)) (q (w 0xf2404f81e50502 0x1bc409e8078813f 0x16602c83b88147 0x1112058c3470b41) (w 0xb6434140b38ec2 0x94a05ac6610892 0xfc08e40b7820a 0x94c0d581b1034a))) (q (q (w 0xccc021403f81ca 0x584163856e8087 0x2f621d80ec8173 0x130421383ed08e9) (w 0x1abc20e82ef0caa 0x14341de80430782 0x15cc0e583a308be 0x58c274856f0ae2)) (q (w 0x182428f82450a12 0x10e133862504ae 0x634193800d0139 0x108c16c80b30ad6) (w 0x134357841d0842 0x117c28683a30646 0x132c2b785710396 0x95c304816309d2)))) (q (q (q (w 0x10c006c2670c4a 0x132c13580f08087 0x1964171404d82c6 0x159425083f4813b) (w 0x93424f847d0eea 0x159c04e80bf8396 0x3f4171409d803e 0xcd402640c1813a)) (q (w 0xe9406085490656 0xaa42b8845f0086 0x1c6a021c56d0876 0x195c08f876d086a) (w 0x72c2b2841d0366 0x129c2b780b90746 0x95c304851f049a 0xb12026c0190b1e))) (q (q (w 0x3f429c85590572 0x1a9a04ec09d020e 0xbac15685390776 0x5e4103821d01ea) (w 0x1e342c7809d0a92 0x10e2b680430032 0x1a2c1f682790bc9 0x15ac07f82ad0386)) (q (w 0x10740ab8425084e 0x72c092866b0116 0x14241de87890746 0x95c304851f048a) (w 0x22e2b782670c4a 0x72c3c5808f0189 0x147c12684a70746 0x15ac04ec2570c12)))))) (q (q (q (q (q (w 0x81c1238323027e 0xef4045810b0a92 0x22e2b8856f0ae6 0x1ec1a640c18086) (w 0x97c1a1831f0632 0xaec18982a50ad6 0x15c42b7810d0a72 0x30403dc1630996)) (q (w 0x1a72026c04d0086 0xb5c00a825f0b7e 0x30607f8175055a 0x1e642a4822904a1) (w 0x15cc0e5807d0486 0x3042b5816309c2 0xb642df83188183 0xa941b4809304be))) (q (q (w 0x42c08287990efe 0x58c26584e10182 0x1592060c5710ae6 0x1cc42b240c5827a) (w 0xee01d8564818f 0x1592067c7790ac9 0x4442b240d58baa 0x37e0fe856481b7)) (q (w 0x1592070c17303bd 0x1cec2b240e388ce 0x346068856481cf 0x1592074c1690ac9) (w 0x5cc0ee40ed833e 0x3d609d856481e3 0x159202ac0550ac9 0x12ec2b24007800e)))) (q (q (q (w 0x28e051856481fb 0x1592042c0850ac9 0x742b240ff8d62 0x2a60548564803b) (w 0x15aa01fc03f0ac9 0xb7c05d4101802e 0xfe01f80428177 0x41e1e786db0891)) (q (w 0xaf406980410ab1 0x10c01f81cb0542 0x22c01fc01f0ace 0x10602680e5017e) (w 0x10e02080c1007d 0x1c9430a872f0555 0x58c26580610f72 0x10401f824d093e))) (q (q (w 0xc3c07540418086 0x1e6438d82a1023e 0x4140858549040e 0x93425385730082) (w 0x1060218019007e 0x55405b879906d1 0x47c19281f10312 0x97c1d983b90776)) (q (w 0x142400a84e1094e 0x9140e58163049a 0xfc2b885390576 0x10401f810d00f6) (w 0x7c2b380410f1a 0xc8c0258558802b 0xa34123805d044a 0x1ca00fc5690ae2))))) (q (q (q (q (w 0x152201fc0e503c6 0x113a020c5590c4e 0xd5c31780cd0a4e 0x542b44043807e) (w 0x13608180ca8097 0x15cc2b683290079 0xf601e856c80bb 0x88c11081490059)) (q (w 0x129c14682fd0e36 0xca016c1cb049a 0x125423784830446 0xf0c213871b025e) (w 0x14ac2538097012a 0x93411582eb0492 0xce0e580150672 0xc8c01f40618652))) (q (q (w 0x79c23481010066 0x7c2019c0150ad2 0x113201fc097024e 0x9ea039c351020e) (w 0xef404e407b833a 0xf42b8856b0646 0x15cc2b7805b00ba 0x15b201ec1e7002a)) (q (w 0x1ef2006c03d001a 0x34080856f0746 0x1672006c2570c12 0xe8c2b7403d80c6) (w 0x18e1a180b280bb 0x19ac1e0842704c5 0xb6417680630b16 0x108421183ed07d6)))) (q (q (q (w 0x18341198135091e 0x147c0f385870b12 0x22e12b86090396 0x542b9805b003d) (w 0x55c2b5401f83ce 0x25e12b86090396 0x7e0f3801f0079 0x108c00f8063012d)) (q (w 0x174210841d05b2 0x22c12b86090396 0x15a006c015001a 0x1d42b9401f843e) (w 0x40201ec2450962 0x95c304805782ae 0x16a006c00d0396 0xe9401681e7002a))) (q (q (w 0xa411c83de80bb 0x10742b885090caa 0x15b42a485ef0846 0x9140f3801b0776) (w 0x95c304824d08fa 0xb410182050396 0x34025805d074a 0xe4403d80288037)) (q (w 0x15c42a480730526 0x139c00d856b0ada 0x80c0ff8205048a 0x12c02e83a5005a) (w 0x3bc29c401b801a 0x15241ab82e7089a 0x80c12285090ae2 0x12c016805d0036)))))))))) (w 0xdc00d074a 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,337600155786444572838870147504863146197038),(6,16108011575),(7,50180425807610790001522565350305423402),(9,1035928528602734689),(10,193),(11,1761313),(12,16174653495),(13,131945086697504),(14,1085494516071407662),(15,1080987616164323389),(16,61484056204829929571723992932211417132),(17,75264524637605817979953352),(19,72844274430684240670031904),(20,1020098864315165366543146418208),(21,132503030603822),(23,15436791896),(25,68006541974351565465960481),(26,540488584495824928),(27,8117414157133615890578),(28,72842245180744791612596256),(29,96768164454446),(30,1116928445742768160),(31,11437373169107428827143),(32,136904297381912),(33,136904298725409),(35,544748025146276650297196699793),(36,1441218405574352921),(37,64),(38,136904298438801),(39,56630755123222),(41,15053088153034193207368),(42,1085458779393286190),(43,203425086586913),(44,1040449725584040102),(45,136352328237113),(46,9150625427811679453216),(47,1117024664486862894),(48,2454451367321918077611993683386414),(50,111233498869980764893323341),(51,8486470648439713308718),(52,6936696433976766726171),(55,203417436479543),(56,131954281414705),(59,9150666050926625734753),(60,12282396838),(62,23220379674),(63,963836847220981792),(64,136903627563161),(65,136905372786902),(66,1035946124077350958),(70,7261830583424204279840980634812456),(72,136349642924089),(73,117657945710647),(79,136905372786833),(81,1121523315305275438),(84,118209782013998),(86,9150666030035836985376),(87,792727004046802990),(88,136905372655817),(90,111834825828848581998084194),(92,1884207),(93,136895036538902),(94,1117024655493488672),(97,172633795076146),(98,127005875298350),(99,1117025214175485998),(101,1121520013012082833),(102,105563317993505),(103,74962293209700666021568558),(104,435807185773817442327222870062),(106,127558852468782),(107,12685074598),(108,1657456617153757288),(109,96768567074862),(110,123709487816849),(111,7932924208293585436718),(112,1035928531690127407),(113,824257699667869742),(115,80274080784430),(116,98967925956654),(117,96768567328814),(118,100615582703662),(120,91280983579209279060885518),(121,12282282131),(122,824250549150687278),(124,224306881888281),(126,12282306606),(127,792724804016930862),(128,704545),(135,16712081580),(137,188031925141526),(138,292764215167688726),(139,6912925710),(141,4169401053807041183776),(148,6510190606),(149,544971292731113504),(152,6125540256393235927987932551790632),(155,100616656593031),(156,8892371075658583056529),(159,136349643120727),(163,4362420253),(165,1612345298024603689),(169,136905305563302),(174,1085491215993086097),(175,62129386946608),(177,428),(184,9150666050919712956463),(187,11142342363015744405542),(188,136349643186265),(190,1441187618644951072),(192,508942495779250208),(199,100617461899411),(201,123158188458017),(204,62129386676241),(205,117277610963797497126060049),(211,1585333595798052896),(219,1035946675981140177),(220,1441187618913452080),(222,166042363101231),(223,11142698173774585741350),(228,1085491219214500000),(240,35738154827808),(249,127005875159086),(260,1441187618443493401),(269,53332488683552),(270,1117015858796429344),(277,30790016974870),(278,23220944988),(290,413),(291,544997684231733304),(292,66528238829624),(294,432),(298,36271058496239748084465688),(299,420),(307,416),(312,127007955665030),(313,424),(319,753746),(326,35738154893344),(327,292764765259038737),(331,6912786470),(336,3691372570),(340,53332488618016),(346,132506251927705),(350,4026941487),(353,3506368),(363,131955691233424),(371,15100747921),(373,66527433523256),(380,1657386792259166225),(382,35737886392352),(385,1085495069049012400),(389,136905305669813),(394,123158188490785),(402,1657456613932204080),(406,3355828250),(408,43983686721550),(412,3408064),(423,136905574121561),(432,1117025214175510701),(433,91812442529834),(434,321),(438,123624471480745502536106009),(439,35738154893360),(441,1837521980522823709),(449,14832697501),(479,36573880323514957748928556),(483,1121520016233332893),(512,13577312604388260847663),(524,126456723046450),(541,16106922065),(544,113643491624268673533354039),(551,105563586494497),(552,1504264402646474766),(555,136905574064281),(559,62128917250080),(568,213308745809960),(570,224853617901608),(572,3481969),(574,3547451),(578,3186967),(582,3186983),(585,105563586428961),(589,85771571175457),(591,3547439),(595,3547447),(608,224306009833544),(613,3514703),(618,3514711),(624,3514715),(628,3514721),(632,3481959),(645,127005874331694),(649,3210111812980367835146),(652,127005875183751),(655,3449191),(658,1085491220019650705),(670,8855486620552029077654),(675,1121528813870252205),(698,183626025934918),(725,16443138194),(741,166029477404686),(744,11437526296992653131814),(748,3481935),(753,1013428677642551441),(754,3099395317540793450536),(756,3481903),(772,3449203),(776,1918659564040838266886),(777,3416435),(785,24294293551),(786,3416427),(788,1085497268072161425),(794,123709555318944),(802,1666530880309051419),(805,1121520017039089872),(820,1540287703315832914),(829,96718234826095207838384153),(843,15571148839),(844,123709823328401),(855,199018182058061),(869,12684951709),(875,16711876821),(888,16711876789),(893,1013428126947156118),(905,98416425255046),(909,170428060852262),(914,9664061455),(917,15435751495),(926,1085494517279621265),(933,436884901674221593),(938,16711819465),(947,123158188392481),(955,508942496047685664),(961,118209782145048),(965,170428060852246),(971,544988887400448032),(980,1360122824748253201),(987,6678442016945168629896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2387094,get4 s2387094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2387094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x16c2b680610ae1 0xe940f380150ae6 0x6c080804b001a 0x15c40198572805b) (w 0x15d403285128067 0x1f4178856d0192 0x1bc05d827f012a 0x34016857105be)) (q (w 0x132c12285090202 0x6c0e5816309c2 0xca016c2570c12 0xe9400a802d0086) (w 0x2b200dc01b001a 0xa42b6402d802a 0x12c12283a5032e 0x3400d802d0866))) (q (q (w 0x102006c57103ce 0x12c43bb867b044a 0x79c0168571048a 0x3600d804b001a) (w 0x88c04a81210c21 0xc408a81770442 0x58415082bd0b96 0x72c01f849f032e)) (q (w 0x15c4080824d094e 0x36006801b0096 0x26a00dc2f1077d 0x11c401384850652) (w 0xf409582230312 0x93425385d10022 0x4600681cb0456 0x494210806d00ae)))) (q (q (q (w 0x10642b784270746 0x79c02d822b0ada 0x129c2e882570c12 0x12c00a8573049a) (w 0xac07540298396 0x174408f805d0ece 0x15cc006824d094e 0xe2016c1cb002a)) (q (w 0xa407b874b066e 0x340258019005a 0x15cc0f3805b0ada 0x6240754029802a) (w 0xb62e8812b023e 0x16741d180210069 0xfe401e8223005a 0x934253804b0032))) (q (q (w 0x72c12b86090a3e 0x86025805d001a 0x24c23e82b50185 0x15cc0108017049a) (w 0xa40e5800d0096 0x9c19b80108043 0x15cc150878b00d6 0xa34110824d094e)) (q (w 0x16c17e81910312 0x8400a800d03ce 0x1a5c38d40118096 0xeec12684a70172) (w 0x15b400881010882 0x15cc0f3805b0096 0x5401082450a36 0xa61bf85248023))))) (q (q (q (q (w 0x51c3d485390ab2 0x584126849f0022 0x46010804b001a 0x440068019021d) (w 0xb4401581c8801b 0x6615a84928023 0x58c270864500f9 0x99c31282570c12)) (q (w 0x884007402185be 0x9343bb8181093e 0x342b3400f832e 0xb60cb811a8057) (w 0x2f402f80670ad5 0xdb426040318ae6 0x1abc05a827504aa 0x10cc2b8856f0746))) (q (q (w 0xc8c12284b1060e 0x1c4c06f403385de 0x31402c803b063a 0x184c19181890066) (w 0x117c154811b0c4a 0x15c415b80150672 0x12c2b680a90062 0x47c03c40338056)) (q (w 0x15bc39582970073 0x117c19186f10146 0xc42b880330ad6 0xadc016802b0ada) (w 0xb602585710ada 0x15ac01782e7027d 0x14e4015802d010a 0x14242b983bd05f2)))) (q (q (q (w 0x15a42b8856f048a 0x3742ac402f802a 0x23c08987830092 0x135417c8539005e) (w 0x58c1de84b10a12 0x15cc2b48571048a 0xac00a802d0ade 0x3f429e844c805f)) (q (w 0xb4017802b0686 0xdac1bf822c8063 0x1b5c17481b70c96 0x58c2708031014e) (w 0xb401783430056 0xa5c18580388063 0xc42b5802b0e56 0x91a017c56f005e))) (q (q (w 0xb9c2b98091027e 0x24417385388063 0x15c41de81810332 0x542b9856f0ad2) (w 0x1142019c02f005a 0x14e419280f1074e 0x8942ac804d0e4a 0x15bc2b881970eee)) (q (w 0x11e42f485d90096 0xb400a803304e6 0x17c2b3402d805e 0xce016802f801a) (w 0xb406281530145 0x3a019c0330056 0x342b483a502c2 0x15c40168033002a)))))) (q (q (q (q (q (w 0x3440b280ae801f 0xc07380e901ea 0x28401287b7000a 0x5c4072800d0ace) (w 0xc543b3843b00ee 0x342b3856d0326 0x542b98569001e 0x15a401881008007)) (q (w 0xc00780150ade 0xc28480d88007 0x15cc2b783bd048a 0x8841b74003802a) (w 0xfb41e181310416 0x65c200816102be 0x9cc23c85e9005e 0x15cc006856d0876))) (q (q (w 0xc1d280150ad2 0x24400f81b8805b 0x9142588569089e 0x65c1738015001e) (w 0x542b4802d005e 0x6f406a401f8006 0x9cc0af85e90776 0x7c03885390576)) (q (w 0x5400685670006 0xd3c02740038ae2 0x3cc1dd808f0b56 0x47c1d481fb03ea) (w 0x13c413282970746 0xc080856f04e6 0x7e006800f0ace 0x9409b87b701c1)))) (q (q (q (w 0xc042f1402d8142 0x113c1ab84570d32 0x18d412e402f8196 0xf1c1ab82d70eaa) (w 0x543b38493019a 0xc6007800301ca 0x5c06280ed04e1 0x159c00a8193003e)) (q (w 0xcb2019c00d001e 0x240e3804500d2 0x1e40fa80f3010e 0x5840df811f01ae) (w 0xc400f80e50a32 0x342b38193062a 0x15c413985e90066 0x742004c015001e))) (q (q (w 0x28401281f90f6e 0x159c07280050282 0xbc0044005801a 0xc07280150062) (w 0x3d402a4003801e 0x3401685668013 0x342b380130012 0x15cc00182b50ada)) (q (w 0x3400e8566801f 0x224218401f8006 0x1b2c01b845b010e 0x940c78046804b) (w 0x188c1f486290706 0x7c00685670272 0x3c19c86250006 0xa4001400f802a))))) (q (q (q (q (w 0x884157801a803f 0x86c12482eb0316 0x15cc17e828d043a 0x6e00980090ada) (w 0x15bc00f856d02f2 0x342b385730006 0x542b4800f0122 0x15b40bc8026803f)) (q (w 0x62439e83830a4a 0x96048857305fa 0x15a4001800f003e 0x6c2b7400f802a) (w 0x342b385730006 0x15b40bc85690122 0x3c07d80150206 0xc00780fb004a))) (q (q (w 0x4a007c0150ad2 0x342b3856d01da 0xc15a801b8ae6 0x33c003856c803f) (w 0x36c07580e30026 0xa340c4821f06c2 0xc00f809105fa 0x15a400685670ae6)) (q (w 0xcbc2f24007802a 0x82c10682230666 0x4a40f0821d003f 0xae40ca8573051e) (w 0x15a429c87250ada 0x2441474025802a 0x1c01282b5004f 0x3c29c85690006)))) (q (q (q (w 0x2940f94007802a 0xae403f800d0ace 0x14e42b982b50ada 0x960038003001e) (w 0x5f40c480ff03e5 0x159c06280150ad2 0x940488365001a 0x54003800f0ad2)) (q (w 0x4a400f81e0800f 0x15b42b9821d05fa 0xc15a856d0572 0x15a400381950e4a) (w 0x9c00a800f0a72 0x15a40078539000e 0x240094007802a 0x3e084815c8013))) (q (q (w 0x1bea004c0090ada 0x15ac14b80a504be 0x31c075808d023e 0x83413984f10ade) (w 0x66c24681e10312 0x342b380090a72 0x91425885730006 0x15a414680910036)) (q (w 0x542b48225002a 0x89428581e08037 0x1c2ac801b0ad2 0x6e00680150ace) (w 0x1e5c10d82af00a5 0x3c2b681a706e6 0x6540c5853908ea 0x784274820b041a))))))) (q (q (q (q (w 0x15cc00182c3051a 0x24400a8569044a 0x1c2ac8225051a 0x1e00a801b0ad2) (w 0x2400cc0190ecd 0x542b385730006 0x332004c007001a 0xc00a81930022)) (q (w 0x74001401181ca 0xc00880090032 0x1c00680150ace 0x402881168013) (w 0x19a40368099090e 0x54161804f09aa 0xca40058101001a 0x159c2b9856d0026))) (q (q (w 0x240038101001a 0x126a000c0ab0ade 0x4005c2b5001e 0x1c00a85690006) (w 0x334014844e8003 0xc000800f8326 0xc0a000c015000e 0xbac0dc83bb0312)) (q (w 0x91425880030ad2 0x4600a85730652 0x5c0b0836304e1 0x4411f80050027) (w 0xc5400b81010ad2 0x1600a87670ada 0xeec00981410769 0x1411e823b05d6)))) (q (q (q (w 0xca400685670ad2 0x542b981010ada 0x542b480030016 0x3c0008009000e) (w 0x60018015000e 0x59c01a814b08e9 0x10cc07c810f0746 0x12c4104827309e2)) (q (w 0x15bc00a8569048a 0x159c00180810a92 0x8a002c001001a 0x15b41a180030162) (w 0x82002c001000a 0x15ac003c56f0746 0x3540154005800a 0xcc2004c0030792))) (q (w 0x14e439282ad032a 0xc087809f0a8e 0x1400480150ad2 0x1c08040058002) (w 0x5c0414007800a 0xc0038001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h92 h95 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u37 := (R u53 (R u45 (R u39 Z1866 39) 45) 53)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387094 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1399,(R Z2881 u55 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),Z3397,(R u65 Z452 65)⟩,⟨Z817,(R u98 Z2160 98),Z3810,Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2374 126),Z4048,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1501 29),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z130 65)⟩,⟨Z546,(R u98 Z1948 98),Z3574,Z546⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3864,Z922⟩,⟨Z1200,(R Z2487 u128 128),Z1200,Z1200⟩⟩,⟨⟨Z261,(R Z1627 u31 31),(R Z3096 u59 59),Z261⟩,⟨Z618,Z2030,Z3641,Z618⟩,⟨Z963,Z2254,Z3909,Z963⟩,⟨Z1227,Z2656,Z1227,Z1227⟩⟩,⟨⟨Z399,(R u39 Z1751 39),(R u63 Z3270 63),Z399⟩,⟨Z722,(R u57 Z2080 57),Z3739,Z722⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u45 Z2283 45),Z3955,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u82 Z1331 82),(R (R (R u53 (R Z2721 u37 37) 53) u55 55) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1406,Z2898,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z498,(R u98 Z1838 98),Z3488,Z498⟩,⟨Z821,Z2174,Z3826,Z821⟩,⟨Z1182,Z2449,Z4075,Z1182⟩⟩,⟨⟨Z184,Z1538,(R u57 Z2975 57),Z184⟩,⟨Z558,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3591,Z558⟩,⟨Z935,Z2229,Z3880,Z935⟩,⟨Z1212,(R (R Z2615 u55 55) u59 59),Z1212,Z1212⟩⟩,⟨⟨Z288,(R Z1631 u31 31),(R (R (R Z3120 u92 92) u123 123) u128 128),Z288⟩,⟨(R u45 (R u29 Z638 29) 45),Z2053,Z3684,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u18 Z971 18),Z2258,(R (R Z3919 u15 15) u79 79),(R u18 Z971 18)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2678,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z406,(R u39 Z1765 39),(R u63 Z3274 63),Z406⟩,⟨Z789,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3762,Z789⟩,⟨(R u18 Z1094 18),(R (R (R u45 (R Z2302 u37 37) 45) u47 47) u61 61),(R (R Z3966 u15 15) u79 79),(R u18 Z1094 18)⟩,⟨Z1343,Z2753,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1414,(R (R Z2907 u119 119) u128 128),(R u1 Z102 1)⟩,⟨Z516,(R (R (R (R Z1904 u97 97) u103 103) u109 109) u117 117),Z3496,Z516⟩,⟨(R Z825 u79 79),(R (R Z2195 u47 47) u59 59),Z3837,(R Z825 u79 79)⟩,⟨Z1187,(R Z2460 u47 47),Z4120,Z1187⟩⟩,⟨⟨(R u1 Z205 1),(R u126 Z1542 126),(R (R Z3015 u114 114) u121 121),(R u1 Z205 1)⟩,⟨Z600,(R u39 Z2015 39),Z3614,Z600⟩,⟨(R Z941 u17 17),Z2236,Z3884,(R Z941 u17 17)⟩,⟨Z1216,Z2630,Z1216,Z1216⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1656 u95 95) u128 128),(R u126 (R u125 Z3209 125) 126),(R u39 Z316 39)⟩,⟨Z671,Z2057,Z3719,Z671⟩,⟨(R u82 Z997 82),Z2265,Z3931,(R u82 Z997 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2682,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z429,(R (R Z1794 u97 97) u103 103),Z3323,Z429⟩,⟨Z793,(R u34 Z2134 34),Z3789,Z793⟩,⟨(R u82 Z1115 82),(R u45 Z2333 45),(R (R Z3977 u15 15) u79 79),(R u82 Z1115 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u126 Z2793 126),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u57 Z2932 57),(R u65 Z126 65)⟩,⟨(R Z533 u15 15),(R u34 Z1922 34),Z3539,(R Z533 u15 15)⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3854,(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2482 u111 111) u128 128),Z4139,Z1192⟩⟩,⟨⟨(R u65 Z231 65),Z1617,Z3091,(R u65 Z231 65)⟩,⟨(R Z614 u92 92),(R u39 Z2020 39),Z3632,(R Z614 u92 92)⟩,⟨Z952,Z2247,(R (R Z3897 u15 15) u79 79),Z952⟩,⟨Z1223,(R (R (R Z2646 u113 113) u119 119) u123 123),Z1223,Z1223⟩⟩,⟨⟨Z377,(R u98 Z1736 98),(R u126 (R u125 Z3213 125) 126),Z377⟩,⟨Z718,Z2064,Z3733,Z718⟩,⟨(R Z1021 u92 92),Z2269,(R (R Z3940 u15 15) u79 79),(R Z1021 u92 92)⟩,⟨(R u18 Z1303 18),(R Z2696 u114 114),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1801 34),Z3335,(R u65 Z446 65)⟩,⟨Z797,(R u98 Z2152 98),Z3805,Z797⟩,⟨(R (R Z1153 u31 31) u55 55),Z2368,Z4032,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2859,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1400,(R Z2883 u55 55),(R u65 Z24 65)⟩,⟨Z460,(R u98 Z1828 98),Z3403,Z460⟩,⟨Z818,(R u98 Z2161 98),Z3813,Z818⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2375 126),Z4068,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u29 Z1502 29),Z2965,Z158⟩,⟨Z547,Z1955,Z3575,Z547⟩,⟨Z924,Z2223,Z3866,Z924⟩,⟨Z1202,(R u57 (R u53 Z2499 53) 57),Z1202,Z1202⟩⟩,⟨⟨Z262,(R Z1628 u31 31),Z3111,Z262⟩,⟨(R u29 Z624 29),Z2031,Z3642,(R u29 Z624 29)⟩,⟨(R Z964 u81 81),Z2255,Z3912,(R Z964 u81 81)⟩,⟨Z1228,Z2665,Z1228,Z1228⟩⟩,⟨⟨Z400,(R u39 Z1752 39),(R u63 Z3271 63),Z400⟩,⟨Z723,(R u57 (R u45 Z2083 45) 57),Z3741,Z723⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R (R u45 (R Z2297 u37 37) 45) u47 47) u61 61),Z3959,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u82 Z1332 82),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z88,Z1407,Z2901,Z88⟩,⟨Z504,(R u98 Z1839 98),Z3489,Z504⟩,⟨Z822,Z2185,Z3829,Z822⟩,⟨Z1184,Z2450,Z4077,Z1184⟩⟩,⟨⟨Z185,(R u126 Z1539 126),(R (R Z2991 u50 50) u62 62),Z185⟩,⟨Z565,(R (R (R u39 (R Z1984 u37 37) 39) u47 47) u55 55),Z3594,Z565⟩,⟨Z936,Z2230,Z3881,Z936⟩,⟨Z1213,(R (R Z2616 u55 55) u59 59),Z1213,Z1213⟩⟩,⟨⟨Z300,Z1646,(R (R Z3121 u92 92) u123 123),Z300⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z2054,Z3686,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z972 18),Z2259,Z3923,(R u18 Z972 18)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2679,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1770 u33 33),Z3317,(R u1 Z417 1)⟩,⟨Z790,(R u34 Z2122 34),Z3763,Z790⟩,⟨(R u82 Z1103 82),Z2329,(R (R Z3970 u15 15) u79 79),(R u82 Z1103 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u53 Z2756 53),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u29 Z1452 29),(R (R Z2909 u119 119) u128 128),(R u1 Z103 1)⟩,⟨Z522,Z1905,Z3498,Z522⟩,⟨(R Z827 u79 79),(R (R Z2196 u47 47) u59 59),Z3845,(R Z827 u79 79)⟩,⟨Z1188,Z2472,Z4122,Z1188⟩⟩,⟨⟨(R u1 Z211 1),(R u126 Z1545 126),Z3071,(R u1 Z211 1)⟩,⟨Z606,(R u39 Z2016 39),Z3618,Z606⟩,⟨Z948,Z2240,Z3885,Z948⟩,⟨Z1217,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1217,Z1217⟩⟩,⟨⟨Z329,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u126 (R u125 Z3210 125) 126),Z329⟩,⟨Z674,(R Z2058 u103 103),Z3721,Z674⟩,⟨(R u82 Z1000 82),Z2266,Z3934,(R u82 Z1000 82)⟩,⟨Z1288,Z2690,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1795 u97 97) u103 103),Z3327,(R u65 Z434 65)⟩,⟨Z794,(R u98 Z2145 98),Z3791,Z794⟩,⟨Z1129,Z2342,(R (R Z3979 u15 15) u79 79),Z1129⟩,⟨(R (R Z1388 u92 92) u95 95),(R u126 Z2794 126),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z127 65)⟩,⟨(R Z534 u15 15),(R u98 Z1942 98),Z3540,(R Z534 u15 15)⟩,⟨(R u82 Z910 82),(R Z2218 u111 111),Z3858,(R u82 Z910 82)⟩,⟨Z1196,(R (R Z2484 u111 111) u128 128),Z4154,Z1196⟩⟩,⟨⟨(R u65 Z232 65),Z1618,(R Z3092 u59 59),(R u65 Z232 65)⟩,⟨(R Z615 u92 92),(R u39 Z2021 39),Z3633,(R Z615 u92 92)⟩,⟨Z960,Z2250,Z3900,Z960⟩,⟨Z1224,Z2647,Z1224,Z1224⟩⟩,⟨⟨Z378,(R u98 Z1739 98),(R (R u126 Z3229 126) u128 128),Z378⟩,⟨Z719,(R u57 Z2067 57),Z3735,Z719⟩,⟨Z1023,Z2270,Z3944,Z1023⟩,⟨(R u82 Z1319 82),(R Z2697 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1802 34),Z3337,(R u65 Z447 65)⟩,⟨Z814,(R u98 Z2154 98),Z3806,Z814⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z2369 126),Z4035,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2877,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1401,(R Z2884 u55 55),(R u65 Z25 65)⟩,⟨Z486,(R u98 Z1836 98),Z3422,Z486⟩,⟨Z819,(R u98 Z2163 98),Z3817,Z819⟩,⟨(R (R Z1180 u95 95) u119 119),Z2435,Z4070,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R u29 Z1503 29),(R u57 Z2968 57),Z172⟩,⟨Z548,(R (R (R u39 (R Z1979 u37 37) 39) u47 47) u55 55),Z3578,Z548⟩,⟨Z926,Z2224,Z3868,Z926⟩,⟨Z1210,Z2594,Z1210,Z1210⟩⟩,⟨⟨Z275,(R Z1629 u31 31),(R (R Z3118 u123 123) u128 128),Z275⟩,⟨(R u45 (R u29 Z628 29) 45),Z2051,Z3682,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z966 u81 81),Z2256,Z3916,(R Z966 u81 81)⟩,⟨Z1231,(R Z2671 u50 50),Z1231,Z1231⟩⟩,⟨⟨Z401,(R u39 Z1763 39),(R u63 Z3272 63),Z401⟩,⟨Z777,Z2094,Z3756,Z777⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R Z3963 u15 15) u79 79),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R Z1337 u92 92),(R (R (R u53 (R Z2724 u37 37) 53) u55 55) u61 61),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1412,Z2904,(R u1 Z100 1)⟩,⟨(R Z510 u66 66),(R u98 Z1840 98),Z3493,(R Z510 u66 66)⟩,⟨Z823,(R (R Z2191 u47 47) u59 59),Z3830,Z823⟩,⟨Z1185,(R Z2458 u47 47),Z4115,Z1185⟩⟩,⟨⟨(R Z190 u66 66),Z1540,(R u126 Z3003 126),(R Z190 u66 66)⟩,⟨Z584,Z2011,Z3596,Z584⟩,⟨(R Z938 u17 17),Z2233,Z3882,(R Z938 u17 17)⟩,⟨Z1214,(R (R Z2619 u55 55) u59 59),Z1214,Z1214⟩⟩,⟨⟨Z303,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z3122 u92 92) u123 123) u128 128),Z303⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z2055,Z3688,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z983 18),Z2261,Z3925,(R u18 Z983 18)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2680,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,Z3318,(R u1 Z421 1)⟩,⟨Z791,(R u34 Z2125 34),Z3786,Z791⟩,⟨(R u82 Z1107 82),(R u45 Z2330 45),(R (R Z3972 u15 15) u79 79),(R u82 Z1107 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u53 Z2757 53),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u29 Z1464 29),(R (R Z2910 u119 119) u128 128),(R u1 Z104 1)⟩,⟨Z528,(R u34 Z1916 34),Z3500,Z528⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2205,Z3847,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,Z2474,Z4135,Z1190⟩⟩,⟨⟨(R u65 Z221 65),(R u126 Z1546 126),Z3086,(R u65 Z221 65)⟩,⟨(R Z612 u92 92),(R u39 Z2018 39),Z3619,(R Z612 u92 92)⟩,⟨Z950,Z2241,Z3886,Z950⟩,⟨Z1218,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1218,Z1218⟩⟩,⟨⟨Z332,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 (R u125 Z3211 125) 126),Z332⟩,⟨Z715,(R Z2059 u103 103),Z3722,Z715⟩,⟨(R u82 Z1009 82),Z2267,Z3936,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2691,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1799,Z3328,(R u65 Z437 65)⟩,⟨Z795,(R u98 Z2148 98),Z3800,Z795⟩,⟨Z1135,Z2344,Z4019,Z1135⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2795,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z128 65)⟩,⟨Z541,(R u98 Z1943 98),Z3542,Z541⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2219 u111 111) u123 123),Z3860,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,(R (R Z2485 u111 111) u128 128),Z4156,Z1197⟩⟩,⟨⟨(R u65 Z233 65),Z1620,(R Z3094 u59 59),(R u65 Z233 65)⟩,⟨(R Z616 u92 92),Z2027,Z3635,(R Z616 u92 92)⟩,⟨Z961,Z2252,Z3903,Z961⟩,⟨Z1225,Z2652,Z1225,Z1225⟩⟩,⟨⟨Z388,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z388⟩,⟨Z720,(R u57 (R u45 Z2070 45) 57),Z3737,Z720⟩,⟨(R u29 Z1025 29),Z2271,Z3946,(R u29 Z1025 29)⟩,⟨(R u82 Z1322 82),(R Z2699 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1813 34),Z3339,(R u65 Z449 65)⟩,⟨Z815,(R u98 Z2157 98),Z3808,Z815⟩,⟨(R (R Z1155 u31 31) u55 55),Z2370,Z4041,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2878,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1404,Z2897,(R u65 Z28 65)⟩,⟨Z497,(R u98 Z1837 98),Z3427,Z497⟩,⟨Z820,Z2170,Z3823,Z820⟩,⟨(R (R Z1181 u95 95) u119 119),Z2446,Z4073,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z176,(R u29 Z1508 29),(R u57 Z2969 57),Z176⟩,⟨Z554,(R (R (R u39 (R Z1982 u37 37) 39) u47 47) u55 55),Z3579,Z554⟩,⟨Z934,Z2228,Z3875,Z934⟩,⟨Z1211,Z2604,Z1211,Z1211⟩⟩,⟨⟨Z287,(R Z1630 u31 31),(R (R (R Z3119 u92 92) u123 123) u128 128),Z287⟩,⟨(R u45 (R u29 Z637 29) 45),Z2052,Z3683,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z967 u81 81),Z2257,Z3918,(R Z967 u81 81)⟩,⟨Z1235,(R Z2673 u50 50),Z1235,Z1235⟩⟩,⟨⟨Z404,(R u39 Z1764 39),(R u63 Z3273 63),Z404⟩,⟨Z788,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3758,Z788⟩,⟨Z1076,(R (R (R u45 (R Z2300 u37 37) 45) u47 47) u61 61),(R (R Z3964 u15 15) u79 79),Z1076⟩,⟨Z1341,(R (R (R u53 (R Z2726 u37 37) 53) u55 55) u61 61),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1413,(R (R Z2906 u119 119) u128 128),(R u1 Z101 1)⟩,⟨Z512,(R u98 Z1841 98),Z3495,Z512⟩,⟨(R Z824 u79 79),(R (R Z2193 u47 47) u59 59),Z3835,(R Z824 u79 79)⟩,⟨Z1186,(R Z2459 u47 47),Z4118,Z1186⟩⟩,⟨⟨Z194,(R u126 Z1541 126),(R u126 Z3004 126),Z194⟩,⟨Z595,(R u39 Z2013 39),Z3613,Z595⟩,⟨(R Z940 u17 17),Z2235,Z3883,(R Z940 u17 17)⟩,⟨Z1215,(R (R Z2620 u55 55) u59 59),Z1215,Z1215⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u126 (R u125 Z3208 125) 126),(R u39 Z310 39)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2056,Z3718,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z985 18),Z2262,Z3929,(R u18 Z985 18)⟩,⟨Z1264,Z2681,Z1264,Z1264⟩⟩,⟨⟨(R u1 Z424 1),Z1792,Z3319,(R u1 Z424 1)⟩,⟨Z792,(R u34 Z2128 34),Z3787,Z792⟩,⟨(R u82 Z1113 82),(R u45 Z2331 45),(R (R Z3975 u15 15) u79 79),(R u82 Z1113 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2779 u50 50) u62 62),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2911 u128 128),(R u65 Z125 65)⟩,⟨Z532,(R u34 Z1917 34),Z3538,Z532⟩,⟨(R u82 Z906 82),Z2211,Z3849,(R u82 Z906 82)⟩,⟨Z1191,Z2479,Z4137,Z1191⟩⟩,⟨⟨(R u65 Z225 65),Z1606,Z3089,(R u65 Z225 65)⟩,⟨Z613,(R u39 Z2019 39),Z3620,Z613⟩,⟨Z951,Z2242,Z3896,Z951⟩,⟨Z1222,(R (R Z2645 u119 119) u123 123),Z1222,Z1222⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1735 98),(R u126 (R u125 Z3212 125) 126),(R (R Z348 u79 79) u103 103)⟩,⟨Z716,(R Z2060 u103 103),Z3726,Z716⟩,⟨(R u82 Z1012 82),Z2268,Z3938,(R u82 Z1012 82)⟩,⟨(R u18 Z1299 18),Z2692,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1800 34),Z3333,(R u65 Z443 65)⟩,⟨Z796,(R u98 Z2151 98),Z3803,Z796⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 Z2367 126),Z4025,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2802 u114 114) u117 117),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1500,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1944 98),Z3543,Z542⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z3861,Z917⟩,⟨Z1199,(R (R Z2486 u111 111) u128 128),Z4163,Z1199⟩⟩,⟨⟨Z249,Z1623,(R Z3095 u59 59),Z249⟩,⟨(R Z617 u92 92),Z2028,Z3639,(R Z617 u92 92)⟩,⟨Z962,Z2253,Z3907,Z962⟩,⟨Z1226,Z2655,Z1226,Z1226⟩⟩,⟨⟨Z397,Z1746,(R u63 Z3269 63),Z397⟩,⟨Z721,(R u57 (R u45 Z2076 45) 57),Z3738,Z721⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2273,Z3952,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u82 Z1323 82),(R u53 Z2707 53),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1826 98),Z3341,(R u65 Z450 65)⟩,⟨Z816,(R u98 Z2158 98),Z3809,Z816⟩,⟨(R Z1176 u95 95),(R u126 Z2371 126),Z4044,(R Z1176 u95 95)⟩,⟨Z1395,(R Z2880 u55 55),Z1395,Z1395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
