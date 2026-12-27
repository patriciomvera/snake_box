import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446959) (lf 119311441649815) (lf 1056831)) (node (lf 11879456911) (lf 11437260579666835947542) (lf 1859683) (lf 3178821)) (node (lf 14698127515) (lf 1581233) (lf 131407411962059) (lf 3277173)) (node (lf 15637749927) (lf 14832738445) (lf 1666395641519816754) (lf 102266795671606))) (node (node (lf 11208417415) (lf 132504104607917) (lf 119311441666201) (lf 3416479)) (node (lf 7748434236364146507923) (lf 35737953542169) (lf 128108608643271) (lf 3359063)) (node (lf 1269911) (lf 127008023044231) (lf 139104396091627) (lf 3539325)) (node (lf 96218878664843) (lf 132505178546321) (lf 68727329415253) (lf 133053390143546))) (node (node (lf 2885902347) (lf 63225610002451) (lf 122610379350227) (lf 3227941)) (node (lf 118207768879251) (lf 102816283967642) (lf 62129454243881) (lf 3342691)) (node (lf 105563586494608) (lf 14027399305) (lf 16040943847) (lf 126453501706256)) (node (lf 7315234829) (lf 120410953375891) (lf 1135041812513849524) (lf 126458467762266))) (node (node (lf 1171471) (lf 3825639445) (lf 121510733389981) (lf 3473719)) (node (lf 31337759285257) (lf 1135012671697354924) (lf 136904835670185) (lf 3178861)) (node (lf 100617059360903) (lf 128657491845258) (lf 132507192074449) (lf 136349643374616)) (node (lf 11142112669538808283150) (lf 14832836821) (lf 16712106200) (lf 133056611369066)))) (node (node (node (lf 9799024774) (lf 62125695672337) (lf 999917878962077846) (lf 1949918)) (node (lf 5570207763) (lf 100617260679318) (lf 133606435250403) (lf 3342661)) (node (lf 14698111115) (lf 1745097) (lf 1071986469458493610) (lf 3375481)) (node (lf 1044931881915957384) (lf 5033746447) (lf 134706483716275) (lf 126456051843126))) (node (node (lf 1122313) (lf 132504104607889) (lf 1117012018962530504) (lf 3547567)) (node (lf 954862087519248530) (lf 66524816023593) (lf 131407143526599) (lf 3490135)) (node (lf 1826967) (lf 5973286983) (lf 139104127639725) (lf 3441023)) (node (lf 102816082649227) (lf 1728595) (lf 13724918087124272185396) (lf 119859653066816))) (node (node (lf 10403045515) (lf 133602945179827) (lf 8191345281055680184474) (lf 3244331)) (node (lf 12282159251) (lf 16980123835) (lf 66528037642281) (lf 3457383)) (node (lf 1482925) (lf 8560262142083443769480) (lf 1974385) (lf 136349106503696)) (node (lf 1450157) (lf 981902380739747986) (lf 70926621122649) (lf 1884262))) (node (node (lf 3154239499) (lf 16443154611) (lf 1135028616763703500) (lf 3391803)) (node (lf 119307280507017) (lf 4362592311) (lf 1925227) (lf 3375473)) (node (lf 819750800968704134) (lf 7315497035) (lf 132506789224625) (lf 138548935098396)) (node (lf 131403384971407) (lf 14832803989) (lf 2072701) (lf 136355548954736)))) (node (node (node (lf 4764852231) (lf 106114751783085) (lf 48934106603545) (lf 8658034801)) (node (lf 5570453523) (lf 100617260679318) (lf 1892455) (lf 3359055)) (node (lf 8043618171440365453450) (lf 5839069255) (lf 68727060930667) (lf 3473785)) (node (lf 58827831877675) (lf 1504253957554880526) (lf 134156727763122) (lf 136351656640566))) (node (node (lf 110512261243017) (lf 8855301943827363070096) (lf 1117012018828214424) (lf 3522833)) (node (lf 47830433718291) (lf 32439015923739) (lf 1071984270166999206) (lf 3391835)) (node (lf 1286297) (lf 7047159881) (lf 132507057627309) (lf 83572547584016)) (node (lf 837765199746654346) (lf 63227623530515) (lf 136905641320661) (lf 131954281152576))) (node (node (lf 13624369291) (lf 133602945163411) (lf 999919527894007962) (lf 3440943)) (node (lf 14429642887) (lf 16980074653) (lf 132506789404873) (lf 3309929)) (node (lf 56628540203047) (lf 7181393995) (lf 62129722499121) (lf 102264782405656)) (node (lf 1433647) (lf 6241820755) (lf 70926621024313) (lf 2031736))) (node (node (lf 96216999387271) (lf 1499191) (lf 1135028616360984732) (lf 3522875)) (node (lf 32437539397651) (lf 4228309039) (lf 58830516477995) (lf 3539313)) (node (lf 1384489) (lf 7315496973) (lf 1085498367650955440) (lf 117659421818926)) (node (lf 1071953480082866318) (lf 48934106488855) (lf 1711438235534458972) (lf 138555109113976)))) (node (node (node (lf 13355786375) (lf 97318524493969) (lf 12691900403601361141784) (lf 3187075)) (node (lf 14161207443) (lf 35737953558553) (lf 1612345848116297766) (lf 3490127)) (node (lf 1279072873654468620) (lf 6912794631) (lf 68727060930605) (lf 3375485)) (node (lf 58827831861259) (lf 7583965201) (lf 2007157) (lf 1523770))) (node (node (lf 1138699) (lf 63225878454323) (lf 12765570287955625001034) (lf 3391773)) (node (lf 47832446984211) (lf 11584834533905444192282) (lf 1071983720075411622) (lf 3539291)) (node (lf 1581209) (lf 14564270279) (lf 1135039063399170220) (lf 105562780467216)) (node (lf 1417261) (lf 120410953392339) (lf 139104933028053) (lf 1753174))) (node (node (lf 24740957921293) (lf 1089971177462849682) (lf 68725718556701) (lf 3162419)) (node (lf 1253401) (lf 16980123821) (lf 128108608430249) (lf 3441003)) (node (lf 96218610196615) (lf 120410282221707) (lf 13577380161132188794928) (lf 1245208)) (node (lf 34637770743847) (lf 7852499029) (lf 13872528070709319761976) (lf 133056342933606))) (node (node (lf 783705509597364358) (lf 34638441930791) (lf 778327) (lf 3440961)) (node (lf 50031738724379) (lf 1441222253865320504) (lf 1630361895557480490) (lf 3473779)) (node (lf 7046897705) (lf 14832771277) (lf 64329148555315) (lf 128654538260526)) (node (lf 35737416622125) (lf 12617996332616565440534) (lf 16980549853) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 118211661586583) (lf 778303)) (node (lf 14026940559) (lf 11437260579666835849238) (lf 63229100089443) (lf 3195205)) (node (lf 12550627475) (lf 630857) (lf 131407411962027) (lf 3309941)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 105565330604086))) (node (node (lf 13355901063) (lf 132503030833297) (lf 136903762043033) (lf 3449251)) (node (lf 15944596496403) (lf 66524816023605) (lf 128108608643239) (lf 3408215)) (node (lf 1269903) (lf 117661167575174) (lf 132507057873101) (lf 3359103)) (node (lf 129204361732267) (lf 114912656949392) (lf 68727329415221) (lf 136351925076026))) (node (node (lf 5033385995) (lf 11289920813158069854226) (lf 121510733439179) (lf 3260709)) (node (lf 12282175639) (lf 12953542837) (lf 66527500755017) (lf 3359079)) (node (lf 160532187676712) (lf 15638143177) (lf 16040943791) (lf 128652524994576)) (node (lf 11879686315) (lf 133605092909203) (lf 1135043461982617780) (lf 128657491050586))) (node (node (lf 25839664226315) (lf 7852204085) (lf 139103053766813) (lf 3506487)) (node (lf 10330573028832560988180) (lf 1135009372759752860) (lf 1080992019110232232) (lf 3244397)) (node (lf 127005875364007) (lf 1679437) (lf 132507192074417) (lf 95667980976156)) (node (lf 131403519221927) (lf 16443449557) (lf 136905574121688) (lf 136355146301546)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 999917328870719638) (lf 8658067577)) (node (lf 5570224147) (lf 12282380454) (lf 15705358563) (lf 3375433)) (node (lf 14698373275) (lf 1745101) (lf 1062978719843958954) (lf 3408249)) (node (lf 1400875) (lf 1504253957957566534) (lf 134706483585203) (lf 128655075131446))) (node (node (lf 13745036271623) (lf 8855301943827497320616) (lf 977398781112287384) (lf 3383707)) (node (lf 954862087519273109) (lf 66524816023577) (lf 131407143526567) (lf 3539287)) (node (lf 1826959) (lf 7047028807) (lf 130307900154029) (lf 3473791)) (node (lf 129205167055019) (lf 50033618231379) (lf 13724936101522781667380) (lf 1572928))) (node (node (lf 11476787339) (lf 133603213615283) (lf 999920078253867162) (lf 3309867)) (node (lf 14429642899) (lf 16980074677) (lf 13282196222757367775272) (lf 3506535)) (node (lf 12081004712) (lf 1663051) (lf 62129722695761) (lf 138548129792016)) (node (lf 15906250925) (lf 1089988771796639890) (lf 70926621122617) (lf 1917034))) (node (node (lf 3154239495) (lf 1482901) (lf 995415378645057692) (lf 3440955)) (node (lf 14563877013) (lf 4362592303) (lf 59930565173323) (lf 3408241)) (node (lf 1035923583082487942) (lf 6241787981) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 131403384938639) (lf 16443416725) (lf 14020102025498824900700) (lf 138554572243056)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 66526426882121) (lf 8658034753)) (node (lf 10403094675) (lf 35737953558581) (lf 57731273482311) (lf 3408207)) (node (lf 1286173) (lf 6912811079) (lf 68726792478797) (lf 3539321)) (node (lf 32438747488267) (lf 1712209) (lf 1099011914909499570) (lf 138550679928886))) (node (node (lf 900803498022609030) (lf 1466419) (lf 1794139) (lf 3424537)) (node (lf 30238247673863) (lf 1414164371814629418) (lf 8781695141208057757862) (lf 3440987)) (node (lf 1286289) (lf 7047028745) (lf 1135039063399415980) (lf 95667175669776)) (node (lf 1053944579064430763) (lf 63228026216531) (lf 136905641320629) (lf 133053792796736))) (node (node (lf 13624500363) (lf 133603213598867) (lf 1810525) (lf 3457327)) (node (lf 14429905047) (lf 12953493661) (lf 132506789404841) (lf 3342697)) (node (lf 56628003266567) (lf 6107521035) (lf 62129454063665) (lf 105563317338136)) (node (lf 26941189349415) (lf 7852433491) (lf 13872528070710125199448) (lf 2064508))) (node (node (lf 11745239183) (lf 34638441930803) (lf 1826911) (lf 3350935)) (node (lf 50029725442067) (lf 1581121) (lf 1630362445917470794) (lf 3359091)) (node (lf 7046766631) (lf 14027432139) (lf 1085497268139327664) (lf 119858445107246)) (node (lf 1071953480082833550) (lf 12617996333166656897094) (lf 1711436585663037532) (lf 1071953480082833550)))) (node (node (node (lf 10134610055) (lf 132503030849705) (lf 136903762043093) (lf 3293443)) (node (lf 12013756563) (lf 66524816023607) (lf 1612345848116068390) (lf 3539279)) (node (lf 1286293) (lf 56630687883271) (lf 13429734148749316948012) (lf 3391869)) (node (lf 10994520702001000833034) (lf 62127843385361) (lf 68727597867123) (lf 126456320278586))) (node (node (lf 1812062219) (lf 63225475784723) (lf 12765570287955625000986) (lf 3490077)) (node (lf 47832446984199) (lf 12550824107) (lf 1908841) (lf 3318163)) (node (lf 1581201) (lf 15638012103) (lf 16175194347) (lf 117657408552976)) (node (lf 3288703019) (lf 133605092925651) (lf 139104933028021) (lf 126458199326806))) (node (node (lf 95117487743115) (lf 1089973376486105234) (lf 68725718491165) (lf 3359031)) (node (lf 31337759301653) (lf 16980123805) (lf 136905372803273) (lf 3457387)) (node (lf 127005338443943) (lf 129207314768011) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 11142112670088899674150) (lf 14564368595) (lf 136905641238745) (lf 136354877866086))) (node (node (lf 44533509398543) (lf 31339772698647) (lf 14967070935) (lf 3473729)) (node (lf 50031738707987) (lf 1441222253865320496) (lf 131407546245347) (lf 3506547)) (node (lf 7046766601) (lf 15906513101) (lf 64329148424243) (lf 131953073193006)) (node (lf 26941189365777) (lf 122610110882003) (lf 16980484317) (lf 26941189365777))))) (node (node (node (node (lf 1204359) (lf 35737416605713) (lf 999917878962176198) (lf 210015311609918)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 194621209362531) (lf 3227973)) (node (lf 14698111123) (lf 178126521466952) (lf 1071986469458690250) (lf 3342709)) (node (lf 15637815465) (lf 6376005707) (lf 1666395090623021106) (lf 119858981978166))) (node (node (lf 13356032135) (lf 132504104607913) (lf 136903762026649) (lf 3482023)) (node (lf 29139004497941) (lf 66524279119897) (lf 131407277777095) (lf 3424599)) (node (lf 1826971) (lf 126457260597382) (lf 132507057873069) (lf 3383707)) (node (lf 102815948431499) (lf 131955422757008) (lf 68727597867093) (lf 138550948364346))) (node (node (lf 9597722763) (lf 102816619602099) (lf 120410684874907) (lf 3309861)) (node (lf 14429659287) (lf 12953542829) (lf 66527500754985) (lf 3408231)) (node (lf 1417385) (lf 14564270217) (lf 16040911023) (lf 131951059927056)) (node (lf 1417387) (lf 133605361344659) (lf 2039929) (lf 133055537627226))) (node (node (lf 1140973575) (lf 7852171285) (lf 139103053717661) (lf 3522871)) (node (lf 10330573028832560988168) (lf 1135012671294636188) (lf 1117020816129196200) (lf 3342701)) (node (lf 127005338427527) (lf 5436448843) (lf 132507191877809) (lf 102265050841116)) (node (lf 96218744414351) (lf 14564368533) (lf 16712007896) (lf 138554169589866)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 1777753) (lf 8658067569)) (node (lf 3422773267) (lf 12282380438) (lf 16242229475) (lf 3490121)) (node (lf 120409073868947) (lf 14228750536) (lf 1071985919098699946) (lf 3424633)) (node (lf 32438747504683) (lf 1504253957957566478) (lf 134156727894226) (lf 131953610063926))) (node (node (lf 22541666230281) (lf 8855301943827497320592) (lf 1117012018962530456) (lf 3375377)) (node (lf 1237015) (lf 66524279021593) (lf 127008828350631) (lf 3178841)) (node (lf 14966546575) (lf 5973352521) (lf 139104396091597) (lf 3506559)) (node (lf 129204361715851) (lf 63227757764691) (lf 13724936103172250435636) (lf 126456722931776))) (node (node (lf 13624270987) (lf 102816619585683) (lf 999920078253801626) (lf 3359023)) (node (lf 118209782145171) (lf 12550774941) (lf 13282196226605859799080) (lf 3539303)) (node (lf 1368103) (lf 6107537483) (lf 62129722695729) (lf 95667712540696)) (node (lf 1417357) (lf 1089990970819895442) (lf 66528306077785) (lf 1966192))) (node (node (lf 9731956875) (lf 2007221) (lf 1135028616763703452) (lf 3473723)) (node (lf 972861642219094152) (lf 4228341815) (lf 59930565173291) (lf 3457393)) (node (lf 1035927981128999046) (lf 7315529805) (lf 1085498367919587504) (lf 102266258800686)) (node (lf 792729753094504590) (lf 1761367) (lf 1711438235534524524) (lf 136355683172466)))) (node (node (node (lf 10134560903) (lf 132503030849709) (lf 48934106505241) (lf 8657969217)) (node (lf 10403111059) (lf 31339772813337) (lf 56631493189671) (lf 3440975)) (node (lf 1279038238836817932) (lf 6912925767) (lf 68726792478765) (lf 3187075)) (node (lf 58827831894059) (lf 7583965261) (lf 1099011914909499570) (lf 105565599039546))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 51133398278219) (lf 3490073)) (node (lf 47830433718279) (lf 1414164371814629402) (lf 1044962122311188646) (lf 3473755)) (node (lf 1581213) (lf 99135754527527676485877768) (lf 1080994218401956012) (lf 100065222246416)) (node (lf 1053937981860438154) (lf 63227757748243) (lf 139104664576213) (lf 136352327729216))) (node (node (lf 7453250302387237781643) (lf 837769598330101906) (lf 68725718605901) (lf 3506479)) (node (lf 118209782145159) (lf 16980123829) (lf 136904835915977) (lf 3359083)) (node (lf 56628540137479) (lf 7181262859) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 26941189349391) (lf 6241853525) (lf 13872528070710125199416) (lf 128658296356966))) (node (node (lf 11745222795) (lf 31339772796967) (lf 6376087639) (lf 3375425)) (node (lf 32437539397643) (lf 1441187619047669808) (lf 1630362445917470762) (lf 3391859)) (node (lf 3825606697) (lf 14832738507) (lf 1990771) (lf 1425454)) (node (lf 1071952929991475342) (lf 12617996333166656897046) (lf 139104664527069) (lf 1071952929991475342)))) (node (node (node (lf 11208351879) (lf 132504104607919) (lf 119311441764505) (lf 3326211)) (node (lf 14161240211) (lf 31339772715033) (lf 1612345298024710182) (lf 3244369)) (node (lf 1810589) (lf 127008023060679) (lf 13429788191944845393964) (lf 3416479)) (node (lf 10994736874783114616842) (lf 12396716465226405969936) (lf 66528306159701) (lf 128655343566906))) (node (node (lf 2885804043) (lf 32439284424723) (lf 12765570287955624935450) (lf 3522845)) (node (lf 10268893331) (lf 12550824091) (lf 66528037642343) (lf 3514795)) (node (lf 12953297041) (lf 14564335817) (lf 16175194343) (lf 119856431841296)) (node (lf 7315234859) (lf 133605361361107) (lf 136905641074869) (lf 128657222615126))) (node (node (lf 774704907479523466) (lf 1482805) (lf 139103053766869) (lf 3408183)) (node (lf 31337759301641) (lf 16979959965) (lf 136905372803241) (lf 3506539)) (node (lf 100616656707719) (lf 119860459298954) (lf 132507192107241) (lf 128653061865496)) (node (lf 11142112670088899674126) (lf 14832804051) (lf 136905574121688) (lf 138553901154406))) (node (node (lf 10035389090457605750796) (lf 30239992635415) (lf 1827035) (lf 3522881)) (node (lf 50031738707979) (lf 11806492703664705568816) (lf 130307900334251) (lf 3539315)) (node (lf 11879653543) (lf 14027432077) (lf 63228563054643) (lf 133052584837166)) (node (lf 35737416622121) (lf 119311441748167) (lf 139104597410012) (lf 35737416622121))))) (node (node (node (node (lf 1204363) (lf 62126769446957) (lf 999917878962176150) (lf 1958111)) (node (lf 1204243) (lf 100617327796375) (lf 194621209395299) (lf 3293509)) (node (lf 12550627467) (lf 1679561) (lf 1071986469458690218) (lf 3252619)) (node (lf 15637749897) (lf 6375956551) (lf 134706483716307) (lf 1490998))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 136903761928345) (lf 3514795)) (node (lf 46731190542357) (lf 35737953443865) (lf 131407277777063) (lf 3473751)) (node (lf 1237135) (lf 1646665) (lf 139104127639757) (lf 3408255)) (node (lf 129204227498123) (lf 131955422724240) (lf 68727597867061) (lf 117660629778496))) (node (node (lf 11476770955) (lf 100617462112403) (lf 999920078253867210) (lf 3326245)) (node (lf 100615582834823) (lf 12953542813) (lf 66528037642313) (lf 3424615)) (node (lf 1482921) (lf 15638012041) (lf 1080995317913796782) (lf 133050571571216)) (node (lf 15906218155) (lf 1089990970954121427) (lf 70926621122665) (lf 138553095848026))) (node (node (lf 3154255887) (lf 1482931) (lf 139103053652125) (lf 3359035)) (node (lf 14563877015) (lf 4362592315) (lf 1117024664621220008) (lf 3285391)) (node (lf 127005875298439) (lf 6241755211) (lf 132507057856721) (lf 1277980)) (node (lf 131403384971431) (lf 16443482325) (lf 136905574121688) (lf 133057014022256)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 66526426882133) (lf 8658067521)) (node (lf 5570256915) (lf 12282282134) (lf 16242262243) (lf 3539273)) (node (lf 120409073868939) (lf 1630279) (lf 1941613) (lf 3449251)) (node (lf 58827026571307) (lf 1504253957957533710) (lf 134156727894194) (lf 133053121708086))) (node (node (lf 40133852274697) (lf 8855301943827497287824) (lf 1117012018962432152) (lf 3490065)) (node (lf 30238247673875) (lf 1531963) (lf 1071984270166999238) (lf 3359067)) (node (lf 122056126677134) (lf 7047094345) (lf 139104396091565) (lf 3539327)) (node (lf 129205167022219) (lf 63228026200147) (lf 139104933028083) (lf 128655746220096))) (node (node (lf 11476885643) (lf 133603213631667) (lf 990912328639266970) (lf 3408175)) (node (lf 12282159239) (lf 16980074669) (lf 136905372803303) (lf 3211625)) (node (lf 56628003282983) (lf 7181279307) (lf 70926084186161) (lf 100065759117336)) (node (lf 1941677) (lf 1744981) (lf 70926621024345) (lf 1982578))) (node (node (lf 9731956871) (lf 16443154581) (lf 1135028616763637916) (lf 3506491)) (node (lf 1269787) (lf 4228341807) (lf 59930564976683) (lf 3482023)) (node (lf 1035927981531652230) (lf 7315628109) (lf 1085498367919390896) (lf 105564793733166)) (node (lf 1071953480082866342) (lf 48934106587207) (lf 1711438235534524508) (lf 138554706460786)))) (node (node (node (lf 11208302727) (lf 106114751783081) (lf 66526426882073) (lf 3162371)) (node (lf 12013723795) (lf 35737953558569) (lf 1612345848116297798) (lf 3457359)) (node (lf 1279072873654468628) (lf 5839052807) (lf 68727060930637) (lf 3219847)) (node (lf 58827026554891) (lf 7583965257) (lf 133605831098546) (lf 119859250413626))) (node (node (lf 900812294652559497) (lf 63225610018867) (lf 50033349713947) (lf 3375389)) (node (lf 47832447000599) (lf 1414164371814563866) (lf 1071984270166769830) (lf 3490139)) (node (lf 1253521) (lf 14027399367) (lf 1135037413930401964) (lf 102264245534736)) (node (lf 1053944578930204810) (lf 12470404365078758055954) (lf 139104664576181) (lf 138551351017536))) (node (node (lf 15944059559947) (lf 1089973376620331187) (lf 68725718605853) (lf 3522863)) (node (lf 7896026202252887867526) (lf 12953428125) (lf 136904835915945) (lf 3391851)) (node (lf 100617059377319) (lf 129207314784459) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 26941189316623) (lf 7852466261) (lf 13872528070710125068344) (lf 131956831289446))) (node (node (lf 11745222791) (lf 31339772796951) (lf 778331) (lf 3408193)) (node (lf 50029725442059) (lf 11806492703664705568816) (lf 1630362445917274154) (lf 3424627)) (node (lf 7046832169) (lf 15906480331) (lf 64329148555347) (lf 126455514972206)) (node (lf 1450033) (lf 12617996333166656798742) (lf 16980549869) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 132503030849681) (lf 136903762043081) (lf 3350935)) (node (lf 14161436819) (lf 66524279136281) (lf 131407277777123) (lf 3342675)) (node (lf 14832345237) (lf 118210990497927) (lf 13429788193594314162220) (lf 3473789)) (node (lf 102816082665643) (lf 132505178579089) (lf 66528306159669) (lf 131953878499386))) (node (node (lf 5033287691) (lf 63225878470707) (lf 12765570287405265141786) (lf 3178789)) (node (lf 100615582834835) (lf 12550758555) (lf 62129454243913) (lf 3309923)) (node (lf 12953264273) (lf 15638077641) (lf 16175194287) (lf 1179664)) (node (lf 7315267629) (lf 133605361377491) (lf 1117027414004367540) (lf 1785946))) (node (node (lf 918828892453732493) (lf 3825639475) (lf 139103053766861) (lf 3424567)) (node (lf 48932092846103) (lf 864793395117523100) (lf 132506789159081) (lf 3539307)) (node (lf 127005875314855) (lf 128656552321162) (lf 132507192107217) (lf 131951596797976)) (node (lf 11142112670088899641358) (lf 16443416787) (lf 16712106216) (lf 131957099724906))) (node (node (lf 10035389090457605750792) (lf 11437260579666835947558) (lf 1827031) (lf 3547567)) (node (lf 12550643867) (lf 1441222253865271344) (lf 130307900137643) (lf 3178869)) (node (lf 11342766217) (lf 15906611405) (lf 1666395641519816786) (lf 136351119769646)) (node (lf 35737416622097) (lf 119311441748119) (lf 1056863) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd23f9c3bf0809 0x1dba3fac73f0406 0x1ce23fbc203041e 0x1cce3fb87330402) (w 0x1b0a39cc33d0619 0x1c3c32847f78e4a 0x1f423fdc6c70ff3 0x19d23fec7c9097a)) (q (w 0x18a433e47ff8e4a 0x1c36387870c8cfb 0x122425748018cf2 0x2016210830c9007) (w 0x1daa403c7250c99 0x174a3b5c2eb05d2 0x1c8c3024809897a 0x1c94384480b8c56))) (q (q (w 0x203e3928722901b 0x199a408c7f70e11 0x189436446678e4a 0x1c2240ac49d1027) (w 0x205e302880f901e 0x196a326c7ff0c99 0x1c94374480d901a 0x18ba40dc7231033)) (q (w 0x6ac0fa462f8d7a 0x207e0a881da903b 0xbf2410c8070dd1 0x1cb430248238402) (w 0x1814314872e904b 0x20a6177876e904f 0x20ae17382e90f01 0x1db2416c19503b9)))) (q (q (q (w 0x223b6c2eb05ce 0x1c5432c482f84a6 0x90e0a182430c7e 0x9fa32cc0d3025d) (w 0x5c01a48318536 0xcdc19e8408802f 0x1b0e40c86c29067 0x19d241ac04d0a11)) (q (w 0x14842b548378cce 0x20ee21185e49073 0x177241ec5af0b21 0x18ac38c483f89b6) (w 0x210617382fa8c57 0x1cac421c6ef0d2d 0x1a62422c605071e 0x211e32a86998d7a))) (q (q (w 0x19da424c6230cbd 0x1aba425c71b0e3a 0x189c33746af8e4a 0x213638e86688c4f) (w 0x1f4a313c6270d6d 0x1abc38c484f8c1e 0xc1430f868890a3 0x1ca430248538c8e)) (q (w 0x209e41386648e53 0x194a20ec41d1009 0x11e43dc48058c4a 0x414084800890ab) (w 0x196e392865a90af 0x19d2400c8010bad 0x1c3c35248598cb6 0x1a8639286a08d4b))))) (q (q (q (q (w 0x18a4378485b8e12 0x1bbc395485d8ab6 0x77c329c6050ca6 0x2186314865690bf) (w 0xc32431c6a50d29 0x1c7438d486588be 0x21a621185e090cf 0x1f42435c1810295)) (q (w 0x21b63c387ab0536 0xc12437c2110295 0x187c32348718d02 0x16bc2f0461f8286) (w 0x21be10b886e8c8f 0x17842f285b310d5 0x21ce0d4800890d7 0x40c00448758eea))) (q (q (w 0x4ba43cc10710ef 0x21f6083887b80ea 0x1e1a3b7c2f10edd 0x22063d5887f85d2) (w 0xad4441c84d0cb9 0x16bc2c74885850a 0x22262448506910f 0x1ac2445c7250d21)) (q (w 0x223635186b18e3a 0x1ed2447c5af0bb9 0x1f42448c6110c2a 0x18443e848938c16) (w 0x1eac30987d0912b 0x56c26984b6912f 0x226e40986a69133 0x227e1fb889d8936)))) (q (q (q (w 0x2a232fc7f90cbd 0x47e13583e9023e 0x1f021f4c16303e9 0x1c8a3fcc7d90766) (w 0x1c8e30282fb0ffe 0x1ece3d483b30f65 0x1f2a3ffc4bd0935 0x6a40f848a18906)) (q (w 0x15b419f84e49147 0x85c0f948a58ade 0x1af439648a782ae 0x225644a87cc8e5b) (w 0x15c2454c24d0519 0x1bb2455c33d0686 0x115c3df48ad8c4a 0x1422457c7670fa6))) (q (q (w 0x175a458c1c5039e 0x1c9436a48b38b36 0x22d60ca82b68dab 0x114245bc1ff05f9) (w 0x1bda45cc34b0752 0x22f633588bb8e1e 0x1bca45fc4770f7d 0xdec29b47258e4a)) (q (w 0xbe2460c5710ada 0x1c94374484b9096 0x23161dc830c9187 0x231e37a871d0cb9) (w 0x1762315c62b0de5 0x32c00446f38e12 0x1c2e433870a9193 0x6540f0865f04fd)))))) (q (q (q (q (q (w 0x185a32fc603047e 0x431f87158e2a 0x63c0cb88cb8286 0x233e38e86f4919b) (w 0x782468c80d04fd 0x1c7436248d3832a 0x161424e88d58dea 0x77432682fa91af)) (q (w 0x186430b800091b3 0x186643386ea8c2f 0x8fc15988830509 0xa0c40685d891b7) (w 0x23760e181b6901b 0x19a446fc71d0c9d 0x238e08e847091c3 0x239614c829b0ec1))) (q (q (w 0x20de17c8837056d 0x239e0a2814705c5 0xa0a474c10b0895 0x5440f048eb82a2) (w 0x18a6314867091db 0x1982338c1510939 0xb043cc48ef8c4a 0x23ce11988f1847e)) (q (w 0x23d602780510a19 0xa7c47bc1390eb1 0x23e63e8827110da 0x231e13f88c70b05) (w 0x23ee025804d0a19 0x141a47ec4bd0bb1 0x206434848ff8a42 0x1896312867a8d23)))) (q (q (q (w 0x1f3240cc5990bf9 0x18943764901841e 0x1bb6441827e8c4b 0x1612481c5210bf9) (w 0x11744324905847e 0x23b2483c44710cb 0x216414048ed8c06 0x54432f485985f2)) (q (w 0x1bd646f86f48cbf 0x20662bf850f1031 0x1b6a484c10d0895 0x13e4336890b8dde) (w 0x243e13685fc921b 0x24460e281c903e1 0x1b22489c17d03e1 0x127413f86c991de))) (q (q (w 0x9b42df48ef8c06 0x8fc15a45bf8bfa 0x245e0ca84f6922b 0x197448cc71d0dad) (w 0x24761ef83ca9237 0x1bde37b870f0db1 0xaca48fc57f09e6 0x20840ee49218c52)) (q (w 0x237e46f86d69043 0x125a491c15104fd 0x2dc3ac49258976 0x1dec0ff8744924f) (w 0x24a60e882010ef7 0x23f23bdc7330ef5 0x53414148fd8bfe 0x24b628885f09257))))) (q (q (q (q (w 0x1ed2497c4bb0bb9 0xe1c24e47b5853e 0x188c36b86c709f2 0x78432786510c42) (w 0xe1e3018483032a 0x1562310c3bf08a1 0x1c3c36346238a22 0x84012840a8d8f)) (q (w 0x24c61f0830c8daf 0x4ba499c3750895 0x5241184105820a 0x15bc0c284e4926b) (w 0xd1418644e58ad6 0x8cc148493787c6 0x24ee23986089273 0x8b611781450459))) (q (q (w 0x1eba117c1c503d9 0x13ca49ec7ad0906 0x1b2414148199032 0x16642ee493f8936) (w 0x250e0d681f49283 0x7724a2c90b09ed 0x195a4a3c66d100a 0x1c54340465790ba)) (q (w 0xac340c3050002 0x39405380a3005e 0x150c245402f81c6 0x8f446540e58a8a) (w 0x9b42e14715846a 0x12042c7485d8bf2 0x252e12782909293 0xb024a6c4bb0bbd)))) (q (q (q (w 0x214c0a1494f849e 0x25461f185fc90a7 0xb924a9c5af0bf9 0xc8a4aac5f904da) (w 0xc2c23749578672 0xd5c226446d88da 0xf9c2c6446f88be 0xde41c0808492b3)) (q (w 0x22262a088888703 0x165a499c93308a1 0x12b4246495b849e 0x91e123828c895b) (w 0x203e302880f0bad 0x1ac4393495d8b36 0x2586302843912bf 0xd361a683530d01))) (q (q (w 0x112c223805106bd 0xd4e0e7814a80a3 0xbe24b1c60f05f1 0x14da400c6131002) (w 0x8942b6496586fe 0x25a628884f292cf 0x25924b5c4cf0ae1 0x25b62b8856b0396)) (q (w 0x10e436d86ef0d69 0xee41ae46db89f2 0x244c0fa496f861a 0x15fc35e86fa9227) (w 0x149c28249718d6e 0x25d6127858e92e7 0xa024bbc2330b21 0x1cac3024827904e))))))) (q (q (q (q (q (q (w 0xe4434b86ef0e57 0x1bbe2cc89768d2f 0x5aa4bbc1af129d 0x1cb4354497982fa) (w 0x1c9c302472d8c0a 0x25f60e381b092f7 0x1c9a4bfc15d051d 0x1c6e302871b0e3a)) (q (w 0x1a2418245eb8bd6 0x1c9e26e85de8d13 0x622354c6bd0d51 0xc9420249818066) (w 0x199633f86649307 0x26162028023080d 0x260a4c3c6650509 0x26262068983930a))) (q (q (w 0x262e0128023051d 0x5aa40bc8171011 0x2636145828d0042 0x18124c7c31507e5) (w 0x14ec304481b9036 0x264e25e84969323 0x17924cac0990519 0x9242c7499789ae)) (q (w 0x150430449998b66 0x1a1634283049337 0x267625880250645 0x1c744bd499f895e) (w 0x268615b86698cd2 0x14224d1c4cf0bb9 0x138a4d2c18b0696 0x26a62f289a78302)))) (q (q (q (w 0x17844d5c5990bdd 0x16cc1248590935b 0x1a1e3438304935f 0x125c24e81730999) (w 0x26c623e860882e7 0x106c4c149b38a76 0x26de21285e0936b 0x114235bc6bd0d6d)) (q (w 0x14ec27249b9821e 0x1414029835c9377 0x19a415a49bd8a0e 0x18144af843a8cd3) (w 0xe2a4dfc0f912bf 0x7140d849c1862a 0x133c2b549c38576 0x271e0a68498938b))) (q (q (w 0xbf2400c2ab1001 0x8414549c98532 0x5fc00b49cb851a 0x188623d8620802f) (w 0x21723bdc2f30ef5 0x18543e6485d87ce 0x20263088808939b 0x25fa4a1c0751285)) (q (w 0xb9c17b497f818e 0x20c61748830939f 0x1c8a442c2ed1109 0x186c00049d18c1e) (w 0x630e80008c37 0x50a30ec63f0285 0x190c0a1463f8c82 0x50e32281428c83))))) (q (q (q (q (w 0xcd2182c6830609 0x1a3c19a46438d1a 0xcd634583348c8b 0x18e2302c72f0c09) (w 0x1c3c31946398e3a 0x18d635e86348c67 0x190a31dc6bd0c75 0x19fc31846438d7a)) (q (w 0x18f633f863c8c63 0x18fa182c7170609 0x1c1c342463f8e0e 0x190637386408cff) (w 0x1a1a30dc6bb0c35 0x19cc00046838d76 0x19ce2a189428003 0x22d2342c60f139d))) (q (q (w 0x226c24b468785de 0x104c20786828d17 0x1a3e1a889c08d1b 0xad235dc6b10d25) (w 0x27c2c746bd81f2 0x10fa373c58d0792 0x1ac44bd470786a2 0x1c5e1a889608e1f)) (q (w 0x214a38ec37f0add 0x25e2262c4c3098a 0x1cbe146828b019e 0xb0444dc1c50369) (w 0x250e003809d116b 0x15624b0c80b0ce9 0xd6422649799036 0xfd24e7c10b1383)))) (q (q (q (w 0xe4242dc5d710b6 0x14b427249d390c6 0x25661ee895893ab 0x275e2c783df0b2d) (w 0x14da4ecc53d0c11 0x276e2b585710396 0x10f229ac1cf0a69 0x3e42f889dd90a2)) (q (w 0x32400449df88ae 0x15524f1c0cf13c3 0x2641e449e59036 0x27a6240859693cf) (w 0x17b24f5c04b0369 0xbf24f6c5590c32 0xea42c849ef92c2 0x90a4f9c23313e3))) (q (q (w 0xe642ac49f58552 0x8cc1d489e893ef 0x27e60c8885293d3 0xa324a4c2331291) (w 0x27f612889fb8192 0x13ca4b6c4cf12d9 0x14444bc49ff9232 0x15fc45d869492f3)) (q (w 0x19418c838e9403 0x1aee35d843880cb 0x10ea501c8670d89 0x22341fa485190a2) (w 0x2dc42d488d8876 0x27fe4ff869290b7 0x125c21c86b70d95 0x258a502c351062a)))))) (q (q (q (q (q (w 0x21442f7496392c2 0x15ec21d485181f2 0xe2a2bdc5ef0d7a 0x14e235ec5550d22) (w 0x740044a07838e 0x216e14f885a9413 0x15fa368c6830da1 0x242c3534a0b919e)) (q (w 0xc5424183f309e6 0x1132506c3b306a2 0x115c4284a0f8216 0x146428b885290a3) (w 0x211618a88448a2f 0x113229ac5350bf9 0x16e42fe4a1181de 0x2856292856c9427))) (q (q (w 0x15ea50bc5990bc1 0x156a2bdc45701f2 0x265250cc2fd0c4a 0x25c421c4a1b813e) (w 0x2876187840a92e3 0x182250fc3750a09 0x288e29e8a2188fe 0x101a512c53b1441)) (q (w 0xc32513c47f018a 0x1b92514c46508ce 0x57c14746e58c3e 0x25461f089509457) (w 0x102420280990799 0x146e371851a945b 0x15b2517c0c50811 0x200a518c56f067e)))) (q (q (q (w 0x122428248038a82 0x28d64b088409467 0x28de2ec82630b55 0x28e62da83bb0b19) (w 0x163a51bca370ba5 0xd9c1c545b78b6e 0x340004a3b86d6 0x28f61c7838b007e)) (q (w 0x141251fc47d0899 0x1822520c52306ae 0x14ec41c4a4388f6 0x291618784089073) (w 0xd9e1b7836709e5 0x1012523c61f0da5 0xd6c2264a49863a 0x16642c74a4b821e))) (q (q (w 0x12e419d84b0949b 0xb0416781b4949f 0x28cc1ba89bc94a3 0xc842044a338912) (w 0x2956133825894a7 0xd0c41c4a578582 0x20bc1604a59867a 0x113404e83ca94b7)) (q (w 0x834154868494bb 0x250e04f894294bf 0x276a530c31507ed 0x276e183853d09a2) (w 0x1132531c3a90b05 0x1c04e8a6586be 0xa2a533c0510796 0x12045264a69849e))))) (q (q (q (q (w 0x29ae30f8704949b 0x281a536c47d1335 0x281e282850d06fe 0x672537c5990bbd) (w 0x5a20cec63f0c92 0x14b42fe4169804a 0xea41a588188c93 0x12ba40cc44b089a)) (q (w 0x25b20b4c4b102d2 0x136c186496d8a7a 0x107c20d830c94e3 0x29d602781b094e7) (w 0x29de2578339133d 0x29e621384250619 0x1ce61f083790e71 0x111a53dc4db0bc9))) (q (q (w 0x133c2f24a5d94ba 0x29fe2dd85de94fb 0x142a4b9c35712e5 0xd5c2378527057e) (w 0x15fa540c9730c0e 0xa42541c7291176 0x9b42e04a85849a 0x2a2626e85e4950f)) (q (w 0x22545c4a3051d 0x8c4ab4a8d849a 0x263e1d9898e951f 0x16cc2f0472d8e5a) (w 0x212e42585ee9523 0x276a549c86512a5 0x151c30449db867a 0xdfc1bb8446952b)))) (q (q (q (w 0x2a6622f8952952f 0xefc23d8a9714e5 0x2a761bc830c9537 0x2a7e2d9824b0b21) (w 0x2a665398a9b1531 0x2a6e186852d12a5 0x142a550c3bd10ca 0x93c4c64aa38902)) (q (w 0x2a9e0c284e2954b 0x1782554c5230619 0x16e42f045bd8b7a 0x1374267816a9557) (w 0x2abe2dc830c955b 0x284e4328a130619 0x52a558c59b0bdd 0x2ad616c8ab385aa))) (q (q (w 0x187a55bc30908d5 0x90a55cc207041a 0x1c0c2d4424384be 0xdd4498425f8d06) (w 0x29ae53585a89577 0xeec55ec5b10b19 0xf140868450957f 0x2b0e1ed842a9583)) (q (w 0xc32562c3c3080d 0x29662908a5912a2 0xa32563c26704a9 0x134c4b34ac98186) (w 0x2b3612982c09597 0xf32567c6830e05 0x1aa437d4ad187b6 0xc2c29685be95a7)))))))) (q (q (q (q (q (q (q (w 0x2b5e1d983f495ab 0xfca517c41d145d 0xecc42d4ad98766 0x189c15b485b8b36) (w 0x1dfe20b877e95b7 0x178256ec2330515 0x1ce42ee4adf8b76 0x1aec3474ae18bfa)) (q (w 0x1a6436e46bb86a2 0x282e50586a295c7 0x1702022c04500b9 0x2b9e2ef8ae587c6) (w 0x96a574c26d0bbd 0x2bae145828f0192 0x145a4f6c60113d9 0x10ea576c5a70b4a))) (q (q (w 0x2640044aef81f2 0xaac3c84af18042 0x2bce0e880788f23 0x10f257ac1ab0581) (w 0x132428b4af786a2 0x6bc16044c7898e 0x189631286228993 0x17ba57cc2a305f1)) (q (w 0x187257dc2f904c6 0xbe257ec1f903fa 0x7f40a14aff8542 0x99c1604b0183f2) (w 0xf8c1ed858c9607 0x2c1e10f81f0960b 0x7c2584c4891609 0xf6c1e44b0b842a)))) (q (q (q (w 0x7cc46e81f4961b 0x2c3e10f81f291bb 0x279a588c15b0961 0xd4427c49e787b6) (w 0x2c5635086f29627 0x274e18a89d3131d 0x1434283837706b9 0x10b4184842e962f)) (q (w 0x10be5678a36885b 0x20462ec88110935 0xc3251bc18102d9 0x16cc2c74acf8686) (w 0x56c0f74b198496 0x2c760e4856e9637 0xe541c583690aa9 0x1fdc37486cb0d32))) (q (q (w 0x21b42118758963f 0x21942254b218532 0x246446788189647 0x8fc2c04b2588e6) (w 0x235646a857e964f 0x2032594c50f0ab1 0x12bc25c84bb029a 0x2cb61f0844a9657)) (q (w 0x2cbe04b809b080e 0xa0c364c6c90939 0x51410a88a49663 0x2cd643081dc9667) (w 0x208232bc65703bd 0x1f4a410c623032a 0xdcc1d14b3792d2 0x24cc596830c9673))))) (q (q (q (q (w 0x4160658104965b 0x180c2ff829910b1 0x2cee13382e490b3 0xa1c1604b3d8392) (w 0x2d065688408967f 0x2a725a1c0970011 0x2a76228844d07ba 0x165c2c6826904a9)) (q (w 0x2d1e19c8324968b 0xf045a4c40b080e 0x1dc09380091697 0x22fc2a2847300ea) (w 0x1ff449f4b4d90aa 0x180c0a685e511f2 0x165c47887ce969f 0x196c478c2810466))) (q (q (w 0x1eac14c82fd0cea 0x2d3c0f681f70602 0x100419d845100a6 0x17fc18783250806) (w 0x15143e480e50c06 0x1d64056853f0f9a 0x4bc0698787018a 0x22fc08280090212)) (q (w 0x24ec42a8b4d08e6 0x156c0fb81ec969f 0x4ec39f8399029a 0xa642f287ab0976) (w 0x1bac142828111f2 0x23cc2c288cf0cba 0x14fc3e686030bfe 0x1e1c0628759015a)))) (q (q (q (w 0x2d34239812f01a6 0x150c3e5848310aa 0x2d4649d85450f92 0x8fc2c289210df9) (w 0x2d440c581a90f32 0x10143e783a90906 0x15143e486030fe6 0x34c3c385430f96)) (q (w 0x4140048109025e 0x21545a68473117e 0x23c25a7cb4f1276 0x23e447e87130cca) (w 0x24cc0298a730fa2 0x2d3c20683ff08a2 0x4bc05680d30f0e 0x39430180090212))) (q (q (w 0x14fc3e685450f92 0x215445f8b4d020a 0x165a389c4731276 0x2d3e3e788f1877e) (w 0x165a5a8c233047e 0x2d4e1df858d04d2 0xefc5a982550b2d 0x15641c2896896a7)) (q (w 0xad433688ad1216 0xe1630185ff0a22 0x72418085bb05bd 0xc2c54b85bf0bfa) (w 0x1f4c483886506be 0x7b418f81f7070a 0x14fc3e686d70816 0x2d4408080ef0006)))))) (q (q (q (q (q (w 0x2d4c3e784830f32 0x344097810b04e2 0x11cc5a681050e26 0x1f2c07288bf10aa) (w 0x24ec2a287c90a86 0x1bf431482b4863f 0x120c18f83a90b0a 0x9c45a88b530f9e)) (q (w 0x15143e480e50c06 0x3bc08285430f96 0x344097810b0f32 0x2d3423988550e26) (w 0xa3a18fc93b117e 0xc7c3c3838582c2 0xc7e42a871301a2 0xc7c54bc1c5036d))) (q (q (w 0xc068812f0216 0x22fc42a8b4d0e26 0xc7e239893b0a86 0x22fa389c1a914ad) (w 0x18944204b4d90ae 0x23e44594625841e 0xa3a459c5ff0fa2 0x8740a04b5582c6)) (q (w 0x120c364828496af 0x2d660ca87ca8d93 0x1e62590cb210f0d 0x120427c4b5b96b2) (w 0xea4240890496bb 0x1884228850d0f9e 0x186a482c85508e6 0xadc5afcb010326)))) (q (q (q (w 0x8d433e862905ee 0x127447786cd047a 0xbde0a886030bfe 0x2d44376c6ed0569) (w 0x1f240a882f70902 0x101c18783211642 0x1dd430184730816 0x1e1c42a82f3063e)) (q (w 0xa443c342f78016 0x962477c233047e 0x1f225a8c2c10586 0x77c48281510a82) (w 0x1dd430188070e4a 0xe645944905863e 0x14ec24687cd0a16 0x1824594c5ff0a82))) (q (q (w 0x215431089050dd2 0x2384159490588e6 0x6545b1c1dd16c3 0x1dd430189050f96) (w 0x18843e788f3063e 0x5440ef48f390aa 0x15043e687c90fea 0xc7c3ba86030a76)) (q (w 0x14344be8504920b 0xc341a184b692fb 0x1424286837f091a 0x138c2ef4b65889a) (w 0x2da618e830c96cf 0x51c5b5c25b0519 0x102a5b6c28f02d6 0x4ec3d54b6f9682))))) (q (q (q (q (w 0xc7c3ba87f50402 0x54c0a788ca96e3 0x2dce15e858e82a7 0x15fa5bac8bd0afd) (w 0x22f42c14b778906 0x2dee11f82b516f3 0x14225bec23f0b05 0x12625bfc34b0a1e)) (q (w 0x233c2c14b818976 0x2e1643081da9707 0x27225c3c23f04fd 0x19340ed49c98402) (w 0x2436241890c8c9b 0x2e261a1833b0811 0x8fc3e783bf05ed 0xbec33a8667056a))) (q (q (w 0x2d3407786030bfe 0x9c445f810b0f32 0xd0c0c3803685ef 0xc845298027096e) (w 0x5443e587c9120a 0x7740ef8195029a 0x1cfc033860308e6 0x1f2201bc31f0eea)) (q (w 0x5340a880270642 0x102a482c31f0eea 0x15041908509088a 0x11141df8b289717) (w 0x12741ab8aa2888b 0x102c203830f14e6 0x1f243fe8609088a 0x62c0ca87cb1716)))) (q (q (q (w 0x2d3418f877508e6 0x156c45f810b0f32 0x1cfc1cc85590a1e 0x11165b885ff0276) (w 0x241422287150571 0x70402b802902f6 0x1f403f855b0ab2 0x2134363862f0dd2)) (q (w 0x193c3288655100e 0x1cfc0338399006e 0xbdc3d581390276 0x1dd430185ff16e2) (w 0x2d3400580ef063e 0x4043b3810b0f32 0xa645f8473025e 0xe1c01bcb530f9d))) (q (q (w 0x1f2c3e4848b02a2 0x1dd445f853b0a7a 0x18241388799063e 0xc7c3ba847300ce) (w 0x20da0bdc8bf0216 0x4dc3d587590532 0x17fc0bd873f0276 0x42c3cc80ef0c06)) (q (w 0x26443e5417b917e 0x1f340bd819505ef 0x1e6418f87750052 0x22fc239812f0216) (w 0x5ee133825a8053 0x21841c3c06703bd 0x5ec14644458e7e 0xa3c23986d7077e))))))) (q (q (q (q (q (q (w 0x2d340148787117e 0x22fc239812f0216 0x23e446888fc8053 0xa20bdc6030fa2) (w 0xa645f8473020a 0xc34206831d0fe5 0x16442cc83e70bae 0x1f4447c82810466)) (q (w 0x1e1c05686030bfe 0x22fc499844b01a6 0x416014812108e6 0xc7418683e70bc5) (w 0x41453987f30942 0x1b7c36c86650e1a 0x2d4c240848b09f2 0xd2c499844b01a6))) (q (q (w 0xc7c3ba8195055e 0x11cc228835b0f96 0x32c06880090242 0x1782082c8bf0052) (w 0x101418e830d07ce 0x1b221f3c47314e6 0xc3c1f387c902a2 0x180c2398a73080a)) (q (w 0x8fc056831f0eea 0xa406987870f9e 0x197442682b287cf 0x8fc1f388f90502) (w 0x180c0ca81050f9e 0x1e1c056831f0eea 0x1f2c499844b01a6 0x484239845106b6)))) (q (q (q (w 0xa406580d10012 0x12a42454105917e 0x11c41f089590fe6 0x216449d87ab0592) (w 0x8cc133811d04b2 0x14c08287990582 0x1144225893306b6 0x48405688bf08e6)) (q (w 0x34400480d30f0e 0xa406287590196 0x32c0698a54820b 0x22fc08283bf0052) (w 0xb2455887d287cf 0x219c33a82f90f56 0x180c2ff865d0cb6 0xb2c26c814a8953))) (q (q (w 0x1c2c2ea44d990ca 0x13643e9859b1562 0xa0c0a684b50976 0x17fc3e888f90952) (w 0x136622988bf0c06 0x1f222ebc5f9150d 0x23e426c84a911d6 0xc7c3ba86030fa2)) (q (w 0x11342eb85e108a6 0x6bc02981a5091e 0x2b423983e70582 0x2406987870242) (w 0x100c1ff80cb01a2 0xefc3e783b90052 0x17a0d2c8bf020a 0x1f4c02a845f05b2))))) (q (q (q (q (w 0x219c1598ab10316 0x23e4140865d109a 0x110c2eb85e10fa2 0x22fc30185ff08a6) (w 0x21643d5813b026a 0x1d643c387cf047e 0x160c50b88f880bf 0x19ac42488bb0502)) (q (w 0xd6c3e581950566 0x180c239805f089a 0xea418f8775117e 0xee43c387cf047e) (w 0x32c068800907fe 0x1e6405680c50242 0xefc01480d3034a 0x1d9a014c8bf020a))) (q (q (w 0x534147405f826a 0x20140d2c1e1020b 0x18430182b30cda 0x1dd40ca8029024e) (w 0x8cc14641af863e 0x6be0148127035e 0x1e1c476823f16c1 0x1843018195035e)) (q (w 0x1f2418f87750052 0x13e445c8584835f 0x23b43278919119e 0x238a1adc48308e6) (w 0xf044848b2f1266 0x62c160826704b2 0x184239878706b6 0xc7c3ba80290246)))) (q (q (q (w 0x2d1a1f3c8bf0f9e 0x110e2058407003e 0x50416287270295 0x1f3419284090846) (w 0x2ac449683070fa2 0x1134229811d08e2 0x17fc004806d009a 0x49c22183b90246)) (q (w 0x6bc3cc84730052 0xa3a254c8bf0fa6 0x2a1c25484d9803a 0x48c160824d048a) (w 0x1e641f388bf0772 0x16143928719035e 0xa409384430752 0x1f3c3e4848308e6))) (q (q (w 0x12a40c581a48953 0xf9c2c286fd10c2 0xc7c3ba80610c06 0xa409384430752) (w 0x1e643e4848308e6 0x226a0d2c7cf035e 0x69411982c10096 0xc7c3e781af0f32)) (q (w 0x69627480290246 0x17bc2bc8b810bbd 0x29cc1ab844d08a6 0x219c38686c71166) (w 0x544476864f0ca2 0xa442048787081a 0x2a1c004801d003e 0x8cc160818b0096)))))) (q (q (q (q (q (w 0x1dd409180610bfe 0xf041dc87c9063e 0x6943e587d30f9e 0xa40938443077e) (w 0x126a0d7c8bf08e6 0x17c428b84bf0626 0x1d64226829d08a6 0x264421183570f9a)) (q (w 0x9fc2d085a314e6 0x212436385831166 0x194446788670e1a 0x1e1c0a888ed0c9e) (w 0x18430185ff0522 0x1f2418f87750246 0x1f2c3e987cf0752 0x62c0d783bf034a))) (q (q (w 0x7c204840d003a 0x110c1e0804b0012 0x11cc0148127117e 0x107c4c88b6687cf) (w 0x9a4328870d1166 0x1e1c12c88ed028e 0x1f2418f877500c2 0x1f2c3e987cf0782)) (q (w 0x49c22183bf034a 0x103445f84730052 0x7c20483e7051e 0x62c0258009003a) (w 0xa409384430782 0x20221f3c8bf08e6 0x7c3e68409081a 0x292c28380090a76)))) (q (q (q (w 0x2ac42f684530a1e 0x160c39287090e32 0xea43e485ff0b36 0x1f4c24687cf0782) (w 0x6943e583e7035e 0x11cc0938443077e 0x142a0d7c029117e 0x12a61ab844d06fe)) (q (w 0x17922f1c1cf0a71 0x18be1868a731712 0x6bc3e8865b8952 0x12341dc812307ce) (w 0x110c1df81a50f96 0x22fc2398029024e 0x69432d87ca835f 0xee409183bf091a))) (q (q (w 0xa409388bf0886 0x23e446341a588e6 0x1dd43018151047e 0x13645b643e7863e) (w 0x1f442cd83e689b3 0x196e5b081e087cf 0x8fc1f381a50316 0x1e6426c878702a2)) (q (w 0x18430187d3035e 0xea43e4831f0eea 0x110c1df87cf0782 0x22fc2398029024e) (w 0x126c2068a44834b 0x20e43e684bd02f6 0x204c18688331712 0x9fc3e5866108de))))) (q (q (q (q (w 0x180c3e888f90cbe 0x6941dc812300c2 0x8fc3ba87c902a2 0xc7c1e084d90f0e) (w 0x49c22183bf0f9e 0x1e6445f84730052 0x1f2c0ca835a82f7 0x8fc0bd862f08de)) (q (w 0x1843cc84d90f0e 0x1f2418f87750246 0xefc3e783c10772 0x11cc01481270886) (w 0x1cfa0bdc8bf034a 0x1bc17d81af83fe 0x19dc16480090f56 0x117c2268b25009a))) (q (q (w 0x1dd409186030bfe 0xd6e23988bf063e 0x2402685d70899 0x2e2420485dd003e) (w 0xee4091830d14e6 0x49c22183bf0782 0xf9e45f84730052 0x11bc3e5848306b5)) (q (w 0xf043e4812307ce 0x49c22183bf0f9e 0x22fc0d284730052 0x2b5454a435b82f6) (w 0xc7c091846f08be 0xa40938443077e 0xd6c45f81a508e6 0x1134231814087cf)))) (q (q (q (w 0x1bc00f835f145e 0x11cc01481230006 0x175e1f388bf034a 0xdb42ce859f10a5) (w 0x156c2c1814f037a 0x22b411981df0aae 0x19ec16088070e4a 0x236417d818b0cea)) (q (w 0x12f416487ab0402 0x18430185ff0f9a 0x1f2418f87750246 0x6941df87cf0752) (w 0xc9c1ad87d102f6 0x110c1dc83e7061a 0x11cc0148127117e 0x10740c180ec829f))) (q (q (w 0xb3c0a085730296 0x118c08f85fb04ce 0x134025844d0582 0x48c2eb800900da) (w 0x53c41c817b0782 0xf9c1868b891066 0x49c45f84430772 0xb240d284730052)) (q (w 0x12e208fc1a502f6 0x24ea0a7c01d003e 0x2cb20bdc11f0a7a 0x60e2058407063a) (w 0x23cc12d828d0f0d 0x504164879905aa 0x117c231831d145e 0x80c025806110ca))))))))) (q (q (q (q (q (q (q (q (w 0x1b439f831f0eea 0x11340bd87cd000e 0x48c0268621023e 0x11cc0148127117e) (w 0x1bac433892c834b 0x1f2c0d287d30c46 0x1134229893b0a82 0x22fc09185ff08e6)) (q (w 0x1dd4101804d023e 0x1b439f8399063e 0x696014817b0f9a 0x25ba193c60316c5) (w 0x12dc5b28b8906ae 0x62c0ca87cb0a82 0xee403088ef064e 0x7c00e83bf0f9e))) (q (q (w 0x1bc39f820314a6 0x47c0c183c10012 0x22fc2398123024e 0x5ec3e68029034a) (w 0x962193c31f0eea 0x62c1608267051e 0x155c378886103ba 0x123c28884b50976)) (q (w 0x1e6449d85410f96 0x180c2ff87d3064e 0x7c00e83bf00c2 0x24037873f0406) (w 0x49c08f81830782 0x69445f84730246 0x1dd40bd87cd0052 0x176c2fe417b863e)))) (q (q (q (w 0x11341bb85bf063f 0x12d45c4830d10ca 0x294c00f801d091e 0x12dc5c4830c864f) (w 0x5ec193854108de 0xf04004801d003e 0x6940c183bf0772 0x49c09188bf023e)) (q (w 0xbea014c4730052 0xf74226411f83fe 0x35a0bdc9b90796 0x4ba06bc003000e) (w 0xa442a418393c6 0xacc0a68adc834b 0xc9e430862903b6 0xa3c14580cf1685))) (q (q (w 0xf9e1ee83ca86b7 0x1f3a231c1510f91 0xef4591459d8b22 0x133c258459f861a) (w 0x17fe0a282e28baf 0xa2c06788e702d5 0x8d4159462f851a 0x22ac554423585da)) (q (w 0x1b260a689388cbf 0x232a375c5110bd9 0x45a02bc05700b2 0x160202cc0f30146) (w 0x16bc4ba470b8906 0x20de26d856a8e4b 0x95242acacf0bbd 0x99c28588598576))))) (q (q (q (q (w 0x215429385fd06ea 0x16bc2c7858d013e 0x226e2d785e1160a 0xdde28383770a19) (w 0x14361fd847d0dcd 0x156a459c315071d 0x194c0f048b98732 0x1dac3b787828ca7)) (q (w 0x138c0a388588edf 0x163c2c6809f0686 0x22fe0a8885e90b3 0x1f4c3e487f50c1a) (w 0x1e1c09d82f10f9a 0x1c8a463c06105ca 0x1ccc3e987ab0c1a 0xbc43c148d18f9a))) (q (q (w 0xb1c09988d10ed6 0x1dae3ba812f118e 0x1cfa231c4630f0d 0xbc43c348c78732) (w 0xffc014876a91a3 0x51444d84a90dce 0x27c271814704aa 0xddc2a186070b1e)) (q (w 0x16345828343061a 0x12a608380088053 0xffc1fe8123004e 0x51c12a8b050dce) (w 0x42c2c7858d013e 0x163404f814704aa 0xa40c389a70b1e 0x9e1a1885909c6)))) (q (q (q (w 0x177a014c9230ee9 0x14344cd4027804e 0x9e0138b050b1a 0xfec3738a4110a9) (w 0x2c1401389910a76 0x149428340278b1a 0x18342aa43fd8a76 0x9e01385e08a1b)) (q (w 0x178e1bb85e30a0d 0x192a3b5c9210c09 0xb020cdc19b0c36 0x15140b6464b8216) (w 0x282242ac1f103da 0x1260f881ef0092 0x18041a889dd1259 0x31c14848598c06))) (q (q (w 0x14fc59948e382c2 0x23b603b800891d7 0x1eaa477c53f03dd 0x4dc11848f38272) (w 0x23f603a88ec8463 0x1e52482c1c50581 0x293c19148299052 0x21461d988509213)) (q (w 0xd7e228893306bd 0x2372490c1cf0bf9 0x23aa46ec1f50346 0x14a428348eb8a5e) (w 0x1822294c5430346 0x21e43cc49238a86 0x24ee072858e9273 0x20a24b7c30b0745)))))) (q (q (q (q (q (w 0x7ac304476d8eda 0x26e62a286089053 0x126a4eec0730e7d 0xbbc3ba4a099026) (w 0x28be29e88aa942f 0x20ac3ca82ed0f05 0xbb617687869057 0x15b2522c5451691)) (q (w 0xd441c54a4b8a42 0x2d22551c39914a7 0x945a04aa98786 0x4ec39f4acf8dae) (w 0x34403b812e964b 0xd7a596c47f1653 0x42c59680090782 0x2cbe0d581a908fe))) (q (q (w 0x4ba599c5110d79 0x2c5a464c47f1192 0x27c1604b418a86 0x2d3617587aa968f) (w 0x1bc0044b538eea 0x2d8e2a084b696c3 0x4ba468c8d10ee9 0x2d9623f80d1003e)) (q (w 0x2d9e29d853d0915 0x105c301860110b5 0x2236301888c90b7 0x52a5b8c4830f11) (w 0x84410b8b818586 0x2d060d58b409717 0x27c240ec5431039 0xba43d449f18b32)))) (q (q (q (w 0xba43c94b8d8f0a 0x1c40f647b78f6e 0x7ca038c21902b2 0x181c5c7c01b0042) (w 0x2e46147828b1686 0x269a1fec1a307f9 0x177c2f089a78686 0xf8c18489a89727)) (q (w 0x25ba4d4cb930b82 0xc1c1d3496f8612 0x16bc1e643a5874a 0x7cc02581b6874f) (w 0x2e5e25e8556972b 0x2e661f988630715 0x15b25cdc26d1205 0x25825cec4cf0a7a))) (q (q (w 0x1ac457b4b9f834a 0xe841864ba192f6 0x1a8e43386a29747 0xc9246ac8d5092d) (w 0x28b61e68a2d000a 0x2792599c60d1665 0x2c324f2c60d0a22 0x65427a4ba594e6)) (q (w 0xd0c19c8802974f 0x2eae26b84b09753 0x1f4a423c84703bd 0x213c3d548939126) (w 0x120c40a872a909f 0x2eb629f8608902b 0x1f445d7c4170eb1 0x2ece04f825a9763))))) (q (q (q (q (w 0x126a5dac2690b16 0x22b445c4bb7862a 0x2eee17387aa9773 0x18225decbb10f71) (w 0x1a645514bbf824a 0x126c36587cb0e7e 0x1024147830f029a 0x1f343e887b9097a)) (q (w 0x180c2068bb10f92 0x1f3442c87d29547 0xb6445788598f96 0xa340ab82690296) (w 0x48455185e1051e 0x3bc20681350276 0x151429f85430c0e 0x2f06134828a9547))) (q (q (w 0x2eec1768aa3177d 0xe1442b4aa38f7e 0x15141f44bc38242 0xbb45e18aa287d3) (w 0x2f0e31585ec9547 0x2f16202833b1305 0x101c03a83c10011 0x11f40698659165a)) (q (w 0x280e5018498978f 0x1f3418a83991665 0x1f2c39f87c90fa6 0x1541a587b90c06) (w 0x240a582d9039a 0x79c09780c904da 0x18242a1853f03d6 0x4ec0ab816302c2)))) (q (q (q (w 0x179425d85e108fa 0xbb45518bc7177a 0x11c2599cbbb081a 0x112c49985af0b62) (w 0x3241348bb504b6 0x4d4599828f0516 0x2f1c5de85e108fa 0xbb45dd82af1546)) (q (w 0x27c0044b33881a 0x2cb4203828d00ea 0x2cb6069847f0cb2 0x20a60978829051d) (w 0x8be180822f05c5 0xa1c134825b0b5e 0x150c2458596978f 0x21ac2d883c91222))) (q (q (w 0x14fc488814a9793 0x21443e94bcb9352 0x18043e787bf0ece 0x2f242cc87b90c06) (w 0x4d45e3828b02c6 0x20a40648127055e 0x2a8c5968bbd0bc2 0x10345dd8b3305da)) (q (w 0x2cce16c814a90a3 0xa2c0ab88510b76 0x20a40648127178e 0x2ef42f08135055e) (w 0xbb45dd8aa3165a 0x9a45994829881a 0x2f2c488886a90a3 0xa340b1826910a2))))))) (q (q (q (q (q (q (w 0x4ac09488a7051e 0x2ef42f088290c0e 0x2eec176840d165a 0x12c0f748299546) (w 0xea435b8aee90a3 0x2cb619284089547 0x20a617788290ee9 0x20a641482e711e5)) (q (w 0x197a428c85103e5 0x179446085df07c6 0x2b5c56985848cbf 0x6040f948f38766) (w 0x21e432c4ad3830a 0x2f3626e88c09793 0x2f3e202833b0bc9 0x228a454c0c91151))) (q (q (w 0x17945de48a380ea 0x56c0a54bd1881a 0x24b25eac48b17a7 0xc543e683f70d46) (w 0x1f4c4608bd1016e 0x1e1c3ac87c90f72 0x6ac5e98a370f96 0xb1416481f1115e)) (q (w 0x11fc09a81390602 0x22a4097860708fa 0xb0c30186010206 0x181c45146a38012) (w 0x1a8c083812f0602 0x2445488808d47 0x5f40a546a38d46 0x6a445182c104ce)))) (q (q (q (w 0x181c09289110d46 0x22ba351c879025e 0x10aa5e9c4530896 0x2f661838bd78616) (w 0x1fca4f3c3ff13cd 0x14ec52047f388f6 0x271629e89c49483 0x1ee232cc47f0cb1)) (q (w 0x14f45654baf975e 0x2f6e30788409597 0x188a44cc53d1131 0x182c55846238c1a) (w 0x24b6306892c9563 0x2c6a56bc47515ad 0x14ec5254b1b8a8a 0x1a3e23b868e9497))) (q (q (w 0x2be24c7c477131d 0xb9c57f4af98c16 0x2c861798b2095ff 0x2f3a522c6071489) (w 0x11dc3964bcf883e 0x47e175811e8e5b 0x2722312c6150c49 0x5145e649c985d2)) (q (w 0x205e3088816979b 0x212a4aec60b12b9 0x183c57d484b8c1e 0x236617588d895f7) (w 0x1daa51ac2e71469 0x11e45cc4bdd85ce 0x281623c8a049733 0x2b62193c2ef064d))))) (q (q (q (q (w 0x183c08f4ad988ea 0x1c4e0038712823f 0x2f224e4c6151391 0x11dc38b4bc988fe) (w 0x28ce2a08a328e2f 0x1aea4e9c47913a5 0x183c51a46bb88f2 0x2f763078bdc946b)) (q (w 0x2082506c4791419 0x170c2c748218c1a 0x2a5c0f64bdf93ae 0x200c244899c952f) (w 0x2f862418498933b 0x6da5f1c53f0ee9 0x4ac3044be5838e 0x7bc4288be497cf))) (q (q (w 0x2fa6064824697cb 0x4ba5f5c37306b9 0xe8a5f6c47d10ae 0x4a43044bd797ae) (w 0xa325f8c53f17df 0x2fd60a58bf384ce 0x229c0f881a117e2 0x6865dd853f05da)) (q (w 0x2fd25f8c53f1221 0x2fc40c18bf58252 0xbb429f88a70342 0x26420d0ca171776) (w 0x13c0db82ed17ea 0x27c5a44bf7855e 0x2fda5fcc28d0012 0x14fc0f888a717e2)))) (q (q (q (w 0x6860d08bbb05da 0x285a5f8c09b04b5 0x140b541a18342 0x2f9c0d04bf784b6) (w 0x2fee093828e8343 0x6861778be30341 0x24425f1c01b051d 0x4d43ba82e311fa)) (q (w 0x27f447e4bfd93fa 0x2ff43b682e11222 0xbbc15785af04da 0x58c5c942e185da) (w 0x2ff45fd81f297fb 0x3006094828e97ff 0xbbc1708bff0ee9 0x165a170c2ed0342))) (q (q (w 0x944148409d813a 0x9a45f842918192 0x52a5f8c12f051a 0x99c4e181c5114e) (w 0x7c450b49c3800e 0xa34133825b1386 0x182417682af0252 0xb865f38bbb05c2)) (q (w 0x1dd417681eb17f5 0x2ccc5e541eb85de 0x2bac50b854502ae 0x270e13682ed055e) (w 0x1ee418a83991731 0xd2c3e6873f0f92 0x165c1d48af100aa 0x20a406982870242)))))) (q (q (q (q (q (w 0x21643df4bcb85da 0x21660778857115e 0x5840e68bcb025e 0x15142a180e503ce) (w 0x16bc3ba822f05c6 0xbbc157826d1386 0x4ec0f582ed0c0e 0x2c1421541e7826a)) (q (w 0xa3c0a380d315d6 0x15140728bfd09c6 0x1dd40f5c5df0686 0xabc09c81e70bc2) (w 0xb840d082ed05de 0x8be5fe828e83cf 0x79e17381e70f55 0x584024804f0011))) (q (q (w 0xb86146828f0136 0xb9e18a889d131d 0x227a177c04f0091 0x293c273489d8c06) (w 0xa3c17644e78962 0x227c00d89e0913f 0xbb42a281f310a2 0x270e5f381f2913f)) (q (w 0x20241f98577092d 0x1a5438686a50d8e 0x1ee41cc8315071e 0x1ff439f87d10f9e) (w 0x202603088290c06 0xfda4f0c1a10f99 0x180418a84bd162a 0x49c54b4b158c06)))) (q (q (q (w 0x150c17682af051e 0x13ac4c94bcb9386 0x210c40985550716 0xc541fb86a7115a) (w 0x1f443e587b90732 0x20a430186010ffa 0x2b43e4873f03ce 0x7b4027812f0cb2)) (q (w 0x278409d8bcb00ea 0x181c44f8bbb05da 0x52a027c9c30a86 0x12f43f844eb97d2) (w 0x1804408489f8fba 0x2eec09d88c69023 0x2fee0d087cd1797 0x324003847f17f1))) (q (q (w 0xfcc1d6868897ff 0x1aa432187cf147a 0x2c7c06e89fd0d32 0x204424d889d0d96) (w 0x1f243ac87b9062a 0x180c30087d10ffa 0x2ffc04382ed1052 0x58c0b0814d03ce)) (q (w 0x2eec09c82ed009e 0x1962043c9e117f6 0xf6c03a83cd10ae 0x34c5a4840917f2) (w 0x28f60b1816108fe 0xc9442b83090799 0x34c5a48a3d0cb2 0x243dc807508fe))))) (q (q (q (q (w 0xbb4027816302c2 0x2b45f64a3d810e 0xc54173889d0f7e 0x1ff43e487cf1012) (w 0x5344148a3d07da 0x13c0b081e702c6 0x2eec09d89e105da 0x174c1e9887085cf)) (q (w 0x1c2430b864307e6 0x2c405a80dd0d52 0x204436587f7163e 0xc5401c87ff113a) (w 0x1ff43e487590012 0x270201cc6030c02 0xe206ec59f10ca 0x27845fd814d1052))) (q (q (w 0x2eec09c81e7010e 0xbb4027816102c6 0x21620f3c1e70fa2 0x92417085431666) (w 0x684069828d0cb2 0x4d4027816102ae 0x1d417682e71776 0x21c00481e70f72)) (q (w 0x285c176804f02c2 0x141402981b0809f 0x291c26540878a0e 0x6c624784ae8343) (w 0x264a0f3c4cf0bbd 0x1c42170c6e90fee 0x33c5b542e79772 0x2bac0be816b000a)))) (q (q (q (w 0xd6c0b080088997 0x177c134828c8b3f 0x16cc5fe828a8c87 0xddc29c47118492) (w 0x242425c48098a0e 0x2f1c0f585e09023 0xabc4d881e30516 0x4bc06180070a92)) (q (w 0x1d4084813505da 0x13c5dd847d142e 0x13ac2cf41eb8fa2 0x85c10882ed03d6) (w 0x7ae0278a171776 0x13ae3df8ad70f71 0x12ec53f48598f9e 0x22b4446855b115e))) (q (q (w 0x1ee435380f90766 0x1f3c42c87bf0ece 0x2f2c0fb88290c02 0x1c4406980ad03d6) (w 0x52c09a82ed0a92 0x13c50b82170422 0x52a0f5c7d11776 0xa343e88bfd04d2)) (q (w 0x84410b81eb051e 0x285c02782ed1776 0xe43dc41eb8a92 0x17145e5882908fe) (w 0x78c09c860903d6 0xbb45aa828f029a 0x285c0038003009e 0x13c4378a168073)))))))) (q (q (q (q (q (q (q (w 0x78c5f4859e83c7 0x2eec50b82ed0072 0x78e18a87d88073 0x1ee2388cbef0071) (w 0x151430187c914c2 0x156c37486a10e22 0x13c0fb88290c02 0x34c0568bcb142e)) (q (w 0x1f22176c2ed0072 0xbb425e8a170a8a 0xe601c8bef03d6 0x285c5dd821d0f99) (w 0xa2201cc039009e 0xd1c01a404f8576 0xa261628b8083d7 0x122a176c4fd0ad9))) (q (q (w 0xa321a3cbdf02be 0x280c2f64603951a 0x1a8630085110906 0x29a228bc39b0a2d) (w 0x52a388caa502fa 0x18ac2c14829848a 0x1fac2cd87e68c57 0x22360ab828890e3)) (q (w 0x17522bbc57712d1 0x105c58a489d897a 0x28c05280569213 0x1632051c119022e) (w 0x57c2464119877e 0x24b430c86229383 0x29a4010828c8c33 0x20a414649e1849e)))) (q (q (q (w 0x24c2501c02102ba 0x24c6203840b0672 0x179250bc01d17c5 0x170219fc33f067a) (w 0x1a822e0c24f048a 0x141a350c59b097a 0x281251ec8090396 0xd2c2284a618766)) (q (w 0x2c7e066828c962b 0x20a25b5c1630515 0x2e06146828f02be 0x1c6e305871b1561) (w 0x10ee21d89f10bdd 0x209440586b70e32 0x2b9e57385e493e3 0x85c58d4bb989ba))) (q (q (w 0x2f1e18a849c9777 0x2eea5e5c4d715cd 0x2dc4064bbb8356 0x2d52406c29f082e) (w 0x8fc1404be381a6 0x2f0e5e185808503 0xae25f6c9430b21 0x111c07783a916f2)) (q (w 0xa3a5bcc039089a 0x1fec0ef4bf982ae 0x29862418a6097f7 0x16025fec0d30855) (w 0x1bde2418ba70dee 0x1bd40ed4bff847e 0x12ec53746f58b02 0x6245f8816e94df))))) (q (q (q (q (w 0x1421580330196 0xc341cf80790272 0x15cc303853f067e 0x16bc2dc89671596) (w 0x1c2ef85e50bee 0x89426e82c9000a 0x16bc2ef4c03956a 0x301e1a887be980b)) (q (w 0xc02a81271691 0x3445b2840a9813 0x2a741e68c090012 0x4440018b4896cb) (w 0x2ddc3d04c09879a 0x302e42688cf056e 0x1e043c78b75056d 0x7841c78151092a))) (q (q (w 0x1e3e605864f0d26 0x1e0601c82f10f01 0x1e6c39b80670f1d 0x2ddc3a347378f02) (w 0x1d1e3c0878f00ce 0x1e243ec823f16f1 0xadc33588bb0e8e 0x1e0422383a90e6e)) (q (w 0x1cdc0ca87988e6f 0x2dec3c54737834a 0x1e0439b87e10f3a 0x2fc460484470752) (w 0x2d9407781210246 0x1dd41d1842b06fa 0xcfc59c85e50366 0x15cc303853f0726)))) (q (q (q (w 0x17dc2dc89671596 0x4e42ef85990bf2 0x292c16d82d90592 0x13746028c03044a) (w 0xe7c186437d956a 0x17dc2dc8573067e 0x177c55a84dd044a 0xdf655a84dd06fa)) (q (w 0x5445d3891b04fd 0x1cde11f82f10906 0x1b423a3c53d02d1 0x5dc266836907a6) (w 0x13e42c285810656 0x1cdc0ed8499093a 0x204c4028483032a 0x197446786611216))) (q (q (w 0xbc40a8823f04fe 0x1cde29d88fe8da3 0x24fa3a3c4cf0e8d 0xe45c3478182a2) (w 0x740db81f08f1f 0x11dc52947e18006 0x246e23b870691ff 0x181249fc947056d)) (q (w 0x14f42584947970a 0x24cc498844a94a7 0x1fca5b2c47b077e 0x2f125bac33b0686) (w 0x2aec4ac87f30942 0x24cc3108b75061a 0x2dd61df847b0896 0x2dde01c860d0e55)))))) (q (q (q (q (q (w 0x7d2334c0390cd1 0x16644a44b7980ee 0x1b1c2ea88310932 0xbea4a4c70d1092) (w 0x280c1474b7b8402 0x2e1e11e8284970b 0xa325f8c5b30f9d 0x30261348c038252)) (q (w 0x1cfa605c6a910b1 0x21043d54c0d80ce 0xecc5be4c0f8272 0xc541a887d496fb) (w 0x1ec2608c38f071a 0x1fa2399c9290e66 0x27ba494c6150c26 0x150c53a49ef8536))) (q (q (w 0x142e282850b1502 0x2c1a53ac24f0b21 0xe644bc4a8180e6 0x2b6c21e4b078c1a) (w 0x304e55c870495b7 0x305610982190295 0x304e1318c130b51 0x305e2578337133d)) (q (w 0x139a60cc3370645 0x126260dc4b115a6 0x20a41454c1d82a2 0x23ec0d681f0983f) (w 0x12e40a783229843 0x26542cb4a4f949e 0x242c27a499584a2 0x30960f286a29847)))) (q (q (q (w 0x2eaa613c0391015 0x18fc28d4bab82b6 0x2e740e388c08a37 0x30a610a814a8c7f) (w 0x22e2615c4c50931 0x6944054c2d841e 0x17b4618c719185f 0x165c4eb83c89867)) (q (w 0x17c4277843c8793 0x219c358843a986b 0x26ae22989aa8877 0x23ba61bca3110c9) (w 0x16b261cc18b029a 0x29e42f24c3b87a6 0x298a61ec52d09ba 0xe46174a638b32))) (q (q (w 0x31060d28604987f 0x2452621cb9f05f9 0x2e7c17c49158072 0x311611f8668973f) (w 0x311e33a86671229 0x179a44ec6111139 0x80451a45e789c2 0x312e2408ba69893)) (q (w 0x126424e832b0999 0x2e9c52685ec989b 0x313e23e844a949b 0x1dae01c81950ed5) (w 0x1daa376c0390dd9 0x30ec2c24c518466 0x122444d4c3b8b02 0x315626b85de98a7))))) (q (q (q (q (w 0x9520c6c18d03b5 0x14ec2b74c57813e 0x123c25a4c598a42 0x14c45384b6396c6) (w 0x2e8a298c56f0ae2 0x2e8e2988a71873e 0x29aa62dc1950565 0x52a535c5ef15f6)) (q (w 0x28d257dc2270446 0x2341214c5d834a 0x90e01c82b70566 0xa2c4288b8f1685) (w 0x26a25c7c16316aa 0x2e4262fcb9304d2 0xd0c5534b9190a2 0x1782553c647180a))) (q (q (w 0x29fc2dd84e30686 0x318e229890298c3 0x16aa2dbc2490b6d 0x16ae2ea85d907ae) (w 0x15c2372c6e50a3d 0x30ea268c4d10742 0x1b4c6264c658e0a 0x99c14546d38c3e)) (q (w 0x319e1898496989b 0x2baa48bc351122d 0x65449f4c6982ae 0x197e32f856c927f) (w 0x31ae267821d1319 0xb92636c06703b9 0x29d2637c2c1038a 0x21b44b14a758752)))) (q (q (q (w 0x2ac24b1c7ab1102 0x18ae2cd83b30c56 0xa34119824f0f9e 0x4a445787bf12c6) (w 0x1f44427813108fa 0x13743c649638fa6 0x7cc3ba4ab18296 0x7dc030814d03ae)) (q (w 0x31c60d58bcc83af 0x19c2295c52b0a11 0x31d63638c73862a 0xb0263bc4dd0cbd) (w 0x179263cc1ab1676 0x2e7263dc30d09c2 0x178263ec1cf0392 0x31bc146826d01ce))) (q (q (w 0x32065fc882898ff 0x7fc3914c839222 0x82c1028a6a990b 0xeac1d986750e32) (w 0x81638b880b0e46 0x24441028c790f95 0x22bc3df8c850eea 0x4ac098847d024a)) (q (w 0x1eac4b185c5109e 0x1cfc44082058fa6 0x81439f420b826e 0x320c63f4205826e) (w 0x4c409281290eea 0x82c10282eb0256 0x31da102c9630f56 0x4e4102420b844a))))))) (q (q (q (q (q (q (w 0xeae26b84b6840b 0x22da4b1c47d08d9 0x1f3245bc80b0cea 0xd0c2154a6b8c1a) (w 0x31e62f085df07c2 0x7c263fc42b0bc9 0x1d3a641c19f0426 0x1d4a3a7c8e50f22)) (q (w 0x1c8a3c8c8e50f6a 0x16bc37347b58402 0x321e165814a91cb 0x5f40b44c89859e) (w 0x54418a881482d3 0x7fc03388d89917 0x3216642873e91b3 0x32363ba81370f56))) (q (q (w 0x323e1678c3d190d 0x12dc42185091821 0x160c4ab86f90576 0x2ce40be83b3000a) (w 0x9642cc8393067e 0x15ac2b685e50f9e 0x52c26e8c050bbe 0x181c1198c8f0596)) (q (w 0xbd2608c2cf07da 0xecc2c1885904ee 0x103446786a50cea 0x194440387cf0b32) (w 0x30142ef85e50c9e 0x32240c584dd03ba 0x19c3e68c110582 0x1e1c39f861503fe)))) (q (q (q (w 0x1efc09281370f56 0x1dd4303820507da 0x1cd2403c47d191a 0xbe40ff87490536) (w 0x7fc4f7474985f6 0x30463e887870e7e 0x225c3ba81370f56 0x31c5c24807900e)) (q (w 0x7fc033885e970b 0x1dd442fc7ab0e7e 0x30f42b64c8d829a 0x2e140a58aad02fa) (w 0x1eac30a87cd059e 0xa341478245191a 0x181c1028129026e 0x53442f4205900e))) (q (q (w 0x1dd40948137051e 0x2d4c1028897100e 0x24c1f580a8840b 0xc601880ec8127) (w 0x8141f5c47f0f71 0x201e4278c84840b 0x1cfc0ff8961181d 0x8143ba876d0f32)) (q (w 0x5445fd849a90bf 0x271425d87c9062a 0x22ca4b0c5211072 0x2df2423c151108e) (w 0x1f3c2cc8915117a 0x1f242678c5315c2 0x14844b08393108e 0x1efc07c893f0f96))))) (q (q (q (q (w 0x1d9c03381ff08fa 0x4c43c3873f0f9a 0x201c42f87990c2a 0x8143dc876d0eea) (w 0x30443ba4807826e 0x201c44b82050eda 0x19a2403c7ab026e 0x238415a485f8466)) (q (w 0x7fc03388bd83be 0x24fe0af8aea91c3 0x1db43ba81371909 0x2ab42f24961840a) (w 0xa3414589cb01ce 0x3e40a688e09397 0x4dc3df828f0e7e 0x4c43b3847d0252))) (q (q (w 0x18543e689cb0466 0x1dd44b088970f32 0x81640382050eda 0xc7a403c9c115d5) (w 0x28c459c431f8a5a 0x14842848c5911c3 0x8143d549618c0e 0x41608281de840b)) (q (w 0x782102c47f0409 0x278400449c18316 0x20a6414898c9397 0xc925c2c4dd1075) (w 0xcbc12f4bfb8006 0x184c10089ee84bf 0x1ed630a87b4981f 0x1f2a2e0c5c10bc1)))) (q (q (q (w 0x181c5274c11980e 0x2c5e3038b16949f 0x251a61ec3151325 0x5445db4c85829a) (w 0x323663987d6976f 0x323e2b681cf1181 0x181c28381c5010d 0x163462b858e9923)) (q (w 0x32562d981e69927 0x235a07ec0fd0c35 0x3f246bc3150906 0x2aac63d40fb81f6) (w 0x325e2d985de81fb 0x177a64cc3a9089d 0x70c0a54c9b8b12 0x5445f041c3830a))) (q (q (w 0x327e162814a993b 0x99c650c26d0b1d 0x231c03388209947 0x4e410248218e7e) (w 0x32961198ac8840b 0xa3a653c0c3051d 0x65432d4ca982fa 0x231c30688448cb7)) (q (w 0x1f343dc87d30f92 0x32ae073828e908b 0x57c26b8c0515d5 0x32be2908aca995b) (w 0x3002658c1291951 0x12244c64cb38302 0x82a65ac9990492 0x2e0265bc1450c0e)))))) (q (q (q (q (q (w 0x26a265cc129058a 0x32e4147828d049e 0x32de0a38cb70252 0xb8a65ccc4d15d5) (w 0x5140a38cbb826a 0x16bc4908ab2997b 0x330658286e6997f 0x191c58284e10855)) (q (w 0x31e465f4cc3980a 0x14840434cc58b5e 0x25422840878a76 0x201e0a38806812b) (w 0xa3c20580251691 0xa2c2558596998f 0x326e24f8c9a9993 0x12962f284a50fe5))) (q (q (w 0x176c14384010969 0x332464d8119094a 0xd1c14544a5877e 0x93c1464347828e) (w 0x33261a584489937 0x332e3d281950fc9 0x17b249fc147127d 0xb144144ccd8b36)) (q (w 0xb0c2538ae69053 0x51c5dc4ccf8c12 0x1bce40586f299a3 0xa3c2c684a513cd) (w 0x135c253849f198a 0x12962d78c050c8e 0x16bc32389e70b19 0x334e2d78b92894f)))) (q (q (q (w 0x230266ac4bd0de5 0x5141128cd789a6 0x1296252860899b3 0x255a66dccd11051) (w 0x3212011c0230802 0x8cc5264401832a 0x25ec3b587191232 0x2fc1234a4d9016)) (q (w 0x80c40d88b8848f 0x32164d48aea9037 0x2baa66ec02502d5 0x1c2a5fbc98d17ee) (w 0x337e3f387df10e2 0x1f643ea859b0dd5 0x32aa375c7d70fba 0x32fa3ecc64719a6))) (q (q (w 0x109421186e710ca 0x1f6426b84d5093e 0x182460286470b5e 0x57c144442586fa) (w 0x17aa655ca690fb3 0xd1c14445eb8a22 0x12c265fc24f1336 0x2972670c15f030a)) (q (w 0x281e1858357140e 0xc50b81110305 0x331c14783bf02d6 0x9242ff89fd01a6) (w 0x2ba457341838c5e 0x297629b85728bff 0x21ac2158307067e 0xb14145871109ba))))) (q (q (q (q (w 0x275c06980c31052 0xb0c5b38c9b17be 0x93c30489d91322 0x336e4ec8cda8e23) (w 0x24a0f5c18703d5 0x11cc102409384de 0x9be069828c840b 0xad2239c1d10e65)) (q (w 0xe415b42b58072 0xae601c82b8856f 0x20b2159c0390565 0x14fc54047338072) (w 0x22ce23c88b2905b 0x30b2268c53d09a1 0x15044ce4a818c2a 0x2f2e0a38bca933b))) (q (q (w 0x2e3a411c6151045 0x13746354b8f8a8a 0x18463088b96985b 0x33425c8c6071721) (w 0xe456d4b9786fa 0x2fb61298bec95b7 0x303a45fc2f1117d 0xbc43c04c0f85e2)) (q (w 0x27be17489ee8f03 0x322a4d0c0391341 0xe42bd447988f2 0x1a5e23b86968af7) (w 0x2082105c37d0415 0xe414048218072 0x208e17588228503 0x316a23bc47715ed)))) (q (q (q (w 0x51c6564af78072 0x11d623a88f298b7 0x25e2479c61313dd 0x88c5d149798c1a) (w 0x11e6178847893df 0x211a285c5270a15 0x2904503484785e2 0x2e8e026817a940f)) (q (w 0x11c41bf83790ae5 0x151a635c3b9089a 0x32ac0048c8b92ee 0x27f4090860913c2) (w 0x307a655c24f051a 0x1f5a60fcbcb199e 0x2992656c7e919be 0xd7c1e583dd0616))) (q (q (w 0x41c4bb83468797 0x93c65f8009154a 0x2f22532c9fd13c2 0x34c091810b159e) (w 0x71e0e3814a959f 0x330c4a984fb0915 0x331a662ccc518f2 0x17b25d9c28d1766)) (q (w 0x219c22c85d3098e 0x25ec38d82a50e1a 0x166c01c895d0e52 0x1ff417385d2898f) (w 0x27b458342e78fa2 0x7443fa873f118e 0x1f2c4f6c5110b36 0x1fd439f82e71336)))))))))) (q (q (q (q (w 0x1f443e9859b03a2 0x1ee45d887cf0276 0x145a173c7cd0272 0x156c2d385a5055a) (w 0x145e2e985d90aae 0x2932410c8210f95 0x1f2a526c0390a22 0x145c3fe8a4d1336)) (q (w 0x2ddc39488ad0e1a 0xb9c65587990072 0x1cfc0e887cd0fea 0x2ec43ac87d10276) (w 0xb9e3e987b90272 0xe441a5817b180d 0xc541fb86a71086 0x32400487b900ce))) (q (q (w 0x1cfc0568121019e 0x333e4c887cb0276 0x274e3df8c0713a5 0x2e8a668ca0b07e5) (w 0xea41af8ba3800e 0x274c085812f19a2 0x120c3dc8067062a 0x264466787cf0f96)) (q (w 0x274e3e4813b0e7e 0x131411981bd0565 0x174c2f688e7131a 0xa94314845b08b2) (w 0x181438d87090e32 0x1e6401c8c2712ba 0x1d9c0e887c913a6 0x166c09c8759026a)))) (w 0x1f444ec87d30f9e 0xb9c3dc81391762 0x54b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(11,109962371203209),(17,14564253847),(19,9187577560622870315190),(20,93698170950976262201860146),(23,5679292589441038684265956960772106),(24,7969898756286629200020),(27,68312389450507019835555954),(28,516155),(34,774704907479539853),(36,8781442908838840983698),(39,842273747109200022),(40,8634076146574324023500),(43,15717511525130361974661126),(44,10478165015062468829203),(47,1581084),(50,12322888963682014994439),(56,788223404620783751),(67,76473450479738993033724076),(73,134700644655253),(74,8191340772507713200275),(78,1094498966211616915),(81,703177749083817277195007696902),(107,963870386017198219),(110,76473524208164645364777099),(114,16040878255),(125,1824007880823758854),(126,1139547609419579561),(130,91280651564809512573853710),(140,1099011914909573335),(143,1441220604597755921),(161,222104838832168),(167,1071983720074961031),(169,31131758528153741401669642),(180,589329584920792334981152489639),(185,891425031574052344718489616454),(189,4908892835657731691631724427624587),(193,5111768928500739592234399633359004),(198,91276187042908412123127846),(205,17531121683048928624328710),(206,32038452888361113923944458),(208,36271648864101102147436584),(210,95),(215,79169199677487),(216,8929296117045168758982),(225,128105185681579),(227,130304208887976),(235,130845172359183),(241,1089997561311977543),(243,136905574195431),(245,128103306305670),(258,14966702233),(261,9187564047072390119593),(278,1080969475564880016),(279,9187577558970112794774),(280,8855301943827363070105),(282,1414162722278776874),(289,777460801234050365134383431720),(291,100617461899411),(303,297140974715045566830726447156),(311,14429905074),(320,11437499272096421175318),(324,12953542824),(328,133602945056915),(338,41875712504036637903923485177197346863),(345,172627285393450),(346,172627285393434),(347,172627285327898),(348,1414162721943142426),(368,13614242124081880907846),(371,41875712499084877746781964077600849967),(374,72846562340433964538658987),(375,8781442908837834277003),(379,16175054954),(386,216059672625224),(399,76473745654669620723523789),(403,15975704559003095130154),(410,124523196739434889154707464),(415,16711819465),(419,76171477315285562537951401),(422,3357685765020355543046),(425,15906275496),(429,12282282122),(431,8634076146023963771018),(435,1630361895557636173),(443,1071985919098724522),(446,139104932995265),(448,8154384215269987958920),(450,100617059221639),(451,11142112670088899641361),(466,16107839632),(467,76473745672675772358877330),(469,9187550532425552830630),(484,8966135553199758000274),(485,599233709365912283561411625098),(499,1089992620221554834),(500,1040432130981970062),(501,1826902),(510,1085496717980590253),(512,413510662695571284177535238191),(526,119311441690777),(530,76473745663670770852094105),(534,136354006220952),(535,62476312257366017395436919340032163912),(541,8458366497383761163935109322858522),(545,8486502191235264069775),(546,15975528920266895122470),(561,126456051392551),(566,138553297944732),(567,9335110969269954388122),(569,1080969473349263407),(570,34760233285634986286137366),(571,1558304301117038618),(572,38689869460746877603864623),(594,626472924476831503160591179928),(595,9335174031210079535255),(596,102814740267142),(598,133056142303399),(611,21270183533375360719027400891059904537),(612,1058448728715903115),(613,73148498426729119549366446),(616,1085494517279621265),(620,599232499111764944048062873743),(626,74962293218737005958660296),(627,74962256325246109491724454),(629,12618554848791562485782),(645,626468692609219500911581560987),(646,13577366650333306880080),(651,511845826933355506030479619962059104657425),(653,33853944816841031007174696),(660,1139539913509036205),(661,8781708637711677890730),(664,75264524673627467636146349),(666,9335151511563212128460),(699,896306371691534365523446489162),(701,63145348290971402350547985950191345693),(718,134154512908402),(719,100617059188874),(725,7627107077052457967525339045756980),(731,1139544311555612853),(734,136903694917813),(735,9335169527061367455956),(736,76171514087164425658622131),(747,9187564047074940698790),(753,9298240007917839073450),(755,1121530462131003561),(757,316950433269073898224575283262),(767,138555177189608),(769,842273745699684486),(770,237503102304318),(776,13577348635934797389872),(779,213856219643910),(780,4612194984015327526960),(781,222652312666118),(782,213308745809960),(783,224853617901608),(784,1094495120404332698),(785,13577366650333239574576),(786,37783101309046965024546833),(787,2842939),(788,3547451),(789,37783396492987540211163186),(791,76170812975765692351889564),(792,3547409),(793,3449113),(794,3514649),(796,3416349),(797,3514653),(798,3547421),(799,5111783787106347402141972267663531),(800,220455571390504),(801,1121523862846480534),(802,130567825837508035028238344),(803,139104933011672),(804,1139544862318362829),(805,120409074057386),(806,11843088944889862635558),(809,38689094494803009225408526),(811,2596428235151315378489095767769102),(812,118209782169742),(813,32341053336696339367772174),(815,76171514199768713013887148),(818,3547447),(819,3383611),(820,576512433309761562),(824,13208332681418425950255),(825,129204361674891),(830,3547457),(831,218258695880776),(832,3099395317538511470598),(833,222656742391880),(834,11806479192865622130736),(835,1414189110826229786),(836,224306009833544),(837,1544791853705740358),(838,1824024375511933004),(839,12322906983029065572432),(840,3023183),(843,4722776351122364284942),(844,3514703),(848,309521584070648513799190470694),(849,56523739179593322934091839),(850,3449175),(852,3514711),(855,3383643),(856,3416411),(859,3514715),(861,32342566118351713927315536),(862,316946806196426609613286752326),(865,3023207),(867,3449191),(868,100615380688935),(872,2434173912501107104681488659439663),(873,7261399777570449922909246547361830),(874,3383659),(875,999917328870465671),(877,264948790558054204299589271594),(882,37480832969660159670714408),(883,9003105606939157643476),(885,7707939644316302170567715534610534),(886,2176968032516785356826),(887,133604756594739),(889,38690090808160015501213752),(890,2353044269853599608671035514503206),(891,287236849716500806075570077743),(899,12765628835850292445210),(901,13651113095330943262770),(902,3449209),(903,190773858123838),(904,623995230935703796032225075374),(905,8929066404873044705419),(906,17833685210871661313736710),(907,4722848418613416312894),(909,4612231017210527318078),(910,8892402621749313249456),(913,576512433712513072),(914,9335174031210079281335),(915,136905574195369),(916,230906032537662),(917,233105055793214),(918,38689869442725882091987006),(919,1035928531555983534),(921,11142315338119512449038),(923,1139543212648317098),(924,14832836817),(931,75264524642109965081100456),(932,792356585258722914493996187695),(935,1116992773347090489),(949,4722848419710780194863),(950,105565599940671),(951,105565331505215),(957,1080959577744744497),(959,9150368735829206351897),(960,31435871654542306642878486),(967,11437499272096421175334),(968,1116998270905163831),(985,8929206021953145167936),(986,508958439301955631),(987,1135012671428460607),(1004,1040437629345521831),(1008,589330187723269991831885373575),(1017,1094495120471548102),(1018,95667176218673),(1019,3383655),(1020,8929260079443331440723),(1021,2941231),(1022,136354877808745),(1023,13208413754460270542886),(1024,4464634531777360674841),(1025,1094503917638443206),(1026,3481903),(1027,1089995916877160617),(1028,76171182144862937689718954),(1029,227057741840446),(1030,316949223900415307494430392345),(1031,38690090862203211029659704),(1032,8781690634858845749382),(1033,3481959),(1034,316947410622438425180156444710),(1035,36574286196931022201487422),(1036,61484137663793644405439341881795108962),(1037,38689795660254834403434513),(1038,1058448728514674830),(1039,91277699689437103546294314),(1040,70727473672761114859274287),(1041,1441214007528063023),(1042,235304079048766),(1043,38689094494807957900247062),(1044,8486371571451095793832),(1045,105565600006207),(1046,132502896590993),(1047,1094477525801844870),(1048,11437526296992653131814),(1049,999917328803635350),(1050,8781713157801831948427),(1051,9187564047075276095689),(1052,1139543212648366288),(1053,136904768675993),(1054,1139547611231568050),(1055,1121530463808848073),(1056,1441222253865295920),(1057,3481935),(1058,623994323835474659697437949966),(1059,255044061059643067450268180494),(1060,3449143),(1061,4612208486566060343352),(1062,3416379),(1063,16913006721),(1064,1071953480082833547),(1065,3099395317540793450536),(1066,55012618834602977764950150),(1067,14698111110),(1068,12618662937388286410774),(1069,309521584070549423609587621913),(1070,16645005533),(1071,806214708352213018),(1072,3547439),(1073,2810191),(1074,139103053766856),(1075,3416445),(1076,136905573982361),(1077,1121529912374952103),(1078,136352328237113),(1079,106114953126063),(1080,9298249016208954138736),(1081,842269349062525062),(1082,842267148361449518),(1083,102814740201606),(1084,12550627462),(1085,999895334879674507),(1086,999901933358727307),(1087,12214345791),(1088,12886392895),(1089,2580791),(1090,2176963526167573512214),(1091,1139547611231699122),(1092,1094504467595583658),(1093,3383631),(1094,869297544702058663),(1095,1139547611231748312),(1096,136352327802993),(1097,16913465473),(1098,16644964481),(1099,16644571265),(1100,1085494517078286505),(1101,9335174031210683580598),(1102,13872496542763753201720),(1103,9298276032309361516649),(1104,128650578813027),(1105,1071959527463968907),(1106,74962293218737005958398120),(1107,8781519474430888452238),(1108,12550856851),(1109,1085498366644265136),(1110,3481969),(1111,138553096110173),(1112,130857655943341),(1113,1504258906229702670),(1114,8633918497494601515146),(1115,38689094508322055384326161),(1116,13577380161131920097297),(1117,3449203),(1118,153522398372117075861960867854),(1119,38689426680315922522431502),(1120,76171219038350535755694252),(1121,3039601),(1122,986406530055766216),(1123,9664602193),(1124,968358591810584710),(1125,1918659564040838266886),(1126,32340684347767820887670790),(1127,3416435),(1128,12215238719),(1129,91277847263391892178780174),(1130,35063091988392191936053318),(1131,34760565381070958495154214),(1132,576496489585786897),(1133,34758904975928346160709654),(1134,71937949244090909535092874),(1135,2973999),(1136,72846562344924918171697296),(1137,824256600088977543),(1138,76473745663672971553325268),(1139,138550948733084),(1140,999920078253867195),(1141,9335169526511208620205),(1142,96217066496138),(1143,1085464278964977830),(1144,1094498968963571890),(1145,544987236320862256),(1146,1071985919098314891),(1147,1581080),(1148,16643465271),(1149,1071985919098216587),(1150,11745247375),(1151,1504261105521393734),(1152,131945757810705),(1153,1139544862318485724),(1154,102816283992218),(1155,9335052420824927125704),(1156,299615645461887266789896953878),(1157,3481963),(1158,11621966739224950030378),(1159,139104060407989),(1160,130853629173902),(1161,1071952929991499918),(1162,1414193508872806426),(1163,13355929156955450859567),(1164,3416427),(1165,1558304301049856026),(1166,1103514963975757970),(1167,35063092006408789468790858),(1168,139104597278893),(1169,15772401839),(1170,1612416766616289350),(1171,83568722632727),(1172,136355549028417),(1173,11437733460926311882774),(1174,1711436585461702748),(1175,136905573990505),(1176,8191349782456284315798),(1177,999919527894032538),(1178,8855301946026721869968),(1179,134704738697353),(1180,10402971706),(1181,1099011915781652655),(1182,8634112159971199967296),(1183,1089998115900416169),(1184,136904768684149),(1185,1053958323832209555),(1186,1914089222441615402),(1187,38689094494803559316799526),(1188,69955552220664109067963232467118645286),(1189,1094477526070509718),(1190,16712106089),(1191,1094477526070542490),(1192,139104060383445),(1193,1139547611231781084),(1194,1103503417626951836),(1195,119311374540934),(1196,133605831188693),(1197,1094498968359362743),(1199,38689094629935189986885658),(1200,76473450479737343095160976),(1201,138553432187036),(1202,1135037413930541228),(1203,8892402629997260972201),(1204,13356005721448725102666),(1205,9187564047074940551344),(1206,76171514199766513923891408),(1207,14295900304),(1208,287236849347507371761057022026),(1209,9335124487216131956941),(1210,1099011914909311159),(1211,8966176068551893532811),(1212,37783101309054662612598832),(1213,228707009282110),(1214,71939757254709658328088714),(1215,100616656593031),(1216,574464631013412292564383563910),(1217,8486502191785355919560),(1218,999917878962176135),(1219,15975159621249294188566),(1220,8486502191235264479321),(1221,13356163207),(1222,1035928531555958952),(1223,12618090917005437370455),(1224,16175161566),(1225,13208413754460270772294),(1226,133605830877331),(1227,136904701575337),(1228,1121529913046130869),(1229,15772475614),(1230,8966176093294126874824),(1231,8781695141208057888968),(1232,576512433309696026),(1233,1121530463808970968),(1234,1071986469457453099),(1235,1080992019110371495),(1236,76171514204273412018700455),(1237,1711502563407298685),(1238,14020647011082321240156),(1239,1121529911972389045),(1240,1949915),(1241,16175161563),(1242,75264118773201901591347400),(1243,136905573965977),(1244,15503966383),(1245,74962293209729256948105416),(1246,8781713157805590659276),(1247,316941063208429076372567580701),(1248,11142603570144864419854),(1249,130853696299174),(1250,1121528814205984976),(1251,1612380482799722594),(1252,11806425149669825175577),(1253,1094477526070345866),(1254,16107184193),(1255,8191345281055344517259),(1256,563001634830401584),(1258,626472622171621152804904214728),(1259,133605831123122),(1260,16175128798),(1261,9298244509318174679241),(1262,11745222672),(1263,316950432973840415854866948125),(1264,133603213631623),(1265,12282159242),(1266,37783101309060161110409278),(1267,119861331779735),(1268,133597307232307),(1269,1053937981860438159),(1270,356564514710682518257104830511),(1271,9187564047073665196177),(1272,4929066279031579845472555744346138),(1273,134156726722611),(1274,2454453832017956928785391987032082),(1275,13577380161132188532753),(1276,264944558653512676857186967592),(1277,12282380435),(1278,16308953235),(1279,1508765255978467402),(1280,1508769654561849426),(1281,842273747176317063),(1282,264950604278852041718247383122),(1283,5111766455038992325608414159487181),(1284,1914087023149891622),(1285,1544798451580813394),(1286,34760602292582301121052759),(1287,999920078253801659),(1288,999920078253801499),(1289,9335174027361318961352),(1290,8892402629447505019053),(1291,12282093703),(1292,316946806048744554688426737712),(1293,14161469587),(1294,999917328870326343),(1295,8781713157805590683853),(1296,1949911),(1297,16175128791),(1298,16175161559),(1299,118761685926041),(1300,139103053611165),(1301,127005875314838),(1302,4908912643605202259445476209877192),(1303,1085494518353567920),(1304,1085498367919333552),(1305,8966180598543021744346),(1306,563001634830377008),(1307,1049465169229701254),(1308,1139544311555875029),(1309,1504253958830006342),(1310,76171182144862937689759914),(1311,120960977551514),(1312,1085496717980950733),(1313,15973703895),(1314,8818512056613516525702),(1315,198465338834984),(1316,8523395679932775022793),(1317,1139543212648366256),(1318,601677549331117465750026543151),(1319,8523413698179507732623),(1320,76473192009122789901680778),(1321,1085495069049110694),(1322,133053122240658),(1323,8929066404872709161106),(1324,1139543212648243404),(1325,8965959886421984624774),(1326,623994626214584615929455706284),(1327,96718677800186443045756969),(1328,34760565385583354886971479),(1329,1666466566462398514),(1330,623996742166765290613531664558),(1331,599233709365916789913845137612),(1332,133603213631654),(1333,16107184253),(1334,15772475611),(1335,16711065705),(1336,132505379938449),(1337,136903762043084),(1338,1099011912292032595),(1339,8781695141208057913558),(1340,136903761952921),(1341,136905372664009),(1342,136905372786904),(1343,139104932921525),(1344,1657386792259166225),(1345,38689906390261073732845630),(1346,842273746773524627),(1347,138554908754132),(1348,136905372663977),(1349,1049465722005545110),(1350,842273747645841542),(1351,119311374540951),(1352,136905506881717),(1353,9335174031210750632136),(1354,1080992568866226350),(1355,70729023428980979499384970),(1356,9335174031209609765079),(1357,76473745663681218024734920),(1358,8191340771957957787802),(1359,1121529911972421813),(1360,76473745663681217957617864),(1361,129665079103057033033113629),(1362,8966153550553756844200),(1363,9335174031211019157681),(1364,73450730043779953600913542),(1365,139104932790485),(1366,9187564044322335940742),(1367,1139547611365736648),(1368,75264229273503114548084790),(1369,139101174333608),(1370,16980123816),(1371,995415378108162204),(1372,1842034374364004401),(1373,121510599155912),(1374,1121529913046376658),(1375,1121529913046393045),(1376,8966117539350199099539),(1377,977398781045178520),(1378,8966117537701803770003),(1379,102266796662930),(1380,12282380441),(1381,1085497268072095913),(1382,1094477525197996179),(1383,599230082330054890412320186514),(1384,1089990971155439762),(1385,1071984816164249742),(1386,9335169527061703000269),(1387,12618090910408166268950),(1388,12618090910408166268998),(1389,28413151371721600143802394),(1390,12282282035),(1391,139104932790453),(1392,9335174031760506552529),(1393,2974031),(1394,1135041812513890484),(1395,1135044011537268916),(1396,16712007861),(1397,1089973376687440038),(1398,37783396502006285545832488),(1399,104575551798932480008347677),(1400,116009685147786),(1401,648596970684858415),(1402,1058448728716075162),(1403,1414189110826254383),(1404,11806479223652350410805),(1405,132503232192657),(1406,1747432393037717551),(1407,11806492703664504217625),(1408,1819489987075645487),(1409,102816485294234),(1410,133605831155925),(1411,37783101309054661404524561),(1412,1094503917571219669),(1413,8892402596458196713614),(1414,981904030141407378),(1415,8892402596457726746766),(1416,8781695141208057569449),(1417,1630361895557619754),(1418,999919527893614667),(1419,8670987650769452613770),(1420,1121529913046163637),(1421,1040428282691272873),(1422,1085498367919390893),(1423,118209782366355),(1424,977399328853729337),(1425,9335052420824927109274),(1426,1581072),(1427,13651113095330338922551),(1428,999917326521548935),(1429,323987199351426540033887986189674905788438),(1430,69521425955105635021537414),(1431,986406528444915883),(1432,255045269358192319330250965014),(1433,139101174399144),(1434,15975159617400802197518),(1435,13356577678601401155658),(1436,114912589840528),(1437,1135012671227527324),(1438,1135012671227568284),(1439,6899906535768877908119),(1440,8670987648018593210506),(1441,98416425255046),(1442,8966135548799832473746),(1443,950362337122140307),(1444,8486502191235264069766),(1445,69521425968616430548181126),(1446,12885418031),(1447,1017933926738837618),(1448,73147133372170714242826386),(1449,12886327359),(1450,127005875363990),(1451,8892127876879786115216),(1452,128646820257835),(1453,128655343083563),(1454,1630427866859126826),(1455,160950038681620837406156668934),(1456,80274080784522),(1457,1089998668676251814),(1458,1094495120403939478),(1459,16175194339),(1460,1040449725651321031),(1461,127005875388591),(1462,599232499111764944048062873734),(1463,73148203422956721666179218),(1464,8486321992267675230262),(1465,1099011914909311131),(1466,1094502817254269082),(1467,1909594969065898043),(1468,1071952929991475335),(1469,11806492730053186011183),(1470,111829918476942290041921591),(1471,1071985915339841611),(1472,1040434330542112918),(1473,1878064824006098994),(1474,1121528812796190873),(1475,93694038682141518159069203),(1476,1049460773398061206),(1477,106115422888111),(1478,981890284097585215),(1479,127005875372207),(1480,1004403334030155942),(1481,1121530463741853863),(1482,589330187723269991831885406374),(1483,1121529364297031849),(1484,3247018815225808371782),(1485,1139543212648267957),(1486,1121528814205984944),(1487,70373106761784),(1488,38689574254288856049762330),(1489,599230082477750442390086344843),(1490,9187460452737296728210),(1491,13355929156955920621615),(1492,1094503917571219657),(1493,9187550532427431927977),(1494,16175055023),(1495,117657945710681),(1496,136349643120727),(1497,599232500440074639142511083670),(1498,134704335896755),(1499,13208337187767973240879),(1500,9298280542513910939817),(1501,8671010152272834715817),(1502,136353804386393),(1503,1949851),(1504,134702456807590),(1505,38690238436167346920636466),(1506,8597218688323234226386),(1507,1612345298024849446),(1508,968376736503939206),(1509,1135044011537260713),(1510,76171514199768713148104873),(1511,1121518367436062921),(1512,127557711364185),(1513,9298158927726081425501),(1514,8634098642579275219111),(1515,8006850813222590808208),(1516,119311374590104),(1517,1441220604597854256),(1518,4612109392530448465962),(1519,9298276039463032750258),(1520,13208386729564038815782),(1521,127008022913199),(1522,71939831077705953421156518),(1523,1949839),(1524,12282405011),(1525,119860794843274),(1526,9003105611335123452051),(1527,1949847),(1528,136905640812658),(1529,12282405014),(1530,122607828828328),(1531,73148498426729119549341864),(1532,100617059377302),(1533,126457260597387),(1534,8006841801074392891543),(1535,287236849716500806075570118703),(1536,14966775974),(1537,14966775986),(1538,139104933011688),(1539,14630608971),(1540,134705141178549),(1541,15828396406213748391958),(1542,9664061455),(1543,4464621024277013389359),(1544,15705260107),(1545,297140974715081595626671513649),(1546,98967926202513),(1547,8781695141208057888977),(1548,117661771554950),(1549,614090803816416128956676489358),(1550,13208337187768711438383),(1551,5111783787408320548563958669697196),(1552,8781708649254805168267),(1553,1914089222441812010),(1554,56523739197617067829280831),(1555,227057741840443),(1556,1085466478122492072),(1557,7261402250730260869058943500255270),(1558,75264524651099022461124785),(1559,27717009470),(1560,25569525822),(1561,576529479565672510),(1562,63145347830456800377844449370605707290),(1563,76473450493255291823153328),(1564,1085464278963937319),(1565,921139219441970303187357696050),(1566,13208413754460270772311),(1567,27717009467),(1568,28992077886),(1569,576496490592534576),(1570,4722884448507799199770),(1571,1445718706264399898),(1572,4612194976866689835055),(1573,13356465085861937504303),(1574,12282405030),(1575,120960977617050),(1576,6604510897970503704623),(1577,9335174031210683621558),(1578,136905574113449),(1579,950361788171845811),(1580,1139543212648169648),(1581,9335174024610325127337),(1582,68723839295536),(1583,76171514204273412018692263),(1584,9335174029561080225960),(1585,1139544862318485597),(1586,1010270902270517682980094640178),(1587,1612345848116297801),(1588,8929061901823508865193),(1589,343044673555747731383004752899957096415386),(1590,11142112670088899674129),(1591,76169411027718040785748122),(1592,5111783787106347190441999697535145),(1593,13208332681419566800943),(1594,15532622434706970304559),(1595,76171514199768709255757993),(1596,1121530462466654360),(1597,1121515068699803817),(1598,136905372786861),(1599,9187523501482879549592),(1600,6899906540717217251478),(1601,8781492448434943303822),(1602,623997044361407791257596911796),(1603,139100771680424),(1604,16980074664),(1605,4929219817148016962072880534995083),(1606,886437612163515885524823236655),(1607,9298244511517399384240),(1608,8707921672963121168558),(1609,9003105606937009897652),(1610,1121529914053157045),(1611,136905507012789),(1612,990912328102002771),(1613,133603213631638),(1614,108203104088588605979025455),(1615,106115422912680),(1616,133605830860978),(1617,16309305525),(1618,12282175539),(1619,12282282137),(1620,100617193595030),(1621,73451098978649335647363246),(1622,7505115550093248009750285254524978),(1623,9335137998015349399721),(1624,122607828869289),(1625,128108071411881),(1626,75264598447077018861682856),(1627,76171514118679177689751721),(1628,133053390708902),(1629,1135013221453168812),(1630,138551418634409),(1631,623996742166805838953499287735),(1632,9003105606939157668054),(1633,76473745663672971284521112),(1634,5132066197616877927234525980008600),(1635,8486502191235264340118),(1636,8191345281055679791179),(1637,9298212957725321977899),(1638,14020102025499160502380),(1641,9335174031211019157671),(1642,316949224232528776009641082936),(1643,623994626362167588360891498665),(1644,76171219038350535688724649),(1645,5111783787408689483445432860729518),(1646,1035937327380496551),(1648,8781690634856765464745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116611989d90c5d 0x1c443e587990ed6 0x74417382a51322 0x19c39942a5826a) (w 0x131625d857285cf 0xe4395880505cd 0x274e34888b292bb 0x1ff4667c0670ab6)) (q (w 0x1f2c4cd88c70f92 0x1cfc0e887f512ba 0x534056828e92bb 0x201435281e107ee) (w 0x19c18a872b0e52 0x27643e587c9032a 0xe44ae87cd1322 0x2ec415282c90f32))) (q (q (w 0x4ec09c873f0f72 0x25764e988b8854b 0x274e3e5899b0f91 0x120c27a81d90931) (w 0x307e1628c1e83b3 0x1f22668cc070871 0x1b5440581d9183e 0x12ec2ab86e90fee)) (q (w 0x1f342ff85110fea 0x7443e787d319b6 0x27643e641d98f96 0xc9c11987f50c5e) (w 0xe40ca86050ed6 0x4d409d81d90f32 0x7663e581d1054a 0x1f243fa84bb199d)))) (q (q (q (w 0x266c3e685ff118e 0x4ec39f81d11322 0x7663dc82a503b2 0x1e6457580390801) (w 0x1fd416a87cb0592 0xa940ec837d0f9a 0xeb41f9440183a2 0x1794371840d0cfe)) (q (w 0x7041b884bb0a3a 0x1f445c85590666 0x18c435286e900fe 0x22cc34d86951116) (w 0x274c4638067062a 0x1cfc3fa840109d2 0x17a43e787b903a2 0xa940ec837d0f9a))) (q (q (w 0x1c44655407d8276 0x1dac22c87cc8383 0x1e643e981d1149a 0x266c033884483b3) (w 0x1cfc3cc80391322 0x1f2c09a81d88667 0x74403e81c10666 0x129466241c18276)) (q (w 0x70421286090b5e 0x11d203ec2a500fa 0x3e43b441c18906 0x1e5c22b876483b3) (w 0x1f4c457871a854b 0x1f02199c7d10f9e 0xdc61fb8ad7062a 0x2572200c3991165))))) (q (q (q (q (w 0x1ff437944258732 0x85c3ba4459975e 0xaec09381ec894b 0x55c575828b051e) (w 0x1f425281470eea 0x53456e8bc2894b 0x1a842cd85110906 0x17fe01c87988a3b)) (q (w 0x18be0b1854509cd 0x1d643b384c70f31 0xa243e987cf0f9a 0x4d409c87d1177a) (w 0x49c02744a5894a 0xa240ab88a703de 0x1f43ba83010a7e 0x33343e7404f894a))) (q (q (w 0x143c40587190fa6 0xc0445285ff0fa2 0x239c03e87750a7e 0x276409a84a5009e) (w 0x150c283404f894a 0x3941618bde894b 0x17fc304824f0eea 0x1a0a027c04f00fa)) (q (w 0x8240a1836b0736 0x145c156892d13ca 0x4ec39f87590f96 0x202c38487190dd2) (w 0x205c13187d30b4a 0x1f445de84bd08b2 0x248c02787cd0f92 0x26e409c807d0eea)))) (q (q (q (w 0x2632027c07d0eea 0x1824127853f068e 0x2eb43ba42ad9322 0x13e027807d068f) (w 0x1f321cdc9c70515 0x131e09d84598fea 0xea445c88c30b05 0x331c2cd87fd0466)) (q (w 0x1f343e887d3051a 0x34c263873f0f9e 0x1d0228bc04f0276 0x145a2d2c7d70406) (w 0x1d45e4463194ca 0x934147859f02c2 0xa32350c0d304de 0x34c16287119902))) (q (q (w 0x1132318c631009e 0x14743cd4765857a 0xe43d0879f0f3a 0x27c50e849a8a3b) (w 0x2bac12d814d050e 0x12f4137825b84ce 0x1e5e28e87290d8e 0xa2c1e8814d1855)) (q (w 0x120c11982391506 0x1c6c2f685130a2a 0x21c43ef8cad0f3e 0x1b1c37587970fce) (w 0x25ec3948719119e 0xe6a289c51d1016 0xe439486c704b6 0x1f7444f87a50906)))))) (q (q (q (q (q (w 0x96e3f787eb0fca 0x126426084bf10a5 0xd9c0c88cb9029a 0x17c427a85a30b42) (w 0x1c64409890b0bda 0x309c5bb85110906 0x1fa43ed87a30fc6 0x18c412d85130fda)) (q (w 0x18c42ff425b809e 0x4d4457892c8737 0x14442f685990232 0x1c643e987cb009e) (w 0x96c245839b1016 0x3e423b425b8f9a 0x96c49185168737 0x130449181828983))) (q (q (w 0x60e12d8631009e 0x1abc15a89f315dd 0x51c634425b8cce 0x60e09a81828983) (w 0x4ec3e589ed0f9d 0x1f4c3ba81831336 0x33845c745138f9a 0x123c289862f0a8a)) (q (w 0x1e62289c1831336 0x1f4c3e685159042 0x1dd44cd813b098e 0x26e40c18513197e) (w 0x218439941838306 0x145e524830c8a27 0x1f4228ec217171d 0x33443df41838306)))) (q (q (q (w 0x1bec63586b7115e 0x2f2449c857f009a 0x6041d489430012 0x20a46638a03044a) (w 0x34c15782c5051e 0x1f244c887cb0906 0x13c0c187cf0b36 0x33222d0c1350fa6)) (q (w 0x2a0c27c80ef0752 0x18a424181950d0e 0xe44bd89190c0a 0xccc38d845305ee) (w 0x1f243e780390b36 0x1dd409a87990fa6 0x27643e885a10306 0x23c43df45a18306))) (q (q (w 0x1dac4d0823301f2 0x1e643b387cb032a 0x13c4c887750916 0x4d42d08183055a) (w 0x60c5d6818313b2 0x206a0c1c2c9009f 0x4ec3e6873f0ffa 0xab60c187750bfe)) (q (w 0x1f2c2d0c4831879 0x1f343e787c90fa2 0x17fc39486c70f72 0x231c45945a38306) (w 0xb540a588a700c2 0x1f343e488250d32 0x168c2a182d90f72 0xab409d85ff009e))))) (q (q (q (q (w 0x62c15945a38306 0x181411981ed0c52 0x85c0ab828b00ea 0x17fc3cc814b0b3e) (w 0x16dc4fe82d90306 0x168c15689230916 0x2e540f745a3809e 0x60c2608ab48c63)) (q (w 0xa3a375c04f055a 0x16dc599815701a6 0xab449186eb0916 0xa32027c04f0b46) (w 0x1f2c3cc80d318a2 0x1dd4027807d1322 0x13e0278bad0306 0x4ec26382e70e7d))) (q (q (w 0x1e6401c860510c2 0x12440c189d30eea 0x276402789b9009e 0x93458f404f809e) (w 0x60e0ab885080fb 0x502156c0730281 0x4bc03682e785a2 0x193632682fa8b47)) (q (w 0x1bae0d5824d0581 0x1c1e3d787070f51 0x165a399c0750cb1 0x5023cbc251078a) (w 0xbac45b47a18186 0xc241ed8b2c8f4b 0x78c1fb47a9879a 0x1ea45a441e395ae)))) (q (q (q (w 0x1f064ea830c8f53 0x2d220c1c21b0305 0x71439b47db9436 0x55c0f74087810e) (w 0x30da3f3c53f0436 0x26c04e47eb8bf6 0x1fb61f08982813b 0x54a3f7c95908d1)) (q (w 0x248416f41538472 0x206e0d482c08fef 0x2942410cbcf0619 0x43c0bd4845849a) (w 0x3345a5417b800e 0x21c61ac844690a7 0x227e1e0804d0011 0x215c5a4812f089a))) (q (q (w 0xcec19248a581a6 0x21c643880508677 0x2352453c2010aad 0x2cbc16048b78906) (w 0x239e1ed80509187 0x23624aec0cb1589 0x166c42548d9832a 0x271e10789f69097)) (q (w 0x29da3f9cb690fe5 0x5f45e649d3899e 0x27563a384cf14a6 0x1e0a4f6c5211379) (w 0x7643e347918f22 0x7c00d840883b3 0x182c30687e88037 0x27ce01c87168c17))))))) (q (q (q (q (q (q (w 0x1964204801b0649 0x27cc3e5401b81a6 0x27ce01c82f8864b 0x2b6a387c1a50e1d) (w 0x28760d289f781f2 0x1c644964a4986a2 0x69430680391016 0x29460688b42949b)) (q (w 0x69401c885f13e1 0x27c60ca8a4890bf 0x2926183830908d1 0xc943e188d90e79) (w 0x288429e89830752 0x292423684530266 0x11fc5d68775109e 0x13e44f48438864b))) (q (q (w 0x199c1a8819515ee 0x199e0d286d50d5e 0x4d451283250f55 0x544329432588da) (w 0xdfc3f74653834a 0x1c7239eca330912 0x2e843e5471d86f2 0xdfc4dd47ef834a)) (q (w 0x14443e648d986f2 0x27a62f889bb8f96 0x1f32529c0f910bd 0xc9422987cb149a) (w 0x1e1c0aa87fe949b 0x2bb40a1831301f6 0x3bc23f801b0f92 0x1eaa28cc5190b4e)))) (q (q (q (w 0x17bc3e6851914be 0x181433e885f0be2 0x1ca4363897b10ce 0x1f4430581a50072) (w 0xc942298a490e7a 0x1efc2368135149a 0x25ec43389ac8a33 0x146422981a50072)) (q (w 0x24b433387188a33 0x1ffe4dc87748b4f 0x1464306860f0f61 0x4d42364325864a) (w 0x1632192c3250a33 0x1f4a250c5dd0942 0x4c42364325864a 0xc9452483e10862))) (q (q (w 0x25ec43389e890bf 0x169c3e549e9834a 0x25b43df87ff0f9a 0xde4229873d10be) (w 0x169e19283e108d2 0x8cc21c862715ed 0x16642c6858f0752 0xd4433387190bde)) (q (w 0x1dd442781a50f96 0x27a2333c48b175a 0x213c333803908a6 0x169e3df84530b4e) (w 0x81c4f982990485 0x28d4426867d041a 0x69401c897b0c0a 0x15d42a185090316))))) (q (q (q (q (w 0x199c3da87748ccf 0x69421187590072 0x213c3d589910f9a 0xdfc1ba885f0b4e) (w 0x146419283e108d2 0x11a62888916864b 0xc9228cc35112d1 0x2d12192c7d308fe)) (q (w 0x169e4ae840701a6 0x199e44889290f61 0x34c0888bfb0811 0x1c5c3e5401b8036) (w 0x1efc39ec4530223 0xe6c3b3485f912e 0xe6e4bd86b10f96 0x225c448c1a50072))) (q (q (w 0x301c0ca89f69253 0x25760d287cb0ece 0x1d9a494c9290f7d 0x114c494496d81f2) (w 0xea444b873c9253 0xe423384650a2e 0x119619289290f7e 0x169c1d4803910bd)) (q (w 0x119615784650916 0x119210fc21f09a1 0xa6c4fa446588fe 0x2bbc17c82610112) (w 0x1ac433e81bb022e 0x19a44d087230c72 0x1d9c07c897b0c0a 0x15d422987d10f56)))) (q (q (q (w 0x199a044c1a50072 0x22623280891322 0x986290853b1461 0x27cc15581310eb1) (w 0x225c01c86050cfa 0x2240d287ab0fa2 0xdfc51c846a8113 0x222232ca330912)) (q (w 0x2ada044c7bf08fe 0x26fc3b344d1860e 0x286228bc1a50072 0x1eac3e68615118e) (w 0xc9432380888b4f 0xb5400d82548113 0x122c2c683c30b1e 0xc9404482af13b2))) (q (q (w 0x2254448401b89a2 0x6e00d84530f7e 0x217400d81350111 0x9565ac87748037) (w 0xea43df88950a2d 0x264426884651306 0x4d4192801b08a6 0x173c017401b8112)) (q (w 0x11fc00d402f8ba2 0x1dd200dc3250c8e 0x2262298bad12ba 0xabe268846511b1) (w 0x11ac15780890f7d 0x1816192801b07c2 0x1dd42c6819516b9 0x24645d683a90b32)))))) (q (q (q (q (q (w 0xe44bd8717101e 0xaac0d287cb180e 0x1f443d5841d0eb2 0x119c00d840d08a6) (w 0x1efc1928605112e 0xc94302846714b2 0x114c1cd46058036 0x199c1cdc1a50072)) (q (w 0x1bbc33446398c0a 0x1f2407c83a9102e 0x1f443b387cd0a2e 0x11940d286670072) (w 0x181420684530c72 0x18e63df801b064a 0x34c11988270f0d 0x16644988591015a))) (q (q (w 0x114c38b880f0752 0x1bbe0d287cb0072 0x1cf63e887590556 0x1cf45d48cd50f91) (w 0x28a420e87590556 0xe43e887ab0f9a 0x1814333801b081a 0x694192863908ce)) (q (w 0x81220ec47f0f7e 0x11ac218871d043a 0xf84044860709a2 0x1e1a044c41d0036) (w 0x1f4402786ef053e 0x4d40444431834a 0x22541cd4089883a 0x11fc218439b8112)))) (q (q (q (w 0x28a423384210eb2 0x103404488950736 0x226192841d0036 0xe6e52c8467055d) (w 0x1634217848118cd 0x16641e987090d8e 0xea440b880b0e52 0x145c3e487fd06c6)) (q (w 0x15d4229846508d6 0xf8420685e90072 0xe6c3e688950fa2 0x694192801b0112) (w 0x1efc192841d05b6 0x122c1fd89b88113 0xad411988870b22 0x1ae40ca86290eea))) (q (q (w 0x301c07c847715b6 0x6942d787cb0ece 0xfee07c825a8737 0x22419284530735) (w 0xc9451487bf0036 0xe6e00d8089083e 0xadc2c88aa30cdd 0x22c40a5818b04ce)) (q (w 0x20e429d84dd0a12 0x10760d280f90b5e 0xe5c18984bf0669 0xbe455c80e10d12) (w 0x10743e689cd1082 0x18dc08b80a5014e 0x1eac07c825b0cea 0xe43ac87670f92))))) (q (q (q (q (w 0x69421185af081a 0x29e0d283fa814b 0x19c03f802b0145 0x4ec263873f118e) (w 0x18b407c87750f9a 0xae3b380a70c6e 0x5c4015847f1245 0xb641be87590296)) (q (w 0x108c05282d50b5e 0xde41bf83750f7e 0x114c232846b06c6 0x6c044832507c2) (w 0x22420f8a290736 0x1c8a00dc3250036 0xbac5bd402b834a 0x69417587b480ff))) (q (q (w 0x179426e88288113 0x1d040a88734814b 0x38623f8bac814f 0x45e29e814519ad) (w 0x1e6212dc82f1169 0x93c137401b8036 0x2c841198028864b 0x1ca44c185971092)) (q (w 0x1f243c381110752 0xa60d2848b0f56 0x169a19ac9e70519 0xeaa1bfc7ab1642) (w 0x2eaa1cdc54502b6 0x26ec3e943ab8a8a 0x107608e846c87f7 0x108623f80ff1651)))) (q (q (q (w 0x1fb2217c29b1291 0x5443c6443187ba 0x29ac3e944bf8fae 0x145e0d28728898f) (w 0x1f322d3c1a511e5 0x11fc3ff81a5181e 0x1e1c51187ab0fa2 0x225c22980288c0b)) (q (w 0x1f0429f86070f7e 0x28e4235837909a2 0xa6302841d0916 0x4441d4898919a9) (w 0x1f443e4886d0f9a 0x1efc23f81a5112e 0x114c302802909a2 0x119420e40299102))) (q (q (w 0x19e40a8842e8223 0xa6c41187c90ffa 0x1e1c44b87cd0fa2 0x248c2358775055e) (w 0xa4088841d0862 0xb443d5847f09a2 0x257a014c01b083a 0xb2401442af834a)) (q (w 0x4ba014c01b083a 0x178421189e7055a 0x26e4245858d16e6 0x107401485af0036) (w 0x240378140855b 0x17844f3812f0b46 0x16bc5b3858d16e6 0x1074014801b0c12)))))))) (q (q (q (q (q (q (q (w 0x119624f8c04885f 0x279c09785a316c1 0x1784232858d16e6 0x10bc2a385af0282) (w 0x16bc156860917da 0xab620e80290036 0xa415684230c8d 0xdfa156c47f083a)) (q (w 0x1bc52d437f88e6 0xdfc1c0806d0246 0x140c60284bb030e 0x1dd44c88609154e) (w 0x178423589230ede 0x10c416582cf0296 0x226c00d811109a2 0xa420e85af055a))) (q (q (w 0x14ec26e856a8053 0xb2423f80288223 0x6c168841d0036 0xc9400d4029883a) (w 0x6941f9401b8052 0x61e0d2843c8053 0xfda156c1a50871 0x6941fc4325834a)) (q (w 0xe060d283f486ff 0xe321f9c1a5087d 0x6941c7438d834a 0xe2e0d2838a871f) (w 0x27421c8c1a50721 0x69441343f5834a 0xfe60d286bc87ef 0x25ea20ec1a5101d)))) (q (q (q (w 0x694412442f834a 0x10e60d2872a8863 0x15ea21ec1a512e1 0x6944ef443f834a) (w 0x1960d2806488cb 0x1b6a239c1a51475 0x6945ee44d1834a 0x15ee0d28aee8a07)) (q (w 0x20522d1c1a513c9 0x6945414605834a 0x18de0d288168c5b 0x19a231cc1a50e35) (w 0x6945834667834a 0x19e60d28b768cd3 0x1daa35ec1a51869 0x6944bc46db834a))) (q (q (w 0x1c6e0d28c488ddf 0x251a21dc1a50875 0x69445f471d834a 0x1ca60d288468e47) (w 0x3112395c1a51341 0x6942f5473d834a 0xcce0d283328bd7 0x1bca1b8c1a506e1)) (q (w 0x69402746f3834a 0x1dae0d287a4809f 0x78a383c1a50e0d 0x1aa419241a5834a) (w 0x1a2e345802883c7 0x164a3d2c2490295 0x8842984335866a 0x16bc41f8a9a8a63))))) (q (q (q (q (w 0x26341338bf68b27 0x740b647b59052 0xadc313857a8fdb 0x1ffe1a582ac8c4f) (w 0x7dc405cb8f0ee9 0x1782407c2fb00fe 0x255c25a48159782 0x24b240bc4d7132e)) (q (w 0x2e24271482388a6 0x209e23d8852904b 0x25aa41fc53f1615 0x14bc58e48478a7a) (w 0x217e2dc89a290a7 0x72e4e281cb108d 0x4123edc0050fb5 0x41c264410590c2))) (q (q (w 0x224661885f08993 0x244a177c00705dd 0x2e7a45fc5430356 0x58454646138c26) (w 0x7b246cc28f051a 0x244c0a548f3967a 0xe32494c1a91222 0x13d2348c6230d22)) (q (w 0x263a498c40115c6 0x12e2431c8b310c6 0x594351494782c6 0x255e0af88169293) (w 0x11fc4f08acf051d 0x21524afc0d10206 0x25ae59d8b3d028a 0x129e2538a990c8d)))) (q (q (q (w 0x1782157c3b3055d 0x25c6136890f0e72 0x16724bcc2671591 0xe024bdc3a90766) (w 0x1a9417a82b504ee 0x1ae4359867d0c52 0x25e43c3897b0af6 0x7dc30087b918f2)) (q (w 0x1efc07c826708a6 0x11fc2f0840d0ece 0x219451487990296 0x15bc2fe8c8910a6) (w 0x15ac26e8837109e 0x1eac30a87cd0c0e 0x7240a542f5912e 0x15ac26e82f50b76))) (q (q (w 0x213c44b86070ade 0xbd63d586150f9a 0x213c44b8aab08d5 0x11ae17a873906f2) (w 0xecc39b86bb0f95 0x11ac4a987cf091a 0x31f416e81c50f92 0x1f343dc87bf0726)) (q (w 0x1eac42788970c2a 0x81463f446b85ea 0x15b4570821b0b72 0x25c4235814b09ba) (w 0x213c44b8607067e 0x1eac17a86150f9a 0x179419f842a88d7 0x13742b6821b040a)))))) (q (q (q (q (q (w 0x22dc3e546b38c0e 0x1f244b084bb062a 0x72463e81c50ada 0xecc53886b30296) (w 0x17f43e785990b72 0x11ac2298953121e 0x213c44b86070f7e 0x1ee417a86150f9a)) (q (w 0x284a17ac47d0f56 0xbd21d0c3a1073e 0x12dc3e442f588fe 0x11ae303830f062a) (w 0x177a359c47d0f7d 0x1eac30a87cd0ace 0x1a3a35cc89705ea 0x1ee43df8c0713fe))) (q (q (w 0x1f24241847f08fa 0x1f3c2478337095e 0x1ae42dc85af061a 0x225c30383930ace) (w 0x14843e5852d0a1e 0xbd43d586150f9a 0x28343e44567909e 0x15c40be84b117a2)) (q (w 0x52c3e7848f09ba 0x1f2c30385bb0b5e 0x11f43df847f0f72 0x1aee65187ce8d73) (w 0x10343e4848b141a 0x1c9c0a585e103ce 0x18543e680d90d72 0x11f43df847f0f72)))) (q (q (q (w 0x2b7c0a546b98f96 0x1ae2393ca791512 0x1d642b385210a1e 0x1f34297852d0e4e) (w 0x213c17a87ab0c2a 0xe4c1c542f5912e 0x1ae61d983f28acf 0x1822393c4831409)) (q (w 0x18543d5496185ea 0x322442749718f9a 0xecc07c862692f3 0x25e2313c7cf0ece) (w 0x214c0a5497989ba 0x1e7a4c4c84f121e 0xbd44ec498f847e 0x29cc233895c9343))) (q (q (w 0x114c3df8897109e 0x1f3c2d78cc092bb 0x213c3df8a0d137f 0x27363dc8897081a) (w 0x5ee0da805302f5 0x299a4e8c5df112d 0xbd44e885af0bf2 0x25c429d8897109e)) (q (w 0xc241a1841f139a 0x1f245b38897060e 0x258429d87cb0a7a 0x15744e849df92e2) (w 0x25c442788650bfa 0x29cc4ae864893c3 0x225c42789e1139a 0x1f2c29e87c916ce))))) (q (q (q (q (w 0x25c429f87750a76 0x1cbc3c349e18f32 0x2ffc37b85730466 0x176c18687cf0a5a) (w 0x27842cc85b90b5e 0x1f2444b884f0f32 0x1dd429d87cb0a7a 0x277c4b889610a7e)) (q (w 0x1ac189868093c3 0x76c0ef849d032e 0x1b641d788610d8e 0xd44279891f0dbe) (w 0x22d24f2c4830c02 0x1efc43289cf0216 0x1f2c17a824113ca 0x7dc42783630a76))) (q (q (w 0x1dd429e87c902a2 0x13ca4e7c9710a7e 0x242c0ef849d0712 0x1bf437c88611026) (w 0x1e1c0a889cf0b02 0x180429f87750e5e 0x1f2c29e87c90906 0xe260fb89710a76)) (q (w 0xd443df88650ec9 0x1be448584f30696 0x15cc1c482330b02 0xc343e7852d0906) (w 0x16642dc85af0bb6 0x1f2444b884f05ea 0x258429d87cb0a7a 0xe264f089df12e2)))) (q (q (q (w 0x1d964b8856313a1 0x25c444b89790ae5 0x27341f088e692f3 0x25e42968a73061a) (w 0x277c4f083890eca 0x2d9c44b884f05ea 0x14ec3e5853d0f92 0x189a1c4c97112c2)) (q (w 0x6544ae87b911ca 0x119c22f87990f7e 0x17f44bc830d08a6 0x225c2b985db0686) (w 0x1dd429d87cb16ce 0x143c4a889710a7e 0xf8642789610712 0x18040a8823f0de9))) (q (q (w 0x119c265878688cf 0x7dc3ba8799032a 0x132e3e487cf0906 0x1bf44308c0d03b9) (w 0x18041198afb0b02 0x241a313c1f712e2 0x1efc1d487b9083e 0x2c4c2bf8c730696)) (q (w 0x246446786c709f2 0x5440ed864f0ca2 0xbd4313872f0f0e 0x7dc300853f0eea) (w 0x1f3c24185bb0b32 0x213c1f087650b5e 0x1f2c29e87c9112e 0x189e4b889610a76))))))) (q (q (q (q (q (q (w 0x1ac53987290f71 0x1b94466836306da 0x15fc2c08091046e 0x120c0fb85490bd2) (w 0x1dd40c787c90f9e 0xb3c0a581710f0e 0x16642d784cb0c4e 0x14f429f853b0f96)) (q (w 0xf843b285bb12e2 0x213c44b89610712 0x24422286fc8123 0xb3c0a8814b044e) (w 0x18043ba87c90f0e 0x16ec2d784cb03ee 0x1d942cc884f112e 0x14fc29d87cb07c2))) (q (q (w 0x2464b089710a7a 0xc5414780d30f71 0x30340ef8391029a 0x1bf437c88611086) (w 0x1cbc1198afb0b02 0x120c31384ef0122 0x16642dd85af0f9e 0xe241f081f70eca)) (q (w 0x14fc3e487cb0eea 0x18044b0853d0a76 0x2464b88897109e 0x2444b8856512c1) (w 0x1f3c43187be844f 0x2e744a983a10f92 0xe4c4b88897109e 0xe864e987c88713)))) (q (q (q (w 0x24642798481139a 0x1efc1a8838d0d26 0xe7c52c87cb0726 0xe242af850f109e) (w 0x225c538841b0f72 0x25c42068739044e 0xf6c52c80510122 0x213c17a8a71073e)) (q (w 0xe26048873912e2 0x18a450786870f31 0x1664241857f0dfa 0x17f43e583a901de) (w 0xbd45208447153a 0x1f3c1d1837b1672 0x213c4b8896f1536 0x2d6415b43e1912e))) (q (q (w 0x7444b8884f010e 0x2b8c27c44458f32 0x120c1a88195071a 0x213c3cc80870f96) (w 0x108c17381d112e2 0xf843df88630f72 0x1f3c5ce87c9091a 0x25bc1d18a9b06f6)) (q (w 0x103442782270712 0x1ce41c98971112e 0xe82113c091067a 0x1034287855f141a) (w 0x1efc3e5841b0f72 0x1ce41cf8a5900a2 0xf8c2c687cf05ea 0x25c40488a7107b6))))) (q (q (q (q (w 0x29c44a8884f112e 0xe264b8884f0122 0x29641c489a10915 0x89c6068389873e) (w 0x89e0488971109e 0x25c40488389109d 0x86c53f814a8713 0x225c4278569042a)) (q (w 0xc7c2b643a192e2 0xe241d1837b0742 0xcf411387750a7e 0x225c4b880910e72) (w 0x2d9c3044091909e 0x1d4c05b8782844f 0xe263a78790863f 0x122a1d0ca0b0051))) (q (q (w 0x120c50043e1893e 0x2cc224fc3b30d1e 0x1f2414c848302a2 0x18043ac87870f96) (w 0x101c18780ad01a6 0x1dd40488405144e 0x182429e8991175a 0xea43dc897105ea)) (q (w 0x2f3c4c144cb8766 0x13be04882f513b2 0x25c426587a7112e 0x1772265c3b30752) (w 0x15a64d18565978a 0x1f3c2d782270b19 0x1b9a113c84f05ea 0x89c44b46278916)))) (q (q (q (w 0x132e1d489710996 0x164c3e7890d0889 0x1f2c3e4830b032a 0x264429e8b6700a2) (w 0x111c1a580910c12 0x213c17a844b01de 0x27bc47045938f32 0x16e416f88530392)) (q (w 0xb7e42785fd121e 0x1a1e296852100a1 0xb7c29f85930ee9 0x112c47481010d0e) (w 0x40642782f5088e 0x2440808a7b10c9 0x2442f24101909e 0x225c08087be85bf))) (q (q (w 0x111e4b883a90996 0x40644b810112e1 0x27442dd8a890295 0x213c29788970122) (w 0x132c2ae86088997 0x54a265c97105ea 0x126427c808d0086 0x204c48584450566)) (q (w 0x65437e86f90c52 0x6e43cc87750afe 0x52c1678bad0906 0x243c3e785990f96) (w 0x12343e486491482 0x133c50988651542 0xbd425d84db09ba 0x225a021c84f112e)))))) (q (q (q (q (q (w 0x132c021815385be 0x10e4b884470202 0x16e4080ca2d078d 0x213c17a89530bfa) (w 0x133c26d80430122 0xb7e44b897102a6 0xb7c1ee86470201 0xbd40a984db099e)) (q (w 0x225c4b88091109e 0x191c42741538086 0x3ea16fc8970122 0x1c0c24b83f30632) (w 0x1b742d686c70d6e 0x120c279891f0db2 0xb2c3cc82df0f9e 0x52c3e483cf04ba))) (q (q (w 0x136c26e84cf061a 0x25c442785e90976 0x1f2c1a888970b8a 0x120c4a0891e81f7) (w 0x24444787cf06a2 0xf1a16fc84f112e 0x14f4257830d063a 0x123c16f87c910be)) (q (w 0x14843e580fb111e 0x54c287852f0a5a 0x111c4b88091109e 0x3ee02187bf112e) (w 0x26220a9c9a112e1 0x27b41b983750222 0x225c427853b0a0a 0x72426288d48223)))) (q (q (q (w 0x1ee42cc814b062a 0x213c27785fd121e 0x4443e58483088e 0x54c3e48575091a) (w 0x10c44b80fb044e 0x166424f431992e2 0xe4c27785fd0f72 0x1f243df884f0632)) (q (w 0x54c24681110f96 0x225c07d82270aea 0x24454489710086 0x1c9a18cc971112e) (w 0x10f43dc8599125e 0x120c18c845309de 0x24408887cb06a2 0x12343e487bf088e))) (q (q (w 0x3ec113857502a6 0x4464b88043112e 0x125c18a85690f71 0x12ec2cc86d90d8e) (w 0x120c16f891f09e6 0x143c29087cb06a2 0x89c0a987c90222 0x225c02187bf01f6)) (q (w 0x25c4048884f05ea 0xec30b4043888e 0x204c36781728123 0xcc41a786f9060a) (w 0xe8448f857f0b9e 0x3ee241831511aa 0xe42088c17b0365 0x26c09741538696))))) (q (q (q (q (w 0x1c0028079051a 0xbe43d540798192 0xdcc4de41738086 0x55c5c8417b8a0a) (w 0x89e45684388367 0x169a16fc45714a5 0x2b4c25842f5841e 0xc1630384e7149e)) (q (w 0x310a18cc6a906fd 0x2e0c217431d8402 0x9b4133859086eb 0xf1e1878b628743) (w 0x1a421eec0430055 0x210c21c443d86a2 0xa3c54785e4888b 0x127e4a28438888f))) (q (q (w 0x1316269853d0ae1 0x8ae0a381490455 0x10aa191c01f0645 0x242c21c44cb840a) (w 0x14443068c3289cf 0x191c53c8c7889df 0x334c0f745058b5e 0x7c43f681ee8a5f)) (q (w 0x16e604f82588b27 0x7cc25983370645 0x14fc269815b098a 0x12ce29f8c8e8647) (w 0x7ca024c1030091 0x2b9453e45bb9292 0xd4424f45cf83ce 0x92c5b38ca0893f)))) (q (q (q (w 0x1a463d987068d0f 0x1e143c583b31235 0x1a3e222868e8d27 0xe561cb83950d11) (w 0xe5e1e083bf04b1 0x5b2367c3150649 0xaa36cc1f51226 0xbcc1ee402b841e)) (q (w 0xc540f1843085e7 0xf76589878483c7 0x13e236ec3690dc9 0xdbc28d44e789ce) (w 0x146e52a84c886df 0x259237ac85d0895 0x10c2383c1cf0bf6 0x86c58d47278c1a))) (q (q (w 0x1d3e1a184e28e73 0x22442f683d90b51 0xd7a2d4cc2f0e32 0x436003810d1286) (w 0x1d9662c81851071 0x10223c8cb1b0919 0xd0c2e047b3840a 0x93c57384e30612)) (q (w 0x30a447744e3848a 0x20a22e0c2450fce 0x22843e447e7972e 0x1ee423a87be8fdb) (w 0xaec0f648298f9e 0x10c113484f90de 0x89e113855a90a7 0x15ca2adc0cf1519))))))))) (q (q (q (q (q (q (q (q (w 0x24dc019852d073e 0xce0c4834501d2 0x175a074c1a90b81 0x1c2c3e143458a7a) (w 0x7043b9439f8f8a 0x1df43b887790eee 0x78c3fc83808383 0x3a43f387a08baf)) (q (w 0x9142e7855b050e 0x15845f745cf849e 0x2bec036805b010a 0x52c00180c303d6) (w 0x52c16685cf048a 0x9141278ae709ba 0xbec3d3405b8ab6 0x30bc35286750bae))) (q (q (w 0x10c0e08b4d0a2e 0xbee23e88e88383 0x2d8c24687370382 0x2b416889550046) (w 0xaec206837d01a6 0x177c019891d03ee 0x32240a284dd1512 0x8cc07480d300b6)) (q (w 0xc143824d049e 0x1fb441440338ab6 0x2d34218405b8f9e 0xfec45340e98086) (w 0x70602187ab0f9a 0x2a52168c245193d 0xa1c1228127109e 0xc16889570066)))) (q (q (q (w 0x34c127848f0ab6 0x15841648cb68ac3 0x214c0e042d185a2 0x2b9c3ba84bb169a) (w 0x18242a388171912 0x4a424780d30006 0xa1c2ad803305a2 0x2b9a0e0c24f048a)) (q (w 0x52c0c2821905ce 0x6a403a81ed0392 0x91412782d10382 0x7062ad80c3050e) (w 0xb462c183b3073d 0x2f42173c6a906e1 0x2243ba43718976 0x10921cfc7cd0f56))) (q (q (w 0x1ee439f80670fea 0x12ec3e484c70f9a 0x2b9c09d87751796 0xe7c16282c90296) (w 0x91412781c10ce6 0x156c0698033050e 0x17841ef83cc8067 0x231c3e641c195a2)) (q (w 0xa3c5c08c5e873f 0x914127814b1772 0xabc3dc43cd8066 0x18aa212c7cf0f7e) (w 0x11f43dc87bf115e 0x1f443e787d308fe 0xb241278233058e 0x12960d584a4858f))))) (q (q (q (q (w 0xb1416483cd058d 0x290c00d42c79806 0x1104373455b8c0e 0x6ca220c9590b1a) (w 0x4ac4884561842e 0x300a2e7c6070b07 0x15845fa45d784ce 0x4a45aa45618b9e)) (q (w 0x18ae1638cba8b9f 0x1bf2385c6db0f95 0x65436d854f064e 0x1f2c37b87ed0b02) (w 0x1e643e687c90f9e 0x8cc16385610eea 0x316c1be8129051a 0x17dc4038c91058e))) (q (q (w 0x30045c98cd30b32 0x52c315837d18b6 0x22f2193c2c70ac2 0x1d9c14780f9029a) (w 0x1fd409a812900ce 0x11f43df813b0e7e 0x1dd43e687990072 0x300a2a7c2c70ac2)) (q (w 0x1f2a2a7c54f0466 0x19c458814d0cb6 0x4a459c873f051e 0x15843ba86070276) (w 0x8cc16387990072 0x31f4518856f131a 0x181c2a78221039e 0xc9e19381450ac2)))) (q (q (q (w 0xe407c82df0849 0x1e643e987bf0ece 0x10961638893115e 0x11f423f82d905ae) (w 0x153e385879885af 0x1cfc3e580670cb5 0x153c300862b8f32 0x5340c082331496)) (q (w 0x4ec094828f051a 0x1dd465d814b044a 0xc9c2b082d7058e 0x12ec0a6846a85af) (w 0x19c45c838f03be 0x4ec3fa873f118e 0x10e44308699115a 0x1f3401c8c410862))) (q (q (w 0xb5c44a87990f72 0xb1c2b0877508fe 0x27c43b342d7864e 0x22bc3cc87bf0f96) (w 0x15843ba81350a9f 0x1bde16b82d5058e 0x32d2385c2d505ad 0x79c3da4737828e)) (q (w 0x109460481470e6e 0x1bdc385847f026a 0x1e6237bc2d70ac2 0x11f437b425584aa) (w 0xb5c16a84c68def 0xe641c747378dee 0x16cc19a8a908ee7 0x53c46e43358492)))))) (q (q (q (q (q (w 0x58c2a288110006 0xf8c455842a8eef 0x1e8629e81e714fa 0x20723dac0b70649) (w 0x55c31847c39292 0x4ec3fa47c58296 0x325c4d3828a8fcf 0x52a403c2491522)) (q (w 0x20a64c6881798fa 0x25ea427c893009d 0xcc14748538466 0xf7c533485f8516) (w 0xc8a1efcad500a2 0x42c46143238436 0x2b54462805090c7 0x14fc2b8489790ca))) (q (q (w 0x1cdc02148a189ba 0x60e29f81828e6f 0x283a2c6c5af0b19 0x156c22048a788fa) (w 0x156e29e8cd88883 0x209a45cc45f15a9 0x183c4f94827800a 0x1fe30a807e917b)) (q (w 0x2c4240fc2f1103d 0xe432d48c38a8a 0x211600388448cb7 0x142a462c1cf0949) (w 0x25cc503435786ae 0x29653e80a48a17 0x224246ac03905e5 0x18342f548dd8072)))) (q (q (q (w 0x229623d88a48bd7 0x203a326c2eb0c99 0xbac3a446158c2a 0x146e003851a8e93) (w 0x20fa082c2eb0209 0x68c29f8525106a 0x12d401185e485d7 0x12d626b815f051e)) (q (w 0x203e0d5854303e1 0x194a105c1450415 0x14ec4f6465385e2 0x183e30788dc906b) (w 0x2752087c10f1745 0x3343ed48dd8a7a 0x1f6e03a8928819b 0x122a470c4cf0cbd))) (q (q (w 0x5640f648e789ae 0x237c0f0415980ee 0x172434548e989ee 0xf3c28780fb0b8e) (w 0xf7c53387ed0bfa 0x1f2418a85490f96 0x1f3c44988b90f72 0x15cc1a5856681f7)) (q (w 0x52c07784df147e 0x18a416c8301056e 0xf3e35388430d56 0x18a406e80ef056d) (w 0x241bf86ab079e 0xa2c14680ad02ba 0x162c2fb82d90296 0x27643e483150752))))) (q (q (q (q (w 0x2ef4056803081bb 0x1aa4014837f081a 0xacc054814b0cde 0x8cc16d82d9061a) (w 0x95406e858f0c92 0xef42db8797175a 0xc541d4879901f6 0x264424587b90f92)) (q (w 0xc64ec804f1126 0x19c0f084950721 0x242c589813b0e7e 0xadc33688051086) (w 0x1e6412a876701f2 0x1dd460382c905b6 0x18044c88bad0f96 0x27643e4884f009e))) (q (q (w 0xd2206ec7bf0dee 0xffc201855f02fe 0x182465c84df0b7e 0xc444b83b91766) (w 0xb244ec88b900a2 0x225416a82d90296 0xefc01840fb8e6e 0x215c0ae835a8063)) (q (w 0x3ec018844b10e2 0xb5416c814b0592 0x22544c88737112a 0x11f402740318e6e) (w 0x11f442740318062 0x11fc21240318062 0x3ee42782d705a6 0x22520bfc70b009d)))) (q (q (q (w 0xc407d817f01ba 0x37637b8bac8063 0xb4c4b1889502fd 0xc444a804f05ae) (w 0xb5442740fb8fa2 0x213a0bfc0fb0dee 0xb5e07d86f70592 0x1bdc427817f1665)) (q (w 0x301c50e417f81f6 0xbc24c43498f7e 0x120c07a8759069e 0x1f3c15b8139071a) (w 0x18cc3638699015a 0x1954146858f109a 0x784119864f0ca2 0x1cfc0a680670c56))) (q (q (w 0xe4c1a08a710312 0x117443284df0ae6 0x1c1c2fc87670692 0x1f2c0bf822505b6) (w 0x26443cc848b04aa 0x1f2406e877505ae 0x13c42789d90c02 0xc422980fb0dee)) (q (w 0x332c15b402f8fa2 0x13e30687d28063 0x103419240dd85b2 0xa3c57580ad0c8e) (w 0x31840a540fb805e 0x1dd43fa81de82ff 0xb2407d814d02ae 0x1a6c34a88610d4a))))))) (q (q (q (q (q (q (w 0xc5430088c71166 0xbc248817f028e 0x37606e804f0276 0x52c3e482c918b5) (w 0x316c01740fb805e 0x13c16a80fa82ff 0x18343e982d901ba 0x37616484c6809f)) (q (w 0x55c669807916d9 0xb640a5817f02ba 0x4ec069828f05aa 0x1cdc26387b9005e) (w 0x13e02780dd00f3 0x5fc2458cc30981 0x1dd44918ab3005e 0x4e409d873f00ce))) (q (q (w 0xfb43e982d90e6e 0x1f4a03cc60d00f2 0x13c03c80fb8592 0x129c215404f8c1a) (w 0x2c1414780e70686 0x55c2458647180a 0x248c0a5817f0982 0x330a03cc02f05b2)) (q (w 0x6c63c4255894e 0x95427d89531526 0x301430483430a8e 0xa3c57585af0c8e) (w 0x1f320bfc17f005e 0x39c0bf404f809e 0xa3c575814b0c8e 0x5fe017885f05b2)))) (q (q (q (w 0x95639f87f5070d 0x10e416bc8050276 0x5343e687990072 0xc9c027877502fe) (w 0x1e401782c905aa 0xbc16a82c9064e 0x1d9c09e825480f3 0xe433c82df100a)) (q (w 0x5144d48aa50f32 0x1dd43e987cd0292 0xbc0a6804f00f2 0x26343d28c5e827b) (w 0x220bfc079005e 0x51c0ae89a913fa 0x1e4017813d02fe 0x122c2808094827b))) (q (q (w 0x286c3cb8609051a 0x5744d4800904a2 0xbc03c847d028e 0xe416b8678812b) (w 0x2634271815d8f32 0x53409e87bf012a 0x1dd43e987cd005e 0x57204ac35b00f2)) (q (w 0x1dd43e987cd049a 0x244fd814d00f2 0x25604a835b02ce 0x4f604a85611245) (w 0x9a440a874f0bbd 0x26e403c8c850982 0x217c14580950ac2 0x21bc54b415d805e))))) (q (q (q (q (w 0x201c42f8a17027a 0x2542b089b902ba 0xa3c04b8009005e 0x2654004413d8516) (w 0x26e4245813d02c2 0x220aec0950ac2 0x1e40ae89a917d2 0x58401785611372)) (q (w 0x15844918095027a 0x1ac421f4095812a 0x30fc2178719109a 0x1f3c3df87670072) (w 0x1e402787d30f32 0x2ed45c9413d826a 0x34c146828f1692 0x57604a8003005e))) (q (q (w 0x1e643df82df0ecd 0x4f409a817f8fa6 0x112209ec079009e 0x10341d485e11356) (w 0x4bc05681e306fe 0x22cc1c580610696 0x145c42187190d4a 0xe418a8439185e)) (q (w 0x1e643e488c70f72 0x13c01787cd0fa6 0x57404a810900f2 0x100209ec13d08fa) (w 0x223442f415d888a 0x322c3044251805e 0x41c128826d1352 0x4f442f82c71726)))) (q (q (q (w 0x4ec04a8079005e 0x3134193899a827b 0x1f4c09d87f50a2a 0x4f403c87750f9a) (w 0x123a163c02f10be 0x205401184b90ce6 0x1474108886f0f4a 0xa3c1638b8f0a8a)) (q (w 0x4f404a802f0516 0x9b44018ae4812b 0xe3c2ef85e5061e 0x195432b86990976) (w 0x231c28a825500ce 0x53401787f50e7e 0x1e6401c87d30f9a 0x4f404a81630eea))) (q (q (w 0x13e09d804f00f2 0x13c09e87d90129 0x14dc3978572809f 0xdf4183833f13b6) (w 0x2ff203cc02f009e 0x39c2ef807907c6 0xa3412880a5155a 0xb145018991079a)) (q (w 0x1bdc017837d10be 0x31f44704095809e 0x4f64c8804e814b 0x122c21583ff0b2d) (w 0x2b9c0a2811700f2 0x2ba41f180e71052 0x8455685df0bca 0xbc027837d051a)))))) (q (q (q (q (q (w 0x8cc09d862a8043 0x1e6401c81d10042 0x1bdc09e8095029a 0x1bdc4c84021809e) (w 0x8c0d84079809e 0x30b429e8a7d192a 0x52c017828d0e5e 0x8e0278221044a)) (q (w 0x12ec3e487ed0931 0x9a432187cf03ce 0x1e401182870f4a 0x19c0ef86510d8e) (w 0x2543cc873f0072 0x8a40fb814d03a2 0x13c11082250296 0x1e92010c02f0042))) (q (q (w 0x8e0278221044a 0x1f2402a831502a5 0x1ee43d081c5039a 0x484069812705c6) (w 0x210c09c835b026a 0x9240118af70cda 0x1e64147828b0466 0x4ec39f8067012a)) (q (w 0x84017804f06fa 0xbdc01080951972 0x15ba010c04f0dee 0x841a340238a6e) (w 0x292010c04f0dee 0x4ac5d6402f8a7a 0x233c16887f8809f 0x16c4250405586ea)))) (q (q (q (w 0x2d0447d88be80f3 0x52c26988c2812b 0x2fac28440a587fa 0x68c17582150ade) (w 0x14e44de40e78a4a 0x23ec51e81f0822f 0x15bc0e1856a827b 0x54e1bb852302f6)) (q (w 0x5ee3a882ab0f45 0x181c0a581a30b25 0x181c09e8b168363 0xf0c1298596827b) (w 0x73602683608387 0x1efc3e583fb093d 0xd4c4a94251898e 0x1ec414d87e8858f))) (q (q (w 0x54c41a42d18f1a 0x29c419b83a282a7 0xb5e2b685710a5a 0x22f2175c1cf12a5) (w 0x231c1c642f78536 0xcde571838c864f 0x1f421a0c15714d1 0xa21a4c86d0c26)) (q (w 0xf9c2284029862a 0x2dc3ad4353889a 0xe1e01483810f12 0x9a1d1c21b1141) (w 0x18421e6c5b31332 0x6ec0ce42e185c2 0x67615a82b30082 0xdfa0ddc59903cd))))) (q (q (q (q (w 0x37e1d98ad901be 0x80e03382030e51 0x14321e7c3510719 0x1c3c34843df8a22) (w 0x55424e43e78086 0x3e439544018636 0x1423f8aa88807 0x2bf40c6861c884b)) (q (w 0x194a0c6c293052e 0x2e1a0c9c19300d2 0xdb427944498172 0xdec423436586ca) (w 0x2cc465437b973a 0x1d6413f8285052a 0x63c16081390466 0x3bc07b80f30316))) (q (q (w 0x1b5423b84f702e2 0x52c3b386650d5e 0x1f2c3df8463180e 0xb8c39087190f0e) (w 0x2ba40e785990be6 0x157428788af0bbe 0x2242079c1d10a8e 0x143c45780f30086)) (q (w 0x1e74241879a81e7 0x73e5b8878a81ef 0x117630385930409 0xe4224ac195103d) (w 0x13c463a44a18d32 0x11141c886530a2e 0x20bc57a44c1862a 0x148450f883489c7)))) (q (q (q (w 0x5f43a344fb8a76 0xc320bec345173a 0xaca1a2cb091752 0x1c142d645018c52) (w 0x1f2c3f68b368a1b 0x15421745158f9a 0x1476605843080ab 0x1e643e6871b0fa5)) (q (w 0x151e35483808a73 0x256c1e480991935 0x2ebc400455d849e 0xc51b88508abf) (w 0x164c0e281b70cbe 0x158629f821d179a 0x24d22b3ccdd0f65 0x59460d456b828e))) (q (q (w 0x31c1c245b7829e 0x1f6c0d48b02818f 0xe6403383ce8b7f 0x106c1dd89828733) (w 0x221ddc47f0612 0x1141c145c790f6 0x189439f4045839a 0x1e420241cd873e)) (q (w 0x1e623f8a73061a 0xe7c1fd85550f99 0x1d6442d87d1099e 0x1e1c25d86010bd2) (w 0xab435a88ad0f92 0x4d409d8139115e 0x10161d985e90866 0x1e7a2aac545128d)))))))) (q (q (q (q (q (q (w 0x24b42f7817b0376 0x1b5433e871905fe 0x1e741528b130dbe 0x7dc1f4818b0352) (w 0x30c004885100ea 0x180401c8433019e 0x123c14885450902 0x252c0bf417b82c6)) (q (w 0x1804219848f02f6 0x5ee0b187ab0bd2 0x5ec0ddc67306b5 0x31ba0bdc88102c6) (w 0x252c4f18107189a 0x1342148c76d049e 0x31bc0c5826d14ea 0xd441278107129e))) (q (q (w 0x24081825a854b 0x1de41488167054a 0x1db43be84570912 0x17a4240817b0ec6) (w 0x15720b3c881169a 0x1db43be824f04de 0x262c408417b969a 0x15140b1855517c6)) (q (w 0x22040b3817b04b7 0x96c5a941678866 0xa3c2568b6e82f7 0xa46069847f00fa) (w 0x1bec45886b70ffd 0xa345c082330b0a 0x1d8c22b84810a82 0xa443b883b3091e)))) (q (q (q (w 0x10cc2ba817b0eda 0x11d2152c167169a 0x132411980330efe 0x2b406189e30e9a) (w 0x1db41488771054a 0x123c2408b4d0866 0xa460b3857502f6 0xa440ddc1630375)) (q (w 0x59c2ba817b091e 0x123c12d41679102 0x19cc476881c82f7 0x16fc4f1425b8dd6) (w 0x3fc12d817b1296 0x2d4c3cc854502c6 0x59e01c81671102 0xb040fa82870d45))) (q (q (w 0x6a403a80030c0e 0x96c5de805a8523 0x2b411982870066 0xa44098887b0582) (w 0x1a8407f81a9129e 0x96e002859e80b7 0x9345428c250581 0x16c4f1825b0012)) (q (w 0x17fc07f81670866 0xa1c479405b9102 0x1d40d481070582 0x16e02d85e913c6) (w 0x59e02d83850c06 0x936083829110f5 0x17fc440805b02ce 0x84468405b96a6))))) (q (q (q (q (w 0xf1c1c7416780b6 0xa465c5880e84b7 0x2b345c587910511 0x1dc0918b410012) (w 0x1e6414881ab00ea 0xe4219805b02ce 0xa9430c87ca854b 0xe7c2198135115e)) (q (w 0x16c2f4813b0a92 0x7c223ac1f7078f 0x1840c587c90a8a 0xf3c28c84f70926) (w 0x59c421890b11fe 0x11d409d8549073e 0x11d602d851106a2 0x4401e808f0335))) (q (q (w 0xf3c23b82ad09ee 0x222c35786d50412 0xfe4374873f078e 0xe41a8851107be) (w 0x22bc0b381d10c02 0x15241cf8433026a 0x1f2c02d85e90276 0x1c7c2f8403d854a)) (q (w 0xf43e5851108ea 0x4d445782a50c02 0xf6219805b0bd2 0x2b405b83eb025d) (w 0xa9453084048413 0x17a40108135115e 0xf1e1a8843300b6 0x156c26e85c30c4d)))) (q (q (q (w 0x12cc1f68289028e 0x25bc01143f9843a 0x4ec16283f90616 0x12ca011c53f043a) (w 0x10cc01187cf078e 0x1f3410e82a50f96 0x59c01e85e90bfe 0x28843dc402380b6)) (q (w 0x59c3e6853f0046 0x8742594023807a 0x8c25d87cd078f 0x16c0b382a5007a) (w 0xb1446040238bd2 0x27645e2403d8a7e 0x10345de83a908fe 0x1f4447c86f30e2e))) (q (q (w 0x4d445787cb0f0e 0x12ec01080231126 0x4e42f48433007a 0xf45e68288807b) (w 0x1f4201ec5e90a7e 0x16e3c38759101a 0x15e40b3c7050b51 0x8d427a85031572)) (q (w 0x18a433c890b0a22 0xa9601c84ef1882 0x59e01c8ab902cd 0xa942bc825f0aad) (w 0x22b411a84f50a06 0x310431486791216 0xdac01c84ef07b2 0x27e211ac5110c1e)))))) (q (q (q (q (q (w 0xa5c1b58235065e 0x22b434286ef0aae 0xf64620867d0cf2 0x1444307803909de) (w 0x1a64278838a846b 0xe3c006832484bf 0x10d404783b70c36 0xcc412f858512d2)) (q (w 0x1aa434c86890656 0x233c33c890b0862 0xf642a4860b085e 0x1444307803909de) (w 0x23e34f87a30332 0xc0c1b384830341 0x19e44858553011e 0x14440b38ab90c1e))) (q (q (w 0x50c3d185490c16 0x168a047c20d040e 0x8fc48a808f072a 0x8d41528ab902ce) (w 0x15243058c410c52 0x183c01c84ef07b2 0x23e3d187e30a22 0x19f404782931179)) (q (w 0xe42a4860b1882 0x2f9c0f8408f8f46 0x6ac2a185e282cf 0x81e0b28b788343) (w 0x2d5a106c2ab1211 0xf211ac1f3161e 0x105c3da403d843a 0x5140c0863084bf)))) (q (q (q (w 0x1ce426982ec8303 0x305a152c6070646 0xa92176c1cb099e 0x30c5aa42a58436) (w 0xc960c581ec8607 0x7ca197c4cf0c7d 0x843d5436780e6 0xd2c411844c86d7)) (q (w 0xec42c2439592d2 0x1b8c30b867f0476 0x153428f86e50dc2 0xfc00881bf02ee) (w 0x2f840f0871d0656 0x10e44098c4110c2 0x139c1b4842f119e 0x111447f403f8906))) (q (q (w 0xda60b1885e8477 0xec607281190035 0x18a43c78c390565 0x2ec21dbc23f0cca) (w 0x1f3a1fcc40d0bca 0x74c15944059136 0x80a0e9c23f0f1e 0x1cfc3e687c9073e)) (q (w 0x80c3e644178f0e 0x1dd43e487870e7e 0x2dc3c64203873e 0x843c344338ebe) (w 0x1d6405b8858886b 0x10a23ac6a9088b 0x2a7a06ecb5b01ba 0x23740a5848f0b0e))))) (q (q (w 0x224c010855b03ce 0x10a23bc043058a 0x22dc3e74435886a 0x52c1d4830f1632) (w 0x10242cc848b0f92 0x11dc25d84dd080e 0x20ec2118869058a 0x10c4498759040a)) (w 0x8ef 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(11,109962371203209),(13,133605495619799),(16,1581239),(17,8389353535),(19,9187577560622870315190),(20,1540287703315832914),(21,576522879072976913),(23,1135044011470151856),(24,777502515631768498475098300442),(25,1121499123834839191),(27,68312389450507019835555954),(28,516155),(30,72846414577305448010981467),(31,174245177230202167180350143428537725829158),(33,1572993),(34,39216972504261784159046697335961813135),(36,8781492448984833540251),(39,16174669967),(40,8634076146574324023500),(42,40213893525859268897552254628077748274),(43,15717511525130361974661126),(44,10478165015062468829203),(45,614073271218727798317865484326),(47,1581084),(50,1504258905759424519),(56,788223404620783751),(60,75264598429080214484648136),(62,118210050842771),(63,175929444278319),(67,9335137998015013798062),(68,7583834159),(71,614088988508747883508341940279),(72,1751915099662180358),(73,134700644655253),(74,71939757254718454488228009),(78,133605830647955),(81,703177749083817277195007696902),(82,8892389116449197031599),(83,8486322008206566809616),(99,100617059246215),(102,1035949974515802259),(107,963870386017198219),(110,1080992562086797355),(111,103367400738063147178860569),(112,16174997679),(114,16040878255),(115,8892402629446565486765),(116,28724166703),(121,2810232855967805655118996836140373885499981871),(123,8634112156672665083962),(125,12953542780),(126,1139547609419579561),(128,599232500440088166436014022856),(130,130872972157190267312922638),(134,8634076146022420430995),(135,73148203427459770799480971),(136,599233709365912283562754015403),(139,623994324130717185557264957612),(140,1099011914909573335),(143,1441220604597755921),(158,623994324019996187069093634218),(161,222104838832168),(167,1071983720074961031),(169,76473450493254742402875572),(172,792729753094529159),(174,38689795655747386485121038),(179,130853696299178),(180,589329584920792334981152489639),(185,175934745854008),(189,1089999768187756719),(190,75264524664630714949877934),(191,9298253507718315999360),(192,71939720392737911536476329),(193,1085468127255666827),(195,1558296054712582170),(198,7870322661647908724924154431004710),(201,4722830386070548766731),(205,17531121683048928624328710),(206,777458383382388615679209488424),(208,9298240006267967332527),(210,103372086837060417840930838),(215,79169199677487),(216,581901339926824181354634535080),(217,1004403334030155945),(221,129208119910575),(224,1121529362753675410),(225,1094498968694907027),(227,130304208887976),(229,1121528813870252205),(230,72540862402183061842698299),(231,8634112154473641828406),(233,777520040665255826518918438959),(235,130845172359183),(236,9298140883638609731611),(241,4722830402015614976022),(243,136905574195431),(245,128103306305670),(257,8855473083362116239447),(258,14966702233),(259,1071983716652630151),(260,693632411631820823),(261,1121528814339891369),(262,299615645461887267889878343702),(271,1085494517279613073),(275,4722875446807511941168),(277,1080969475833340078),(278,1080969475564880016),(279,9187577558970112794774),(280,8855301943827363070105),(282,72846562070181698247786638),(285,4722848418062922203198),(289,777460801234050365134383431720),(291,100617461899411),(294,6899906538516516003903),(296,9298240005717673623594),(298,91280319496422626523734054),(301,100954235206915329794637838),(303,12618117929805699014681),(304,1139543212648112304),(311,14429905074),(320,11437499272096421175318),(324,12953542824),(328,1058452027854938254),(338,72846451641950175097118889),(342,1558296054712647754),(343,38689869393186286123597850),(345,172627285393450),(346,172627285393434),(347,172627285327898),(348,1414162721943142426),(355,9335174031209676570792),(360,9150666030035837517881),(363,76473450493253092195754160),(367,8965694149300729634845),(368,36574175493948582075613232),(371,129665780637790831972638742),(373,1139547611231649965),(374,75264524673637914204881069),(375,1071953480082743435),(377,4362584112),(378,544997681681326097),(379,11806479223652350386231),(381,120960977617083),(385,127005875363993),(386,614090803558139192279955792038),(396,1932092074401251350),(398,4722875425365827190831),(399,7084369463005371957271),(401,8892371099301103132841),(402,792729752825872427),(403,1504281447962853390),(407,623997044324505298112966164651),(409,9298276038912739868734),(410,9187573047676252905653),(411,199566729756686),(413,128108541304966),(415,16711819465),(416,1094477526070583465),(418,1094503917571219660),(419,16175054894),(420,1116998272918495294),(422,3357685765020355543046),(425,73148203427459771806204050),(427,76473229078273864857125019),(429,12282282122),(431,8634076146023963771018),(434,1630361895557537869),(435,1071953480082833553),(436,1121523313359118511),(437,1499200),(439,33853944816850376856010792),(440,117657945579609),(442,4722888963653842223154),(443,1071985919098724522),(445,1121528813870227632),(446,139104932995265),(447,1540278906820018198),(448,1540279456911474710),(450,100617059221639),(451,103371643899063401802555474),(452,1116998272919207993),(453,183623811153990),(454,183623811153934),(455,183623811121166),(456,183623408467982),(458,7708211985079540732558256110395490),(459,8080642294215360282803),(460,12322934006825852723217),(461,1121523314097250473),(463,16107307089),(464,16309174453),(465,1121528812326477993),(466,16107839632),(467,76473745672675772358877330),(469,1121523315976298665),(472,9003105614086184558767),(475,1072128918295813206576848109623),(477,1121529913314828501),(483,9298244509318241591471),(484,8966135553199758000274),(485,599233709365912283561411625098),(486,1121529913650462901),(487,1504261105521393678),(494,109415830275254040306040874),(495,13577366650333239771216),(496,131407344902371),(499,599233709218216663956767359002),(500,1040432130981970062),(501,1826902),(505,1558295504352788506),(506,68723839320112),(507,4722645736836559159318),(508,127553550098519),(509,138554573144173),(510,1085496717980590253),(512,13208332681419566800903),(513,576510784042254365),(514,9335174026812032729202),(523,8855473083360102506543),(526,4722911482202137542712),(528,968376735967191175),(530,1094501167717859475),(534,136354006220952),(535,27918336062),(536,28723642430),(537,8855256894083166822423),(538,1056822),(540,28455206974),(541,1032515441575166157706788298778),(542,37783101309053013345042446),(543,7708172398800220013494626989596701),(544,1099011914909606109),(545,8486502191235264069775),(546,846824134927031063122482487351),(547,9187523501482006995110),(548,93694961032858202682998803),(556,131953073455153),(558,69521462695449952620183705),(561,126456051392551),(562,38690238400125353480118301),(563,21436154476303134535663187721095340074),(564,109412398870107955571154991),(565,1044957720237236295),(566,138553297944732),(567,9335110969269954388122),(569,183624683593798),(570,1062225701762687230954930102327),(571,41875570507360255097270341031886151704),(572,38689869460746877603864623),(586,91277847448039477437923375),(591,4722852930459380727850),(592,235850210787342),(594,1062978719843836079),(595,9335174031210079510679),(596,102814740267142),(602,1121523315976364201),(607,8855473083357954695207),(608,316944992623153168144899891214),(610,1085494517749383337),(611,16913399937),(612,129205167079563),(613,8228225255655572308142),(620,599232499111764944048062873743),(625,73450914353572713774268550),(626,74962293218737005958660296),(627,4722848421910810181674),(629,12618554848791562485782),(631,563013732679901246),(637,9335137998015014084826),(640,238048227246122),(642,9335174031209743958220),(645,599234918771378773706835411149),(646,15053101676479338151988),(649,15975362285431414972430),(650,109417084915129658790273098),(651,28186771518),(652,13356005721448725102683),(653,1090000314990772363),(654,73148055830941897341779990),(660,1139539913509036205),(661,8781708637711677890730),(663,5132066197314535787362824251367594),(664,75264524673627467636285613),(666,9335151511563212128460),(668,1135039059975479343),(675,1932092624492707862),(679,9298212975321669664815),(685,9298244509318174482601),(686,8966135553199758074039),(687,64683139704580399499296793),(688,5111783787106199810153540585177263),(690,75264635318068610969821394),(691,569517707998417786829486104726),(692,75264635367608206870896850),(693,1080969475833340048),(699,896306371691534365523446489162),(701,12765561280206010277917),(705,130856850415789),(710,1139547611231699154),(713,71939572589096243238879400),(718,134154512908402),(719,100617059188874),(720,108203325485551235583762519),(721,4612194984016132833342),(722,8855473062466562695215),(723,66524816007216),(725,7627107077052457967525339045756980),(731,74962256325246109491781767),(732,1089987120515678387),(733,589329281065798769005946847295),(734,136903694917813),(735,1071959527396688011),(736,72844680538322124993282214),(739,8191142583334293618822),(743,127008559784111),(747,14966775989),(755,1121530462131003561),(757,4612208498113751253054),(767,1523775),(770,38689869460746876463071270),(775,563009333223759931),(776,13577348635934797389872),(777,66524816064568),(778,11806956639300933394494),(779,213856219643910),(781,222652312666118),(782,213308745809960),(783,224853617901608),(784,1094495120404332698),(785,13577366650333239574576),(788,3547451),(790,4722888963654916128830),(791,74962256293718160435437736),(792,71939720181063231424790694),(794,3514649),(795,4464634545523806371902),(796,563016481593065534),(797,3514653),(798,3547421),(800,220455571390504),(801,1121523862846480534),(802,130567825837508035028238344),(803,139104933011672),(804,1139544862318362829),(805,120409074057386),(806,4722659243236857823270),(809,4722830383870988599310),(812,118209782169742),(813,3947868971642804027406),(815,76171514199768713013887148),(818,3547447),(819,70372704010266),(820,4612194984013313998865),(824,13208332681418425950255),(825,129204361674891),(830,3547457),(831,218258695880776),(832,3099395317538511470598),(833,222656742391880),(834,11806479192865622130736),(835,1094507216642728117),(836,224306009833544),(838,1824024375511933004),(839,38689574294820702671994942),(841,856725237389530740534217719834),(843,4722776351122364284942),(844,3514703),(849,56523739179593322934091839),(850,3449175),(852,3514711),(856,3416411),(857,1826906),(859,3514715),(860,12765664862997775466522),(861,15168086130),(862,7708172342585058639872490431930394),(865,3023207),(867,3449191),(868,100615380688935),(871,1540287703315832854),(872,2434173912501107104681488659439663),(873,7261399777570449922909246547361830),(874,3383659),(875,999917328870465671),(876,71939572589095693147291782),(877,576519580135342127),(878,37480832969659609914900520),(882,37480832969660159670714408),(883,9003105606939157643476),(886,2176968032516785356826),(890,9150688564529132617882),(899,15906717917),(902,3449209),(904,842273747377684630),(905,8929066404873044705419),(906,17833685210871661313736710),(907,4722848418613416312894),(910,4722645732437975711782),(913,4722830383871055749134),(914,9335174031210079281335),(915,235303877877822),(917,70372703944730),(918,38689869442725882091987006),(921,968374536943911051),(926,576523978181894170),(931,75264524642109965081100456),(932,96723215973965199523192879),(946,1139543212648169641),(949,576496490189807633),(951,105565331505215),(953,1504264402646474766),(955,69823804974938738677637293),(957,1080959577744744497),(960,31435871654542306642878486),(967,11437499272096421175334),(976,9187564043225508741272),(980,599232500440088165882096926854),(987,1135012671428460607),(992,626472622171621152805172674760),(993,71032915140390865480040511),(994,589330187723301519778324537516),(1005,1071959527732404363),(1008,589330187723269991831885373575),(1011,106114549948465),(1013,9335137999663945965744),(1014,128658296430691),(1015,8633652737832015872026),(1017,73450766923757856256327884),(1018,95667176218673),(1019,76473561092630749182853276),(1021,2941231),(1022,136354877808745),(1026,3481903),(1028,76171182144862937689718954),(1029,127005875372078),(1031,1058448728581857422),(1032,8781690634858845749382),(1033,3481959),(1034,1121515066753458342),(1035,1121528813870022824),(1036,61484137663793644405439341881795108962),(1037,842270998598467723),(1038,1058448728514674830),(1039,11142297321521979711530),(1040,9187478466036361740492),(1042,72544146395566073649102998),(1043,1035948325248360595),(1045,105565600006207),(1046,132502896590993),(1047,1094477525801844870),(1048,11437526296992653131814),(1049,999917328803635350),(1050,9335137998015014060236),(1051,9187564047075276095689),(1052,1139543212648366288),(1053,136904768675993),(1054,1139547611231568050),(1055,1085463729074946190),(1056,1441222253865295920),(1057,3481935),(1058,76473192009125538680750227),(1059,1121528813870252208),(1060,3449143),(1061,37783396492987538466127928),(1062,3416379),(1064,1071953480082833547),(1065,1098928342696615987),(1066,55012618834602977764950150),(1067,14698111110),(1070,16645005533),(1071,136901748514982),(1072,3547439),(1073,986406528444940463),(1074,139103053766856),(1075,3416445),(1077,1121529912374952103),(1078,136352328237113),(1079,106114953126063),(1081,842269349062525062),(1082,842267148361449518),(1083,102814740201606),(1084,12550627462),(1085,999895334879674507),(1086,999901933358727307),(1087,12214345791),(1088,12886392895),(1089,2580791),(1090,2176963526167573512214),(1091,1139547611231699122),(1092,1094504467595583658),(1095,1139547611231748312),(1097,16913465473),(1098,16644964481),(1100,1085494517078286505),(1101,9335174031210683580598),(1102,13872496542763753201720),(1103,8080642294216769265798),(1105,1071959527463968907),(1106,8486493186235368398982),(1107,120960977551547),(1108,12550856851),(1109,1085498366644265136),(1110,3481969),(1111,138553096110173),(1112,130857655943341),(1113,1504258906229702670),(1114,8633918497494601515146),(1117,3449203),(1118,1441220604597854264),(1119,1058448728514699406),(1120,76171219038350535755694252),(1122,1058470169796796589),(1123,9664602193),(1124,968358591810584710),(1125,1918659564040838266886),(1126,32340684347767820887670790),(1127,3416435),(1128,12215238719),(1129,91277847263391892178780174),(1130,4362559536),(1131,34760565381070958495154214),(1132,842273747377504394),(1133,34758904975928346160709654),(1134,623997044324487282064853745838),(1135,2973999),(1137,824256600088977543),(1138,76473745663672971553325268),(1139,1121524965713928361),(1140,267427389981714202635886968846),(1141,9335169526511208620205),(1144,1094498968963571890),(1146,1071985919098314891),(1147,1581080),(1148,16643465271),(1150,11745247375),(1151,1504261105521393734),(1152,131945757810705),(1153,1139544862318485724),(1154,102816283992218),(1157,3481963),(1160,130853629173902),(1162,1414193508872806426),(1163,13355929156955450859567),(1164,3416427),(1168,139104597278893),(1169,15772401839),(1170,1612416766616289350),(1171,83568722632727),(1173,11437733460926311882774),(1174,1711436585461702748),(1176,2292179712603690545416527254003726),(1177,999919527894032538),(1180,10402971706),(1181,1099011915781652655),(1182,8634112159971199967296),(1183,1089998115900416169),(1184,136904768684149),(1185,1053958323832209555),(1188,69822365953250156289835071),(1190,16712106089),(1191,1094477526070542490),(1192,139104060383445),(1193,1139547611231781084),(1194,1103503417626951836),(1196,133605831188693),(1199,968376736504045703),(1203,8892402629997260972201),(1205,5111642644108036047927687804731526),(1206,85768014356507),(1207,14295900304),(1210,1099011914909311159),(1211,8966176068551893532811),(1213,1098976171720892499),(1214,71939757254709658328088714),(1215,100616656593031),(1216,574464631013412292564383563910),(1218,999917878962176135),(1219,15975159621249294188566),(1222,1035928531555958952),(1223,8855274888140710928435),(1224,16175161566),(1225,13208413754460270772294),(1227,136904701575337),(1229,15772475614),(1230,8966176093294126874824),(1231,8781695141208057888968),(1233,1121530463808970968),(1234,1071986469457453099),(1238,14020647011082321240156),(1239,1121529911972389045),(1240,1949915),(1241,16175161563),(1242,75264118773201901591347400),(1243,136905573965977),(1244,15503966383),(1245,131957099831405),(1246,8781713157805590659276),(1247,76473745587107379774406770),(1248,11142603570144864419854),(1249,130853696299174),(1250,1121528814205984976),(1251,13577380161132188672017),(1252,11806425149669825175577),(1253,1094477526070345866),(1257,75264524673637914204905686),(1259,133605831123122),(1260,16175128798),(1262,11745222672),(1265,12282159242),(1269,1053937981860438159),(1271,9187564047073665196177),(1273,1441222253865295928),(1278,16308953235),(1281,842273747176317063),(1284,1914087023149891622),(1288,999920078253801499),(1290,8892402629447505019053),(1291,12282093703),(1293,14161469587),(1294,3394610777814538207261),(1296,1949911),(1298,16175161559),(1301,127005875314838),(1303,1085494518353567920),(1311,120960977551514),(1312,1085496717980950733),(1313,15973703895),(1314,8818512056613516525702),(1315,198465338834984),(1317,1139543212648366256),(1319,8523413698179507732623),(1320,118209513709706),(1323,8929066404872709161106),(1324,1139543212648243404),(1326,623994626214584615929455706284),(1329,1666466566462398514),(1332,133603213631654),(1334,15772475611),(1335,16711065705),(1336,132505379938449),(1337,136903762043084),(1339,8781695141208057913558),(1340,136903761952921),(1341,136905372664009),(1342,136905372786904),(1344,1657386792259166225),(1347,138554908754132),(1348,136905372663977),(1349,1049465722005545110),(1352,136905506881717),(1353,9335174031210750632136),(1356,9335174031209609765079),(1359,1121529911972421813),(1360,76473745663681217957617864),(1363,9335174031211019157681),(1365,139104932790485),(1366,9187564044322335940742),(1367,1139547611365736648),(1368,75264229273503114548084790),(1369,139101174333608),(1370,16980123816),(1372,1842034374364004401),(1373,121510599155912),(1374,1121529913046376658),(1375,1121529913046393045),(1376,8966117539350199099539),(1377,977398781045178520),(1379,102266796662930),(1381,1085497268072095913),(1382,1094477525197996179),(1384,1089990971155439762),(1385,1071984816164249742),(1387,12618090910408166268950),(1391,139104932790453),(1395,1135044011537268916),(1396,16712007861),(1400,116009685147786),(1401,648596970684858415),(1402,1058448728716075162),(1404,11806479223652350410805),(1406,1747432393037717551),(1407,11806492703664504217625),(1408,1819489987075645487),(1409,102816485294234),(1410,133605831155925),(1414,981904030141407378),(1415,8892402596457726746766),(1417,1630361895557619754),(1418,999919527893614667),(1419,8670987650769452613770),(1420,1121529913046163637),(1425,9335052420824927109274),(1426,1581072),(1427,13651113095330338922551),(1428,999917326521548935),(1429,323987199351426540033887986189674905788438),(1431,986406528444915883),(1433,139101174399144),(1434,15975159617400802197518),(1436,114912589840528),(1439,6899906535768877908119),(1440,8670987648018593210506),(1443,950362337122140307),(1444,8486502191235264069766),(1446,12885418031),(1447,1017933926738837618),(1448,73147133372170714242826386),(1449,12886327359),(1453,128655343083563),(1455,160950038681620837406156668934),(1457,1089998668676251814),(1458,1094495120403939478),(1459,16175194339),(1461,127005875388591),(1462,599232499111764944048062873734),(1466,1094502817254269082),(1470,111829918476942290041921591),(1471,1071985915339841611),(1474,1121528812796190873),(1476,1049460773398061206),(1478,981890284097585215),(1479,127005875372207),(1481,1121530463741853863),(1483,1121529364297031849),(1484,3247018815225808371782),(1485,1139543212648267957),(1486,1121528814205984944),(1487,70373106761784),(1490,9187460452737296728210),(1491,13355929156955920621615),(1494,16175055023),(1496,136349643120727),(1499,13208337187767973240879),(1501,8671010152272834715817),(1502,136353804386393),(1503,1949851),(1506,8597218688323234226386),(1507,1612345298024849446),(1509,1135044011537260713),(1510,76171514199768713148104873),(1512,127557711364185),(1513,9298158927726081425501),(1514,8634098642579275219111),(1515,8006850813222590808208),(1516,119311374590104),(1517,1441220604597854256),(1519,9298276039463032750258),(1520,13208386729564038815782),(1521,127008022913199),(1522,71939831077705953421156518),(1525,119860794843274),(1526,9003105611335123452051),(1528,136905640812658),(1529,12282405014),(1531,73148498426729119549341864),(1532,100617059377302),(1536,14966775974),(1537,14966775986),(1538,139104933011688),(1539,14630608971),(1542,9664061455),(1544,15705260107),(1545,297140974715081595626671513649),(1546,98967926202513),(1548,117661771554950),(1550,13208337187768711438383),(1552,8781708649254805168267),(1553,1914089222441812010),(1559,27717009470),(1565,921139219441970303187357696050),(1566,13208413754460270772311),(1568,28992077886),(1569,576496490592534576),(1571,1445718706264399898),(1573,13356465085861937504303),(1574,12282405030),(1575,120960977617050),(1577,9335174031210683621558),(1578,136905574113449),(1579,950361788171845811),(1582,68723839295536),(1584,9335174029561080225960),(1585,1139544862318485597),(1586,1010270902270517682980094640178),(1590,11142112670088899674129),(1591,76169411027718040785748122),(1592,5111783787106347190441999697535145),(1593,13208332681419566800943),(1595,76171514199768709255757993),(1596,1121530462466654360),(1597,1121515068699803817),(1598,136905372786861),(1601,8781492448434943303822),(1603,139100771680424),(1604,16980074664),(1606,886437612163515885524823236655),(1608,8707921672963121168558),(1609,9003105606937009897652),(1610,1121529914053157045),(1612,990912328102002771),(1613,133603213631638),(1614,108203104088588605979025455),(1615,106115422912680),(1618,12282175539),(1619,12282282137),(1620,100617193595030),(1623,9335137998015349399721),(1624,122607828869289),(1625,128108071411881),(1630,138551418634409),(1633,76473745663672971284521112),(1635,8486502191235264340118),(1637,9298212957725321977899),(1641,9335174031211019157671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c5ad82c91125 0x11fc221812e8927 0x3440b789808887 0x177c20f858b0886) (w 0xb140a584dd1512 0x276409d81390042 0x5be021847f0586 0x3745ad81d1057a)) (q (w 0x2c0c64f44ad8926 0x2e5c15e84b38086 0x124c5ad818b095a 0x2972256c04301ba) (w 0xf8c2158307067a 0x12cc26e8a890bbe 0xf8e021837d058a 0x2d6c0c584ad057a))) (q (q (w 0x10c06e84930272 0xe4c0798572895b 0x84300838d0fa6 0x3044304802f026a) (w 0xb140a584dd0216 0xb0409280670586 0x1cfc5ad818b095a 0x374249837d0276)) (q (w 0x28c3b340f38086 0x2c079869b0c7a 0xf240b884770012 0x41c0a5848b115e) (w 0x3bc08181210216 0xb0c16082c5005e 0x2d6c3e5818b03a2 0xdf409d873f026a)))) (q (q (q (w 0x12b402180dd0926 0x3ce14480428017 0x124c0058043172e 0x10c1808b5b01ba) (w 0xa1403082088017 0x207c3fd8c9c81bb 0x19c5924121929a 0x101a23bc1e10793)) (q (w 0xf24021449388fe 0x3014473858c895b 0x122c62a814a8967 0x27c2d7858d09a3) (w 0xb2416c8ac704ae 0x10c0108895098e 0x312c64944f184ce 0x84565850f0bee))) (q (q (w 0x196a281c0430592 0x140c3e4815101ba 0x19b4335890b1092 0x26c09c82b30eb2) (w 0x95c0a587870f32 0x180416482d9158e 0x10c13382330042 0x18410488f681bb)) (q (w 0x10c300865b050a 0x10c2ad881684af 0x220c12b45039126 0x2b1c3cc809b0566) (w 0x10d411980430042 0x2e5c0b783e28137 0xaf407982250272 0x1f240a8809b0576))))) (q (q (q (q (w 0x37444984350a06 0x10c13387cb09e2 0x1efa04dc00b03a2 0x23c44578c11055a) (w 0x1ac435283870f72 0xea40f0864f0ca2 0x1cfc2cb840d00ce 0x4ec09a8b971512)) (q (w 0x2c01086010272 0x54402188930136 0x376248848b086a 0x5be04d88f10a9d) (w 0xc6c3b380f50e29 0xadc141837f053a 0x194442688490d4a 0x180432d81e10c9e))) (q (q (w 0x1ee403380b702a2 0x16cc0a581b902de 0x2c2cb858f0752 0x122c21a87cb0136) (w 0x4d43cc80dd0922 0x224c021813b0e7e 0x5be3ac80dd01e6 0x1f3c11f80670cb5)) (q (w 0x10c09d873f02de 0x1e6421a81510f96 0x10c09c80dd01e6 0x133c574850281bb) (w 0x37644980dd0f92 0x5be3c581cf07b9 0x10a0e7c5970f9d 0x2ad402142578272)))) (q (q (q (w 0xc6e16480428577 0x1ee41a586210f7d 0x22cc1c683cf01de 0x19544268699056e) (w 0x1cfc03381e10c9e 0x544300839314e2 0xe1e02180210f0e 0x2dd41c6c96d0f7d)) (q (w 0xadc5db80ef0f72 0x193c328884d0d8e 0x12ec02180210f0e 0x275c1c3857308ee) (w 0x122c112809b0c02 0x1e1c56587c902a2 0xb243cc82db0042 0x10c06e800b0f96))) (q (q (w 0x8fc1e4865a879f 0x10c010878702a2 0xf741e787ce87bb 0xb243cc8acb0f92) (w 0xf3e02180dd0f96 0x21343df8a11056d 0x23a4327834b06a2 0x4ec39f806703c2)) (q (w 0x1804303858f0bea 0x143c3e5809b0016 0x3743c38151079e 0x124424580430042) (w 0x245c1de87be87bb 0x1b142da89190b2a 0x12ec26f8bb70f82 0xdf401087870ae2)))))) (q (q (q (q (q (w 0xf8e2488043044a 0xea41de8c071731 0x16d409f8595177a 0xf8c1c9838712de) (w 0xf7451087b9062a 0x10c1be809b0016 0x3741e7850f0f96 0xb243cc84910916)) (q (w 0x1efa09fc04301ba 0xf761a883879362 0x12b41ee833709ed 0xf3c28787cb0016) (w 0x1f2426283930a7a 0x4fe0218225027e 0x89416b813b12dd 0x237c27a42d78086))) (q (q (w 0x18040a8848303c2 0x131416b84ae866f 0xcdc3e4853d09a6 0x4fc3e7848f095a) (w 0x2c11283cf0a1e 0x8406e87870f96 0x37606e82bb0086 0x15f40e7413f898e)) (q (w 0x301216bc3a90902 0x96a19bc88707c2 0x4ec2d284d7073e 0x544402884303ba) (w 0xacc32d866d029a 0x52c19b87cf047e 0x18043e587870f32 0x37404d800b0042)))) (q (q (q (w 0x4fc16a82d90592 0x37444a413f8086 0x10a09fc13f04b7 0x4ec02143378602) (w 0xf3c606813e879f 0x119c2cc8120827f 0x5a425841218906 0xf7607c838682d3)) (q (w 0xf8644385af09a1 0x3405780631195 0xa140f081fb052a 0x12c40a681db0f1e) (w 0x4fc005860109ae 0x1b72006c171047e 0x13e427a81fb052a 0x1f2424181210da2))) (q (q (w 0x3740058745001a 0x18e0b887cb0b8a 0x1cfc090800d0f91 0x2c0e880630fea) (w 0x95c3ac400d8f96 0x242c424800d00c7 0xacc336866b100a 0x123c3cc814b047e)) (q (w 0x26c00583e10f9e 0xb2416a82d90bd2 0x2e1e784350086 0x96a006c3e10f9d) (w 0x2e06e84c70016 0x52a04dc3a90a8d 0x29ec18640dd89c2 0x1f3a09fc5bd0243))))) (q (q (q (q (w 0x32444c841db907a 0x16c429282c5091a 0x137409f830d0296 0x2c0e884db099e) (w 0x88450a413f8086 0x17920f0c53b0086 0x9b40a5413f827e 0x78432f822503f7)) (q (w 0x2c29d813f0bb6 0x22c209fc04306fa 0x10c29d853106e6 0x13744b341e18616) (w 0x4fc29181e103f6 0x4fe021800b0a76 0x3cc3cc41e18bbe 0x1aac3328285047e))) (q (q (w 0x1f240a8860115ae 0x137421a813f03ce 0x261a110c1e1081a 0x12642c886cd0466) (w 0x9c265848107b6 0x74401086011322 0x79c3e481510016 0x12ec0218435027e)) (q (w 0x1efa013c1e109b6 0x9c3e782211366 0x1ee2013c00b07da 0x9e0058027144a) (w 0xc2c4c8847f0995 0x2c0e881e109b6 0x29e449387b883c3 0x10d401381e114e6)))) (q (q (q (w 0x131a013c13f0bc2 0x4fe021802705b2 0x18ec08a80570e7d 0x2bc14a80db0cde) (w 0x221437682b50166 0x52c07c8171079e 0xb6c16a823f0ece 0x1efc09f82c90f32)) (q (w 0x131c4cd87c902a2 0x8401387870016 0x6c4a940578086 0xb6406e8100815f) (w 0x108c56f8bc51556 0x1f3c02b87591076 0x131c4cd8043015e 0x178202bc00b004e))) (q (q (w 0x15c2938a730bee 0x11fc01384c70016 0x2be1ab846e80af 0x1232059ca7301f9) (w 0xc1c29380af1526 0xb6416a814b0166 0x266c01384c70086 0x15e02b847b0016)) (q (w 0x1ee40e883cf0405 0x9c02180570042 0x314c55340af94da 0x22144cb846281b7) (w 0x1d6422280b7081a 0x245433786a90272 0x1ee43c38575047e 0x3e416a814b0042))))))) (q (q (q (q (q (q (w 0x1e6409f82db0ece 0x10c26380570592 0x164206ec0270f7e 0xad411981391586) (w 0x54424c86cd0c52 0x1f2424084bb0686 0x226c2d78647180a 0x3e406e87cf18a6)) (q (w 0x1e1c3df82db0ece 0xb243cc80210016 0x9c02184c700ae 0x15e09d8202804f) (w 0x37601087b903a2 0x9e00580af004d 0x224c0218caf0575 0x2be01388950016))) (q (q (w 0x74402182c9010d 0x9c44988950016 0xadc4d2818681fb 0x114c3f587bf01f2) (w 0x18a4112831b0f32 0x126436586b70d9a 0x14ec55a89670976 0x54444a800b0a42)) (q (w 0x3f424080210f0e 0xb6c3b380af0f92 0x40602180271126 0x2ce403389c10a11) (w 0x240c2da8a710e7e 0x126436688610202 0x1d944b382610976 0x14ec3008ab5044a)))) (q (q (q (w 0x225400588930a42 0x9c3c387c902a2 0x123424080430042 0x2b4a005c0af01fa) (w 0x4ac49140278256 0x292a057c00b0eea 0xb640a5889515a6 0x1dd42a1804305aa)) (q (w 0x22ca057c0af0016 0x180446d40fd873e 0x2f4460281a48203 0x7cc569820902b6) (w 0x4ac09287b90f7e 0x18c09c847f08fa 0x1dd401087870d52 0x14ba08ac0430016))) (q (q (w 0xadc3e7818b18a6 0xf7408a866f122a 0x248c3c387990ece 0x840a580af06fa) (w 0xb2416a82db05b2 0x2c3ba85430086 0x232a057c0430602 0x6640c8808b04c6)) (q (w 0x13d42c285810026 0x204c48588bb093a 0x1bb4442866d0cd6 0x5342878171122a) (w 0x1f243e58483047e 0x6042b68be502b6 0x10c16488950a7e 0x2c3ba8337015e))))) (q (q (q (q (w 0x17443e8408b8576 0x143208ac81317c2 0xf4c2e582630c3e 0xacc2c285810322) (w 0x17a408a866d0df2 0x113c3df41158906 0x16141a584370752 0xedc36f86fd09e6)) (q (w 0x120c04580ef022a 0x143c0b887cb047e 0x56c3e4814d0e0e 0x14fc0c0856d17ca) (w 0x2bc02182c9112a 0xaec0058775066e 0x45664987ce8117 0x2f945ea85f70116))) (q (q (w 0x14fc15d81810ada 0x1dd416c8337112a 0xb5416480af0016 0x16b2045c0430042) (w 0x1a0c1408703052a 0xc3c2058313015a 0x177c1b184bb092e 0x17142f4847f0166)) (q (w 0xea4424866d1026 0x1664031858507a6 0x8fc33588bb0b02 0x123c1d587c90906) (w 0xf843e789150f96 0x2c3ba80af09e2 0xb64045837d0296 0x13e209fc04305aa)))) (q (q (q (w 0x1bfc30b819906aa 0x2dc14082951876 0x4fc3dc8401076a 0x212445d858500c6) (w 0x19b433588131216 0x8fc2e285e9122a 0x123c1d587c90906 0x1f3c3e5800b0eea)) (q (w 0x13c416c814b07c2 0x2bc16a808b06fa 0x140437e413f8086 0x1bfc30e8c3b0322) (w 0x17142f481550c2e 0x1f24241823f02e2 0x2c3ba848f0756 0x52c1f087cf0f96))) (q (q (w 0x2bc16a84f105b2 0x1d9c09f80f101ea 0x10c16d808b06fa 0x1874200861682ab) (w 0x40433281910d9a 0x8fc0b88155050a 0x123c1d587c90906 0x1f2c300800b0eea)) (q (w 0x2bc27883e10f9e 0x18c05b80f101ea 0x52c16d8767027e 0xb5416c808b06fa) (w 0x10342f340f58086 0x233c40c80e310ca 0x198c32e890b0c6a 0x98c13282810cc2)))))) (q (q (q (q (q (w 0xeac3e4848301ea 0x1f2c0058775091e 0x2bc27883e10f9e 0x3e43df847d01de) (w 0x1d9c09f8063016e 0x22c1be814b05b6 0x38e02182d505b2 0x62c0f6806101f9)) (q (w 0x210c14282b3029a 0x1bf437c86650c52 0xeac3e487cf047e 0x2bc27883e1091e) (w 0x18040058775079e 0xdf40a58063016e 0x10c16a82d90116 0x16640714063866e))) (q (q (w 0x120c11f80630b02 0x1dd424783ab0f92 0xf843e787cb0016 0xdf427882d90296) (w 0x10c05782d50116 0xf041ac800880c7 0x2ca422f8933089a 0x11f403187b90166)) (q (w 0x4fc07780f90f7e 0x1dd404587670296 0xb5416d82d90016 0x2c1a340638086) (w 0x1e6403184348117 0x1f3a031c0430592 0x18c44940af97be 0x38e2c787ce8167)))) (q (q (q (w 0x131a07ac21d098d 0x4ac04540fd80c6 0xcdc07e853f03e2 0x7ea045c00b0eea) (w 0x3f405985e11512 0x18c63880f28203 0x14fc021821d0116 0x3ce059800b0eea)) (q (w 0x40604581c50201 0x52a09fc1c50115 0x4fc32f84dd0742 0x18c455842b07b6) (w 0x95c26380b30202 0x14fc07e415580c6 0x2c3ba833702aa 0x11fc5d684c682ab))) (q (q (w 0x18c005877502aa 0xb4189864482ab 0x1cfc03280a3069a 0x4ec1c980f9075e) (w 0x1efc02c8a1d0af6 0x29043b388af0ade 0x12342b082d30a46 0x1d640a584bb0f92)) (q (w 0x29cc5cb865f005e 0x40420680210846 0x18ec33688430c52 0x8fc159866f0d6e) (w 0x62c21a81550f9e 0x4fc07987990116 0x10c00587750a7e 0x1f22016c0b300c6))))) (q (q (q (q (w 0x1d643d080b70d9e 0x1aa401687b904ae 0x1e6411f82b30cde 0x62c059843501e6) (w 0x1f3c080840d0116 0x1dd407a80fd02aa 0x2e03180430016 0xe5c37a402d83c6)) (q (w 0x11f41af402f8232 0x16623e8bac8087 0x11f41af809f0c95 0x22e56687ce80c7) (w 0x4f204fc4250f9d 0x135c53b40a38346 0x16bc2208647058e 0x10c2059c47f0c0e))) (q (q (w 0x2c11340f38016 0x8fc149819c81eb 0x19c05340fd82ea 0x40644487ce814f) (w 0x1f3a08cc4890799 0x9243e7413d877e 0x55612587ce827f 0x1f3a0b8c4890f9d)) (q (w 0x15d42474181905e 0x6762c487ce8333 0xbfa0d2c00b05f9 0x15d412c41e18016) (w 0x7ee2d787ce83c7 0x174a101c00b0bb1 0x2c2ea42218016 0x89e1de87ce844b)))) (q (q (q (w 0x1f3a124c3c50f9d 0x162c3e7424b8786 0x966005855884af 0x155a12dc00b0be1) (w 0x2c2f642618016 0x99600585ee84c7 0x1f3a127c24f0f9d 0x94c3e742818b62)) (q (w 0xaee00582f884a7 0x1f3a169c00b1081 0x18843e742db90d6 0xbf62ba848c85f3) (w 0xfda17fc9770f9d 0x254c3e743138016 0xcde4d787ce8637 0x10721a3c00b185d))) (q (q (w 0x2c62043558016 0xd8e005851686af 0x10e21b9c00b085d 0x2c38b43978016) (w 0xebe4fe87ce8743 0x10fa1dac9590f9d 0x2c23243bd8016 0xf0e55f87ce877f)) (q (w 0x1f3a1e2ca990f9d 0x1b9c3e743cd9542 0xf4e54887ce879f 0x1cb21eecac10f9d) (w 0x2c143e743e18016 0xfb60058afe87c7 0x1f3a1fbc57516d9 0x2c643e744018e4a)))))))) (q (q (q (q (q (q (q (w 0x10962ba8b50883b 0x2a1a217c5750e25 0x15d426c44318aea 0x10e60058b2a886b) (w 0x18b221fc00b0c09 0x221c3e7444d8016 0x117e49d87ce889f 0x1f3a232c99d0f9d)) (q (w 0x29a43e7446792ea 0x11de2ba8bca88df 0x1f3a23dcc050f9d 0x2c3334489953e) (w 0x123e5b287ce891b 0x1a5a24ccbed0f9d 0x2c35e449d8016 0x12be00586da895b))) (q (q (w 0x1f3a258c6470f9d 0x1f3a21dc00b0876 0x2c2d544c798a6 0x1346005871c8997) (w 0x1c8a269c9cb0f9d 0x2c39544d98016 0x11e6005847889bf 0x2fda270c00b0e79)) (q (w 0x15d419944f18aea 0x13d666187ce8667 0x142a27bccd30f9d 0x15d449f45018aea) (w 0x43e2ba810e8a07 0x1932285c00b0ed5 0x15d43d4450d8016 0x27604e87ce8a23)))) (q (q (q (w 0x194a00dc01b0f9d 0x1fcc3e745178016 0x1f3c00582de8a3f 0x148e55387ce85bf) (w 0xaba292c575172d 0x15d45b142af8016 0x14c64a787ce8a5f 0xf2a088c5750221)) (q (w 0x2c62143cb8aea 0x151e47287ce8a83 0x1f3a2a7c58d0f9d 0x129c3e74553911e) (w 0x155600589f2894f 0x139a2abc00b0e91 0x2c24f44e78016 0x156634387ce893f))) (q (q (w 0x1a3a28dc5750a35 0x32543e7455b8016 0x110622087ce8ac3 0x7022b6c57515cd) (w 0x326c3e741c18aea 0x15e62ba8a568ae3 0x1f3a2bec57515a1 0xdd20bfc00b02fe)) (q (w 0x2c0ae43758016 0xcd619a87ce82bb 0xd4a2c0cabd0f9d 0xbac3e743538aea) (w 0xf9e2ba83e685d7 0x100a163c2c70f9d 0x2c01544038016 0x161e0058b9e8057))))) (q (q (q (q (w 0x1f3a2c4c00b138d 0xd043e741c38386 0x64e00581928683 0x1f3a282c5050f9d) (w 0x15d40bd4345868a 0x16e005805a82f7 0xc722c5c00b0fdd 0x1e43e7431d8016)) (q (w 0x130600584c080f3 0x1562ba800b00a9 0x16e2271c4e30f9d 0xeec3e7458d8aea) (w 0x15762ae87ce8777 0x147600585750a39 0x8ea01fc00b007d 0x2c4d6423b8016))) (q (q (w 0xec61d887ce8017 0x11d2222c5750889 0x12cc3e744758aea 0x36e06d87ce8967) (w 0x1f3a017c02f0f9d 0x4643e740b38166 0x14e629c87aa8233 0x10222bac7fd1501)) (q (w 0x324147458f88fe 0xc5450483968193 0x22a2c8c47f0f72 0x24e40c5890b0aee) (w 0xe8424f83970f32 0xfec60383bf0bd6 0x8c3e680050f96 0x5fa2bbc7d30f7e)))) (q (q (q (w 0x21343cc8113077a 0x8c1b988670d62 0x44e3b387d30f7e 0x21241b143bd826a) (w 0x228a2cbc2850b2b 0x162a2d2c0090602 0x1084077881d115e 0x16940b28b2900ee)) (q (w 0x15143df8023077a 0x3ea1dec47f0fa6 0x1ac41b988810046 0x1efc3e58c0707e6) (w 0x5842a1810b01de 0x11fc59486d70752 0x2e3401187b681f7 0x6404980ec82c3))) (q (q (w 0x50421184090bc2 0x52c5398c7a8127 0xf0c20e83830813 0xb140e0805d0a66) (w 0xd8429f80e5000a 0x11b404985430006 0x2ca408580d10842 0x17629f83a508fe)) (q (w 0x108c55583a70bc1 0x108400282c90282 0x17423f8b290216 0xb2420d843080bb) (w 0x85c41285de8127 0x7b20e0c5450a7e 0x34404981c1057e 0x11fc594807701f6)))))) (q (q (q (q (q (w 0x24c15e81ce8127 0x1744c284230282 0x39423f84211652 0x24e2c587be80bb) (w 0x7063df80230fa5 0xb24049c8af0126 0x42c21080ef0a86 0x1eaa15ec47f1652)) (q (w 0xa3c1a4c8810692 0x3ec068805d057a 0x1504643816080bb 0x7b403881f70426) (w 0xa3c1c487ab057e 0x4dc07d8b290216 0x1dc068805d0276 0x2ba40a542bd88fe))) (q (q (w 0x7b40388213104a 0x151429f8b29057e 0x17415e807701f6 0x176510847f01a2) (w 0x138a038c2e90f55 0x52c3ed8bbb05fa 0x21e45818543058a 0x26440d040fb8356)) (q (w 0x17423f82c901f6 0xaf60e083328427 0xafe3c388f90625 0xba63c280230f25) (w 0x21f405681c1057d 0x2bc1198181005e 0x11fc16189b90916 0xb24109802100ba)))) (q (q (q (w 0x6066038514805f 0xafe1cb890b0f96 0x2cbc212842f00c5 0xafa199c2130042) (w 0x38410983330382 0xef215fc02f0592 0xccc45787670aee 0x84c09a802f057e)) (q (w 0x1452017c2c901c2 0x1f2c6038577077a 0x22bc1cb890b0ece 0x4d419982130382) (w 0x70215fc0e10592 0xd6441043338592 0x123c17c813d14a2 0x26e41dd833310c6))) (q (q (w 0xcce15f802f08fe 0x241ac847105f5 0xd6602e82f9027a 0x9941b0c3470e31) (w 0x21cc0f68b930b32 0xc042998409008a 0xb0c1d2805d058a 0xd6445787d30036)) (q (w 0x4d41dd848b0386 0x11fc15f89b90666 0x84c070802f0276 0x174254402f8592) (w 0xbe01780458206 0x161a070c05d0011 0x24ac25c41c38532 0x46c13580aa8427))))) (q (q (q (q (w 0x101c05080eb07ca 0x2ae14d884a8143 0x18240f48b471489 0x384065847f025e) (w 0x282070c05d008a 0x17e41d840a18496 0xbec08e85bf12d6 0x1d4017805d027a)) (q (w 0x6a41608733085e 0x1eaa075c04501c2 0x5840fb811b85e6 0x1cd4015878c83d3) (w 0xd8c42482850f06 0x2eb40f481ed029a 0xbc0b0896b0266 0x3ac43e80ad00ea))) (q (q (w 0x1ccc0d482c10466 0x11fc02e804501c2 0x1bc433e81e08057 0x1eac43f858680bb) (w 0x182407284a70712 0x21f421780c5005e 0x384015873308fe 0x12b415b402b808a)) (q (w 0x1b62022c0f908ae 0x150c0018075035a 0x3ae2ca878e81c3 0x3e623f8b290b8d) (w 0x20420f0c5950505 0x58c0d6c1ad0332 0x1d429f800307d2 0xe5c2418c2283d3)))) (q (q (q (w 0x158424583348497 0xade55c8c6484d7 0x1e0a15fc14718c1 0x1c0461d42fb993a) (w 0x1eb417d87ae8667 0x16742cc835485f7 0x2b5c3528362866b 0x151410c836686b3)) (q (w 0x8cc2ce436782b6 0xe9640983968707 0x5ca1d3c3b306e9 0x22b413043b190da) (w 0x1fe03f82010cf6 0x2d3c04e8097091d 0x16641c14037806e 0x27629e89d2812f))) (q (q (w 0xe0e1d683d90899 0x44a1d6c1c104a1 0xb5423e81350586 0x248426b814a877b) (w 0x2c9a1f2cc790bbe 0x11d43cc84810df6 0x135c206878714ee 0x2ccc01087b9132e)) (q (w 0x181c1de83e50b32 0x11fc164847d0272 0x1a94222878687cb 0x841f4c7b906c6) (w 0x4e423f8bbd08fa 0xf9616483e50bfe 0x11f4203c5ff07d1 0x102609c847f0042))))))) (q (q (q (q (q (q (w 0x25240cc82350609 0x4ac23f86070f86 0x11f420483e90252 0x4e409a847f0042) (w 0x11dc14484068813 0x8423f847d0812 0xeb2203c3e50272 0x62c0e381a3173a)) (q (w 0xef40a5886f03e2 0x101c2068bbd132e 0x4ac09c847f0c0e 0x44a203c47d07ca) (w 0xba2204c47d193e 0x11dc20442e985e2 0xbc61f28135077a 0xba41788bbd07d1))) (q (q (w 0x4e41f284070eea 0xbc623f802108fa 0x7bc52781a30331 0x15aa0d1c60703e6) (w 0x68c0a543bd826e 0xecc1d087ca8347 0xa940a543e58f7e 0x133c4e9819915d2)) (q (w 0x11fc3038c7d14fa 0x46a203c2050f9a 0x1eac09b873f041e 0x81418182f11102) (w 0x6641914407880e 0x41c21742a5854a 0x1e2c05587e28647 0xecc1d087e50f5e)))) (q (q (q (w 0x1ee409888af0f7e 0xbc423e816108fe 0xb2c20382050606 0x67c095883e8157) (w 0xa9405584098296 0x2072055c47f040a 0x4b4081800902ca 0x39c0d5814b1606)) (q (w 0x11f430382a50156 0x814181832308fe 0x59440e81988157 0x59630380770b6e) (w 0xa96102812b1039 0xa940ad85830295 0x6ac00481031606 0x22ba152c2050c0e))) (q (q (w 0x1a8c1f2814b0596 0x2f409581311222 0x664182815b0012 0x101c0558165054a) (w 0x11fc3dc847d0c0e 0x1d6410283030646 0x1e6420187668157 0x36405586b30316)) (q (w 0x311c16940bd8262 0x1eac3cc8787071a 0x4c405e81f103ee 0xbc423e86070256) (w 0x36410283030156 0x3662cc8374817b 0x1e1a0b2c1ad0011 0x6b61c6879909c2))))) (q (q (q (q (w 0xa96214837b0619 0xfe20d6c1ad0f31 0xdee3dc8bbd099e 0xd1c37483711501) (w 0x58c40a81a287cb 0x1f3439f83e516a6 0xdac5de899714fa 0x1f44155850a8347)) (q (w 0x101e1b587590e7e 0x1cfc05680670209 0x7443bd83570a3a 0x106c53e84068837) (w 0x202c0d1836b169a 0xbc405e847d08fe 0x4ac09485ba8347 0x1efa094c6071056))) (q (q (w 0xf943e6440786b2 0x1eac39f83e906f6 0xbc405e847d0252 0x142a094c47f0346) (w 0x1d643c3873f0532 0x68c09487750f56 0xfa2094c2f1017a 0x4a4206878700e2)) (q (w 0x11f423f82f1017a 0x211c4b782a48347 0x2d4c20d42a5945e 0xdac1528b8f0eea) (w 0x4a4206842d0346 0xbc405e847f08fa 0xd6405681048253 0x1cfc1f4806706ae)))) (q (q (q (w 0xfac1bd87bf0f56 0x11f423f81d1045a 0x4a40fb82f1017a 0x1cfc1f287aa820b) (w 0x10345de8a7d0f9a 0x68e05e847f05e2 0x58c352846b01bd 0xfa41b184bb0a82)) (q (w 0x3d43df87ab0eb2 0x11f41cf83eb0f9a 0x7dc17880bd08fe 0x68c08287750252) (w 0x11fc0f4835a81eb 0x11f423f83e902c6 0x1dd407a81a3017a 0x6ec0bd40f5820a))) (q (q (w 0x1e1c17880f516a6 0x1c617880f500e2 0x11f44158c8902c1 0x3d6038836705e2) (w 0x41603882cb1829 0x41423e81330359 0xfd43e9410580e2 0xbc40fb81050f56)) (q (w 0xb2c128410581ea 0x6b4641880f0296 0x181c0f8818b08fa 0x3ac3cc412980e6) (w 0x7cc0a687870712 0x1c407a810500e6 0x3ae1788607017a 0x6644cf84bb00b5)))))) (q (q (q (q (q (w 0x87c3d080eb101e 0x7cc0a681330252 0x2f430380f5020a 0xd9c039847f0f72) (w 0xc74219405b80e2 0x1f32075c313063e 0x1e1c1ab867d1392 0x1dd405e87590f56)) (q (w 0x3d6178805b0ede 0x1efc3dc83f906b1 0x133c3b787b9016e 0xecc11f80d8820b) (w 0x2ac3ab875103ce 0x1ee405e847d020a 0xbc402d876f08fe 0x101a055c78701ea))) (q (q (w 0x3663c380b7177a 0xe243a986130ec1 0xbc402d876f0156 0x1dbc05580d9017a) (w 0x11f423f87b900b6 0x1f3202dc0bd05e2 0xaac3e840ab863a 0x88c3d040d98b0e)) (q (w 0x19f430a87cc81eb 0x1c406c80f506ae 0x16c1b5847f017a 0x4a642f8502820b) (w 0x5ee206826d0bc1 0x5ec27580ad17e5 0x3a435484b50296 0xbc41b580d9020a)))) (q (q (q (w 0x68e23f805b08fa 0x13ac0568a8b0c85 0x57c094417b82f6 0x1aa40d1817b0296) (w 0x11fc06c810501d2 0xbc402d836b08fa 0x167c001816481b3 0x58c0fa847f0192)) (q (w 0x1c4039860700b6 0x1dd406c875880b7 0x16c5a9805b017a 0x1514304805b85e2) (w 0xaea05ec77500e3 0x4e406b40c98536 0xd8449640d990fa 0x416119848c81d3))) (q (q (w 0xe12094c40d0051 0x143c13040d581aa 0x5ee18c80f282cb 0x13441ab80a71669) (w 0x14f40228386814f 0xd5c4308c6c8347 0x8a43ba873f032a 0xe43e581f7043a)) (q (w 0xc3c21c41ad8f32 0x97c05b829f0902 0x1ee43ac8bbd1626 0x26c451082050f7e) (w 0x1f4c1be87d10c12 0x1e1c231853d0346 0xe43ba81950042 0x68c1e488d28347))))) (q (q (q (q (w 0x1adc35487750f96 0x21841a3871901e6 0xdcc48c83570c52 0x1efa0d1c05f0072) (w 0x1c643148059008a 0x3cc1a383570d6e 0x24aa022c7d30072 0xbbc428804b0412)) (q (w 0x2843dc41bb836e 0xa0c13f80b70466 0x164a050c039076e 0xdf45e688c1099e) (w 0xd5c42480a111f2 0x48c095800906c6 0x5343f08075024e 0x1e1c01c81ef03e2))) (q (q (w 0x4e43ac853f0042 0x2863cc81ad0346 0xdf45e6832f02d9 0x23e40f041278042) (w 0x12c104814d024e 0x6dc00182ef10a2 0x843c380390142 0x68c09c87590a7e)) (q (w 0x112050c1ad0f32 0x4d43b380a105b2 0x1163cc87cb0346 0x7941418bbf0411) (w 0x1e1c3cc8039029a 0x270c09c87590042 0x1e6401c83631092 0x13bc3e940a182ce)))) (q (q (q (w 0x166444e87d1089e 0xe4119823f08be 0x3962a287c901ca 0x245a483c1180d) (w 0x21ec0308077064e 0x1ee405681278412 0x7b20b3c787016e 0xc4c0a681670246)) (q (w 0x15140e280e504fe 0x1d6409d80a10c0e 0x1c3407986990272 0x843c383631092) (w 0xe43e580450f9a 0xc9415c40a18f32 0x1ee409380ef0246 0xc4c0a680ad016e))) (q (q (w 0x181c2a280e504fe 0x212438680f30d32 0x1e1c1ab862906c6 0xbe43dc40e58072) (w 0xc9c05b834b180e 0x18409182830f1e 0x6ec0f781f1029a 0x1a6442480a101ca)) (q (w 0x4ec3ac80f306c6 0x1e1c3cc80390272 0x1f2c02287cd0042 0x11f4578812e8143) (w 0x1efc08580e58086 0x87411a803d1146 0xf609c8135008a 0x228c0c580e50759))))))))) (q (q (q (q (q (q (q (q (w 0x42c1d640e583e2 0xc040f880e50316 0x7ca072c7d3007a 0x19a2072c0e50602) (w 0x1e64050803903ee 0xf43e680e5024f 0x1f4c09d873f0f96 0x1cfc09387ca807b)) (q (w 0x12ec0c440e58276 0x67c456814b07be 0x7b435382c3002a 0x264578837f0012) (w 0x42c021812f0752 0x1ee418a80d90f96 0x563e48021005e 0x543df81c10ab5))) (q (q (w 0xbc3dc80b70602 0x1f341cf87c901ca 0xf4303853f0a8a 0x4ec01087870f96) (w 0xf63e981390eb2 0x301c0a6852f07b9 0xc9c141830f0696 0x212425d87c90ee6)) (q (w 0xd8c2d1815d0d32 0x26639f87cb01e6 0x1c43e487ed1261 0x10c03182490316) (w 0x1ee405b80990382 0xe7c1fd80e5005e 0x843c387cb0f9a 0x4ec39f81390eb2)))) (q (q (q (w 0x4ac09180610fa6 0xf403a80770012 0xf601e812b175a 0x28410b82111565) (w 0x186a01ec03d0592 0xeac0a187c900ca 0x52c02080f10322 0xa5416a84e10566)) (q (w 0x231c3ac873f053a 0xb6409c813b11f2 0x1a6401e81350ece 0x1f341ab862901e6) (w 0x66401c87cb008a 0x1e640108787047e 0x315c25940638592 0x8416a814b001a))) (q (q (w 0xb2416c88f900c6 0x3601e80210f0e 0xe7c2778a6f0b45 0x1e6402280390f9a) (w 0x343e982890f96 0x843c388f90276 0xea41af4039807a 0x42c23e88d70646)) (q (w 0x1f2c0e0827304f2 0xc8c1af40638f0e 0xecc3df810b08fa 0xc54031817b0752) (w 0x1ee405b84770f92 0xf447c82e3005e 0x51c0068145026a 0x1d6401087870072))))) (q (q (q (q (w 0x70407440638272 0x2f344d887cd115e 0x168a032c7d30f96 0x22038c02d06e2) (w 0x541af80770492 0x1f2403881c10216 0x151406c87cd073e 0x18c03286070a7e)) (q (w 0xb8c01787b9016e 0xe40a38145042e 0x4e409d88f90eb2 0x843c387cb026a) (w 0x3600687d3007a 0x304a00ac3fb09e5 0x3a42c382f307b2 0x135c23d402f89de))) (q (q (w 0x280c42f40399912 0x22f407e8bda807b 0x38402c8b4080c7 0x1c610d81f280cb) (w 0x29ca04cc3e3079d 0x6c0fd84b10c92 0x2c5c27f8c908143 0x36623f855d12fa)) (q (w 0x1c2028c47100a1 0x1e9a038c54502b6 0x1bc09740e587ce 0x2444581814a80df) (w 0x3c62a181ab117e 0x46a07ec0c31951 0x7dc10b80fd02c2 0x22c00440fd840a)))) (q (q (q (w 0x6ac03b812d0247 0x1eac480873e824f 0x4dc63b811b8236 0x4e40a2860702c2) (w 0x55c65340fd81fa 0x3f4013847a825b 0x9e102812d0c0e 0x55c145824f0f89)) (q (w 0x3f60a281470c0e 0x181c0af8447096d 0x181c105412d89ae 0x8402b87b88287) (w 0x50c0e88bd9068a 0x15a0adc47f004e 0x56c4cb81d10042 0x15e23f81430f72))) (q (q (w 0x1dd42fe84fd03dd 0x131c27b80db18f2 0x8430381fb09ea 0x9c65e847f0286) (w 0x4ac45f40db80ae 0x15e02b877501b6 0x1f343f383fb04b1 0x4ec1cf83470dd2)) (q (w 0x1dd417480570286 0x36e02b800d0042 0x7ec5ec8c790a69 0x50c02b80db0962) (w 0x11ea02bc02708fe 0x9c06dc4f511ce 0x11fc4df414388fe 0x161c075878282b7)))))) (q (q (q (q (q (w 0x1eb460e878281d7 0x1d7c14c8ab082bb 0xd8c363815d0112 0x5140a387b901d6) (w 0x1f5a075cb4d0976 0x1ee4056807f005a 0x2d34075828f0f56 0x13dc25d81ef0eea)) (q (w 0x143c27e823308f6 0x181c1ed895103b6 0x56c240840d00ae 0x50c52c83450a46) (w 0x12c423f802717b2 0x10ac1a1847a80ff 0x9c23f84b100fe 0x26623f809880ff))) (q (q (w 0x2dc0b0802d0f91 0xc743ba40eb8eb2 0x20dc19c87cd0736 0x14dc140842b067a) (w 0x3ac26b83450bbe 0x181c3ac87ab0532 0x1e1c5ec840d028a 0x9c03f805702c2)) (q (w 0x1f4a075c47f0f72 0x1324245414380fe 0x56e2ae824f09a6 0x56a096c47f0259) (w 0x46a0adc3af08fe 0x14e43ba80fd0432 0x8c0a28607022e 0x4b40ad8c03033a)))) (q (q (q (w 0x50c23f802717b2 0x1efc02b807f01d6 0x8c658865e8047 0x1fc07586070bbe) (w 0x8e0758cb3028a 0x11bc0d985390ee9 0x2a242f282db030a 0x8c03f8057028a)) (q (w 0x1e1c0e187aa8047 0x1fc01181610eb2 0x1b92011c02700ae 0x9e0df820103fa) (w 0x181c46280950295 0x1a430b40578d76 0xca4110406980d6 0x48a03fc4c3092e))) (q (q (w 0x6ac14481590092 0x13c56940499146 0x2f417e8065078e 0xb2429f81d10042) (w 0x13c024800c809f 0xa242ff821d0a7e 0x12601088d10bfe 0x684148807701f5)) (q (w 0x2344024800d0592 0x14aa024c5ff0042 0x141424583431576 0x110423d84b1038a) (w 0x13e30381fb05d6 0x1dd2032c4fb1735 0x17fc5a6824f16d6 0x1245a680bd0092))))) (q (q (q (q (w 0x3ae0248b52812b 0x2d4a07dc02b0ee9 0xae2ff80490056 0x17fc075824d11b1) (w 0x206c08bc9e301fb 0x3f414380eb0bfe 0x3f406785ff10f2 0x2a0436185a08247)) (q (w 0x12f410687310eba 0x4b63e480490f56 0x12f4155805d1501 0x4b43dd87550e76) (w 0x1f440fb8c150f9a 0x1d433981ed0b82 0xa2c12281170352 0x1eac091885f08de))) (q (q (w 0x3ac01580950bfe 0x12407e80c3015a 0xac02488808057 0x294051814a8057) (w 0x8c26381710232 0x7240d8404988fa 0x12423e80230296 0x71c2b7405d87a6)) (q (w 0x1d63038215107e 0x17840c581fb04a1 0x1d41cf8c150b26 0x11f401186070296) (w 0x1841e9802b0726 0x1f2418a855b0722 0xe5c42187cb06a2 0x1d6015847f0f72)))) (q (q (q (w 0x1f3454089dd03e9 0x17744d184bb0946 0x29f41fd40958c0e 0x2c4c0c5809503f6) (w 0x1f2c1a8848109e6 0x1cc60a8854812b 0x62c2c482070e7e 0xbb41d687cd07f6)) (q (w 0xf4c0a580950166 0xe5c48c88ad00ea 0x181c011805d06e6 0xac23f87ab08fa) (w 0x8ec09b839e80bb 0xc140a6828307e2 0x1d6015847f177a 0x894119859901c5))) (q (q (w 0x267c0a684bb04fe 0x181c039821f161e 0xac424870d08fe 0xe4403d81a4812b) (w 0xe5c42183510476 0x29601583570cfa 0x29418783f10425 0x181c03a80950e7e)) (q (w 0xd8c42487cb0fa2 0xac40cd40758056 0xc4c1f9808d0082 0x1ac418b83f107de) (w 0x132a046c02b06e6 0x1f344dd825d0a96 0x7c44168703182a 0xd94030873f0d1a))))))) (q (q (q (q (q (q (w 0x23411d8391014a 0x13cc589818b037a 0xd443e881d10c0e 0x1c341b989190f96) (w 0xac1cb884306c6 0x7dc30887cc811b 0x62c27681f1105a 0x15442a040958c0e)) (q (w 0xdb433f869d073a 0x18439f8095093e 0xc542ad8391014a 0x23424080750f92) (w 0xe5c1a888ad1086 0x1f4420784130f96 0xe944c940758056 0x23601587c90fa2))) (q (q (w 0x25623f81371779 0x2ce20181310ecd 0x38e23f8799177a 0x7dc41a86850fa5) (w 0x16241bb81f10f9a 0x38c456867d0316 0x1cfc303839706ae 0x11f402b8799012a)) (q (w 0x11fc3dc878700ea 0x38a075c50f0056 0x4ac07585070316 0x1d423e860700ae) (w 0x38e23f87b90f0e 0x62c0d580b30f31 0x1f32059c47f177a 0xd74183808d09ca)))) (q (q (q (w 0x23623e860717d6 0x181c04680b30a11 0x98a046c7c9062a 0x219c36384970b9a) (w 0x2ce015837306c6 0x14843e6820f05c1 0x23428780b30fa6 0x5c407087c9062a)) (q (w 0x25439f80e30902 0x1743e8886d00ea 0x1ee43c387ab081a 0x11cc340405d88fe) (w 0x127415683f30076 0xecc209840f069a 0x244356403b8056 0xd3420c839107e6))) (q (q (w 0x9ec0eb854080eb 0xcc4196849b071e 0x210c1b186c70c0e 0x1f2418a817b072e) (w 0x1e62046c02b0766 0x3bc3e5823315ea 0xabc1d083a716fa 0x23403a83d507ae)) (q (w 0x2dc05c80bb0076 0x1ac4467884302f6 0x1f241b98397062a 0x1eac02e83b300b6) (w 0xac23f87b90f0e 0x1e0425d85e48077 0x1eac14c87c9062a 0x1ee43c38759016e))))) (q (q (q (q (w 0x133c055405d88fe 0x1d6414c805d0bca 0x1dd420687870f56 0x11fc01d8205177a) (w 0xee23e87bf0056 0x93c48280ef0875 0x23601580f280bb 0xd1a048c02b06ad)) (q (w 0x7dc22e40958056 0x62c13b8023034a 0x137c24684e10cea 0x10ba055c02b068e) (w 0x2ce3038b4111ea 0x90a032c06502a5 0x18a416982bb02ea 0xc4a071c02b0cfa))) (q (q (w 0x9f41bf40eb8056 0x70a079c02b087e 0xac15740fd8056 0x48e01581de822f) (w 0xa0a095c02b03b9 0xac13f412d8056 0x51601582848287 0xd8a0a9c02b06a9)) (q (w 0xac1b941598056 0x576015839682b7 0xf820b0c02b0741 0xac57c41678056) (w 0x5d6015843e82db 0x18da0c2c02b0899 0xac31c41898056 0x66e015849c8323)))) (q (q (q (w 0x18520cec02b05e5 0xac2a041a18056 0x5ce01581728347 0x139a016c02b0059) (w 0xac39341a58056 0x6b601582548353 0x161a0d8c02b06e9 0xac22441b38056)) (q (w 0x636015818c836f 0x13020ddc02b0b15 0xac02a41bd8056 0x6fe015855e80ab) (w 0x8ea01fc02b007d 0xac05341c18056 0x32601580c8814f 0x5ea0e1c02b0b21))) (q (q (w 0xac074417b8056 0x71e015824a81d3 0x234a0ebc02b0669 0xac2cb41db8056) (w 0x77e015838283bb 0x392017c02b005d 0xac1d840e58056 0xae015811a83c3)) (q (w 0x3aa08dc0950ce9 0x109204bc153012e 0x16c02441538042 0x79629e82ec8093) (w 0x1ee2073c53f01cd 0xbdc3f141e7888a 0x1f943c587af0f3a 0x7b609e844a83d3)))))) (q (q (q (q (q (w 0x7be0ff80670255 0xf4c19b8a1b1619 0xacc02082b483e3 0x71e01f81c68083) (w 0x7ce18a84a10119 0x30820fac98f0f19 0x14a405142098c0e 0x2be5b380ae8147)) (q (w 0x4b20eec46303b9 0x144c048420b815a 0x6b2106c7cb0f32 0x15f4205420f88c6) (w 0x1fc2108c47f0b1e 0x166c131408f811e 0x27e060809e8427 0xc6a060c2990259))) (q (q (w 0x7ac2f242158a4e 0x3c008817483d7 0x460cf8774801f 0x1f2418a80df0365) (w 0x843d5875900b6 0x1ee404686a90f7e 0x1f2206fc47d08fe 0x11fc3dc831500b6)) (q (w 0x2dc3df83b302f6 0x1ee43ac80df0f0e 0x12c206fc47d08fe 0x11fc5de80df081a) (w 0x187c22a8688842f 0x1c6415382a10016 0x85c3e980950366 0xf4c3d5814b0372)))) (q (q (q (w 0x104420a840d0042 0x8c3df87590f72 0x2e23f8bbd01be 0x12c43e982df00bd) (w 0x10343cc800b0076 0x11fc5de80df0f7e 0x85e20683d280bf 0x85c0a582c50075)) (q (w 0x2ef4011805f0016 0x2e23e847f01be 0xb5a02fc4811249 0x54463981450466) (w 0x8660b387c8842f 0x8763e882ab0365 0xf3a10fc0210f56 0x11fc0b884650612))) (q (q (w 0x26c04b422188fa 0x25e14f80b7011a 0x37c00587d10f0e 0x26e23f821f0f72) (w 0x1d62078c0f10ee9 0x286c5d2409b8136 0x11fc1e9833717b2 0xcfc5eb421f8136)) (q (w 0x11fc0e580f514fa 0x11fc0f840f58136 0x7c610c87be8397 0x11a424087770ee9) (w 0xe0442980ea8433 0x1eac3c380b70532 0x2fc410f808d0d52 0x2c06f83eb0136))))) (q (q (q (q (w 0x31e417540eb8f7e 0x87e04d847f03f6 0xc2c25d81651379 0x11fc30383cf0442) (w 0x69c06c416582e2 0x1664131850f0202 0x19ec43388ad02ca 0x1f3410081a10cee)) (q (w 0x15743bb81e50eea 0x1f4c23f860702e2 0x1b5410c851881b3 0x4063cc81a10cea) (w 0x40428c84810ab9 0x24643e580f50f9a 0x87c3e9815b01b2 0x8c0a5847f06d6))) (q (q (w 0x3f43c340d98136 0x3ac06c87ab01eb 0x36623e87bf01be 0x3ae23f804f0135) (w 0x31741f68b5f01c5 0x22ba07ec0910cfa 0x1e6402ec05d059a 0x9c4073877501fa)) (q (w 0x1efc3e9815b0372 0x317403d873e81cf 0x23fc3cc89ef03e6 0x1f2c2ae8581180e) (w 0x52c30380e70916 0x210c18a80230396 0x1f243df87d302ba 0xaa03dc47f0f72)))) (q (q (q (w 0x52c075817f0266 0x17404d80230396 0x2d401483a900f6 0x56401686a50162) (w 0x1f2407587d302b6 0x52c3dc87bf0f56 0x2c23f80230396 0x11f406c80df0136)) (q (w 0x1e1c05b802c8057 0x36402ec00b0f92 0xae23f802b0f72 0x1ee09a84890225) (w 0x1d9c16f82c50f31 0x1f4c03d814b026a 0x2dc1c083a9156a 0x56435287bf0f0e))) (q (q (w 0x26c005805b0046 0x11fc01580210f72 0x1743dc400b88fa 0x2c23f802b0042) (w 0xae1d187748017 0x18ba005c00b0eb1 0x31743e9405d8a06 0x8240fb87ab0f32)) (q (w 0x2fe40a582470012 0xff430380650186 0x814063805b05fa 0x7c203dc47d0016) (w 0x1ee402d809b8076 0x1ee23e807b08fe 0x1c42058c40d03e1 0x2c10280b30186)))))))) (q (q (q (q (q (q (w 0x8141fe807b08fa 0x1ee02d82fd0016 0x30c5fc82310411 0x52c12380090016) (w 0x31c00580c317f2 0x81402d82fd0146 0x16c03d809b0016 0x1ee23e847f0f72)) (q (w 0xc540ba814d1801 0x1ec02d87cb0f92 0x1efa03dc47f0f72 0x1ee423e803b02ce) (w 0x16c3e4847f00f6 0x25433a806280b7 0x16a031c15b109a 0xa2a02dc00b0272))) (q (q (w 0x1ee02d8163027e 0x2204dc05b0ac1 0x2fe44bf8183017e 0xbc3e540a38016) (w 0x2a059c7cd0fa6 0x173c1a440b58262 0x78205fc00b040a 0x31e048867d0bae)) (q (w 0x23ac0a580a303c1 0x24416f867d0fa6 0x16c3df87990ece 0x31c05f800b040a) (w 0x1f32051c00b0262 0x1b1c3e487d1187a 0x1b240e140d982b2 0x1f341c684bd091a)))) (q (q (q (w 0x30c3e487990fa2 0x37e05f80a30016 0x1f243e881890f99 0x36424081150b32) (w 0x1ee402d80df0076 0x31c051847f017e 0x2fe09b800a8147 0x28e00581310145)) (q (w 0x28a063c3a902c1 0x18c2051c00b0272 0x177c04c84a3077a 0xf4c5f881190136) (w 0x81402d86070292 0x6ea04cc0a30016 0xbac16e8453071a 0x1e643df804900b6))) (q (q (w 0x2c10280a30606 0x36405a811281b3 0x28c01180990296 0x318c2bd409980b6) (w 0x7ec227897b0916 0xb7c24687d30466 0x1efc02d8767071a 0x1ee404686b70f32)) (q (w 0x2d6051809908fe 0x11fc0e5804f0295 0x2d2027c05b0046 0x44a05ac00b0262) (w 0x28c005804f0262 0xe7c1c5404f8132 0xa40558437026e 0x13c01d8787005a))))) (q (q (q (q (w 0x23434c86a9016a 0x1efc3e48799062a 0x1ee400580990f56 0x2c09c80a308fe) (w 0x2c1028409009f 0x131403b8c188133 0x264038821b1132 0x24081808a80e3)) (q (w 0x16c0a5819f040e 0x28aa045c6070fb6 0x1c204cc00b0186 0x1c6005820508fe) (w 0x28e02d80231911 0x2bd2055c05b0681 0x1aec0aa848b024a 0x21dc29840b580b6))) (q (q (w 0x16c005824f11c6 0x3640e4859281b3 0x2d43ed814b033e 0x49c45f40d98c0e) (w 0x75a06fc05b0916 0x21b445787cb018e 0x1ec16581710076 0x81402d86bb02aa)) (q (w 0x1f443df804f0016 0x13c00582050116 0x120401c80148077 0x1f2c02d86bb0136) (w 0x56027815b1232 0x22bc3e9892d0f99 0x540a580a318fa 0x1f2c60380950e32)))) (q (q (q (w 0x81401d83690092 0x1f3200ac04f0016 0x1f4439f878705ea 0x8c1b3809900e2) (w 0x81402d8015028e 0x2c09887ab0016 0x81402780d9002b 0x2943e540398016)) (q (w 0x37c436873f00ae 0x16c01180ab017e 0x1f2418a87bf0f56 0x2d43ed847f0f72) (w 0x2c102804f002a 0x2c09c80390c0e 0x7e4071400b88fa 0x31740ca8091002b))) (q (q (w 0x121c00086c08047 0xe615585548003 0x248a01dc00b13b1 0x2c4c840498016) (w 0x15e005899a809f 0x1822024c0490ee9 0x1743ba405b8016 0x1c60058bac80bb)) (q (w 0x1ee168829b011d 0x1efa032c53b00c9 0x301c35c408b8376 0x322047c7cb0f7e) (w 0x286c28840998236 0x26e00580d51692 0x20e202cc0590ee9 0x331a02fc06500be)))))) (q (q (q (q (w 0x2dfc12d40658016 0x27453e40a3830e 0x29600589b8813b 0x12c2055c4bb1281) (w 0xa3a05ac21514e6 0xb1c2a7815707fe 0x2943ba40bf8962 0xc2420f851e814b)) (q (w 0xee44da40c7860e 0xf142b440d98016 0x37e005813d03f6 0x4f40fd83c50ac9) (w 0x18c3f240e38016 0x39e006877480c7 0x12ba075c281136d 0xfc33840fd8472))) (q (q (w 0x4061078774807f 0x5ea01fc03f174d 0x6dc00080bb042e 0x54418a8c730326) (w 0x1b1c048866509d2 0x19c106400182b2 0x44e3ba84590e7e 0x844cd89230201)) (q (w 0x2c04888610276 0x315c2a741018f9a 0x4ec0894115889e 0x692006c101001a) (w 0x22ec2c283a9162a 0x20ca089c00b02b2 0x2c22841198016 0x496005812e8237)))) (q (q (q (w 0x24ca093c00b0dad 0x2c591412f8016 0x5560058b88827f 0x2f4a0abc00b1789) (w 0x2c28041658016 0x43e005810e82e3 0x4420bfc00b0a21 0x2c1e541118016)) (q (w 0x33600580cc8307 0xd4a086c00b0219 0x2c1ca41878016 0x14600580508313) (w 0x7b2037c00b00dd 0x13c022400b8016 0x150c3ba400d801a 0x67e0d58774808b))) (q (q (w 0x6d203bc0770ee9 0x58c3ba41a183a2 0x1ce039877482c7 0x1dd20b5c1d102d5) (w 0x7444a141a58ce6 0x6ae0e883f6834f 0x10d20dac42f0ee9 0x2d043ba41b983a2)) (q (w 0x70e22f87748377 0x1dd20e4c8fd0ee9 0x74455641cb8b3e 0x786117877483af) (w 0x26320f2cbe30ee9 0x7443a341ed83a2 0x7ce0e8849883e3 0x102c1d109e1))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,71028598223926864126599215),(5,990912328974418034),(6,1581242),(7,517972787932028935),(8,102815948431406),(10,1072090530805340806644479942698),(11,109962371203209),(13,121510666362994),(16,1581239),(17,37783138202526865703747631),(19,37480722140570882396266543),(20,1540287703315832914),(21,1121528812326428718),(22,56630755123222),(23,4612226513062419324993),(24,777502515631768498475098300442),(25,1121499123834839191),(27,8338914727845095194738),(28,1441218405574598681),(29,1974503),(30,1121499123834781831),(31,4036922185888840249218562394648995687376961574),(32,172627285393419),(33,1053962723422060682),(34,16040943662),(36,1925166),(39,1974507),(40,76170960698353014797861020),(42,70730646931578211273465906),(43,1925351),(44,16175030318),(45,238),(46,614090803558139171936909811758),(47,886441541578812011424235970630),(49,623992506203507668607664840750),(50,1035946125889560726),(52,213858165866511),(55,84672462856327),(56,1974447),(57,9731956782),(58,3858483556528270033699254185809302377705127942),(59,9597673518),(60,75264155635162102235725938),(61,41875712499088503712552542970529128503),(62,118210050842771),(63,113652235457531251960594505),(67,9335137998015013798062),(68,7583834159),(69,128657490935834),(70,428),(71,12766200861174300074010),(72,432),(73,1135035763588825114),(74,413),(75,4464625524579582271513),(76,8120705079),(77,69521278376631851853987955),(78,1121528813870399702),(79,1035946122064060530),(80,9335174030110031011954),(81,7708172375834577246715927371407386),(82,1892398),(83,8486322008206633984042),(85,136903694131305),(87,76171477306281111860953202),(88,1035947775626207319),(89,9298240005711097380929),(90,9335174026811630346354),(94,15503089710),(95,5132066192175863080629072192462962),(96,11437274089914821189654),(99,9187519000632232583282),(100,175929981149239),(102,126458267099283),(106,118209782341767),(107,963870386017198219),(108,9187514497032605311176),(109,76473745623133974548381810),(110,1080990368768991279),(111,9335174030110098120818),(112,1058472368484507787),(113,9335174024062784168050),(114,70730204191747825176412186),(115,15705055278),(116,68727060914268),(117,136903493099634),(120,1058448727105191982),(121,6936868843000473018281953585455155),(122,12214345753),(123,8634112156672665083962),(124,968370137488081042),(125,14429937710),(126,517972784979550255),(128,16108052673),(130,12012970010),(134,1053962721878720659),(135,8080637777418975797363),(136,70730241085226080816947315),(137,66194370739048437453832234),(138,76473745587089785239273586),(139,517964540790104090),(140,118211527385238),(141,120410617757850),(143,1441220604597755921),(144,1121528812863652044),(145,1360113478899384334),(146,10335993998),(147,118211594215559),(148,1540350376485249106),(149,1360113478899417102),(150,1396146674501730326),(151,120410617782426),(158,120410953375858),(159,1139531116342476954),(161,1396146674501828646),(162,1396146124410372118),(167,1071983720074961031),(169,7121285479051029528691),(170,128107534688406),(171,1049465171511795922),(172,420),(173,416),(174,424),(176,58830046847058),(177,127005875298350),(178,1135022565288525917),(179,517970588104065111),(180,71939646596776408078753966),(181,1035920284480225327),(182,1441220608355999797),(183,896339319089546933522122850346),(184,71939757254719006056226931),(185,21476409400),(186,517972787932479526),(189,47834259308566),(190,75264524664630714949877934),(191,69521278376613707965841523),(192,896344759624742164816829767787),(193,70730241085215083955568755),(194,63779392733266),(195,8080637785666051260531),(196,940943845723931660218104897634),(198,960732746783178471124440047654),(200,68727597850716),(201,463903200903553035),(204,15705333875),(205,50032745693198),(206,532528),(207,129205167022126),(208,1053936882281431087),(209,4362534960),(210,129203757473838),(211,1053958323831988271),(212,28723617905),(213,569508639874070957905364803631),(214,11142617126028152528934),(215,79169199677487),(216,63779392602162),(217,532536),(218,6899902023371278147630),(219,11437373171306787553299),(220,569508639874070957905968783407),(221,8670987648018592907310),(222,3948067150367910387726),(223,7895891077219287048217),(224,58829979648070),(225,1099009712664231982),(227,307043890308155370335036063782),(228,9799065646),(229,100615112966190),(230,72540862402183061842698299),(231,124258908258418),(233,777520040665255826518918438959),(235,9187564044321865908271),(236,9298140883638609731611),(237,11142315338119445266446),(238,8486321959278500765718),(239,517967839459205205),(240,9187577558970112589870),(241,819754100241612915),(242,127008022913070),(243,103371201321320822661120055),(244,792357796619918106011788296298),(245,1121515064672723078),(246,1035928531555909679),(247,1360122824748253201),(248,75264524642109965081051183),(249,9003065053097269018671),(250,8855274924974552252467),(253,139104933027954),(257,1693419987324829752),(258,69520097640894296629338159),(261,1396198901371297830),(262,1053944570607689742),(264,8043748798918967836787),(265,1711436585998639212),(270,16643530777),(275,120410819158130),(277,1080969475833340078),(295,102816619585650),(297,102816350888050),(299,134704335839346),(301,208915598770268),(305,208915598835820),(306,208915598835804),(309,75264524655616365983866994),(311,14429905074),(347,61479310120983582144144381721146966065),(350,1135043460170219635),(351,1139547611030405301),(355,9335174018562608398450),(371,129665780637790831972638742),(381,7261682063566002567025611843829807),(382,15436898419),(383,8670811988389457387634),(401,842273197621600371),(409,990463861641951598581708652594),(413,128108541304966),(420,16644571318),(429,12282282122),(437,1499200),(439,33853944816850376856010792),(454,119857236893723),(460,12322934006825852723217),(463,16107307089),(470,1135039063197958186),(474,124259646742642),(477,1121522765482598514),(479,4612172457219889520669),(481,1121520566459342962),(486,76473745654661923538010226),(487,9003029041347177382002),(509,138554573144173),(512,9335174021861613166706),(513,50031738830877),(514,9335174026812032729202),(523,8855473083360102506543),(526,1121520564580032626),(542,37783101309053013345042446),(545,1035946125889323158),(551,1139547610090455154),(556,131953073455153),(561,126456051392551),(563,1099002566443196530),(567,102816619479154),(572,4243233078744013266991),(573,139104932921458),(582,3959832602),(585,118761685926038),(586,91277847448039477437923375),(594,1062978719843836079),(599,58827831918639),(600,139104932790386),(607,8855473083357954695207),(612,129205167079563),(620,463901001410535438),(624,63225878470682),(625,71031291772857637833588850),(629,12618554848791562485782),(646,292760367212609574),(650,109417084915129658790273098),(651,463901001343385614),(653,1058448728984215667),(658,1121528811319795827),(668,1135039060379123759),(675,76473745587107379573063794),(679,1139547610090717298),(681,1139547610493419634),(682,175926223003704),(683,11807033199946923253807),(684,1085498914386649202),(686,8338910223695779127410),(691,569517707998417786829486104726),(694,1135044010865754227),(696,102816619348082),(698,13577920657409238900753),(700,6899902032168378056819),(710,950359589014364275),(711,118761685827734),(723,66524816007216),(775,563009333223759931),(779,213856219643910),(781,222652312666118),(785,13577366650333239574576),(788,3547451),(800,220455571390504),(805,120409074057386),(812,118209782169742),(818,3547447),(830,3547457),(833,222656742391880),(834,11806479192865622130736),(841,856725237389530740534217719834),(844,3514703),(850,3449175),(852,3514711),(859,3514715),(867,3449191),(873,7261399777570449922909246547361830),(899,15906717917),(906,17833685210871661313736710),(967,11437499272096421175334),(976,9187564043225508741272),(1014,128658296430691),(1019,76473561092630749182853276),(1022,136354877808745),(1026,3481903),(1028,76171182144862937689718954),(1032,8781690634858845749382),(1033,3481959),(1039,11142297321521979711530),(1043,1035948325248360595),(1048,11437526296992653131814),(1057,3481935),(1058,76473192009125538680750227),(1059,1121528813870252208),(1060,3449143),(1067,14698111110),(1070,16645005533),(1071,136901748514982),(1072,3547439),(1074,139103053766856),(1075,3416445),(1082,842267148361449518),(1084,12550627462),(1103,8080642294216769265798),(1106,8486493186235368398982),(1107,120960977551547),(1108,12550856851),(1110,3481969),(1111,138553096110173),(1113,1504258906229702670),(1114,8633918497494601515146),(1117,3449203),(1118,1441220604597854264),(1122,1058470169796796589),(1124,968358591810584710),(1126,32340684347767820887670790),(1130,4362559536),(1134,623997044324487282064853745838),(1146,1071985919098314891),(1148,16643465271),(1157,3481963),(1164,3416427),(1174,1711436585461702748),(1182,8634112159971199967296),(1194,1103503417626951836),(1199,968376736504045703),(1207,14295900304),(1227,136904701575337),(1241,16175161563),(1250,1121528814205984976),(1265,12282159242),(1269,1053937981860438159),(1291,12282093703),(1311,120960977551514),(1313,15973703895),(1315,198465338834984),(1329,1666466566462398514),(1336,132505379938449),(1337,136903762043084),(1340,136903761952921),(1341,136905372664009),(1348,136905372663977),(1367,1139547611365736648),(1401,648596970684858415),(1402,1058448728716075162),(1406,1747432393037717551),(1408,1819489987075645487),(1409,102816485294234),(1414,981904030141407378),(1439,6899906535768877908119),(1459,16175194339),(1474,1121528812796190873),(1491,13355929156955920621615),(1496,136349643120727),(1502,136353804386393),(1507,1612345298024849446),(1517,1441220604597854256),(1539,14630608971),(1574,12282405030),(1575,120960977617050),(1582,68723839295536),(1591,76169411027718040785748122),(1596,1121530462466654360),(1604,16980074664),(1606,886437612163515885524823236655),(1612,990912328102002771),(1614,108203104088588605979025455),(1618,12282175539),(1620,100617193595030),(1637,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21a103c1d113d5 0x74446e408783a2 0x1c603887748413 0x442107c1d11169) (w 0x2bd43ba411183a2 0x85e4628774842b 0x1dd210cc1d11089 0x744086421b894a)) (q (w 0x87e0e8822a821b 0x5f20d6c1d10359 0x7442b3417d83a2 0x88e27187748443) (w 0x1dd20b4c1d102d1 0x3843ba40f981f2 0x896191877481c3 0x1dd20e8c1d108b1))) (q (q (w 0x26c3ba40bf817e 0x35606a87748137 0x8a626a8aaf0bc1 0x264115c00d0f55) (w 0x298c0ab40998fa2 0x6a0abc5e50bc2 0x8aa05ac0b501c6 0x108c0ab40e38112)) (q (w 0x6dc05d861682af 0xa643af81570f72 0x1e3c0a2818d0326 0x1f5c3cf84bf03ea) (w 0x2184138822b01c6 0x56445d80910cca 0x1e5400087ac81c7 0x2246464001801a)))) (q (q (q (w 0x120405a87b90002 0x1b1c13880e3080a 0x604c804902b2 0xea424d80ab0361) (w 0x2b42c78493061e 0x1b1c0488665028a 0x122055c42302b2 0x6000800d0a72)) (q (w 0x2d653c80eb0241 0x29cc53d80d90619 0x6027800081b3 0x199431481d30d09) (w 0x8a42f240e38cfa 0x15c000412194f2 0x235414982b68003 0x17143e687ed02e6))) (q (q (w 0x19d400687ab0132 0x56445d823f012a 0x55e3cc85e90002 0x32620d8c0ef09c1) (w 0x183c2c2834b08a6 0xfec3e987ed0a2a 0x22ec00681b10f56 0x40ad891902b2)) (q (w 0x6c60ab8799047e 0x6c43d5818100c5 0x2464006879902ae 0xcca031c00102b6) (w 0x55e46686410482 0xbec24a854d174d 0x1eb43d887af127a 0x8fc257418184e2))))) (q (q (q (q (w 0x340c087948363 0x564363809110c2 0x18c000815b1232 0x74e04487de8303) (w 0x6c40c080630002 0x18e05280630f32 0x8ac11f84af03a5 0x18e3cc800100c6)) (q (w 0x45622782670229 0x122a0c0c06304e2 0x2640008181014a 0x74e04487cc8303) (w 0x6060c081f58456 0x9c43d5807b0365 0x1ee00680010302 0x40c080630165))) (q (q (w 0x18e115807b0b8a 0x1a40ed407b80e2 0x12bc57e823d04ea 0xa4c0488861033a) (w 0x60601d80628167 0x207a0ceca470999 0x1e820edc18f03f2 0x14b44cb812114e6)) (q (w 0x14f40be81f102d2 0x37c0504121899e 0x6540a8803e8143 0x1b1c3d787ad127a) (w 0xfe0ac815b1232 0xfc04a86750aa9 0x42f4879900f6 0x10430b40df801a)))) (q (q (q (w 0x2ac3dc80bb036e 0x6c40a2875d031a 0x18a4332886102a2 0x10614c823f0122) (w 0x37c02084af0fa9 0x4006823f007e 0x1ec04c87990bd2 0x4138848b022a)) (q (w 0x66423d403f8132 0x1ec01f84cf0242 0x264031800104e2 0xa4c14b86d2807f) (w 0x1e6c0a881db0366 0x343ce879501ee 0x24443080630a92 0x18e00081590d8e))) (q (q (w 0x1063ea804101c5 0x343ca80c900c5 0x18e03d80950cea 0x6c43f2804103d1) (w 0x9c400680630f56 0xfc04880950cea 0x50a020c07b0002 0x1ac0348715031a)) (q (w 0xdc3dc81b70326 0x1994020848b04e2 0x12540fe81db02a2 0x24443087990fca) (w 0x332c3ee85170456 0xde03d8001007e 0x1f1c20181330ed1 0x12540ff874b006e)))))) (q (q (q (q (q (w 0x21843f28ccb0fba 0x1e64000803f0122 0x1f2a01bc22b00f6 0xdc45e807b0166) (w 0x1e6400080950cea 0x172000c1810456 0x7e41b740378332 0x5b410981910552)) (q (w 0xfe3e988bd17b6 0x1eaa020c1af0419 0x2c34258405d83a6 0x209c42b80f880c7) (w 0xa3c0b1817f01a6 0x26a034c0d501a6 0x7940008787104e 0x43c380d300d2))) (q (q (w 0x1d64155820280d3 0x1ff439f81371762 0xd6a035c7d10aea 0x1ac0b18037034a) (w 0x343d580010f0e 0x1ee404a87090dd2 0x179201bc7cd00d2 0xa3c056802d081a)) (q (w 0x5d424b814d0976 0x1b1c3e483150fda 0x1f2c000878702b2 0x1ee401b8049017a) (w 0x227c51f403780d2 0xda034c865027e 0x2fa01bc00d00ba 0x1ee02482bf0916)))) (q (q (q (w 0x782032c13d00c9 0x31e4163409983f6 0xafc04c80c301b6 0x49204cc04903f6) (w 0x1d6204dc10900da 0x15d439f81370072 0x57404888ad0cfa 0x343d587990fa2)) (q (w 0xbc02487ca8157 0x343d580990fa6 0x1e1c01b80ab0b8a 0x73204cc7cd0002) (w 0x301c1df87670266 0x1f4c02487cb07f6 0x1f3400d87bf00f6 0x6c06980648037))) (q (q (w 0x1eac3cc80ab0132 0x43c387cd001a 0x1eac3e68089006e 0x6e0fa80a5001a) (w 0x8440bf8025051d 0xa3a012c0d3019a 0xde2118b850442 0x6fa032c0710035)) (q (w 0xa8c013407b8b36 0x2260008786804f 0x1e643d5803f0fa1 0x19d400d8549001a) (w 0x13a404380950e32 0xfe03282fd0036 0x17a40b9802711a9 0x9e00687ab0f32))))) (q (q (q (q (w 0x1fc58083d10d05 0x166c62e82650afe 0xd3c01387d301fa 0x1f2c5d3819509f2) (w 0x1eac3e887c90fda 0x1c2433a800d0f32 0x242c40980950e32 0xfc0ac88bb02ba)) (q (w 0x9e00d803b00ca 0x81201fc2e70119 0x2a242f081ed04d2 0x1ee4058807f8036) (w 0x9600d89b3004a 0x8cc24680f70b09 0x49c07783a9051a 0x6e40d5828f0cb2))) (q (q (w 0x22ec04480d3019a 0x2f1a043c06502b2 0x2660a687c90fda 0xa3c056802d0f91) (w 0x1ee403f840d0132 0x940ae8813010e 0xec01380650112 0x5446a40258036)) (q (w 0x8ac3cc87cb032a 0x6c0008059009e 0x7ba00ac0250122 0x1f2c3cc873f032a) (w 0x6c099804f00e2 0x9e115809110c2 0x1e641c6810504dd 0xb60448015004e)))) (q (q (q (w 0x1043e9839300bd 0x194033811f1166 0x5400d81330e7e 0x204c42180950cea) (w 0x1f2418a822b02ba 0x1d62016c02d0f72 0xe3401c848d194a 0x8ac3e88799005a)) (q (w 0x5404480950cea 0xc2016c01b0076 0x8c3e5403183b2 0xe6031854e8047) (w 0x1fdc5b383b50a8d 0x3405081fb00b6 0xb4012804f04d6 0xc2006c0890036))) (q (q (w 0x18a43cc800d0046 0x401380650122 0x8ac00d8025009e 0x16340214001802a) (w 0x458182c1036a 0x561618000801b 0x200dc19f0001 0x41c00040238216)) (q (w 0x9e07f8000804b 0x2016c1030001 0x93c00040318582 0x4600880008083) (w 0x202cc2c90001 0x94c000405f858a 0x196167800080c7 0x203fc8790001))))))) (q (q (q (q (q (q (w 0x69c000408785fe 0x26620080008113 0x2055c41d0001 0x6d400040b182a6) (w 0x2f60dd80008167 0x205fc4670001 0x7cc00040c988de 0x3560878000819b)) (q (w 0x203ec07d0001 0x31bc00040db9152 0x38e107800081bf 0x207bc4c90001) (w 0x85c00040f9842a 0x3fe453800081fb 0x2081c95f0001 0x322400041058432))) (q (q (w 0x42610d8000820f 0x2085c10d0001 0x146c000410d8ab2 0x45642f8000821f) (w 0x2019c0330001 0x15e4000411f8ae2 0x4fe1118000824f 0x20a2c55d0001)) (q (w 0x192c00041539606 0x5a643a800082c7 0x207dc0fb0001 0xf4000416d844a) (w 0x5ce59f8000807b 0xd22000c0f10001 0x6c1d640f181ce 0x23d405e417d8316)))) (q (q (q (w 0x2cc05e4181808a 0x5a2059c2fd0302 0x2008c011007a 0xf6070813f00ee) (w 0x1aa03bc04901e1 0x3ec3dc86e90e12 0x1f3404a80210f56 0x612035c07700e2)) (q (w 0xecc0b384970b9a 0x5740a284831026 0xc543df848b0f96 0xaa03bc7b90f92) (w 0x474238880912de 0x424627814b0bf6 0x5c4039858d01fa 0x407c815305fa))) (q (q (w 0x3ec022801b007a 0x3ca000c02300d6 0x62c08980430752 0x8c00687ed02da) (w 0x1ee418a87cb0f0e 0x3ec04686a90f92 0xea409484b0801b 0xbc3e9401b8a9e)) (q (w 0x3403887cd0036 0x1ac2e2808d0d52 0x1f2c24587c90f72 0x3ec00080e70f56) (w 0x36059803c8003 0x6e024848b0071 0x2e419681df00e9 0x1a6435b80bb016e))))) (q (q (q (q (w 0x1fb40bd81c102c2 0xecc0b387cb011a 0xc543df87870166 0x18c0e1402b8f92) (w 0xac02d81fb0036 0x171407d87b90002 0xbc3d5401b80d6 0x1f3400680e70f96)) (q (w 0x3ec3dc802b00e2 0x6c3e9806b0b8a 0x114051400d8002 0x3bc01388af0116) (w 0x25435b8719001a 0x6c3e9817d0352 0x43df80710f9a 0x440b981248003))) (q (q (w 0x1ac06d81150392 0x36c0e5400d8002 0x294000800d004a 0x8dc14981428003) (w 0x5dc0c7819c801b 0x4aa008c4d90a2e 0x5d200dc15d100a 0x5e40ab402b838e)) (q (w 0x3c0ea85a70346 0x5643638c9d1176 0x544006802b031e 0x186a007c0910cca) (w 0x20c409682410026 0x80458080110536 0x2184006800f0246 0xac0cb80910cca)))) (q (q (q (w 0x5643638c9d0656 0x52a006c15102ea 0xc2007c01500be 0x46021811b00a6) (w 0x75c0b581470ad9 0x3440374013822a 0xbe1908210802b 0x492018c05d0001)) (q (w 0xf609b806d01ae 0x49c0f181490341 0x2bcc464404381c6 0x1f2a022c10f0002) (w 0x62c093404988f2 0x2142b185e480bb 0x14f423080d880bf 0x29c402f40639486))) (q (q (w 0x3140f580630282 0x49452183ff0772 0x12c0c3811b01fe 0x49c0048053008e) (w 0x484104405f8062 0x118c06040638002 0x24433287870eb2 0x5fc05680c50f56)) (q (w 0x24087819900c6 0x1ae02f80310002 0x7fc3a084790e85 0x1eac02e816f014e) (w 0x43c01e8199013a 0x1ee40ad89190012 0xc4000805f00d6 0x110c0278088807b)))))) (q (q (q (q (q (w 0x2bcc0408083108e 0x17600380cb024a 0x18c3c380490f91 0x1743dc804f0332) (w 0xf60188001007a 0xd22024c03b0061 0x13c018403d807a 0xc000804300bb)) (q (w 0x15ca01ec03d000a 0x32a42fd811902aa 0x34c32c88a500d2 0x8743ac405f8076) (w 0x58c061803306d6 0x17c06a8111024a 0x42c004810700ca 0x285c092405f8002))) (q (q (w 0xc402f8065819e 0xda02fc05d007a 0x6443e94037938a 0x5041bc80370fa2) (w 0x114c383811d08e2 0x13408d80ff0772 0x34c32c80090136 0x1ec3ac40378216)) (q (w 0xcc3d587d10fa6 0x14c09281630186 0xdc0c1818701aa 0x402f80650216) (w 0xce02e803d0062 0x1eea01bc0d302fd 0xfc0c587bd0056 0xae0a680ad02e6)))) (q (q (q (w 0xa3411980550f71 0x4542ef85990056 0x17a426e8a89081a 0x1f42015c03b020e) (w 0xdc015803f80ee 0xae01d8001020a 0x741088115007d 0xac0678125003e)) (q (w 0xae00081050076 0x1f2c3df8c070335 0x1840698211061e 0x174019865900fa) (w 0x2740094037807a 0xcc01581990002 0xdc018803d00ba 0x30c5de84ea8027))) (q (q (w 0x13604686a9015a 0x53409181af0f55 0x21840cc853d1022 0xaf202ac03f0122) (w 0x49403080550266 0x401b8013009a 0xf402e80330056 0x14f40a740138062)) (q (w 0x741088115007e 0x140678125003e 0x1740cc80330026 0xba009c031007a) (w 0x76068802d0046 0x2343548bbd03cd 0x7c09b8556803f 0x1a4c07280910cfa))))) (q (q (q (q (w 0x7404686b70f72 0x8c077800100c6 0x664018801300fe 0x120c006401f80ba) (w 0x1eac2f487cb0f92 0x8c01380930f0e 0x23c3dc400d81de 0x17400f800c8057)) (q (w 0x22006c0130002 0x4c01680250206 0x1adc015400d801a 0x3bc02e800d011a) (w 0x112006c0130046 0x32009c0210276 0x15c027800101ba 0x188a009c00d0026))) (q (q (w 0x1ba43e687d303a2 0x1f2c09d839f012a 0x4006801300b2 0x1f32012c03b003f) (w 0x2444308463035a 0x7c292800e8057 0x23e4105400f801a 0x12c092878708c6)) (q (w 0x24433280b10012 0x3c000800d0042 0x4ec5794009804a 0x2400380cb024a) (w 0x592003c00d0002 0xecc0b081350112 0x1643dc87cb0f7e 0x24000810b001a)))) (q (q (q (w 0x6a003c013000e 0x49c0c5801503a2 0x14068812500c2 0x3401080070002) (w 0x840008043009e 0x1c0028003001a 0x1ee402b84168013 0x4ec004804f0042)) (q (w 0x14021800d0002 0x8400080070006 0x1e03f8005801a 0x74000804f0055) (w 0x1c09d8021000a 0x1640494007801a 0x9c077800d000e 0x1efa003c0050046))) (q (q (w 0x1643dc88af022e 0x3bc0118027000e 0x47a002c00d000a 0x142003c00513c6) (w 0x4f4005812f023a 0x3d43ac40098046 0x57c064400b8f56 0x212006c005020e)) (q (w 0xde40a3821f006a 0x3423882e5060e 0x5044aa80bf0916 0x4407f8227023a) (w 0x7140298207008e 0x1c0b18003010e 0x2c02080010046 0x1041374003800a)))))))) (q (q (q (q (q (w 0x2a007c005001b 0x47a006c005001a 0x322009c00b000a 0x3dc245805b0956) (w 0x3c0a2801313c6 0xc002800b0082 0x14c42e8a3e8007 0x264011800702c6)) (q (w 0x3424580bf028a 0x2c020804f0076 0x7dc286400d800a 0x313400b8085029a) (w 0x50406f830706f2 0x89c07f811d08e2 0x7140298207008e 0x1c0b180110316))) (q (q (w 0x400280410046 0x2c001800d009e 0x2d9c02d40078f56 0xc0078007028a) (w 0x1e2001c0050016 0x14063813d025e 0xc0278100800f 0x1e01180068017)) (q (w 0x363e580e90fa5 0x74439f80670879 0x1f4c3df813b073e 0x43e68059000e) (w 0x5ea003c03b0f96 0x116c1d486830622 0x98c12d83d902ca 0x2dc0c484850d7e)))) (q (q (q (w 0x1f4c3b387cd07f6 0x124409a80230eb2 0x1c6402c80050076 0x1ee40ad8919012a) (w 0xc00587cb000e 0x22bc00687cc800f 0x4d401d8059000e 0x22003c0030016)) (q (w 0x8cc0ee4009800a 0xea422181cf015a 0x1efc045816101de 0x22bc00087cb0042) (w 0x122c02c83c30012 0xc09a800b000e 0x19c0de4009800a 0x409d873f0f92))) (q (q (w 0x243dc800b0f96 0x1f4a003c0070006 0x4f402c8165125a 0x263e687cb0046) (w 0x1efc09d83990e7d 0x25438c81350012 0xc3e5815d1086 0x2600287cd0002)) (q (w 0xa7c0a1400d8076 0x8cc3ac84630fa2 0x16c0868059015e 0x56442480210012) (w 0x1c00680010006 0x1d62004c0050016 0x1ee400287d1012e 0x1e1c0038009177a))))) (q (q (q (w 0x154a001c0030042 0x153c1e6842709b6 0x1401c8003000a 0x405081fb019a) (w 0x6419d4001800a 0x163c05485e501da 0x4c421183bb013e 0x140558003018a)) (q (w 0x1e02e80490916 0x178420680290f91 0x37c09783a904ae 0x260ac86a50046) (w 0x22bc1e7859904c9 0x219c05a800901d6 0x14055800302b6 0x400387d30f72))) (q (w 0x124018805d0916 0x61a480030262 0x1400080c3023d 0x4e400140018006) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  intro h39 h48 h55 h59 h61 h79 h80 h92 h94 h95 h112 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1191,Z2205,(R u63 Z3236 63)⟩,⟨(R u80 Z387 80),(R Z1364 u59 59),Z2488,Z3632⟩,⟨(R u79 Z648 79),(R u94 (R u80 Z1646 80) 94),Z2738,Z3847⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1223,Z2258,Z3331⟩,⟨Z455,Z1406,Z2623,Z3716⟩,⟨(R u80 (R u79 Z751 79) 80),Z1792,Z2781,Z3879⟩,⟨Z1052,Z2056,Z2971,Z4062⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2303,Z3491⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),Z2654,Z3774⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1838 98),(R u127 Z2843 127),Z3912⟩,⟨(R u18 Z1095 18),Z2103,(R Z3016 u114 114),Z4127⟩⟩,⟨⟨Z300,(R u18 Z1302 18),Z2364,Z3577⟩,⟨Z579,(R u94 Z1548 94),Z2693,Z3810⟩,⟨Z960,(R (R Z1904 u97 97) u103 103),Z2891,Z3938⟩,⟨(R Z1155 u55 55),(R u98 Z2154 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1198,(R Z2221 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z415 1),(R (R Z1388 u92 92) u95 95),Z2525,Z3641⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),(R Z2750 u125 125),Z3858⟩,⟨(R Z1021 u92 92),(R u39 Z1971 39),Z2947,Z4044⟩⟩,⟨⟨Z141,Z1228,(R Z2270 u112 112),Z3339⟩,⟨(R Z510 u66 66),Z1412,Z2632,Z3722⟩,⟨(R u80 (R u79 Z757 79) 80),(R u34 Z1801 34),Z2788,Z3883⟩,⟨Z1063,Z2064,(R Z2989 u50 50),Z4069⟩⟩,⟨⟨(R u65 Z231 65),Z1265,Z2324,Z3521⟩,⟨(R u79 Z550 79),(R u94 Z1530 94),Z2665,Z3789⟩,⟨(R u82 Z910 82),Z1850,Z2859,Z3916⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2112 u97 97),Z3083,(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1323 82),(R Z2376 u112 112),Z3591⟩,⟨Z600,(R u63 Z1560 63),Z2700,Z3826⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),Z2904,Z3960⟩,⟨Z1171,(R u98 Z2161 98),Z3177,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1210,Z2227,(R u63 Z3269 63)⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2594,Z3680⟩,⟨Z669,(R u39 Z1751 39),Z2755,Z3862⟩,⟨Z1032,(R (R u39 Z1984 39) u55 55),(R (R Z2961 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z187,Z1234,(R Z2275 u112 112),Z3399⟩,⟨Z516,Z1464,(R Z2642 u123 123),Z3735⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1813 34),Z2795,Z3895⟩,⟨(R Z1070 u81 81),Z2074,Z2994,Z4075⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R Z2328 u125 125),Z3539⟩,⟨(R u79 Z556 79),(R u94 Z1536 94),Z2679,Z3799⟩,⟨Z935,(R u39 Z1866 39),Z2875,Z3924⟩,⟨Z1129,(R u34 Z2122 34),Z3089,(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z332,Z1341,(R Z2381 u112 112),Z3596⟩,⟨Z624,(R u63 Z1571 63),Z2719,Z3832⟩,⟨Z970,(R u34 Z1924 34),(R Z2910 u128 128),Z4023⟩,⟨(R Z1179 u95 95),Z2179,(R (R Z3201 u30 30) u61 61),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1214,(R Z2249 u48 48),Z3318⟩,⟨(R u65 Z447 65),Z1400,(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨(R (R Z695 u16 16) u30 30),(R u39 Z1765 39),Z2768,Z3873⟩,⟨Z1043,(R u39 Z2021 39),Z2965,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨Z194,Z1242,(R Z2297 u61 61),Z3452⟩,⟨Z528,(R Z1473 u61 61),(R Z2646 u123 123),Z3741⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1827 98),(R Z2805 u114 114),Z3903⟩,⟨Z1076,Z2091,Z3003,(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨Z261,(R Z1285 u81 81),Z2348,Z3553⟩,⟨Z565,(R u94 Z1541 94),Z2683,Z3805⟩,⟨Z949,Z1887,(R Z2883 u55 55),(R (R Z3931 u48 48) u112 112)⟩,⟨Z1140,(R u34 Z2134 34),(R Z3096 u59 59),Z4155⟩⟩,⟨⟨(R Z349 u103 103),Z1346,(R u63 (R u39 Z2399 39) 63),Z3616⟩,⟨Z628,(R (R Z1629 u16 16) u30 30),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2921,Z4029⟩,⟨Z1184,(R Z2196 u59 59),(R u94 Z3222 94),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2211,(R u63 Z3246 63)⟩,⟨(R u80 Z388 80),(R Z1366 u59 59),Z2499,Z3633⟩,⟨(R u79 Z656 79),(R u34 Z1719 34),Z2739,Z3848⟩,⟨(R u82 Z1008 82),Z1955,(R (R Z2935 u59 59) u61 61),Z4035⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2259,Z3333⟩,⟨Z460,Z1407,Z2624,Z3718⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z1794 u97 97) u103 103),Z2782,Z3880⟩,⟨Z1053,(R (R Z2059 u103 103) u112 112),Z2972,Z4063⟩⟩,⟨⟨(R u1 Z212 1),(R Z1259 u17 17),Z2307,Z3493⟩,⟨(R u79 Z544 79),(R u94 Z1527 94),Z2655,Z3784⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R u127 Z2847 127),Z3913⟩,⟨(R u82 Z1103 82),Z2106,(R Z3017 u114 114),Z4128⟩⟩,⟨⟨Z303,(R u18 Z1303 18),Z2365,Z3578⟩,⟨(R Z588 u16 16),(R u94 Z1551 94),(R Z2696 u114 114),Z3813⟩,⟨Z961,Z1905,Z2892,Z3943⟩,⟨Z1162,(R u98 Z2157 98),(R (R Z3121 u92 92) u123 123),Z4160⟩⟩⟩,⟨⟨⟨Z88,Z1199,(R Z2222 u123 123),(R u63 Z3265 63)⟩,⟨(R u1 Z421 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3652⟩,⟨(R u79 Z660 79),(R u98 Z1739 98),(R Z2751 u125 125),Z3859⟩,⟨Z1023,(R (R u39 Z1979 39) u55 55),Z2948,Z4045⟩⟩,⟨⟨Z146,Z1230,(R Z2271 u112 112),Z3341⟩,⟨(R Z511 u66 66),Z1413,Z2633,Z3724⟩,⟨(R u80 (R u79 Z759 79) 80),(R u34 Z1802 34),Z2789,Z3884⟩,⟨Z1064,Z2065,(R Z2990 u50 50),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R Z2325 u125 125),Z3524⟩,⟨(R u79 Z551 79),(R u94 Z1533 94),(R Z2671 u50 50),Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z2871,Z3917⟩,⟨(R u82 Z1115 82),(R Z2114 u97 97),Z3084,(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z319 39),(R u94 (R u82 Z1331 82) 94),(R Z2377 u112 112),Z3593⟩,⟨(R u80 Z604 80),(R u63 Z1562 63),Z2706,Z3827⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),(R Z2906 u128 128),Z4017⟩,⟨Z1174,(R u98 Z2163 98),(R Z3198 u61 61),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,Z2231,(R u63 Z3271 63)⟩,⟨(R u65 Z437 65),Z1395,Z2597,Z3682⟩,⟨Z671,(R u39 Z1752 39),Z2761,Z3864⟩,⟨Z1037,Z2011,(R Z2962 u123 123),Z4049⟩⟩,⟨⟨(R Z189 u66 66),Z1235,Z2276,Z3434⟩,⟨Z520,(R (R Z1469 u30 30) u61 61),Z2643,Z3737⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1815 34),(R Z2801 u114 114),Z3900⟩,⟨(R Z1071 u81 81),Z2076,Z2995,Z4076⟩⟩,⟨⟨(R u65 Z239 65),Z1280,Z2329,Z3540⟩,⟨(R u79 Z557 79),(R u94 Z1538 94),Z2680,Z3800⟩,⟨Z936,(R u39 Z1867 39),Z2878,Z3925⟩,⟨Z1130,(R u34 Z2125 34),(R Z3092 u59 59),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z334 79),Z1342,Z2382,Z3613⟩,⟨Z625,Z1606,(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R Z2911 u128 128),Z4024⟩,⟨(R Z1180 u95 95),(R Z2191 u59 59),(R (R Z3202 u30 30) u61 61),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1215,Z2252,Z3325⟩,⟨(R u65 Z449 65),Z1401,(R (R Z2619 u55 55) u59 59),Z3688⟩,⟨(R u94 (R u80 Z709 80) 94),Z1766,(R Z2776 u50 50),Z3874⟩,⟨(R Z1044 u17 17),Z2030,Z2966,Z4059⟩⟩,⟨⟨(R u1 Z205 1),Z1245,(R Z2299 u61 61),Z3456⟩,⟨Z532,(R u94 Z1478 94),Z2647,Z3756⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1828 98),(R u127 Z2834 127),Z3907⟩,⟨(R u18 Z1077 18),Z2093,Z3004,Z4118⟩⟩,⟨⟨Z276,(R Z1286 u81 81),Z2349,Z3572⟩,⟨Z568,(R u94 Z1542 94),Z2690,Z3806⟩,⟨Z950,Z1898,(R Z2884 u55 55),Z3934⟩,⟨(R Z1151 u55 55),(R u98 Z2145 98),Z3111,Z4156⟩⟩,⟨⟨Z363,Z1349,(R u127 Z2420 127),Z3617⟩,⟨Z637,(R (R Z1630 u16 16) u30 30),Z2727,Z3840⟩,⟨(R u18 Z986 18),(R u98 Z1943 98),Z2922,Z4030⟩,⟨Z1185,Z2197,(R u94 Z3223 94),Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1196,(R Z2217 u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z402,(R Z1367 u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3635⟩,⟨(R u79 Z657 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2747 u125 125),Z3849⟩,⟨(R u82 Z1009 82),(R u39 Z1960 39),(R (R Z2938 u59 59) u61 61),Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1226,Z2265,Z3335⟩,⟨Z471,Z1410,Z2626,Z3719⟩,⟨(R u80 (R u79 Z754 79) 80),(R (R Z1795 u97 97) u103 103),Z2783,Z3881⟩,⟨Z1057,(R (R Z2061 u103 103) u112 112),Z2977,Z4064⟩⟩,⟨⟨(R u65 Z221 65),Z1262,Z2320,Z3495⟩,⟨(R u79 Z545 79),(R u94 Z1528 94),Z2656,Z3786⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u127 Z2850 127),Z3914⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2109,Z3071,Z4130⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1308 18),Z2374,Z3579⟩,⟨(R Z590 u16 16),(R u94 Z1552 94),(R Z2697 u114 114),Z3817⟩,⟨Z962,(R u34 Z1906 34),Z2895,Z3945⟩,⟨Z1167,(R u98 Z2158 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,Z2223,(R u63 Z3266 63)⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3658⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2752 u125 125),Z3860⟩,⟨Z1025,(R (R u39 Z1982 39) u55 55),(R (R Z2959 u123 123) u125 125),Z4046⟩⟩,⟨⟨Z158,Z1232,(R Z2272 u112 112),Z3392⟩,⟨Z512,Z1414,Z2636,Z3725⟩,⟨(R u79 Z765 79),(R u34 Z1810 34),Z2793,Z3885⟩,⟨Z1065,Z2067,(R Z2991 u50 50),Z4073⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R Z2326 u125 125),Z3536⟩,⟨Z554,(R u94 Z1534 94),(R Z2673 u50 50),Z3792⟩,⟨Z917,(R u39 Z1854 39),Z2872,Z3922⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2115 u97 97),Z3085,(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z328 79),(R u94 (R u82 Z1332 82) 94),(R Z2378 u112 112),Z3594⟩,⟨(R Z615 u92 92),(R u63 Z1566 63),Z2707,Z3829⟩,⟨(R Z967 u81 81),(R u34 Z1917 34),(R Z2907 u128 128),Z4018⟩,⟨(R Z1176 u95 95),Z2170,(R (R Z3199 u30 30) u61 61),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1212,Z2232,(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),Z1397,Z2610,Z3683⟩,⟨(R (R Z692 u16 16) u30 30),(R u39 Z1763 39),Z2762,Z3866⟩,⟨Z1038,(R u39 Z2014 39),(R Z2963 u125 125),Z4050⟩⟩,⟨⟨(R Z191 u66 66),Z1236,Z2281,Z3437⟩,⟨Z521,(R (R Z1470 u30 30) u61 61),(R Z2644 u123 123),Z3738⟩,⟨(R u80 (R u79 Z806 79) 80),Z1824,(R Z2802 u114 114),Z3901⟩,⟨(R Z1072 u81 81),Z2080,Z2997,Z4077⟩⟩,⟨⟨Z244,(R Z1282 u81 81),Z2337,Z3542⟩,⟨Z558,(R u94 Z1539 94),Z2681,Z3801⟩,⟨Z937,(R u39 Z1868 39),(R Z2880 u55 55),Z3929⟩,⟨Z1132,(R u34 Z2128 34),(R Z3093 u59 59),Z4153⟩⟩,⟨⟨(R u79 Z340 79),Z1343,(R u63 Z2394 63),Z3614⟩,⟨Z626,(R (R Z1627 u16 16) u30 30),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z2912,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z1181 u95 95),(R Z2193 u59 59),Z3220,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1217,Z2253,Z3327⟩,⟨(R u65 Z450 65),Z1402,(R (R Z2620 u55 55) u59 59),Z3691⟩,⟨(R u94 (R u80 Z713 80) 94),Z1780,(R Z2778 u50 50),Z3875⟩,⟨(R Z1046 u17 17),(R Z2037 u48 48),Z2968,Z4060⟩⟩,⟨⟨(R u1 Z206 1),Z1247,(R Z2300 u61 61),Z3458⟩,⟨(R u79 Z539 79),(R u94 Z1479 94),Z2652,Z3763⟩,⟨(R u80 Z817 80),(R u98 Z1836 98),(R u127 Z2837 127),Z3908⟩,⟨(R u18 Z1083 18),Z2096,Z3007,Z4119⟩⟩,⟨⟨(R Z294 u66 66),Z1288,Z2361,Z3574⟩,⟨Z573,(R u94 Z1546 94),Z2691,Z3808⟩,⟨Z951,(R (R Z1900 u97 97) u103 103),Z2886,Z3935⟩,⟨(R Z1153 u55 55),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4157⟩⟩,⟨⟨(R Z377 u16 16),Z1355,(R u127 (R u79 Z2424 79) 127),Z3619⟩,⟨Z638,(R Z1631 u16 16),Z2733,Z3841⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2932,Z4031⟩,⟨Z1187,Z2198,(R (R Z3224 u125 125) u128 128),Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1197,(R Z2219 u123 123),(R u127 Z3260 127)⟩,⟨Z406,Z1381,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3639⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),(R Z2748 u125 125),Z3854⟩,⟨(R u82 Z1012 82),(R u39 Z1969 39),Z2946,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z139,Z1227,Z2269,Z3337⟩,⟨Z472,Z1411,Z2627,Z3721⟩,⟨(R u80 (R u79 Z755 79) 80),Z1799,Z2787,Z3882⟩,⟨Z1059,(R (R Z2062 u103 103) u112 112),Z2978,Z4068⟩⟩,⟨⟨(R u65 Z226 65),Z1264,(R Z2323 u125 125),Z3496⟩,⟨Z546,(R u94 Z1529 94),Z2664,Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R Z2855 u103 103),Z3915⟩,⟨(R u82 Z1109 82),(R Z2111 u97 97),Z3082,Z4132⟩⟩,⟨⟨(R u39 Z310 39),(R u94 (R u82 Z1319 82) 94),Z2375,Z3589⟩,⟨(R u80 Z598 80),(R u63 Z1557 63),(R Z2699 u114 114),Z3823⟩,⟨Z963,(R u34 Z1910 34),Z2897,(R (R Z3952 u48 48) u112 112)⟩,⟨Z1168,(R u98 Z2160 98),(R (R Z3123 u92 92) u128 128),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,Z2226,(R u63 Z3268 63)⟩,⟨(R u1 Z424 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3660⟩,⟨Z664,Z1746,Z2753,Z3861⟩,⟨Z1027,(R (R u39 Z1983 39) u55 55),(R (R Z2960 u123 123) u125 125),Z4047⟩⟩,⟨⟨Z159,Z1233,(R Z2274 u112 112),Z3397⟩,⟨Z515,Z1447,(R Z2641 u123 123),Z3733⟩,⟨(R (R u79 Z776 79) u95 95),(R u34 Z1811 34),Z2794,Z3886⟩,⟨Z1069,Z2070,Z2992,Z4074⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R Z2327 u125 125),Z3538⟩,⟨(R u79 Z555 79),(R u94 Z1535 94),Z2678,Z3794⟩,⟨Z924,(R u39 Z1855 39),Z2874,Z3923⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2117,Z3088,(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1334 82),(R Z2379 u112 112),Z3595⟩,⟨Z618,(R u63 Z1568 63),Z2710,Z3830⟩,⟨(R Z969 u81 81),(R u34 Z1922 34),(R Z2909 u128 128),Z4019⟩,⟨(R Z1177 u95 95),Z2172,(R (R Z3200 u30 30) u61 61),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1213,Z2233,Z3317⟩,⟨(R u65 Z446 65),Z1399,(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨(R (R Z694 u16 16) u30 30),(R u39 Z1764 39),Z2767,Z3868⟩,⟨Z1039,(R u39 Z2017 39),(R (R Z2964 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R Z193 u66 66),Z1239,Z2294,Z3451⟩,⟨Z522,(R (R Z1471 u30 30) u61 61),(R Z2645 u123 123),Z3739⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1826 98),(R Z2804 u114 114),Z3902⟩,⟨(R Z1074 u81 81),(R Z2086 u33 33),Z2998,Z4078⟩⟩,⟨⟨Z249,(R Z1283 u81 81),Z2339,Z3543⟩,⟨Z562,(R u94 Z1540 94),Z2682,Z3803⟩,⟨Z948,Z1886,(R Z2881 u55 55),Z3930⟩,⟨Z1135,(R u34 Z2131 34),(R Z3094 u59 59),Z4154⟩⟩,⟨⟨(R u79 Z343 79),Z1344,(R u63 (R u39 Z2396 39) 63),Z3615⟩,⟨Z627,(R Z1628 u30 30),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2920,Z4028⟩,⟨Z1182,(R Z2195 u59 59),(R u94 Z3221 94),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1218,Z2257,Z3328⟩,⟨(R u65 Z452 65),Z1404,Z2621,Z3706⟩,⟨(R u94 Z716 94),Z1781,(R Z2779 u50 50),Z3877⟩,⟨Z1051,Z2053,Z2969,Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1248,(R Z2302 u61 61),Z3488⟩,⟨Z541,(R u94 Z1481 94),Z2653,Z3773⟩,⟨(R u80 Z820 80),(R u98 Z1837 98),(R u127 Z2841 127),(R (R Z3909 u48 48) u112 112)⟩,⟨(R u18 Z1089 18),Z2102,(R Z3015 u114 114),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1290 18),Z2363,Z3575⟩,⟨Z575,(R u94 Z1547 94),Z2692,Z3809⟩,⟨Z952,(R (R Z1901 u97 97) u103 103),Z2888,Z3936⟩,⟨(R Z1154 u55 55),(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4158⟩⟩,⟨⟨(R Z378 u16 16),(R Z1363 u59 59),(R u127 (R u79 Z2427 79) 127),Z3620⟩,⟨(R u79 Z647 79),(R (R Z1632 u16 16) u30 30),Z2736,Z3842⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z4032⟩,⟨Z1190,Z2200,(R u63 Z3235 63),Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
