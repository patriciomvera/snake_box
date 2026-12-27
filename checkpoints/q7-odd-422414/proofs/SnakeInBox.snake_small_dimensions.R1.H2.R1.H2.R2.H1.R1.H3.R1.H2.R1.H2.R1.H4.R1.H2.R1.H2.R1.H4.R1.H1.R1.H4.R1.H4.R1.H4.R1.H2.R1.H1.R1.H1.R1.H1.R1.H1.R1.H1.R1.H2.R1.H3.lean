import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573787 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783081) (lf 118761685926038) (lf 3457327)) (node (lf 96216999387271) (lf 1515577) (lf 14765719712) (lf 3441003)) (node (lf 50031738724379) (lf 12953460897) (lf 68727060930605) (lf 119856968712216)) (node (lf 15637749927) (lf 15906480331) (lf 1135041812513849524) (lf 128655746220096))) (node (node (lf 13355786375) (lf 63225475784723) (lf 136903762043033) (lf 3473723)) (node (lf 3422773267) (lf 136901614297269) (lf 1612345848116297766) (lf 3539315)) (node (lf 10537361549) (lf 113812943986823) (lf 1925351) (lf 131951865233436)) (node (lf 10994736874783114616842) (lf 7583932433) (lf 136904768684216) (lf 131955757547606))) (node (node (lf 1138699) (lf 1089973376620331187) (lf 12765570287405265141786) (lf 3244363)) (node (lf 47830433718291) (lf 172627285393434) (lf 66528037642281) (lf 3473789)) (node (lf 864779649611399312) (lf 15638143177) (lf 64329148424243) (lf 2064508)) (node (lf 11879686285) (lf 133605092909203) (lf 8658067521) (lf 133056611369066))) (node (node (lf 24740957921293) (lf 2007221) (lf 14832853149) (lf 3490139)) (node (lf 1253401) (lf 12953493661) (lf 59930564976683) (lf 113259361976336)) (node (lf 127005875314855) (lf 129206375243915) (lf 66528306159701) (lf 133053121708086)) (node (lf 26941189365777) (lf 14832803989) (lf 3522823) (lf 26941189365777)))) (node (node (node (lf 9799024774) (lf 106114751766673) (lf 1777753) (lf 3309875)) (node (lf 783705509597364358) (lf 35737953558553) (lf 1859683) (lf 3244397)) (node (lf 120407060603019) (lf 1679561) (lf 139104396091597) (lf 133051108442136)) (node (lf 12416524425) (lf 15906480269) (lf 13872528070710125199448) (lf 138551351017536))) (node (node (lf 11208417415) (lf 63225878437907) (lf 16711885001) (lf 3375425)) (node (lf 12013707411) (lf 101717107875993) (lf 128108608643271) (lf 3375481)) (node (lf 1318945) (lf 118211393151111) (lf 1892527) (lf 1425454)) (node (lf 129204227498123) (lf 63228026200147) (lf 1711438235534524524) (lf 126458467762266))) (node (node (lf 5033517067) (lf 3825639475) (lf 120960977617098) (lf 3490127)) (node (lf 47832446984199) (lf 12550824091) (lf 136904835915945) (lf 3408255)) (node (lf 1482925) (lf 1663051) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 1433647) (lf 1089990970819895442) (lf 3162371) (lf 136355548954736))) (node (node (lf 112711552835723) (lf 1396146674501828630) (lf 16980353237) (lf 3162467)) (node (lf 88520954929289) (lf 16980123805) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 127005875298439) (lf 981897982156300426) (lf 68727597867093) (lf 113262180548666)) (node (lf 62125695688745) (lf 52232641470535) (lf 3178789) (lf 62125695688745)))) (node (node (node (lf 4764852231) (lf 132504104607913) (lf 66526426865689) (lf 3424567)) (node (lf 1140973577) (lf 35737953542169) (lf 194621209395299) (lf 3408241)) (node (lf 837755303000948874) (lf 1630279) (lf 1135039063399415980) (lf 100066027552796)) (node (lf 32438747504683) (lf 5302181903) (lf 136905641238745) (lf 128656685744206))) (node (node (lf 13745036271623) (lf 102816619602099) (lf 9150562459341049888920) (lf 3522881)) (node (lf 12013756563) (lf 136901614280857) (lf 1044962122311188646) (lf 3473785)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 70926084186217) (lf 1687630)) (node (lf 837765199746654346) (lf 12470512453668838203410) (lf 16980549869) (lf 136354072559706))) (node (node (lf 10403045515) (lf 11363716797751741530132) (lf 120410617757850) (lf 3424599)) (node (lf 118209782161559) (lf 12953542837) (lf 136904835670185) (lf 3539327)) (node (lf 56628540153895) (lf 50033081278475) (lf 133605898215603) (lf 138550143057966)) (node (lf 1360113478899417102) (lf 7852499029) (lf 3326211) (lf 138555109113976))) (node (node (lf 1171471) (lf 101717107957911) (lf 16980353181) (lf 3424615)) (node (lf 119309428072601) (lf 1135012671294636188) (lf 15772442795) (lf 138548129792016)) (node (lf 1384489) (lf 630859) (lf 139104933028083) (lf 128655343566906)) (node (lf 62126769446957) (lf 12617969311018801217558) (lf 3309861) (lf 62126769446957)))) (node (node (node (lf 79187223900077411688054791) (lf 8855234388183685070992) (lf 14564384969) (lf 3211577)) (node (lf 792721505079378060) (lf 66524816023577) (lf 1892455) (lf 3539313)) (node (lf 10478164982626875818004) (lf 56630151012359) (lf 1974507) (lf 117658213859356)) (node (lf 58827831894059) (lf 13893198023) (lf 136905574121688) (lf 138552290541646))) (node (node (lf 110510650499207) (lf 133603213631667) (lf 104575551798932480008470554) (lf 3227973)) (node (lf 29139004497941) (lf 7084382990303170461848) (lf 62129454243881) (lf 3375485)) (node (lf 12953329821) (lf 7047028807) (lf 13577380161132188991536) (lf 1917034)) (node (lf 3288703019) (lf 133605361361107) (lf 1056863) (lf 133056342933606))) (node (node (lf 13624369291) (lf 16443154611) (lf 68725718491165) (lf 3359067)) (node (lf 963853893275631750) (lf 16980074677) (lf 1117020816129196200) (lf 95667175669776)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 96218744414351) (lf 14295916693) (lf 3482023) (lf 96218744414351))) (node (node (lf 43433863536651) (lf 101167352135846) (lf 6376054863) (lf 3309929)) (node (lf 1269787) (lf 1441222253865205792) (lf 68727060930667) (lf 102264782405656)) (node (lf 7046897705) (lf 761933) (lf 139104664576181) (lf 113262583201856)) (node (lf 91880723694654925561987088) (lf 119311441748119) (lf 3244331) (lf 91880723694654925561987088))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 972895731106496662) (lf 3522863)) (node (lf 113809185431687) (lf 35737953558581) (lf 1802400) (lf 3457387)) (node (lf 102814874558611) (lf 106115288670369) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 12416589993) (lf 13758980237) (lf 1135043461982617780) (lf 131954281152576))) (node (node (lf 10134610055) (lf 32439284424723) (lf 16711885013) (lf 3506491)) (node (lf 5570256915) (lf 106115288719529) (lf 1612345848116068390) (lf 3277173)) (node (lf 14832378013) (lf 127008023060679) (lf 1925327) (lf 133051376877596)) (node (lf 102816082665643) (lf 7583899665) (lf 2072701) (lf 133055269191766))) (node (node (lf 1812062219) (lf 1089971177462849682) (lf 121510733439179) (lf 3342667)) (node (lf 47830433718279) (lf 172627285327898) (lf 13282196226605859799080) (lf 3539325)) (node (lf 160532187676712) (lf 14564270217) (lf 63228563054643) (lf 105564793733166)) (node (lf 1417357) (lf 133605361344659) (lf 8658034801) (lf 136355146301546))) (node (node (lf 42333143965709) (lf 1499191) (lf 139103053766869) (lf 3539291)) (node (lf 84628054144109948558278664) (lf 16980123829) (lf 58830516477995) (lf 117657408552976)) (node (lf 127004935774343) (lf 129207314800843) (lf 66528306159669) (lf 136351656640566)) (node (lf 62125695688749) (lf 1761367) (lf 3490073) (lf 62125695688749)))) (node (node (node (lf 1105927) (lf 132504104607917) (lf 66526426882133) (lf 3391797)) (node (lf 927837190414786698) (lf 66524816023607) (lf 63229100089443) (lf 3342701)) (node (lf 120409073885339) (lf 1745097) (lf 139104396091565) (lf 136349643374616)) (node (lf 15637881001) (lf 1062970472097464460) (lf 13872528070710125199416) (lf 117661569302606))) (node (node (lf 13355901063) (lf 11289668611578937106450) (lf 14564270233) (lf 3408193)) (node (lf 10403111059) (lf 136901614297257) (lf 15638257831) (lf 3408249)) (node (lf 18143888220177) (lf 127008023044231) (lf 1695919) (lf 1490998)) (node (lf 102816082649227) (lf 63227623530515) (lf 1711438235534524508) (lf 128657491050586))) (node (node (lf 9597722763) (lf 3557187605) (lf 990912328639266970) (lf 3244369)) (node (lf 100615582834835) (lf 12550758555) (lf 136905372803273) (lf 3441023)) (node (lf 12081004712) (lf 50033081294923) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 26941189349415) (lf 1089990970954113170) (lf 3187075) (lf 138554572243056))) (node (node (lf 774704907479523466) (lf 1396146674501730326) (lf 14832803997) (lf 3342691)) (node (lf 101715631349911) (lf 16979959965) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 1035923583082487942) (lf 1053955576194228362) (lf 68727597867061) (lf 117660227125306)) (node (lf 35737416622097) (lf 47834326425623) (lf 3195173) (lf 35737416622097)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 66526426767385) (lf 3473719)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 15705358563) (lf 3441009)) (node (lf 981870491076804746) (lf 56630151028807) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 58827026571307) (lf 52232104534087) (lf 136905641238713) (lf 131955220676686))) (node (node (lf 22541666230281) (lf 133602945179827) (lf 1794139) (lf 3547567)) (node (lf 14161240211) (lf 106115288604825) (lf 1908841) (lf 3539321)) (node (lf 10805813401) (lf 1646665) (lf 7584194665) (lf 1753174)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 16980549853) (lf 138553095848026))) (node (node (lf 11476787339) (lf 12416622771) (lf 1810525) (lf 3473751)) (node (lf 118209782145171) (lf 12953542829) (lf 1117024664621465800) (lf 83572547584016)) (node (lf 56628540203047) (lf 58829174300683) (lf 134156727894226) (lf 102266795671606)) (node (lf 1360113478899384334) (lf 14564368595) (lf 3350935) (lf 1360113478899384334))) (node (node (lf 25839664226315) (lf 101717107859607) (lf 9298154428528259072156) (lf 3457383)) (node (lf 7969822186296669536392) (lf 1581121) (lf 15772246187) (lf 85772107743256)) (node (lf 3825541159) (lf 6241755211) (lf 136905641320661) (lf 131953878499386)) (node (lf 62125695672337) (lf 12617996333166656798742) (lf 3326245) (lf 62125695672337)))) (node (node (node (lf 9597689991) (lf 1466419) (lf 16711885015) (lf 3359035)) (node (lf 792721505079378056) (lf 66524279021593) (lf 57731273482279) (lf 3359091)) (node (lf 10478164982626875817996) (lf 56630687883271) (lf 1974503) (lf 119857237147676)) (node (lf 58827026554891) (lf 13893197967) (lf 136905574121656) (lf 119861129461846))) (node (node (lf 756688309946753158) (lf 133602945163411) (lf 12765570287955625000986) (lf 3293509)) (node (lf 46731190542357) (lf 9150449853405299277976) (lf 66527500755017) (lf 3391869)) (node (lf 10805780625) (lf 14564270279) (lf 16175177961) (lf 1966192)) (node (lf 7315267629) (lf 120410819158163) (lf 25636634718) (lf 136354877866086))) (node (node (lf 13624500363) (lf 1515701) (lf 14832853205) (lf 3391835)) (node (lf 963870386017198226) (lf 12550774941) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 100617059377319) (lf 113813212455051) (lf 133605831098546) (lf 126456051843126)) (node (lf 792729753094504590) (lf 14832836821) (lf 3514795) (lf 792729753094504590))) (node (node (lf 43433863536647) (lf 101167352135830) (lf 14832836769) (lf 3342697)) (node (lf 32437539397651) (lf 11806492703664302850080) (lf 68726792478797) (lf 105563317338136)) (node (lf 11879653543) (lf 893005) (lf 139104933028053) (lf 117660629778496)) (node (lf 106114751783085) (lf 119311441649815) (lf 3359023) (lf 106114751783085))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 118761685827734) (lf 3244337)) (node (lf 113811198697611) (lf 31339772813337) (lf 1769632) (lf 3539307)) (node (lf 120407060603027) (lf 106115221553312) (lf 139104127639757) (lf 128653061865496)) (node (lf 11879653513) (lf 15906611405) (lf 2039929) (lf 133053792796736))) (node (node (lf 11208351879) (lf 63225878470707) (lf 14564368537) (lf 3522875)) (node (lf 5570453523) (lf 106115288719513) (lf 1612345298024710182) (lf 3342709)) (node (lf 14832345237) (lf 118210990497927) (lf 1925295) (lf 136349911810076)) (node (lf 96218878664843) (lf 1513252360850833424) (lf 68727329366109) (lf 136353804124246))) (node (node (lf 5033287691) (lf 1089973376486105234) (lf 121510733439131) (lf 3440975)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 136905372803303) (lf 3359103)) (node (lf 1417385) (lf 15638012041) (lf 1666395641519816786) (lf 113261375242286)) (node (lf 1941677) (lf 981902380739747986) (lf 8658034753) (lf 138554169589866))) (node (node (lf 95117487743115) (lf 31339772796967) (lf 139103053766861) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 12953428125) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 100617059360903) (lf 120410416439435) (lf 68727329415253) (lf 138550679928886)) (node (lf 35737416622121) (lf 52232775721043) (lf 3522841) (lf 35737416622121)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 66526426882121) (lf 3359031)) (node (lf 927837190414786694) (lf 31339772715033) (lf 194620672491619) (lf 3285391)) (node (lf 120409073868947) (lf 1745101) (lf 132507057627309) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 1695823) (lf 13872528070710125068344) (lf 119860592590926))) (node (node (lf 13356032135) (lf 11289920813158069854226) (lf 16711884953) (lf 3440961)) (node (lf 12013723795) (lf 136901614297241) (lf 15504007367) (lf 3424633)) (node (lf 35736342732825) (lf 963883583378350214) (lf 1080992568866095278) (lf 1523770)) (node (lf 129205167055019) (lf 63228026216531) (lf 1711438235534458972) (lf 131956025983066))) (node (node (lf 10403029131) (lf 7852171315) (lf 120960977617050) (lf 3293523)) (node (lf 118207768879251) (lf 102816351084699) (lf 136905372803241) (lf 3473791)) (node (lf 1368103) (lf 58829174317131) (lf 134706483716275) (lf 133052584837166)) (node (lf 26941189349391) (lf 6241820755) (lf 3227907) (lf 136355683172466))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 16980353229) (lf 3359079)) (node (lf 119307817394327) (lf 864793395117523100) (lf 15906726091) (lf 133050571571216)) (node (lf 1035927981128999046) (lf 1053962173263995018) (lf 13724918087124272185396) (lf 119859250413626)) (node (lf 62126769446959) (lf 12617996333166656897094) (lf 3227941) (lf 62126769446959)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 14564384981) (lf 3506487)) (node (lf 720655664502898824) (lf 66524279119897) (lf 16242229475) (lf 3457393)) (node (lf 981886983751221386) (lf 56630687899719) (lf 1135037413930401964) (lf 105563585773596)) (node (lf 58827831877675) (lf 43435743043599) (lf 136905641107641) (lf 133054732320846))) (node (node (lf 40133852274697) (lf 133603213615283) (lf 51133398278171) (lf 3178821)) (node (lf 14161436819) (lf 136902151184553) (lf 66528037642343) (lf 3187075)) (node (lf 106113677893777) (lf 598087) (lf 62129722695729) (lf 1785946)) (node (lf 1053944578930204810) (lf 133605092925651) (lf 16980484317) (lf 128658296356966))) (node (node (lf 13624270987) (lf 1482931) (lf 68725718605853) (lf 3490135)) (node (lf 118209782145159) (lf 16980123835) (lf 1117024664621465768) (lf 85771570872336)) (node (lf 56628003266567) (lf 12175256455500821782538) (lf 134156727894194) (lf 105565330604086)) (node (lf 1360112928808026126) (lf 14832804051) (lf 3416479) (lf 1360112928808026126))) (node (node (lf 25839664226311) (lf 100617327796375) (lf 6376087639) (lf 3539303)) (node (lf 7969822190145161576584) (lf 1441222253865271344) (lf 1062978719843958954) (lf 1245208)) (node (lf 3825606697) (lf 7315497035) (lf 136905641320629) (lf 136351925076026)) (node (lf 62126769446953) (lf 12617996332616565440534) (lf 3326247) (lf 62126769446953)))) (node (node (node (lf 10134560903) (lf 63225610018867) (lf 14564384921) (lf 3391803)) (node (lf 792721505079361672) (lf 94300641405253634983526424) (lf 56631493189671) (lf 3391859)) (node (lf 10478164982626875768844) (lf 12027664488512367419398) (lf 1974479) (lf 126454307012636)) (node (lf 58827831861259) (lf 113813011087502) (lf 136905573990584) (lf 126458199326806))) (node (node (lf 900803498022609030) (lf 133603213598867) (lf 12765570287955624935450) (lf 3342661)) (node (lf 954862087519248530) (lf 1531963) (lf 66527500754985) (lf 3416479)) (node (lf 12953329817) (lf 15638012103) (lf 132506990739632) (lf 1982578)) (node (lf 1417387) (lf 133605361377491) (lf 8658067577) (lf 138553901154406))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 14832853197) (lf 3440987)) (node (lf 963870386017198214) (lf 16980074669) (lf 1925227) (lf 102264245534736)) (node (lf 96218610196615) (lf 129207314784459) (lf 2007157) (lf 128655075131446)) (node (lf 1450033) (lf 16443449557) (lf 3547567) (lf 1450033))) (node (node (lf 96216999387275) (lf 101167352037526) (lf 1802456) (lf 3359083)) (node (lf 50029725442067) (lf 12953526449) (lf 68726792478765) (lf 113259898847256)) (node (lf 12416524455) (lf 7315628109) (lf 139104933028021) (lf 119859653066816)) (node (lf 97318524526737) (lf 118211661586583) (lf 3408175) (lf 97318524526737))))) (node (node (node (node (lf 1204363) (lf 132504104607919) (lf 118211594469526) (lf 3162419)) (node (lf 113811198697607) (lf 35737953558569) (lf 14765719712) (lf 3178861)) (node (lf 102814874558603) (lf 178126521466952) (lf 130307900154029) (lf 131951596797976)) (node (lf 15637815465) (lf 14832738445) (lf 66528306077753) (lf 136352327729216))) (node (node (lf 13355835527) (lf 63225610002451) (lf 136903762026649) (lf 3350935)) (node (lf 10134659219) (lf 136902151184567) (lf 15638257891) (lf 3252619)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 1892559) (lf 138548935098396)) (node (lf 129205167038635) (lf 1728595) (lf 14020102025498824900700) (lf 138552827412566))) (node (node (lf 2885902347) (lf 1482805) (lf 120410684874907) (lf 3457359)) (node (lf 47832446984211) (lf 12550824107) (lf 136904835915977) (lf 3383707)) (node (lf 1482921) (lf 1044953874296258696) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 15906218125) (lf 1089988771796639890) (lf 8657969217) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 121510733389981) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 16980123821) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 127005875364007) (lf 129207314768011) (lf 68727329415221) (lf 105565599039546)) (node (lf 26941189333009) (lf 52232775721031) (lf 3522845) (lf 26941189333009)))) (node (node (node (lf 2617368583) (lf 106114751733905) (lf 66526426882073) (lf 3408183)) (node (lf 1187857) (lf 66524279136281) (lf 194621209362531) (lf 3375473)) (node (lf 120409073868939) (lf 14228750536) (lf 139104127393965) (lf 1277980)) (node (lf 1400875) (lf 5302214727) (lf 13872528070709319761976) (lf 126457662455886))) (node (node (lf 7305658333200028598407) (lf 11289920815357093109778) (lf 136903761928345) (lf 3473729)) (node (lf 14161207443) (lf 136902151184565) (lf 15504007335) (lf 3449251)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 1974385) (lf 1572928)) (node (lf 129205167022219) (lf 63228026183699) (lf 139104664527069) (lf 133055537627226))) (node (node (lf 11476770955) (lf 7852204085) (lf 120960977551514) (lf 3408215)) (node (lf 100615582834823) (lf 102816283967642) (lf 132506789159081) (lf 3506559)) (node (lf 56628003282983) (lf 58829979639883) (lf 134706483585203) (lf 136351119769646)) (node (lf 1360113478899417126) (lf 7852433491) (lf 3293443) (lf 138554706460786))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 14832738461) (lf 3408231)) (node (lf 119309428007063) (lf 1135009372759752860) (lf 130307900137643) (lf 136349106503696)) (node (lf 1035927981531652230) (lf 1679437) (lf 13724936103172250435636) (lf 126456320278586)) (node (lf 62125695688721) (lf 12617996333166656897046) (lf 3260709) (lf 62125695688721)))) (node (node (node (lf 4765048839) (lf 8855301943827497320616) (lf 136903762043093) (lf 3522871)) (node (lf 792713258540826760) (lf 66524816023593) (lf 16242262243) (lf 3482023)) (node (lf 1286173) (lf 56630687948871) (lf 1135039063399170220) (lf 113260167282716)) (node (lf 32438747488267) (lf 12322848423038629232654) (lf 136904835801273) (lf 136353267253326))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 12765570287955625001034) (lf 3195205)) (node (lf 15944596496403) (lf 136902151184537) (lf 62129454243913) (lf 3219847)) (node (lf 10805813393) (lf 5973286983) (lf 7584161841) (lf 1884262)) (node (lf 1417261) (lf 118211795902611) (lf 139104597410012) (lf 131956831289446))) (node (node (lf 11476885643) (lf 12148170901) (lf 68725718556701) (lf 3539287)) (node (lf 819738705199775878) (lf 12550840477) (lf 1080992019110232232) (lf 1179664)) (node (lf 56628540137479) (lf 12175328513094859710474) (lf 134156727763122) (lf 113261912113206)) (node (lf 11879702695) (lf 16443416787) (lf 3449251) (lf 11879702695))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 6376087631) (lf 3211625)) (node (lf 7969822190145161560200) (lf 1441222253865271328) (lf 1941613) (lf 100065759117336)) (node (lf 7046832169) (lf 5167996941) (lf 139104664576213) (lf 138550948364346)) (node (lf 62126769446929) (lf 119311441748167) (lf 3162411) (lf 62126769446929)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 136903762043081) (lf 3440955)) (node (lf 3422740499) (lf 106115288719541) (lf 1612345848116297798) (lf 3424627)) (node (lf 10805813403) (lf 118211393167559) (lf 1974447) (lf 128653330300956)) (node (lf 10994520702001000833034) (lf 7583948817) (lf 1121530463204868280) (lf 128657222615126))) (node (node (lf 900812294652502150) (lf 837769598330101906) (lf 12765561280206010400794) (lf 3211591)) (node (lf 1237015) (lf 172627285393450) (lf 66528037642313) (lf 3441021)) (node (lf 12953329809) (lf 13490512009) (lf 1990771) (lf 2031736)) (node (lf 1450157) (lf 120410953375891) (lf 8658067569) (lf 131957099724906))) (node (node (lf 15944059559947) (lf 1482901) (lf 16980353243) (lf 3473755)) (node (lf 963870385950048390) (lf 16980074653) (lf 59930565173291) (lf 105562780467216)) (node (lf 100616656707719) (lf 120410282221707) (lf 68727597867123) (lf 131953610063926)) (node (lf 35737416622125) (lf 16443482325) (lf 3383707) (lf 35737416622125))) (node (node (lf 113809185431691) (lf 100617260679318) (lf 14765719712) (lf 3391851)) (node (lf 32437539397643) (lf 12953526433) (lf 68727060930637) (lf 117657945423896)) (node (lf 11342766217) (lf 14832738507) (lf 1117027414004367540) (lf 126456722931776)) (node (lf 132503030849709) (lf 118761685926086) (lf 3440943) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a3e9c3bd07fd 0x1b7a3a1c1ef03ee 0x1b663a186d903da 0x17fa336c6c70cd9) (w 0x1f5633887438d5e 0x2223ebc6c70c51 0x177431847d980a6 0x1f6e35786ac8c63)) (q (w 0x1abc34947dd8c5a 0x1b1c2fd46938d5a 0x16223efc6a90d5b 0x1b142dd47e1896a) (w 0x1b1c36247e38bbe 0x1f9e33686a88fcb 0x1fa625a87e1093e 0x17c230dc6c70c35))) (q (q (w 0xc1c0a1863b0cca 0x1fb62ec86728fd7 0x1f9435447ef894a 0x1f843f8c5bb0fcb) (w 0x1fd63eb85fa8fe7 0x1a3a3fbc3630891 0x54c0e747f98d8e 0x1ff6356868e8ff7)) (q (w 0x16ea3ffc1ed05f5 0x6640e848018d9e 0x2016394872d1007 0x181a403c23d0011) (w 0x8b42f486078d6a 0xa2c13348098286 0x203612e85829017 0x203e2de856b0b51)))) (q (q (q (w 0x20460f484c10a71 0x14e2409c01f007d 0x12d440ac58f0d26 0x20662de881789f2) (w 0x18a240dc253047d 0x18e240ec2bf0c36 0x10842d0481f8d4e 0x208e2b885569043)) (q (w 0x1212412c42b0909 0x177c35c4827885a 0x191e34b86469053 0x1922415c2110609) (w 0x175c30846498cce 0x1aec35e862a905b 0x20c623a8734905f 0x41608281090011))) (q (q (w 0x40e08181070011 0x188a32cc6c70cb1 0x1af430e46238bb6 0x188e31186609067) (w 0x41608181050ed9 0xbba41ac6590d71 0x18f241bc305037e 0x1b2c2dd48398ba6)) (q (w 0xc3c23684828d97 0x20ee242842b084a 0x20f62368469061d 0x119441fc359089d) (w 0x210e22f84829083 0x74c422c5d90c01 0x17ec0e948478c5e 0x11e439945fb8bbe))))) (q (q (q (q (w 0x1b1c30648498e62 0x21363ee858c9097 0x213e135884b0c51 0x19422edc5db0c29) (w 0x1a5c36648518d5e 0x74c300c5bb0c02 0x180e2ee860290a7 0x2144322485583a6)) (q (w 0x215e232830e8c8b 0x52a42cc6bd0d75 0x1adc2f5485b8302 0x52a30cc1430c32) (w 0x174c2f9485d83f6 0x15c42ce45d38286 0x2176100885c8be7 0x16742d0857510b5))) (q (q (w 0x217e0d5800890b7 0x1552430c3bf0801 0x211c17c48638ae2 0x196e35e865a90cb) (w 0x219e2e085bd0f0d 0x21a639785c50e7d 0x132c435c83d08f9 0x17143d2486d8b42)) (q (w 0x21c62b8859890df 0x21ce2e185c70f0d 0x52a43ac83d0905 0x1fb4329487785ce) (w 0x1d0c30848798946 0x9840c3814a8e87 0x21ee0df859d0b42 0x21ea43ec37f0905)))) (q (q (q (w 0xa9409e8305085a 0xf8409280bc90f7 0xfcc399412584be 0x97e2ff85d70ca2) (w 0x21740eb825504f1 0x29e053812487c3 0x1122328c8310e65 0x1f5c362483186ca)) (q (w 0x128a362c5bb05f2 0x186414e47d7896a 0x18662458738853b 0x95c05e487f8e7a) (w 0x95e33386ce817b 0x19f2367c5d90d29 0x220e35488818d8e 0xbea442c1990585))) (q (q (w 0x211e2dc81eb108e 0x1a7a3fec7fd0a71 0x1fe433e469f8d5e 0x1b1c34d467d8a72) (w 0x1fe6194802e8d8f 0x221e2d5882f05ed 0x16ac414c8290d35 0x222e12d82ee9113)) (q (w 0x1aaa446c6a90b1d 0x223e2c585a710b2 0x17223a1c74303a9 0x42f488918d6a) (w 0x64c0cd88938286 0x225e2af873e912b 0x1aa244cc6bd0d39 0x6640ea489b8d8e)))))) (q (q (q (q (q (w 0x1a7435e866e913b 0x1f0c14587808d3b 0x225e44b8740913f 0xbe2450c34909c9) (w 0x2451c1d10fea 0x9a22e4c5cb0b92 0x1aa410d85df0c1a 0x1a4642c86908b97)) (q (w 0x17f2452c55f0a91 0x1c2a30ec61d0d7a 0x1d3a453c2890516 0xb12454c7750332) (w 0x177431248ab844a 0x18962af85aa8bbb 0x1ae2456c1530949 0x176430948af8c36))) (q (q (w 0x223625a888c9163 0x18ba459c4b50b1d 0x1a5617d86950bb2 0x163a45ac28b0e5d) (w 0x118c42b47df8fbe 0x215e1ee857e88c7 0x1a0a45bc10d0899 0x22c433948b98d2e)) (q (w 0x16dc130857e9163 0x22f611282c09177 0x19fa45fc19909d1 0x230e30788c18d7a) (w 0x13aa462c3d7078d 0x177415f48c78916 0x232e0a982669193 0x272466c4b3093d)))) (q (q (q (w 0x7ac37548cf8686 0x7240f688d18e96 0x234636c88d091a7 0x16b2459c5b91165) (w 0xf4c23e48d589f2 0x2366147878691af 0x100418f8415061d 0xc7c20248db880e)) (q (w 0xf5423e48dd8832 0x1292470c3d311bf 0x19fc33884eb0726 0x17f42ff85d50bae) (w 0x1756245819903aa 0x19c233fc3bd08a1 0x1ff40e946718d5e 0xc3c22e847c8d5f))) (q (q (w 0x238e22e830e8ffb 0x239620a845b08f9 0xc3a473c45d0891 0xb41ce48e987b6) (w 0xe7c36f48eb804a 0x137c29c48ed8f06 0xc3a477c1cf0942 0x23ce20a88f18832)) (q (w 0xc3a47ac329080d 0x226c2c648f78852 0x23ee0a282ba91f3 0x152247ec8f308f9) (w 0x23fe2af858d1136 0x122c2ef869b0a89 0x168412e85808d37 0x116c47149018b32))))) (q (q (q (q (w 0x215642a86b29207 0x157c482c40f0b19 0x1dfc2458780920f 0x242e1fc847c9213) (w 0x1662486c84b0d1d 0x169c487c4b30aba 0x16e434786b90a72 0x17fc33988ee9223)) (q (w 0x177c2eb85d90d1e 0x9ac30686110c26 0x54c2dc828f096a 0x176612982b88baf) (w 0x16642ce818b09ad 0x18360c385a08bbf 0x14e2308c8b909d1 0x2154459449b8936))) (q (q (w 0x5f40b5467382a6 0x23be13f885584f6 0x864489c25b0609 0x18d248ac1470292) (w 0x18d618380011122 0x224629485250925 0x16cc48bc2610b05 0x246e44885549233)) (q (w 0x155248ec8af057d 0x8e413f491f8912 0x148c43e836c9243 0x248e11c82ce90fb) (w 0x51c14f816b04f1 0x249e0df8304924b 0x1212494c3dd0b6d 0x40438c492b8682)))) (q (q (q (w 0x7ac3a247198f36 0x1d16468851d0dc2 0xbc2496c4d10b31 0xcb2497c5b304c2) (w 0xef420049318676 0x24d61ef85529267 0x167249bc3b9089a 0x25a49cc5990316)) (q (w 0x354004493b870e 0xdfc226493d81a6 0xb24088493f88a2 0x8e42ad49418162) (w 0x251609f84829287 0x1f962dd87e50b19 0x196c36449478abe 0x252e2dd84371293))) (q (q (w 0xd2e1a583510c69 0xdaa4a6c41b0801 0x253e226844900b2 0x15fa4a8c5c105ed) (w 0xbda4a9c2590a9e 0x1452426c5c5109a 0x13e42724515870a 0xc1c40f864a92ab)) (q (w 0x109418743a5874a 0x108c47b44258856 0x1a0c34b865e8c97 0x1a0e1a784eb086e) (w 0x27404c801b007d 0x17443138642813b 0x15521abc00106ae 0x86c2ab46978472))))))) (q (q (q (q (q (q (w 0x176e2ed8654903f 0x248a40fc55d103d 0x5ec0b548f7835e 0x256636485ba92af) (w 0x16a44adc6bb0d7a 0x16ec12b865492bb 0x257e4ad85a684af 0x25860af82a904f9)) (q (w 0x1aee35d86bd0d91 0x20ea31ec63d060d 0x199c32a46c9827a 0x16ec35d85ac8cab) (w 0x258e09d84848d77 0xb144b2c5dd0da1 0x18cc30b49678b76 0x16ec13486d10c2f))) (q (q (w 0x25ae062828f12d3 0x25b61ff802b0801 0xc124b7c2810609 0x4a424149718316) (w 0x25d6204847c92e7 0x25de4b6832f07fd 0x177a4bcc40907fd 0x106c23e497b8836)) (q (w 0x25fe014816a92fb 0x16ea4c0c27904f6 0x51c4bf46cd8d9a 0x11f24bfc27904f6) (w 0x1fc42c74983870a 0x127a4c2c28f0fe3 0x60c13e4987896a 0x262e15182789313)))) (q (q (q (w 0x15524c6c0af04f5 0xc1a4c7c5750466 0x1a442d346398c72 0x264e163823e9323) (w 0x16da4cac4c50b31 0xc4420149978ae2 0x239e1ae88e68807 0x9ea4ccc18109ad)) (q (w 0x15742d5499b819e 0x267e299849e933b 0x154a31dc63b060d 0x9642c149a18912) (w 0x17d24d1c5530ab6 0x25da2fac3071072 0x13340a548398836 0x19863338660934b))) (q (q (w 0x16ea4d3c10f08a1 0x10544bb496592ca 0x25964b282c09353 0x15dc4d5c4690b6d) (w 0x26be105814a935b 0x10ea4d8c4090909 0x12124a4c5bb1292 0x16da4d9c48307b6)) (q (w 0xc9c1ff49b5907a 0x26e60a684a0936f 0x9e24ddc28905f5 0x16724dec27b0052) (w 0x5fc40949bf854e 0x2a605480bc9027 0x246205ec2f311a1 0x170c3f048d187be))))) (q (q (q (q (w 0x1d1617987448fc3 0x204248cc0cf12c1 0x170c3f448118b86 0x2586235847c8fd3) (w 0x24e0c5c10d89 0x174400045cf8b9e 0x62e680008ba3 0x50a00cc5e10031)) (q (w 0x17ac0a145cd8bd2 0x17a62f681428bc3 0x50a2f5c5ef0285 0x182c12841438be2) (w 0xc1e31b830684a3 0x9422ddc6d10b75 0x199c2f142518d7a 0x179631985e48bc7))) (q (q (w 0x622f3c6330bcd 0x1ad433440198c66 0x17be35a85f68bdb 0xc1a2f0c6b70bc1) (w 0x1a9c00043078d6e 0x17a635385e88003 0x17aa2f8c6a70c71 0x199432645eb8d1a)) (q (w 0x173e33285ce8bef 0x1742305c6650c75 0xf5c4a945d18c4e 0x18ce2e082f48c4f) (w 0x182a1f0c2fd07c1 0x11f231bc40d0816 0x404160463986fe 0x193624985528c77)))) (q (q (q (w 0x120a332c01f02d5 0x114c241466788de 0x1a3632d89588cd3 0x26d2353c34f1295) (w 0x2d42aa46b58a12 0x12f43f546b7878a 0x2bc47746bd8976 0x6f40d946d1800a)) (q (w 0x2cc4a9c2cf1297 0x1f8c31449c3800e 0x82c108814a938b 0x19163228396938f) (w 0x156a49ac3d51269 0x144a4e4c55507ae 0x26ae4d589cb838a 0x4042d688350879))) (q (q (w 0x15cc4ca49cd88aa 0x26861d389a0939f 0x19aa4e8c0af0789 0x4dc24149d38ba2) (w 0x16a24ebc46f13ab 0x271417d46918d22 0x276e0ee82f893b3 0x277617d87dd0b1d)) (q (w 0x52a4efc3a70aad 0x86c48f49e18992 0x1a36346843c923f 0x248a4f1c17b04f1) (w 0x11744be494b9296 0x279e195840693cb 0x16aa4f4c8590b55 0x18c417b49eb92b6)))))) (q (q (q (q (q (w 0x20d641a843a93db 0x177a4f7c82f0b55 0x52a4f8c3df07b6 0xbda4f9c2af056a) (w 0x7744b749c5938a 0x20d641a85aa92df 0x10ea4fac647072d 0x27de2d5863b0a82)) (q (w 0x19e24fcc0bf0809 0x22e432946798c16 0xc5c24583ed09ca 0x25524fdc3ad069e) (w 0x157c24587e11106 0x27f605580089107 0x1faa4ffc40112da 0x86227fc50109fe))) (q (q (w 0x254210cc305037e 0x16da280c59d0502 0x15ec2db4a019396 0xa042ae859c9407) (w 0x115408089f6940b 0x1b4605a86d093ef 0x101a503c311080d 0x6fc0a54a09804e)) (q (w 0x28361a784369417 0x24a2345c5d30d15 0x169a494c8bb07b6 0x13e42d34a0f90b2) (w 0xffc05783c89423 0xdbc3054a13880a 0x15e62bc8554942b 0x52a50bc38106d5)))) (q (q (q (w 0xb840a54a19841e 0x287610a83049437 0x101250fc0d513cd 0xdcc2724a218622) (w 0x174c33d437386fa 0x288e19183fe86fb 0x2842512c9351345 0xd9c2274a118abe)) (q (w 0x2a40794a27821e 0xb3c16e81b28153 0x160c406897e81e7 0x28a6195840492ff) (w 0x28ae16782550485 0x9a2516c325061d 0x18a417d4a2f8436 0x28ce06680089463))) (q (q (w 0x28d622780b3078d 0xc3422e835d11ce 0x28e609c8482946f 0x28ee0fa82970c65) (w 0x270a51ec31707d9 0x7d417a49c3816a 0x15ac2b484ff052e 0x3da51fc5ad0b56)) (q (w 0x1212053c0f5014e 0x142445d40f58832 0x290e1b5844e9483 0x253c1e380070166) (w 0x291e11c8278948b 0x6862f485f90341 0x9122fcc5090b6d 0x292613f827d04a6))))) (q (q (q (q (w 0x105e20f8417061d 0xc3a514c0d51451 0x2402213c42f084e 0x132c480442f87be) (w 0x16042ce4a4b8616 0x28d651a8448949b 0x166a527c2b70b41 0x1252528c57d0542)) (q (w 0x17bc0cf4a538a42 0x1a7c2a2419f8b9a 0x8dc13f45ef8d96 0x295e150859c94ab) (w 0x168252cc2610b01 0x29762648a5b8556 0x25f252fc45308f9 0x51c2c04a6186fe))) (q (q (w 0xeb451e4a6389ae 0x295a12bc257147b 0xf0c2ad4a578aea 0x299e106853c94cb) (w 0x29a61c283810891 0x105a535c465132d 0x105c53583bd14d2 0xc3c284899694d7)) (q (w 0x1ade35b855294db 0x1732537c2391301 0x35a538c4910bda 0xf4c51a4a738006) (w 0x61c26b4a758fee 0x29e61ac8a3494ef 0x29ee185857b0bbd 0x29f6041807f0011)))) (q (q (q (w 0x29fe26684c502d5 0xc3a540c30d14f1 0x151a501c4631406 0x22ea541c567043a) (w 0x284a542c30f0a0a 0x1132543c30b063e 0xc1c31f4105820a 0x18fe171814a860f)) (q (w 0x7d42e94a8985ce 0x5442504a8b83e2 0x9244044151897a 0x2a3e1bf88e8951b) (w 0x2a461e080d30801 0x8fa549c5730aa5 0x8f41674a9584aa 0x6760ce84ea952f))) (q (q (w 0x290254cc3d30791 0xeb41f74a41861a 0x2a761d683ec9537 0xffa54fc55f1099) (w 0x2232550c31f0782 0x188c161488d8fc6 0x106c22e8a349547 0x20f45424aa58c96)) (q (w 0x2a9e10d8278950b 0x20f2554c9f30b35 0x2aae24284830852 0xb0a556c5af0b31) (w 0x185c1354aaf8bba 0x2ace15a85a09563 0x2ad62ce83df14b1 0x166c55bc3dd0b01)))))))) (q (q (q (q (q (q (q (w 0x2aee130859a9573 0x2af62b5856909fd 0x2255fc1010875 0x1012560c029015e) (w 0x10742024ac38652 0x2b1e1cf86da958b 0xb3a564c2990ec5 0x130427f4acb835a)) (q (w 0x2844044acd897e 0x2b4614982f6959f 0x2b4e0ef81e50b99 0x2b56237846b061d) (w 0xa4417b4ad788fa 0x77c0f281428523 0x2b6e12a82ce95b3 0x2b761ee83d30aa5))) (q (q (w 0x238a56fc36314e9 0x2cc22448e387b6 0xf4c4e84ae1889e 0xc5c3228a3c93a3) (w 0x2b8e1728a1a8c8b 0x27760f684b513b9 0x1f9e2c787e70945 0x2b9611a85750aa9)) (q (w 0x52a4d0c9a112a9 0x2ba61698ae785a2 0x1b609381c300d9 0x1ca2093c1011109) (w 0x147439d4aeb8a56 0x2bbe293873695db 0x2352578c5230e71 0xe72579c885115e)))) (q (q (q (w 0x113257ac3290106 0x156c39e4af788c6 0x10be217859895f3 0x298e4808a630bbd) (w 0x129234ec69d0a89 0x1512458c26b1162 0x139a44dc7e11136 0x22e429c84a10396)) (q (w 0x2bee2dc86cf0fda 0xf6c2264afd8d82 0x9d41674aff861e 0x213e42782fa9603) (w 0x2254cca990809 0x96411f4b03815a 0xcba582c55b0aa6 0x2c1e20384010676))) (q (q (w 0xef42ad4b09877e 0x154c12c855a9617 0x8fc2ad4b0d877a 0x28aa587c3bd161a) (w 0x24fc57f4b118356 0x213e144884e95ff 0xbe2589c61d0585 0xf4c2024b15825e)) (q (w 0xafa58bc32911ea 0x2c660e8861d8c3a 0x9ea58dc323061d 0x5ac0a3817d048a) (w 0x53c4494b1d9492 0x122c2a24b1f82aa 0x2c8e0f786dc9643 0x14e2592c2250a91))))) (q (q (q (q (w 0x1674259855d0d22 0xc1c18e46918b42 0xc7644c8548860f 0x99a593c603039d) (w 0x7b44dd4b29844a 0x1fd63fa81ce9377 0x2cae1a0833d0809 0x24e412d82ff0571)) (q (w 0x16cc52c42b98b3a 0x281650285aa965b 0xd74227838509e9 0x2cc60e28516965f) (w 0x2cce58e80251491 0x288259ac61d03a9 0x7ac17c4a218812 0xf1c1ea844e966f))) (q (q (w 0x114c2274b39934e 0xafc0a68aa69677 0x2a9e30185dd039e 0x9aa59ec3d5078d) (w 0x122c3d54b3f9096 0x2d0e27c85a89683 0x22ca5a2c33b0661 0xa6420782fb0fba)) (q (w 0x18444947dd8b72 0x2dc08c406180be 0x122c2a340fd81fa 0x2d1e2b886969127) (w 0xdfc12a899309e9 0x13d24c9c5050b6e 0x2d262db8443058e 0x13b42da82c9089d)))) (q (q (q (w 0x1adc2cd881b1692 0x264c18784170682 0x15c42aa8553016a 0xb740a544ed95ba) (w 0x24e440d82531327 0x154c05a84ed0b3a 0x1b72276c5710aaa 0x2d2e3b48b49873e)) (q (w 0x2d3639880770dad 0x21225a7c41b0d6d 0x7b43974b518836 0x2d5622e844e96a7) (w 0xd04187841b0d6e 0x18040ea4b5795ba 0xb342798b5696b3 0xd0426b8147047e))) (q (q (w 0x13ce2aa8553016a 0x2d3a429c15310a5 0x2b741a0830f165e 0x26ee2e389ba96af) (w 0x171c0f68153109d 0x1cbc39b86f5018a 0x213e39d872b0e66 0x2d40a382c9047d)) (q (w 0x135c2798b570aaa 0x2d52279c3410aa6 0xad44274b5586ba 0x4a427a85070296) (w 0xd745aa8483059a 0x1494394864b11c6 0x206c1298429085a 0x155405a84f30b36)))))) (q (q (q (q (q (w 0x1ca2279c553077a 0x13cc5a7484f9196 0x13ce28c852115ba 0x13b416d847312f9) (w 0x177c1de830b0612 0x52c40d85190a42 0x2d449c859d04a6 0x13b627985550aa6)) (q (w 0x13d2465c44308f9 0x13b435b88cb038a 0x146429085df0616 0x206c129814b034e) (w 0x2d4279859d1272 0x16ea129c5550aa6 0x14a40b644ed9192 0xe7c398416d83b6))) (q (q (w 0x11141ea83c889e7 0x232e1cf86d69193 0x2d3e0b280cf04fd 0x2d5e2aa89c91019) (w 0x2d6e3bf83170ef5 0x16da5aec3d50789 0x5f40ed4b5f838a 0xd3c4e64b618306)) (q (w 0x25f4438847296c7 0x2d9e59584d896cb 0x2c1a5b4cb4b0ee5 0x19ac2474b6b8a52) (w 0x106443a448f8ba6 0x2db647984848cd7 0xf045834b6f8cce 0x114449f836a96e3)))) (q (q (q (w 0xc444fa865e96e7 0x59413f465f886e 0xede1db830e93eb 0x2dd6378855f0dd9) (w 0x124a3d7c55f0f5d 0x1d6a5bbc5190a36 0xe7c37e4b798916 0x277e2ae89de96f7)) (q (w 0x2df6374839f0f7d 0x1b5636a839f0e41 0x2dfe184830b08e5 0xad41824b818906) (w 0x2e1620787329707 0x35a5c3c4f90e71 0x76a5c4c40112da 0x80c0ae8b8b8102))) (q (q (w 0x16741a08998971b 0x26642d04b8f8b36 0x2e3c2c083dd0616 0x2e4e09484849723) (w 0x7b45cac4b50a71 0x834109814a972f 0x2e6e2a684949733 0x21225cec13f0909)) (q (w 0x132c29e4b9f880e 0x2e8e02c81109743 0x136629e851b09b1 0x20f25d2c25b0b35) (w 0x60c29e4ba78996 0x10a449685a10b5e 0x1cd25d4c4cd107a 0x1cdc3988a4513f6))))) (q (q (q (q (w 0x1cf4204851b0a3a 0x142420b87330e72 0xb7c0a08aaa9757 0x142429e82d51732) (w 0x11f4266864b085a 0x2eb616c814b1752 0x16725d7cba908f9 0x52c5d8c57d04b6)) (q (w 0x1ad43254baf975e 0x1ad65d784cb0b22 0x192a5d2c57d1749 0x2ea40a54bb38a12) (w 0x16da5d4c6b5174a 0x13dc5d54bb59766 0x14745a885190a7a 0x89413c872a96a3))) (q (q (w 0x17f441982bf0436 0x2e640bd8b4d03a2 0x1ca40cc8b5103ba 0x146439c851f0a3a) (w 0x1cf42ca857b0e5a 0x2eb40a58bb50ae2 0x2e945d486b5175e 0xd3c39a46b58d6a)) (q (w 0x2e9643f873696a3 0x127a5d4c34f0879 0x14197469d8d3a 0x136a5d5c3c91426) (w 0x136e2cb818b0682 0x1cba5d6c19909cd 0x131c1874baf827a 0xd401987ea976b)))) (q (q (q (w 0xd609e84828067 0x9e25dbc13d0909 0x1fbc3664bb9854e 0x40434647ef8916) (w 0x1dd420786f88d1b 0x1bd4207873e9777 0x2efe15385a0977b 0x8045e0c2a30609)) (q (w 0x153c05a82449787 0xe9c2ad4bc584b2 0x2f2612c8278978f 0xc3a5e5c4f30e75) (w 0x111422e83ff067a 0x22472c47d11ca 0x20a42d44bcd81a6 0xffc19e8976979f))) (q (q (w 0x9e4056824497a3 0x75c13c4bd384fa 0x2f5e068873297ab 0x16825ecc4250909) (w 0x120a5edc3ff067a 0x11bc5ec4bdd88c2 0x2f8620c88e297bf 0x2cb24e8c3f913a1)) (q (w 0x2cc4644b2d87be 0x2f8e2e082f89193 0x2352312c5bd0c49 0x11d454d48d58b7e) (w 0x27d606a89f49537 0x2b4251ec4771479 0x170c5cb4ad18b7a 0x2f6e20f8bda972f))))))) (q (q (q (q (q (q (w 0x2bca12bc47704ad 0x170c3f94af38b7e 0x251e2de89468fe7 0x221a341c4770d05) (w 0x108c55248878b82 0x1a462df8690954b 0x22e04580030119 0x23606d800501b9)) (q (w 0x2a1a06dc4751539 0x14ac5b540dd883e 0x28462e18a1088eb 0x2c4254ec5c1166d) (w 0x11dc3534b11800e 0x191623c86448d4f 0x27724fdc47913f5 0x106c5b249dd8b8e))) (q (q (w 0x27242c18554966f 0x28260118a0896cb 0x4425b5c1651491 0x12825f2c003000a) (w 0xa7c0a54be78916 0x26fa5f5c2a317d3 0xc5c2514bed8c96 0x2fc612a827a97df)) (q (w 0x2fce122800502d5 0x2fd63cc83170f79 0x9f25fbc32f0809 0x28f43994bf98046) (w 0x59e0b38b8e97f7 0x1b5a5fec13f1195 0xe7c3c74bcb9796 0xe7c3774bff8dce)))) (q (q (q (w 0x1b5a601c7971803 0x2a3c2414c05827e 0x1ef425a87d0980f 0x302e49a86b69813) (w 0x18f2606cbfd0e61 0x12bc2aa4c0f8ac2 0x304e0bd8bd29823 0x1f324c8c9910a71)) (q (w 0x16b260ac7b9096a 0x30662d58c17957a 0x306e3d1855f0f4d 0x9ea60ec34f09d5) (w 0x2f5c37a4c1f81a2 0x308611c8b5697af 0x308e5b281610925 0x23ca612c4b30a79))) (q (q (w 0x145c27a4c2788de 0x16aa614c36716aa 0xe8c27f4c2b8cd2 0x29bc0bd8a46985b) (w 0x1bb41cf8794985f 0x182a619c7c71863 0xe7c3cc4c358746 0x30e6118814a986f)) (q (w 0x152a61dc3d70b01 0x30f646a848b1052 0x1f1a61bcc370de1 0x1ec261fc7cb0abe) (w 0x11f2620c72508aa 0x1b5a621c3590c96 0x157c3b14c4589e6 0x122c4c347618ec2))))) (q (q (q (q (w 0x31261ef8a62988f 0x12d42c54c4b92fa 0x313e059855a989b 0x46405b80b900c1) (w 0xef42a940618236 0x314e1de896c98a3 0xc1416982d11431 0x31561b389a69433)) (q (w 0x315e16782db1871 0xd24529ca5309e9 0x316e05582ce98b3 0x8e4523802904f5) (w 0x57c61c827a98bb 0x1440044c5f8052 0x1c3a630c0230156 0xcec4744c6388aa))) (q (q (w 0x2f3219dc401080e 0x2e942a348e993ea 0x2f360128bf8974b 0x362190c3210739) (w 0x16025fcc41b085a 0x1bd22c0c2390462 0x7bc36b4c6581a2 0x31a6069827a98cf)) (q (w 0x9ec13e81611871 0x31b6414862498d7 0x256e2de895b0c49 0x1ae421d89df0b55) (w 0x277e40087e30cc2 0x31be43f84b50941 0x1334638cab9177d 0x31d618b873098e7)))) (q (q (q (w 0x31de2cd8ab70b41 0xc142408185014d 0x2bf42d440a7827a 0x13e42df855f096a) (w 0x2bf61128268830b 0x52a5e7cbcf0a8d 0xe5a63cc2a10556 0x14f2324c8010c92)) (q (w 0x844266859b0b62 0x15c42cd4c7b9512 0x2eb4461826698fb 0x230e112848b02a6) (w 0x130c1ba83cf0cf1 0x152c2a3833902ee 0x73c25084a509d6 0x211424581991186))) (q (q (w 0x226430988b90fda 0x54c11282670c1e 0xb9c4f98c7a8c1f 0x1d4c0cc875c8cf3) (w 0x31ee080870e9187 0x1ce263fc4770e61 0x2c9c2dd4c818332 0x1d8c0a987ba964f)) (q (w 0x24fc19d844c9907 0xde431a4c85877a 0xcf41a087d2990f 0x241b28bd09913) (w 0x1f4c2ab84a9015a 0x2a3c1ef893518a6 0x321433f8c89061e 0x322e1de844d127e)))))) (q (q (q (q (q (w 0x2e5a646c5bf0d99 0x247a34ac1ed0d2a 0x162c40584a10aba 0x247e3ed882d0ce2) (w 0x9f2647c1ed05f1 0x88c1364c9198be 0x145e1c485169927 0x35a64ac4c91565)) (q (w 0x1c00182b10542 0x2c961d68b248563 0x1b6646986d90f05 0x200c3ae81530f69) (w 0x17143e448d383a6 0x13e45d64c978b8e 0x276614589d89933 0x100264dc2390aad))) (q (q (w 0x13c40d94c9d815a 0x52447d4c9f9122 0x2a8e551843c91f7 0xf12650ca8b0d49) (w 0x80c0a54ca38da2 0x32842b64ca583fa 0x15ac247456d849e 0x3c0ac4ca18abe)) (q (w 0x52a0acc1cf03a2 0x161c2d44ca782b6 0x54c25045878a72 0xb640a54ca9896a) (w 0x22e42734cab85ba 0x32be262859a995b 0x3232658c42d0b39 0x16ea659c4f9195a)))) (q (q (q (w 0x1af42504aaf955e 0x21241b18650996b 0x156c4e483c4996f 0x16b4270843c9973) (w 0xe9c2ae88349977 0x1e841cf86e2906b 0x32fe2308a38997b 0x29e6186845d14f1)) (q (w 0x1e2a660c66911a9 0x109423e4cc3873e 0x15be1e7856e998b 0x2592663c45f0ca1) (w 0xce42614cc9844a 0x14e2665c4a1094a 0x11743254ccd89f2 0x33462428483199f))) (q (q (w 0x11742124cd3827e 0x13b60cc84ec99ab 0x11bc66bc64b0909 0x15bc2a54cd98906) (w 0x1a94246856f8a8e 0x12362e685d30bda 0x17b654484c91551 0x8fa352c191039d)) (q (w 0x4fc5554aa9816a 0x148424b84b099b7 0x337e0cc82be99bb 0x2a32670c2331301) (w 0x2a3616182bf0142 0x2e42659c48b1965 0x152a671cb8f04b2 0x32c0044ce58916))))) (q (q (q (q (w 0x31f41a08a7699cf 0xd042ce4a778be6 0x33a6528857d09ae 0x140a675c2330af1) (w 0x7b4362468b8d16 0x256446084ea99db 0x96c13c4cef8916 0x11844ea4cf184aa)) (q (w 0x243e48785a899e7 0x22fa52fca5f11a9 0x192c24048bf869e 0x33de09d848299eb) (w 0x2c4e0cc8b131005 0xa9c26282071301 0x1c8c2af872699f3 0x33ee1d688a48e47))) (q (q (w 0xbc267ec5570e79 0x25a67fc2cf037a 0x182411749db93b6 0xc5c456422f8c16) (w 0x27a62ae89e89a03 0x1672681c3df0b01 0x2b2437b4d05965a 0x236437d46f7914e)) (q (w 0x31437a46fb914e 0x23662b886b6914f 0x2b262b889390295 0x228a683c3170fdd) (w 0x285a684c1eb00ee 0x1ce2277c05b09de 0x285e39e87371a0e 0x1cac39f828b1389)))) (q (q (q (w 0x342e2b8873c9a0f 0x1c5a686c21b12c9 0x2f4a687c78d0202 0x13142d04d1182c2) (w 0x345661c89809a27 0x345e00180050225 0x45600180050229 0x1f0a2bdc57b0b39)) (q (w 0x133441048a99152 0x1d0e3a1826c9043 0x1672676c5c719d9 0x33c6734d198b02) (w 0x99c0a9873699cf 0x34762ba859c9a37 0x16825f7c15317dd 0xb5c0a548cd919a))) (q (q (w 0x5fc3324d1f85b6 0x155405a881a8ccb 0x1c41ce481b8aa6 0x348e2ba859a9a43) (w 0x151a692c15317cd 0x1cea693c225112e 0x9842aa4c6798ce 0x34ae40287389a53)) (q (w 0x34b63b981990f7d 0x34be0cc8aa70b75 0x2a606880a9183d 0x1dca59ac1991669) (w 0xe7c3784b239646 0x34ce5fe873a9a63 0x5ec0c38a4718e1 0x20aa69ac2a3028e))))))))) (q (q (q (q (q (q (q (q (w 0x33c45e94d378546 0x1e9460d85aa9a73 0xb940a54c1b8f4e 0x249a69ec71f1a77) (w 0x263c0a54d3f826a 0x291c53782d3095e 0x13c44a54d41854e 0x1b440558a971286)) (q (w 0x9ec0b080d9000e 0x350e11c8a4718ba 0x3626a2c0231241 0x9ec2ad815f0786) (w 0x2c1a6a3c2a31316 0x352613e8407005a 0x1f4a6a5cadd1345 0x155c256880d07ba))) (q (q (w 0x253a1eec3bd16ae 0x3536406830d07be 0x26fc2cd841f09ad 0x34fc50d4d4f854e) (w 0x51c611898a9a7f 0x308425784929847 0x8e413d8921054e 0x148428c8d4e9aa3)) (q (w 0x112e1a4844a9a9f 0x1f1a288c5110715 0x1f126a9c7cb128e 0x1f226aac7770332) (w 0x1eec3e188a91966 0x2c72659c7d10f9a 0x355e3688a49005a 0x3452688c1471a21)))) (q (q (q (w 0x1f2268ac2a705a6 0xd045264d539aa6 0x8c463884d70616 0x31ca526c2a71302) (w 0x1012639c2a3028e 0x82c29e4327864e 0x27442a94d598a16 0x2e3a6adc5710be6)) (q (w 0x9641224d5d8ae2 0x353e4c08d4f1abf 0x24a41c082e70a25 0x52a6b0c3fb073a) (w 0x35964c08d638466 0x7246338b4d1009 0x35a629387309acf 0x86c39a8b0b1a8d))) (q (q (w 0xba455784ed18f6 0x2ddc6b287390332 0x1cb40e482e70a32 0x35ae6398d149a8f) (w 0x24c601583fb1261 0x2f4a6b6c4c5177d 0xb40b54d6f9722 0x83c67082ee9ae3)) (q (w 0x2f4a670c305124e 0x224a5f9c98117e6 0x35ce3e387bf187e 0x1ee43da855f1685) (w 0x52a6bac7b70f7a 0x13e44af4d7782c2 0xb442578b649af3 0xbba6bdc239148e))))) (q (q (q (q (w 0xd940044d7d828a 0x360655d8c709aff 0x1c6c38f88bf0e2d 0x9fc2578b569b07) (w 0x1bbc03b87969b0b 0x71e0e385169b0f 0x29a28bc1c90db1 0x171c3ff40a78566)) (q (w 0x1ffe2668cf88db3 0x31ca5cac5c31729 0x96c5f84c738cf2 0x1a562e3869497e3) (w 0x612638c2a718e1 0x11dc32441858916 0x11e623c8a168c93 0x28fa030c12b00c1))) (q (q (w 0x11dc5d44a178b8e 0x26ae2bb89aa88ef 0x14b24ecc5c513b1 0x35cc3db4a3f873a) (w 0xc345214ba98f92 0x290e5b983c707aa 0x282650480271531 0x2f0254ccd7f089d)) (q (w 0x40438f4bc1841e 0x30b267cc4ed12ca 0x14e42b585690536 0x3092616c5890b1e) (w 0xc5c401849f03ba 0x2d0c3a04c2580ee 0x1ae444b873b0e72 0x148439b4d738fc6)))) (q (q (q (w 0x35cc44b873b0fe6 0x1bd26b9c73f0e7a 0x35cc3998d89881e 0x53423c4d738e7e) (w 0x86c28e82790e62 0x1a7c39b887f0a8e 0x1f94140851b0d96 0x1cf46b988970a32)) (q (w 0x4f439f87331b12 0x2e54577873088f3 0x1cec63384f9073e 0x31d439b4aef8dae) (w 0x2bbc28d851d18eb 0x14842918c7495df 0x2032577caef0e72 0x113413d855708b6))) (q (q (w 0xafc07c87350436 0x1cb40cc8885024e 0x30b2406c7391aa2 0x1cdc39d8c67096a) (w 0xe9c40685210a32 0x2bbc1f983ed017e 0x19542ee868f0d52 0x1d0440085bb0fc6)) (q (w 0x1cfc37a840f0dae 0x9ea406c7330e1e 0x103c3864aef85fe 0x4e440684789aa3) (w 0x13aa406c13d027e 0x1cb40cc89670a86 0x112407c834905aa 0x1cd41d3845f089a)))))) (q (q (q (q (q (w 0x200432a8a9b07de 0x1cf439c86cd1172 0x35ce606873a92cf 0x319c28e8c250e61) (w 0xc546074c258dae 0xd541d680db0bde 0x1dc03985d10c86 0x13dc1ba8c2503a2)) (q (w 0x1b5c43f8cef175a 0x195439986f5081e 0x1fb42dd86031002 0x66439e86cd1172) (w 0x149c6b340738e72 0x1cc39b86438a36 0x180c09f82d50e5a 0x30c06087390b76))) (q (q (w 0x203439f840f12ce 0x1ce399813d0dea 0xe7c4b3c5230e61 0x1b5c03985190e76) (w 0x117c35b4073827e 0x13dc2ae89ad0b6e 0x319c39d8b950fe6 0x303e17f8d46935b)) (q (w 0x103c2498737135a 0x1cc16a87e30d1e 0x1cfc09f813d0dea 0x180c321880d0e66) (w 0x4fc39c82d50b76 0x148c6b94073901a 0x1cc406c5190c87 0x112411d8ba280e7)))) (q (q (q (w 0x2bc24d6c55b089a 0xe7c29c873109f2 0x2bc63a086d718ce 0x12cc36686cf0e76) (w 0xa9c0e48d6b1b02 0x3092677c073027e 0x6645d68aa709ee 0x35ba612c73910fe)) (q (w 0x14646a3cbed04c2 0x27dc39a8c25146e 0x22e433085dd0d72 0x1cdc38788450fda) (w 0x1f8c3a0873d0e5a 0x33bc36688010b76 0x1cc09f8139054e 0x1cec2598ccc984b))) (q (q (w 0x1d041538d8118ce 0x1b3436787390a36 0x3094039813f0a42 0x148c6064c258e66) (w 0x74c2918b4c999b 0x1b340cc88450e72 0x2f4c396814d164e 0x4fc1718c6705aa)) (q (w 0x30940398679054e 0xa9c6a18d40984b 0x86c6be898099df 0x1cb40cc82bf131e) (w 0x124c2dd85dd0e72 0x4e440682a70392 0x1cc43d8c2519de 0x146c633480d8392))))) (q (q (q (q (w 0x1ce43968199154e 0xa9c40685210b76 0x21ec6128cef027e 0x34ba406c1c900e6) (w 0x263e39c872d18ce 0x16dc4c785050c95 0x19e42f9857108f6 0x7246128cef101a)) (q (w 0x1cc43d813f054e 0x203666186e280e7 0x10c2612cd3715d1 0x1c4a4d9c4851366) (w 0x256a389c76d08aa 0xd044d94cc38cd2 0x33be0e284850a7a 0x34be3f889471811))) (q (q (w 0x1cd439e8c6312b5 0x1cfc66187409a83 0x25126a1c0730e7a 0x11745ec4d6b88a6) (w 0x330c39e4d6f99ee 0x34d40a54cc38e82 0x31c269ac1bf05a2 0xbba6c0c147030e)) (q (w 0x12ac2cd4d3f9a7e 0x9541308cf11302 0x6fc0e482191a7e 0xa9c1828d811a6a) (w 0x166a255cd4300e6 0xa9c12a82610ffe 0x31c42628bf28fff 0x34d46c084ab0ffe)))) (q (q (q (w 0x7246a182a7060a 0x304c0a544ab80e6 0xc5c3d44c13860a 0x304a69fc3f31536) (w 0x12ac17182d505ce 0xa8c5444c1380e6 0x21da255c4ab1826 0x350e1718c139a6e)) (q (w 0x13a40ac83710be9 0x1faa0acc4f90332 0x15a426084bf0742 0x241461683a18ad6) (w 0x1ddc3b98bbb0dba 0x1a3c3b586f90eea 0x5622fac7e30d52 0x130425a84bf0ad2))) (q (q (w 0x23043f887e51812 0x26c4366884512b2 0x13e424d8c988ed7 0x2c9c3b587d10f76) (w 0x23043f1868f0332 0x103c446449b92b2 0x126c3e187050f6a 0x1e7c27c8b948937)) (q (w 0x126c3d387a50f3a 0x123a24dc7e30d1e 0x13e464c8811101e 0x1ae43478741091f) (w 0x12644ac88c10fc6 0x1dac2938d868ed7 0x1dae36688451006 0x103c48283a10fe1))))))) (q (q (q (q (q (q (w 0x1f143cf86e90e0a 0x98c24d876b0f86 0x17d439d87e30d52 0x1fc425a8bfe8743) (w 0x1b4e5bd86d28beb 0x1b4c2fa840f1019 0x35ec61745f59806 0x1dcc27687be8da7)) (q (w 0x1cc5e0898e8ed7 0x72425582fd0da6 0x33c460889808f4b 0x6fc0a5823304c2) (w 0x72425582fd1007 0x9846088cf0901b 0x1e944064b7b8466 0x120c2298c188f4b))) (q (q (w 0x19c02e480d8666 0x1094045800906c2 0x300a033c0a71232 0x63c03389b3101a) (w 0x16ec07c86b9154e 0x148c0e489650fc6 0x86c0398bc102e2 0xbbc61b84ab0476)) (q (w 0x5ec4c581bf028e 0x148c0398bc116d2 0x12ac17e86d30f4a 0xfca033c1dd0392) (w 0x1b2c428808b9362 0x1e843db8793062e 0x5ec13e80bf00ce 0x148429182fd00e6)))) (q (q (q (w 0x1e942908d650f4a 0x12ac0e482fd037e 0x29e1698bea80cf 0x1cc03383050e5a) (w 0x1304406809c8da7 0x1e7c382840f0fe2 0x1f8c35c868f091e 0x126c24c89591182)) (q (w 0x14fc13183a10e7e 0x1d040e181b70502 0x29c36982a317d2 0x19c18282a50956) (w 0x2b3a1d0c73b00e6 0x13b40cc82c3101e 0x11642d6448f89f2 0x12fc566860b0937))) (q (q (w 0x15ac2b487f10286 0x34f43828905081e 0x1ae4354848f0f3e 0x1e964ac88330fc6) (w 0x13b4161824d159d 0x1f146aa870d120a 0x78c39f87a50f4e 0x244c29f826303d2)) (q (w 0x1aa415282a30502 0x29c4ac88330fc6 0x7a62558073060a 0x2843f881771011) (w 0xb0c0db840f0ad6 0x1dac0a58707120a 0x1f243e587a11a5a 0x1aa441983a103d2))))) (q (q (q (q (w 0x98c36987e312b2 0xa8c14089130a7e 0x19c18280a7054a 0x2bca050c4ab00e6) (w 0x233c04e41e98202 0x70c2fa809d890a 0xa94151828117d2 0x148c0398067060a)) (q (w 0x182a1d0c0a10a42 0x16b42fac14308b2 0xec41a8868c8da7 0x30c2fb84590b92) (w 0x50c2e687eb0182 0x15ac2b483f307da 0x1f9442884bd0976 0xc5c36587210fe2))) (q (q (w 0x1e4c0db82e5081e 0x1dcc0a587070f6e 0xe843e487cb0f42 0x29c05085210a46) (w 0xc1414082a3054a 0x14fc03980671226 0x200c18240678956 0x12ac03380731a6e)) (q (w 0x33bc0a540a18392 0x28414f82a505fa 0x19e03380731a6e 0x2863cf840f0e09) (w 0x120c22f88d10d6d 0x306249848515ba 0x149c3b58bc11695 0x262c10d82d50182)))) (q (q (q (w 0x1cc151830502f6 0x1eaa060c4ab00ce 0x30442184ed19f2 0x5ec4c5821b05d2) (w 0x1cc03382a3060a 0x30603382e310ee 0x30e38e81010f51 0x343c06183170115)) (q (w 0x1b2c4b288510e32 0x2fc5b4848308be 0x5ec4c5827d0436 0xa8c5e0830505d2) (w 0x148429182d500e6 0xb8c43b80670182 0x19c1718c1300ce 0x14a4394406780e6))) (q (q (w 0x2e5434987e080e7 0x30611b80088117 0x30521a8c48b1135 0x1c0a1d0c7f11a5e) (w 0x1cf21d8c79d081e 0x1e9a255c7410abe 0x149439445f79aa2 0x1c24312870c8d1b)) (q (w 0x1a4c2078c1a8d27 0x1f8c35c847d08a6 0x147c39446938812 0x1c8a38cc0670e13) (w 0x1ebc2d685a908aa 0xf8439447238b52 0xe846a9476b80ce 0x1f0a349c6930743)))))) (q (q (q (q (q (w 0x1f8c35c85251982 0x1ca434987d10f92 0xc14152828100ce 0x1ca429484790ed6) (w 0x244c0a5447980ce 0x1a4e69b8729040e 0x11e6033870908f1 0x1ca23b5c2d116c9)) (q (w 0x8cc5ea479f90ba 0x19c23c87290f3e 0x1e962048a5e88f3 0x17de44680a10bee) (w 0x7cc0a183791869 0x1ce436b88d5185a 0x1ae4354868f0536 0x12d42b486f50fc6))) (q (q (w 0x93e44687f3049e 0x1cfc12787a50141 0x4fc39b873b0e82 0x1ca429287e30d72) (w 0x1ca4294813d00ce 0x216466040a180ce 0x93e25a858f0d56 0xa6e05084790609)) (q (w 0xc1410081fb1435 0x11e6295879683f7 0x17d23d7cbc115c5 0x2af40a585ad036e) (w 0x12fc2b585690e3a 0x163c2c6888d0982 0xa6c140829f0546 0x17d63f186b90d52)))) (q (q (q (w 0x1f0c27c86690b59 0xa042fb83b08fe7 0x14943f9829b0bea 0x1ca43f186b90142) (w 0xa042fb43b180ce 0xec43e887bd0536 0x1ca43f186b90a4a 0x26c444643b180ce)) (q (w 0xa7c1518d3a8beb 0xec43f9c1fb0bef 0xec605080670e52 0x6dc35e84fb0935) (w 0x52c2c7856b0ad2 0xa0414f82a3120a 0x1ae435487210536 0x1efc3db87cb0fc6))) (q (q (w 0x103c03387290a4a 0xec43d087c90e0e 0x28403387290fe6 0xa941f083048537) (w 0x1ca405085290536 0x308c4c040a180ce 0x124c11c8c210a3e 0x1c64050429b8a32)) (q (w 0xec63478af08143 0xec21f0c9b904f1 0x1cdc39f87e3096a 0x126e09f83b18e76) (w 0xec624d8a190761 0x1cfc39b84b515e1 0x29c1d847198e76 0x124c3b543b18e52))))) (q (q (q (q (w 0x8c465347f38472 0x200e169827b04fa 0x1c8a404c39f0dcd 0x1c8e27c88d51676) (w 0x30c42af848b179d 0x31bc39b480d89f2 0x9e40a6880f8e76 0x19c442e82311137)) (q (w 0x203439c485d8d96 0x9e4295821b1752 0x1ae46ba89591132 0xb4409f8ca70fc6) (w 0x1cfc169885d060a 0x52a406c3b10e82 0x29c406485d85a6 0x203618889f8814f))) (q (q (w 0x124c05382390ed5 0xc1a053c3b10a4a 0x122c3e243b18ac2 0x2d450384a28ed7) (w 0x2f4c122814d04ea 0x12d444d824584aa 0x32d244dc6cb0ce2 0x17bc13c83cd029a)) (q (w 0x13f4245821b043e 0x1dcc4ad85a909f6 0x1f1c61f87bf1752 0x22643388d751136) (w 0x1f8c4ac86cb0d72 0x19c412283e09137 0x1ef4604848b0d96 0xf863e787cb0f8a)))) (q (q (q (w 0x128425c84b70fd5 0xdcc0ca8d39029a 0x16b427385670aca 0x1ae43f688b90b52) (w 0x1f8c64684f90916 0x1f243dd87750f86 0x29c1f0889b0f9a 0x4e424241958142)) (q (w 0x157c52f87c087c3 0x162c1d084090d72 0x1f3a2b2c7e30d52 0x12d42c58565112e) (w 0x65414087e30d52 0x1f8c35c8d748acb 0x13ec22c895e9137 0x87c1f086bd0e42))) (q (q (w 0x2ea43b9858b0822 0x1f2c61f87bf0e0e 0x6dc44d85650f8e 0x1aa444c84090296) (w 0x29c3f189590742 0xa8c152829f0502 0x159c3f542a5832a 0x16b42d4837307a2)) (q (w 0x122c27c84b9096e 0x22e43f186b9036e 0xe3c23c43a1991a 0x22e427283a1093e) (w 0x323427c848b0fda 0x1eec3e18cb30296 0xa943e687d10f92 0x29c0ca829f0546)))))))) (q (q (q (q (q (q (q (w 0x15746288712832b 0x2c8a152c5a90b5a 0xc1424782a5026a 0x2e5440881dd03c6) (w 0x1d0439c853f09f2 0x16ec2ee849304c6 0x4d63f186b90d1e 0x181430583a303f1)) (q (w 0x22340ba85e90286 0xbbc0db8a5f0812 0x15ac46a83d106f2 0xbcc09c84f90b52) (w 0x15644e88a5e83c7 0x31440f1823304f6 0x77418285a90aba 0x1ce405084f9172a))) (q (q (w 0x1a3c35c81350e82 0x29c24980a10fc6 0x314209ac737032a 0x16a43d481e38aba) (w 0x2a9a0fcc5ad08aa 0xe8639482a58332 0x169a09ac1350e75 0x1e921d1c56908ae)) (q (w 0xa043f1888d0d72 0x115e3a08739026a 0x1ae40fc8d3b0e39 0x1ef43da84f90fc6) (w 0x65424980a108ae 0x1cec09a82a3053e 0x16a40f18c40826b 0x7741d041e38b5a)))) (q (q (q (w 0x16ec09c830503f6 0x1ae40f185f70eea 0x1f0c27c80a10fc6 0x65409a87d10f92) (w 0x35f209ac0a70926 0x6561228981028e 0x32343f684b50a4a 0x29c09a80a10e6e)) (q (w 0x245417741e38e76 0x7e62928ce1124e 0x1b3c0fdc13f0e31 0x7e439d83a1991a) (w 0x29c0f185250e52 0x4fc69840a7826a 0x29e053874083c7 0x1b4a0fcc45312b5))) (q (q (w 0x12fc2b4856b157a 0x1ae43f887e50982 0x52c0db89b10fc6 0x25da22bc5f50e3a) (w 0x11e61de88e711e6 0xa7c14083a108ad 0x149439480a70546 0x17d21d0c73b026a)) (q (w 0x1f2c3de879903c6 0x29c14085230742 0x4e45b740a7826a 0x29e39f80a1014e) (w 0x1cec05385271819 0xe861518d10826b 0x148411c8c2315d1 0x123e1de844888af))))) (q (q (q (q (w 0x1c3c39a845503d1 0x101a0f4c72d0e72 0x35341388553095a 0x1d021eec3bd07ba) (w 0x149c5e544fb9a82 0x225c4ae4559814e 0x1d0439c873d09f2 0x159605385210e76)) (q (w 0xbba2f4c1e90e75 0x17d618281bf16f6 0x1ca21eec52107b9 0x149c1ee87410bd2) (w 0x159429084570bea 0x14a409a80a70142 0x288c18740a7814e 0x4d43d7855887bb))) (q (q (w 0x43c22640a7814e 0x244ad84fb08a6 0x1cf413d8c6901aa 0x151410d83a705fe) (w 0x1cf444b887f0a8e 0x14644ac88990e6e 0x4e43a080a70142 0x112a09ac0a7184a)) (q (w 0x13ac225c0f9074e 0x122c0cc88850bde 0x256446085bb0bba 0x1cdc39c84fb03f2) (w 0x1cf4394855f0e5a 0x29c28c87410272 0x4d639f8cc3026a 0x4d20fcc4550c49)))) (q (q (q (w 0x2aba09ac0a70a36 0x1ce439a819918f6 0x28944d644578e5a 0x124c22b84fb877a) (w 0xa6c39480a10a32 0x4e4050c135014e 0x34dc57180a0826b 0x29c28d80a7026a)) (q (w 0xb54050c0a70a3e 0x15fc234847c814f 0x242c224413590ae 0x115e22f89ac8537) (w 0x115a2a2c9e31301 0x1a41c54457877a 0x20f400483990a1e 0x237447a840711b6))) (q (q (w 0x9c411d854f0296 0x4fc4c7872880d3 0xe6605382ff0c86 0x19c2acc66b0909) (w 0x19e05083990e52 0x1bd4387812b0dad 0x159623884828733 0x52a2fac2010609)) (q (w 0x181617385f79786 0x17de17382e30bed 0x3112305cc7b0e69 0x17dc033813f0a56) (w 0x19e39d80a100ce 0x87c14a80b904a1 0x13ac1ba868b0ac6 0x7840f38199175a)))))) (q (q (q (q (q (w 0x1ce437a86d710fe 0x2d34695870f0e7a 0x1ca429785a30a3a 0x146409f813d0272) (w 0x1cb439b873f1182 0x7862dd89590c06 0x2840f0813d181d 0x350c053872900ce)) (q (w 0x19c28f80670142 0x16449e8406814f 0x115c2268449095a 0x2a220f0c3bd08be) (w 0x146c03341e79782 0x2d0c3a44067814e 0x1d1c3f086ab10b2 0x1d2c3a7874d0abe))) (q (q (w 0x9461888986814f 0x218214ac23b18d1 0xa644ee44ad81a6 0x17de5a981ce8ac7) (w 0x189611c88551241 0x190e1b383650a59 0x6bc5298b2f1661 0x6be24a810f0c86)) (q (w 0x190e13f80b51491 0x2952335c5230f01 0x113a369c23710aa 0x16c34b8cb90b66) (w 0x1c4e47b82cf0926 0x52c0ad8b61148d 0xb3c16c82dd00a2 0x1c4a3a3c2390356)))) (q (q (q (w 0xff41ce47138472 0x1c4e00387128e93 0x1bd23a5c7f505f1 0x1b623d2c9dd0532) (w 0x8ec53247af8c62 0x1fd628e87308f8f 0xf4c5fb481184ae 0x339242ac3c90616)) (q (w 0x21545834857875a 0x1cc4353873890ab 0x8ec368855a90c3 0x233e28c87809137) (w 0x1f3c6aa88c70f89 0x2d44c648c78f7a 0x242e3688b1c920b 0x23ba48acb5b0ef1))) (q (q (w 0x147c58e493d8a3e 0x26360588c4e92bb 0x263e39c84770e61 0x30724d6c5190e71) (w 0x87c58f49b38916 0x278e10d8bc69373 0x21224fcc41b1451 0x27e64fc8a078a4e)) (q (w 0x288e230811f0905 0x111c4754a2597ca 0x148c249855b04fe 0xac1ce4a5593f2) (w 0x250c52a84470046 0x212429184930472 0x2bea52ac9f9144a 0x18ac3178859121e))))) (q (q (q (q (w 0x7b42dc84f905f2 0x243e663847c8c5f 0x1ce439d887f0c5d 0xb2413c462f8e6e) (w 0x1cbc15382d11722 0x1d0424281290c5e 0x295453c864b121e 0x14ac29187290a3a)) (q (w 0x27e64fc8a251092 0x106c200844512f9 0x19444fcc9f901aa 0x2484464897c944b) (w 0x1004202802d022a 0x27e451280d50836 0x186c10d8cde822b 0xbe40a6862904fe))) (q (q (w 0x1d2e0cc85b90e96 0x113a4fcc3590c95 0xddc08e4a259886 0x13a411683550496) (w 0x2204304864119be 0x173c00085e70bba 0x3ec07f86c30d72 0x2bcc0cc84f911aa)) (q (w 0x4a4387872d0e76 0x11843a0864b090a 0x2894229845f08ba 0xe34219800b0a7e) (w 0xa9c6a340019092 0x3fc317872e81ff 0x12143a08129023b 0x453c864b121e)))) (q (q (q (w 0x98c291851d0e72 0x21242958729022a 0x326427c867c8003 0x149c000422d8b72) (w 0x47439440019092 0x192c24281290e82 0x1344526872e823b 0x116c217830f0c5e)) (q (w 0x243c094874108fa 0x252c53c864b090a 0x14ac291851d0e52 0xc00088490a4e) (w 0xc943fe4001822a 0x106c20084050766 0x1944000c00101aa 0x92e63f8734822b))) (q (q (w 0x35420d84050652 0x1bd2000c001022a 0x120c09481330fba 0x1bd208ac46103da) (w 0x7b43a587dd019e 0x2540e08216864b 0x1bd401b89190136 0x4a4097812d0dae)) (q (w 0x1c3c2918739064a 0x1cbc39480010e7e 0x212428e873b0e5a 0x1cdc08a87330e6e) (w 0x147439d80010e7e 0x1cbc39487331092 0x8b61168740822b 0x45642485270229))))))) (q (q (q (q (q (q (w 0x206434c8281154d 0x1cfc2dc87410e32 0x319c0cc87370e76 0xd560af8876864b) (w 0xbfc173818d1ac9 0xd041a183550602 0x33ac420847d061e 0x1bd42078325198e)) (q (w 0x439f813d027e 0x24dc39c87290a3a 0x212429185270926 0x268c22183208687) (w 0x1214241845f11c6 0x45f289370686 0x45429185270926 0x32fc399872d1092))) (q (q (w 0xf4c1e34343822a 0x331c23e8355889a 0xddc0c2874086ef 0x148c39c800517ca) (w 0x8b21bbc73d1092 0x4e44a2856518ce 0x12d4245837708c2 0x1cb439d87370e7a)) (q (w 0x148c39c80010e7e 0x454394851d1092 0x212429383431092 0x102423d824e822b) (w 0xc3c1a3873b0e6e 0x113c22f845d0e82 0x124c65f8be5126e 0x149c26a87390736)))) (q (q (q (w 0x1cfc2dc82a30a46 0xa04013801b0002 0x8c524851d179a 0x21240028115004a) (w 0x1ce40cc8b188037 0x6c28b872d0a46 0x8c13f821b0a3a 0x45403880250106)) (q (w 0x212429588490e52 0x9e09c85648037 0x4561f283e70d39 0x13e457d86b10b12) (w 0x21fc16a8741112e 0x1ca439c85b90e7a 0x21242938737096a 0x1fca116c73b0e7e))) (q (q (w 0x2124293800105aa 0x6143d043438036 0x8b43a0879d0f46 0x149c394834305aa) (w 0x1ce4000873f0a56 0x616424801b0a3a 0xc8423e80f10861 0x272422284470906)) (q (w 0x317411c89431296 0x6c42480010006 0x1f7466286f481e3 0x1cec39b872f0252) (w 0x439f8cc70906 0x147439d81ed14f2 0x61439787291092 0x13e408a808a845b))))) (q (q (q (q (w 0x21fc1168741112e 0x1cdc0f684b50e7a 0x1ce4000873f0e76 0x61439788490a3a) (w 0x3c40c2c7330e52 0x308462e40f18926 0x149c29580f0845b 0x24840c240f19092)) (q (w 0x21c00d80250046 0x45200dc84901e2 0x149c00d4087912e 0x6e42485231092) (w 0x2dcc421811f17c9 0x23d44a184150b06 0xef46298b0d18a2 0x6c06a80010006))) (q (q (w 0xd64599839c81e3 0x124c078800511e6 0x6c06a8329080a 0xecc51641858a56) (w 0xc86479896d080a 0x25cc1a1c7a50e75 0x2f2a1bbc41d0812 0xddc397839b928a)) (q (w 0x1cdc000873f08fa 0xc8422e8b6b0e52 0x6c06a8005030a 0x5020c2c49301e2) (w 0xf9657a837785aa 0xf9429682c913e9 0x1074241844f0216 0xc3445d89830702)))) (q (q (q (w 0x354000845f0642 0x61424980f10036 0x1d046338816830b 0x16e439d87390e52) (w 0x1f3c26f854a87cb 0x16e440c881503a2 0x1b1c3598603096a 0x224a1f3c8b30d52)) (q (w 0xf9c0f786ed16ea 0xf9e45986a90d8e 0xf9c3e088a50f89 0xf9e45986a90d8e) (w 0x16e461f88f91751 0x16e4053875089d3 0x1ee447f87bc814f 0x1cfc2dc84e907ce))) (q (q (w 0x9fc140821b014e 0xe744758071179a 0x4479835915ea 0xe9c0c2849301e2) (w 0xca4202840911ea 0xf9e295801b01aa 0x1cf439c88971125 0x22cc35486c70c13)) (q (w 0x9f410d828109d2 0x1024296816513ea 0x1cdc000873f01aa 0xf9c190845d08fa) (w 0x3c400d80d5030a 0x111c1ce41858926 0x13a6016840487cf 0x17f410d88990c11)))))) (q (q (q (q (q (w 0x77418181d304f6 0x2f9422783810a7a 0x1cdc4a28139169a 0xc8422e8a410906) (w 0x2d9c0a681850a3a 0x3c4524800102be 0x6c00280d50926 0x157c0cc87c08c13)) (q (w 0x73c463858d0e5a 0x18b435688810fb6 0x14f40ee82fb0c52 0x19062dc83490702) (w 0x1ba436e85d50dc1 0x4dc5a688470dda 0x1cdc320844f17ca 0x120c094847d0812))) (q (q (w 0x1824397829908ba 0x107437a8a410e7e 0x1474190845d08fa 0x57c5b3814d030a) (w 0x1424980f11492 0x1ca400d800101aa 0x1364286814a8c13 0x190618483030546)) (q (w 0xb4432082d31921 0x2a7c3a0464181aa 0xa6422e8a410e7a 0x190439f86f50e5e) (w 0x124c07880010c12 0x4a423e841d0812 0x354190845d0906 0x61428f81850036)))) (q (q (q (w 0x146c26d827c81e3 0xcac1de84970962 0x3c40b48a1f1452 0xc82078c01b01aa) (w 0x199a0c2c3bd11ce 0x1f7c0e9432b8272 0xcac39785170532 0x12d45a686f50812)) (q (w 0x1ca40a68ac5080a 0x275c39b873b0e7e 0x2f942918a491aae 0x16e41908b5511ce) (w 0x3c40c28001000a 0x294a26dc01b01aa 0xb340a585078a0e 0x9f413f829f0546))) (q (q (w 0x317c1668506853f 0x141a304c0d504f6 0x2fa43044507834e 0x141c5aa829f02be) (w 0x6c06a818506ba 0x102440a429f81e2 0xa0452984f71306 0x16e413f827d059a)) (q (w 0x190612d814a859b 0x7b4166815f0c12 0x12d4283829f0e5e 0x1cdc39d873f0e52) (w 0x136c1908b5506ba 0x35407881850002 0x146407885250036 0x6e078852101e2))))) (q (q (q (q (w 0xed451640f18ca2 0x616479896d080a 0xf9409f887d15e9 0xa04151814b05ce) (w 0xc13f827d0466 0x6c39b80010e7e 0x35419484050812 0x33ac43b429f81e2)) (q (w 0xb342f48740859b 0x124c14f815f0656 0x3540c287290036 0x34b4451429f81e2) (w 0x120c27b81290d2a 0xf942dc883d136a 0x1fe40388083017a 0x189c14082bb0312))) (q (q (w 0x1cfc13f827d0466 0x102456288f50002 0xc243948329080a 0x1cbc07880d5030a) (w 0x21f40948342830b 0xa7c397818511d6 0x439f80030e52 0x1024562801b0e6e)) (q (w 0x3c406a8329080a 0x4e415d41858a56 0x20f40af84831a2e 0x24844fa857901e6) (w 0x61462e8239045a 0x237424980010006 0x23d41e48329158a 0x6c1258b17000a)))) (q (q (q (w 0x2822000c0f101aa 0x14144da40f1800a 0x148c12540f38612 0x6000801b030b) (w 0x6c14fc51d0495 0x149c12540018002 0x6000801b0577 0x10ac47180ed0905)) (q (w 0x66440e8b148037 0x145c36b872d0e1e 0x4cc09e813b0e5e 0x6c24242cd8b72) (w 0x291c13c821b059a 0x1212166c00101b2 0x2d92077c0ef01d6 0x6c2d0847d08be))) (q (q (w 0x5ac13a81470302 0x226c06c80ef059a 0x1ce429587290002 0x2d1423e401b8926) (w 0xd942278051073a 0x66448e85ac81df 0x1d0439d872d09f2 0x24077845308be)) (q (w 0x189444d88ef0436 0x14ac00085b90e52 0x6e00d84930e72 0x2122166c1ab059d) (w 0x6e42485230036 0x268c190cbdb061d 0x112422f845d08b6 0x1f1c00082711afe)))))))))) (q (q (q (w 0x20c2194c3bd0ab6 0xca446d800908ba 0xca61de87c70002 0x23cc22f85a11345) (w 0x322c49f844d126e 0xc8427d432b877a 0x112422b845d08b6 0x2419580590212)) (q (w 0x250c1948b0704e2 0xef400087c70ab6 0x1cbc09488868643 0x2f6c5df80f50502) (w 0xca4292897e8653 0x322422985570aba 0x117c22d830f0e82 0x2a4400483670892))) (q (q (w 0x124c47388f30002 0xca600d83bd0642 0x19fc07c82c10e59 0x1cfc4c386750bba) (w 0x86c2a682710b3e 0x315418884890652 0xc3c39d87371912 0x241b3844908b6)) (w 0x10043e980011522 0xc8424988e711e6 0xdc01b077a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12282028127),(12,130868802688602808906743815),(13,8966198610191946539103),(19,16980123805),(25,25390246351217788077613065),(26,14765531289),(48,703177749083817277195007696902),(51,1116998822741934174),(52,42041805158754705633121178341258715304),(54,544755278406032920444406988938),(57,1892398),(67,5111781273140161196063621714223191),(69,36574286196933771584536624),(70,117659959230615),(78,6494010606654292369548),(80,9298276011972355948638),(83,41875712504042078808148142193061330990),(84,534855084556336815274632355976),(94,1080959577744744497),(96,842273747645841542),(97,8486484144393913065499),(109,12618090910408166268998),(110,9187568539678377894089),(119,69521352181639589779300486),(120,8929206034601757237383),(121,139104597401805),(122,14430052512),(126,85837127803393394184757267),(127,5111783787408652625992130177220791),(129,102814874558598),(130,66499000698551131796357178),(138,287236849568908836341021352023),(142,343046002986612182710833828979463935082591),(146,14832279698),(147,11585037213481465929757),(154,1139547061610234036),(161,222104838832168),(168,13208413748962376736809),(172,33069842127296617624832827650898904947243646050344),(179,75264635363083714307678375),(182,55012618834602977764950150),(194,15772368991),(202,3992176435376650207379048424497691361356349543),(206,13355924648406880313355),(207,17531343052985563827470346),(208,32038452888361113923944458),(215,5111766455643455253428475841069195),(227,138554573168781),(240,626471110645326176403510976668),(241,9298028296396704981071),(243,1139516820879048849),(244,70730204065627245072228399),(252,14020088512500852285469),(253,7464550730885870836867555021291567),(268,72542670448848202592682128),(278,76171477315281164759916679),(279,282275719203508000156018958354),(290,7261701866072937957670853993627751),(293,14631419999),(295,3245502487017720809170522480508984),(296,13208765039629923311714),(297,9187577560622870315190),(299,38689869442725882091987023),(303,11179690730671198224406),(328,11806492703664101392409),(330,1094492919300546707),(333,990912328974811287),(334,36269877760486248263516184),(335,16175022175),(338,130873009199320292917641263),(344,1121498024188764299),(348,9187577545775906037912),(349,15503933535),(358,842270998598467723),(387,25995004526041467670028294),(398,1878064824006098994),(400,73450730061796555496022111),(402,343045836792523116171283190583790884315183),(403,1040450275608486038),(413,995413729243398294),(421,27506161805062804009533446),(424,299616552599090953313529299026),(426,73148129640485127040745618),(427,32039412254177976394006534),(441,1630361895557636173),(443,9334894762948507664528),(446,198465338834984),(460,85772108693537),(461,131956160970945),(464,8929264569304701395113),(465,114852675792889122365546525),(466,378345254753468432),(472,2454461274770835405505767825530886),(475,968389932053233811),(494,8523368657785053659340),(496,14497095837),(498,41875550224938258369290160175516942392),(499,8080624277618901082254),(513,972895731106103367),(523,136903762043084),(530,14564294809),(531,136903761952921),(535,9298280542513307295960),(549,990912320115400731),(561,139103053766856),(570,968389380350853254),(571,12765628834750780792858),(572,73450914547251691101208776),(582,61479310120983581885907971940762877992),(583,1094495670428688586),(589,5111781310923742043885961525051439),(597,138554706436213),(598,986407080079843475),(620,9150670557825929183400),(628,972895728220422279),(630,4722848419710780194863),(631,130305953980587),(633,13825351697),(639,37783101318056363772248104),(640,96723253146716106056540192),(648,623994323983075667427231891596),(650,1135037413930541228),(651,1080969473349263407),(674,8486331036855090684078),(684,16980304032),(689,299615645461891771488432029721),(690,16979853469),(694,297140974715081595626671513649),(695,921139219441970303187357696050),(701,1139547609419653304),(704,9298262511619103187123),(707,7708226811946787259666526789640240),(733,28992077918),(740,213856219643910),(741,1697955469567909910),(742,213308745809960),(743,222652312666118),(744,224851335921670),(745,224853617901608),(746,2332742054721694262400277683683342),(747,20106865613482366968483541731550371862),(748,7084382990303103352984),(749,2810167),(750,3547451),(751,9187577558973267247304),(752,216057524879400),(753,3514649),(754,3547417),(755,3547421),(756,72544183234991230370684975),(757,220455571390504),(758,9335174031760170688684),(759,4722888963654916227154),(760,218258695880776),(761,1139547611231617208),(762,869295894897696928),(763,11142698173774585741350),(764,1139544862318362829),(765,1860013037537509390),(768,20335034462),(769,3547439),(770,9334921796642510594208),(771,3186995),(773,119857236893723),(774,1121515066820534441),(775,2434173912501107104681488659439663),(776,1914089222441615402),(779,3547447),(780,128650578813027),(781,3383611),(782,166579971440682),(785,2842939),(786,73450729886136376067539078),(787,136355885244595),(791,338961451468484933650667093164812375810080),(792,3547457),(793,1441220604597829680),(794,3099395317538511470598),(795,1824024375511933004),(796,14497194187),(797,1414180314733232157),(798,224306009833544),(799,139101174333608),(800,12416549032),(801,8929174493463661822102),(802,284757342233196325944452268046),(803,3481935),(804,4722776353871411855374),(805,16711885004),(806,1099011915446534354),(808,14631485535),(810,3514711),(812,3383643),(813,3416411),(815,492728548786953075409384194062),(816,3514715),(818,126455515504777),(820,1310813),(821,113812339245120),(822,3383655),(824,3449191),(825,20106865603576428544311360690059599886),(828,139104932995265),(831,1094495120404332698),(833,32342381650910976496230442),(837,37480832969660159670714408),(838,1925166),(840,75263602093181567148851248),(841,8892199938872944361518),(842,299615645646426766220542205984),(843,1099011914909311159),(845,15237533085669964701778),(847,3449203),(850,11142099159290017587238),(851,4722848418613416312911),(854,3383599),(855,316946806196426584322304425998),(858,139104932995244),(859,9003105606939157643476),(861,576529479028686940),(862,36573880323514957748928556),(866,576512433712398368),(867,3383667),(868,16980123801),(869,28186771550),(870,28455207006),(871,3481969),(872,1035943925054292115),(873,69520134534379144305860742),(874,1080949682140209180),(876,11806425149669892284448),(891,1116992773347090489),(893,1116998270905163831),(900,1974318),(905,626471110608410154864590667915),(913,517271073310536988327690548119700826366059),(929,16624574905800796888285198),(930,783705505234690097),(931,9335146978823103701131),(932,7933050325029493072014),(944,9150675031733708955702),(949,9298212923639857995875),(975,106114953125934),(983,15975389310328250949664),(995,1094498968963309715),(1001,1094495120471548102),(1002,2941231),(1003,13208413754460270542886),(1004,783720353071489158),(1005,3449209),(1008,13872496542763753201752),(1009,27717009502),(1010,4722911482202540408888),(1011,316949223900487379383126261798),(1012,36574286196931022469922886),(1013,3099395317540793450536),(1014,3481959),(1015,38689869460746878073749542),(1016,4722911475605470642232),(1018,1974350),(1019,1058466873409683663),(1021,11142297321521979711530),(1023,9187564022332707479729),(1024,28723642462),(1025,7121285486749557317782),(1026,11142671185715952746510),(1027,1094477525801844870),(1028,1035907086716551247),(1029,11437526296992653131814),(1030,118761684787223),(1031,108207790160633555424583718),(1032,72842503516234865525325911),(1033,109962371203209),(1034,316949224232551299505336025136),(1036,309521583996834513706558095408),(1037,9003105606937009922230),(1039,133604756594739),(1040,9187564034427402395801),(1041,1139547611231568050),(1042,13490192537),(1043,16711418009),(1044,3121523),(1045,1085473625417785504),(1046,3449143),(1047,3121473),(1048,990912328639307915),(1049,3416379),(1050,606654394809750490895824412698),(1051,76169447916704787734986908),(1052,9187514494833246453960),(1053,16979853465),(1054,16980353224),(1055,990912328437964954),(1056,1139531116141191322),(1057,16980336800),(1058,3481903),(1060,14362984543),(1061,3383607),(1062,4464634531777360625696),(1063,11437765008663691845682),(1064,3449175),(1065,38689426680315922522431502),(1066,599232500292500697545736077446),(1067,111829881547431942942285874),(1068,3416445),(1069,9187573042176412975271),(1070,106115422912680),(1071,842269349062525062),(1072,8634004038394227417170),(1073,1139547611231699122),(1074,38688024520596339019743246),(1075,136352327803005),(1076,16644571265),(1077,16980312264),(1078,1139547611097399480),(1079,1117010363989803073),(1080,1139547611231748312),(1081,136352327802993),(1082,16980181152),(1083,139101174399144),(1084,1544791853705510950),(1085,136902151168153),(1087,133056611278947),(1088,3383659),(1089,309521584070648513799190675530),(1090,1414189110826229786),(1091,4612208486566060294176),(1092,1670905838888190044),(1093,1135009373095297180),(1094,38690090848697360352739384),(1095,316950433453554850310979813432),(1096,1859759),(1097,13651113095330943262770),(1098,32340684347767820887670790),(1099,138555109056627),(1100,3416435),(1101,8966153571994233585811),(1102,11142315338119445266446),(1103,9150639008432972570679),(1104,1630414672786972770),(1106,13651153631026661179442),(1107,83568722632727),(1108,9150639005139001606187),(1109,11585073224686030372890),(1110,13208332681418425950255),(1111,3121467),(1112,31133455732197912253612054),(1113,113643491664804369251631160),(1114,105561236906039),(1115,990912328639144083),(1116,3481963),(1117,9335169527061367455956),(1118,1414193508872806426),(1119,109411771653779054783848495),(1120,3416427),(1121,8633913996085943459883),(1122,1103514963975757970),(1124,133055739748507),(1125,9664602191),(1126,108208048306936699987705926),(1127,132504036917312),(1128,16645005533),(1129,747786514375139103323181146126),(1130,1711436585461702748),(1131,14765695187),(1132,76473745663672971553325268),(1133,968389382498779286),(1134,118211393167510),(1135,14497259731),(1136,1745107),(1138,1049459124197843099),(1139,129207314825421),(1140,7932924208295196156042),(1141,113813010833543),(1142,1080969473349509184),(1143,8486326530506415587462),(1144,119311441756364),(1145,14564384972),(1147,8966176068551893532811),(1149,1116998273120706712),(1150,14765711564),(1152,9298280542513307254996),(1153,14832853192),(1154,116010826260627),(1155,930969599781064652067789275161),(1156,8634112159971199967296),(1157,599232500034115663481835536518),(1158,3023159),(1160,8356969316130658788217708012601392),(1161,106115020226720),(1162,8486466157489234174016),(1163,138555110105300),(1165,134156727500975),(1167,69955552220664109067963232467118645286),(1168,1094477526070509718),(1169,1094477526070542490),(1170,69520355895311878990446726),(1171,106115221528736),(1172,9335169527061367455961),(1173,15638012064),(1174,1121530462131003561),(1175,1103503417626951836),(1176,119310837670039),(1177,1094495120471548054),(1178,133605831188693),(1180,136905573990569),(1181,8154384215269987958920),(1182,8892366572059559641222),(1184,98416760938634),(1185,1094498968359362743),(1186,14765531281),(1187,4612231017210527285304),(1188,4722789871818260496410),(1189,73450877460088965743984778),(1190,136903627784342),(1191,8634067138824709456076),(1192,1441220604597829664),(1193,8633918497494601515146),(1194,13356005721448725102666),(1195,1035925232752582790),(1196,27918336094),(1197,563016481593081948),(1198,599235825281095878511418294406),(1199,4722929496601989464156),(1200,14497259677),(1201,14496768145),(1202,576512433309761562),(1203,1925198),(1204,4722789852024635015190),(1205,38690090763120168722120729),(1206,118761685926023),(1207,106113609965617),(1208,1049444827861950624),(1209,1802273),(1210,1802329),(1211,8486475169637500305608),(1212,118211594469465),(1213,9187577558973267239112),(1214,16711909591),(1215,623996742240588306150480822446),(1216,8486331036855090659496),(1217,15906570445),(1218,38690090808160015501156377),(1219,13208413754460270772294),(1220,824256049930616982),(1221,869295345343209638),(1222,133605830647955),(1223,12766200854575686836250),(1224,316950433269073898775002185776),(1225,139100771745960),(1226,1121530463808970968),(1227,1139547611231781084),(1228,1080992019110232231),(1229,828762948696744071),(1230,1711502557166149724),(1231,13208377723464228552774),(1232,896342341883292443312474710090),(1233,9298276039463033012434),(1234,1121528814004240556),(1235,986403780672577675),(1236,8486470664938361307336),(1237,9335147007963584700620),(1238,1974378),(1239,1085473625149415592),(1240,1310809),(1241,109412029908202684592807978),(1243,1040450275608510671),(1244,2332732137901572505995236178280458),(1245,96718234826095207838384153),(1246,101167352135815),(1247,1121530462130938039),(1248,563001634830286880),(1249,1053958323832209555),(1250,576512433712463904),(1251,132504104632497),(1252,133605831123122),(1253,131957302051020),(1254,316950432973840415854866948125),(1255,9187573055923462799573),(1256,119861331779735),(1257,195164521971718),(1258,14765236369),(1259,13758603409),(1260,4464535439940503601184),(1261,792325453943110301899748286496),(1262,299615645461891771489036132384),(1263,601692661014597149105536589850),(1264,1121524415823511724),(1265,133605830058035),(1266,136903896260813),(1267,1040449725516660871),(1268,1878135743378858076),(1269,576529479565557852),(1270,1950129011758137376),(1271,1445725857519665244),(1272,9187559539076595622088),(1273,136902151184556),(1274,968374537145409671),(1275,63145348290971402350547985950191345693),(1276,1121516718302814411),(1277,284758853980834210783664201807),(1278,85222285721734),(1279,972895731106144394),(1280,9335151511563212128460),(1281,9335174027361318961352),(1282,114857140314786375599358009),(1283,15503900767),(1285,12081045672),(1286,104576031423286146071412815),(1287,15385161086953331720284),(1288,114852565094406983399596124),(1289,8929206035155875692742),(1290,222664862629960),(1291,940931148534689195368192213057),(1292,869297544769044625),(1293,106114416181405),(1294,1085473625417711761),(1296,118207567044679),(1297,14698127515),(1298,1121517268192845978),(1299,1058466873409495179),(1300,1040450275608289415),(1301,8929066404872709161106),(1303,1396214294534086678),(1304,15200693613226860347424),(1305,968358042658750598),(1306,8929215044004330766538),(1307,1090000317138518221),(1308,14765531293),(1309,11806479223655571660841),(1310,103367400792108542938767439),(1311,72544183289043224811126926),(1312,9335169527061703000269),(1313,599233709255209296722970951818),(1314,599233709292125307270466224332),(1315,1094477526137757862),(1316,8929061901822569136274),(1317,9298280542513911234761),(1318,41875732786451682312077987517155360936),(1319,1121523865061171353),(1320,1139547610493149365),(1321,1090000867967975594),(1323,1121529912375042229),(1324,138554908754132),(1325,1121523865061089449),(1326,1121523315305275561),(1328,136903627743435),(1329,623997044361407791259610415304),(1331,1085497268139040913),(1332,130306826453197),(1333,9335174031209609765079),(1334,76473745663681218024734920),(1335,73450729886136926427529384),(1336,4206335084795594637352),(1337,819738705199775883),(1338,599234011523580212577161568458),(1339,76473745663680668939780273),(1340,1089991520709894349),(1341,9335174029561080512725),(1342,113809252556943),(1343,9187564044322335940742),(1344,8929215044004330725581),(1345,13651153627726985224245),(1346,9335169527061300281544),(1347,8929206035155875651785),(1348,16980123816),(1349,1842034374364004401),(1350,777460801234050365134383431720),(1351,121510599155912),(1352,1094493471136735379),(1353,1121529913046376658),(1354,102266796662930),(1355,1094477525197996179),(1356,8117553794560386285702),(1357,12618090910408166268950),(1358,11806479192864816627729),(1360,8966090515553747280019),(1361,28413151371721600143802394),(1362,1121529362820833482),(1364,950361788171845811),(1365,16980582560),(1366,9335174027911947329752),(1367,576512433309696026),(1368,1950089428668301334),(1369,1121523865061171369),(1370,9298280542512569057464),(1371,1135041812513890484),(1372,76171514204269013099806900),(1373,136904768422069),(1375,104575551798932480008347677),(1376,116009685147786),(1377,972895730904776839),(1378,118210788794518),(1379,819734304602578998),(1380,9335174031209408135340),(1381,1058448728716075162),(1384,11806479223652350337056),(1385,1747432393037717551),(1386,14832697501),(1387,14497153181),(1388,1819489987075645487),(1389,102816485294234),(1390,133605831155925),(1391,73148683047312037668110543),(1392,120960977551507),(1393,12953387165),(1394,1121529913046163637),(1395,106115422847144),(1396,12953542824),(1397,1695790),(1398,1695856),(1399,869295345343144086),(1403,1139531116342476954),(1404,124258908258418),(1405,8620303888645783627377463232553007),(1406,11437499272096421175318),(1407,986407629500252314),(1408,6899906535768877908119),(1409,98416425255046),(1410,8966135548799832473746),(1411,8486470663288824971398),(1412,69521315270132641979064454),(1413,1094498968963571890),(1414,1094498968963571893),(1415,73450582456316567458594962),(1416,8929066404873044705419),(1417,3947868970543292301326),(1421,1040449725651321031),(1422,599232499111764944048062873734),(1423,31131758528153741401669642),(1424,13651113095330943262802),(1426,111829918476942290041921591),(1427,4722789847626051567654),(1428,11437499272096421175334),(1429,128107534688406),(1430,16443654365),(1434,3947868971642804027406),(1435,616567590367932118753854718108),(1436,599229175598864247485581377675),(1438,1089992620221554834),(1439,1860017436120891414),(1440,8634058074443668545626),(1442,1035947225669755014),(1443,9335174031210079281335),(1444,837748703112060986),(1446,113259361722383),(1447,824256600088977543),(1448,119853948723275),(1451,9298276039463032791218),(1452,4722789847075960176654),(1454,995415378779332754),(1455,139104597278893),(1456,833262149740863630),(1457,2596457946922180315549132560752669),(1458,9298276039463032750258),(1461,73146875099735434166681735),(1462,14430077088),(1464,73450730012249808406995078),(1465,8634062630277010899082),(1467,1974499),(1468,8486321992267675230262),(1470,1080992563093913679),(1471,1135028616763613340),(1472,1135026966354985116),(1473,1121502421899878560),(1474,117655865073689),(1475,128651249983597),(1476,7969961829223346929810),(1477,6494042137350181625991),(1478,788223404620783751),(1479,9187577558973266985127),(1480,623997044361407791257462669479),(1481,1769505),(1482,13577348635934797389872),(1483,111225640025577860217970735),(1484,132503232192657),(1485,134705611301043),(1486,14497095825),(1487,945869184734249055),(1488,1121528814205739184),(1489,914332989407846546),(1490,111834567592453638510764082),(1491,1139547611097538781),(1492,7505115550093248009750285254524978),(1493,4908912642396202648349303235002568),(1494,13355929156955920621615),(1495,10805780544),(1496,139104932790453),(1497,1139547611097571545),(1498,1121524415823773900),(1499,14497095833),(1500,1121502422369714342),(1502,136349643120727),(1503,1121523865061171383),(1504,869295344739156113),(1506,134704335896755),(1508,1103483076057931942),(1509,16107815056),(1510,101167351849095),(1512,8597218685024632193230),(1513,8929061902373466046630),(1515,100615448084504),(1516,13691519129),(1517,1121514518809747640),(1518,14698152093),(1519,121506773573785),(1520,121510733488343),(1521,1441220604597764128),(1522,102265051635847),(1523,13208386729564038815782),(1526,1121530461325631671),(1527,108202698242195238399959087),(1528,12282405014),(1529,599232499111769452597506064552),(1530,9298194954321929101383),(1532,1121515614361501830),(1533,103371053301484930229534799),(1534,106113677533263),(1536,1116971880479072335),(1538,12953329680),(1539,119310636351648),(1541,9003105606939359002838),(1542,113262650990705),(1544,1099011915244781735),(1547,7707632599821088320456614069469224),(1549,940910601334199779887437021270),(1550,13355924648408021327914),(1551,968375087236792473),(1552,76171477315281164759933111),(1555,121510599254173),(1556,5111761502371808746430327438917771),(1557,1711455827921969268),(1561,1090003065044598898),(1564,842273747646120104),(1565,1135041812513841332),(1566,309519770608105091763064684594),(1567,9298249016208954138736),(1571,108203325485551235583762502),(1572,5111783788315420822729688700616904),(1573,5111783788315420822729688365064392),(1574,113643749955257346237980728),(1576,1099011914909573335),(1577,1094495120471548039),(1578,1058466323049701515),(1579,6899906535768945041562),(1580,1090000867967713355),(1581,842270998262898835),(1582,1094477526137757831),(1583,6899911046515666509959),(1584,10403111055),(1585,85770296336475),(1586,118209782145048),(1587,131951059410991),(1589,8523238036351483216022),(1590,1670904189352304732),(1592,76171514204269011489185972),(1593,9187568552321285021865),(1594,126457662332999),(1595,9298280542513306992820),(1596,136901614297260),(1597,85768014356507),(1598,1139547611231748280),(1600,128646820257835),(1601,9150620988537844391975),(1602,1094495120403939478),(1603,3431472739662302363654),(1604,1094502817254269129),(1606,233104854622302),(1607,11806492730053185888288),(1609,11437247068317056942099),(1610,1121523315305357481),(1611,136355549028417),(1613,1099011913835569335),(1614,972895731106341011),(1615,124806113878154),(1616,37783396502000237560561704),(1617,69521278372144197561409710),(1618,98967926202513),(1619,824257699600760999),(1620,108203325476538538166509615),(1621,16980074664),(1622,1914089222441812010),(1623,1121530463808970936),(1624,136905573728409),(1627,129206979223647),(1628,8966135553199758000274),(1629,63145347830456800377844449370605707290),(1630,1080981567977472079),(1631,14698422429),(1634,14765621401),(1635,139103053725791),(1636,4722884448507799199770),(1637,891425031574052344718489354278),(1638,129205569593457),(1639,136904030511321),(1640,16711901344),(1641,136903896080529),(1642,121510733488281),(1643,16711778464),(1644,16711418013),(1645,139104932602001),(1646,1089998668676251814),(1647,1414189110826254383),(1649,623997044361407791257462661287),(1651,100615582834826),(1652,626472924366146514227314466984),(1653,1139544311555612853),(1654,508958439301832736),(1656,12282405030),(1657,14698127505),(1658,136903963279520),(1659,14765203601),(1661,111830250545370408986271794),(1662,134154512908402),(1663,76169411027718040785748122),(1664,108202661326189092844003375),(1665,9298262516566905512115),(1666,1121529362955043000),(1667,9150404786067171975200),(1668,38688541105991596820922385),(1669,139104933027954),(1670,806214708352213018),(1671,8043708243427744768027),(1673,1121528813870317752),(1674,75264118642582117221253288),(1675,119857237680263),(1676,623997043402050974995499638963),(1677,11438017184404234190895),(1678,1121529912375050421),(1679,12550733981),(1680,113813011087375),(1681,1121529913448792245),(1682,108203104088588605979025455),(1683,111834936590322284357967927),(1684,133605830860978),(1685,11142887365099632590862),(1686,8855491099955487432747),(1688,1134986279256989775),(1689,131954348662863),(1690,9298280515572252205233),(1691,1085473625350676640),(1692,1089973376754573478),(1695,6937153602757642903437406078885910),(1698,8965959893569615552647),(1700,69521167673662056447795350),(1701,9298276039463033053394),(1703,2776772209598979912317127548839037655338778770),(1706,9298212957725321977899),(1708,1139543212446720173),(1709,76473745663672971553079447),(1710,76473745663680668939780263),(1711,1103514962096447634),(1712,2821381867936124628581042897834589937997111438),(1713,1094475326778867880),(1715,91282754745903670759350319),(1716,1892430),(1717,12953198685),(1718,9187564043225643098295),(1719,120407261913233),(1720,1035937327380496551),(1721,131955221340321),(1723,1040432131317530791),(1724,38690238436166247341867100),(1728,76171514204247570341306537),(1729,7342811698354348181614135569932316),(1730,623996742166805818611863011478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573787,get4 s2573787 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573787 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca643188d108f9 0x2efc5dc8b7f1331 0x48c239432b8272 0x48c0a0434394c2) (w 0xcac1a1839d00fe 0xca44bf897d090a 0x156c4e489d107fa 0x2412580d10aaa)) (q (w 0x400d865101a6 0x7740c643298926 0x13dc287808b0296 0x12c03f838b007a) (w 0xd6c2a9839d0aba 0xfec47989d109a6 0x356c23e84090832 0xa94331843e8657))) (q (q (w 0x1cb43948c6718f6 0x2c4a1a1c7350e72 0xd0c63d83491a42 0x1ce4396872918ce) (w 0x14ac291813f0e6a 0xe921a1c4850496 0x1a54208835d86f6 0x50414c808f13ba)) (q (w 0x4a41d383430e5e 0xccc18f848507fe 0x11b437a883d11e6 0x1cfc195845308e2) (w 0x8e413a82711ab6 0x124c194872919d6 0x1cdc06885230a56 0x34c004824b071a)))) (q (q (q (w 0x6c328873b0002 0x10544e889a28657 0x7a43a043438836 0x10fe0c284928823) (w 0x7a6394813903d1 0x1cbc14c8b870d29 0x153c2ce873f03d2 0xca4094823904e2)) (q (w 0x1cdc29584850e52 0x1d0406886f50e76 0x92c291832b0686 0x1ca2194c01b0ca2) (w 0x2b5c29584578822 0xca44a183ff063e 0x1cec12583430a46 0x10fc00d86510656))) (q (q (w 0x1fa439f43298036 0x106c2ae84890622 0x155c2ad84070812 0x8ee11d83c11522) (w 0x1cb46338c7b1625 0xcae39487350e72 0xcac17485630e5d 0x1cec41e84830252)) (q (w 0xa0441b432b8e52 0x7a4241846f07ca 0xf921a1c7410e76 0xcac1a1872f0532) (w 0x1fc31288ef0466 0x1bd41ce852b00e2 0x106c20e83f70e7e 0xed4187835b0812))))) (q (q (q (q (w 0x1cec11d800911ba 0x6c32883290e6e 0x189422b423b8002 0x1cec56b80010a56) (w 0xca446e823b10d6 0x1cba11dc01b0ca2 0xa0403489dd0546 0x423a827d0e52)) (q (w 0x53420a82330b06 0x1f84354866d0fae 0x101c188855d0812 0x4a4200841b0e7e) (w 0x10542c1883d0906 0x154c20082330836 0x2374291823b0ab6 0x194419487370e76))) (q (q (w 0x92c00d843f0036 0xc94396401b8036 0xb3c16981b280d3 0x1cf4441873a8367) (w 0x220c3d1423b8e6e 0x117c11d8740864b 0x2bc228844d0692 0x192c06c873f0156)) (q (w 0x212453c8409084a 0x2e1403443298ca2 0x1bd4581813f0366 0x2bc226845f0196) (w 0x194424280090156 0x400d87390652 0x1cfc424852b0e52 0xd0e27c869480d3)))) (q (q (q (w 0x1a4203c72f0532 0x1bd439d87370e7e 0x113422f87410196 0x4a400480ab015e) (w 0x1ce41948651090a 0x1cba034c0010036 0x1a408e862f0366 0x212453c84850252)) (q (w 0x6c39c83291606 0x2bc226845f0e82 0x194400080090156 0x1a6424852b0e52) (w 0x21fc11d84b5010d 0x47439f87330e7a 0x114422f83490e82 0x1b4436980b1089a))) (q (q (w 0x212453c800111de 0x1cec39b86510036 0xfa434d40878e72 0x4543f087e90d52) (w 0x12d439e887f112e 0x14ac04340cb8e7e 0x400480691092 0x2802034c8490a46)) (q (w 0x29e46638831118a 0x21e00386511092 0x456003810f1671 0x2c72065c0cb0e71) (w 0x47406541b38a56 0x1cdc53c80870e66 0xd9429581150e76 0x2124034801b0ca2)))))) (q (q (q (q (q (w 0x22034c8490a46 0xd6446d40878002 0x34c1df8ae1160e 0x1a4000845f010e) (w 0x9141528674823b 0xa8c39c872d18ce 0x16dc46d850f0296 0x1ca447786d10da6)) (q (w 0x251429582e3026a 0x237441e801b0002 0x12d4034824b01a6 0x4d639b873b0e7e) (w 0x13dc14c81290d29 0x107449486f510ea 0x14ac39486d10802 0x34c46e883d0e6e))) (q (q (w 0x236a122c73f0496 0x1cba152c8dd076e 0x1cec00d8135048a 0x237441e897d00d2) (w 0x474125800901a6 0x25e208ec0690002 0x2c842c48311074e 0x19b436387db130e)) (q (w 0x122c2dc86b90d7e 0xd641524135896a 0x9145f08ae0848b 0x34c1df84ad160e) (w 0x21e0348001010e 0x1ca436981e9080d 0x14ac09487370002 0x120c23e841d0dea)))) (q (q (q (w 0x1a43a0824b01a6 0x1b4c20842458e76 0x11bc39d852b0e52 0x92c1528739048a) (w 0x47403480d30002 0x91604380010012 0x91439f841b14c5 0x34c46e82a5061a)) (q (w 0x474043824b0012 0x476034801b0002 0x21e08e80870309 0xa6c227810f0365) (w 0x1c0008365023b 0x29a4494424588be 0xa6e22f83f911e6 0x253c1d989cb1175))) (q (q (w 0xa6c23e42a588be 0x1a422f897d08be 0xb8c0a043298036 0x75c409814b012e) (w 0x4485864302b6 0x144084845f0906 0x260c227841d021e 0xc241af850f0712)) (q (w 0xecc22f82a51176 0x9140008329160e 0x25f4034801b010e 0x4720ebc06908be) (w 0x1c034801b0002 0xd1a08ec08706ca 0x2e5201dc4d50076 0x1ee43a686ed03de))))) (q (q (q (q (w 0x1b0436386cf114a 0x1d0427c88d50d72 0x1f4461e87cc848b 0x2292122c2450f76) (w 0x1f043e187c518da 0x1f2c4448ba8854b 0xa9412287c9187e 0x51417782cf0436)) (q (w 0x14c03f803b028e 0xe741d388c9010a 0xc3c479831f07fe 0x21c00d80010b72) (w 0x91603480d108a6 0x3fa09ac1351421 0x21403f8141149a 0x121418f84d1073a))) (q (q (w 0x91420d830f1202 0x21c1b281d70036 0x474230845b08ba 0xc3a07fc06901a2) (w 0x117422d80ff11ba 0x112207fc069023a 0xfe4479811d86be 0x1a4152c47d048b)) (q (w 0x157c1a84329810e 0xd46204841b0e7e 0xca458383a708fa 0x1d0439d80690002) (w 0x1ce400d873d03ae 0x4d2194c0ff0e6e 0x20a459041358abe 0x1721dbc5b90b4e)))) (q (q (q (w 0x1f40a58065034a 0x2fb42ce81410562 0x34429683b70aba 0x12141d388c90886) (w 0x10bc5e88b2b09a2 0xc3c479846109f2 0x1cfc22d808708ba 0x1cf41948453026a)) (q (w 0x75c3a087390036 0x3fc03487370e76 0x294c28288fc80bb 0x6c22f844f00ae) (w 0x1a4043805d06ce 0x1494152890a80cb 0xd9c0008a270892 0x1a4043805d0036))) (q (q (w 0x162c140819481ff 0x1ae435f866d0fb6 0x12d400d85b90b4e 0xec0a382ee832b) (w 0x69614c88868077 0x114409f83fd0075 0x6a40d280570e5e 0x4a40ca84f714a6)) (q (w 0x114c39d8737090a 0x117418788f308c2 0x2c7406886f508b6 0x3fc2928007035e) (w 0x1cfc2af800106ce 0x1943a0801b0e7a 0xee034808700ba 0x26420cac2a71a9d))))))) (q (q (q (q (q (q (w 0x85c04b41d78b72 0x13c02981a9042f 0x1a6414087ae809f 0x13dc0a4853917e6) (w 0x7b40278a531852 0x4a40ca872f0282 0x13441a288e5090a 0x34401d842f0966)) (q (w 0x149439481af163a 0x116c23088f3061e 0x1cec03280ff08ba 0x42dc805d06ce) (w 0x1c034801b092a 0xb54195403b810e 0x1bd4204873f0282 0xb540d98d6100e2))) (q (q (w 0x158c39789450272 0x106437a84830252 0x6c0008409083a 0x1cec39b8087000e) (w 0x1a4125852b0e52 0x13e23e803b0e7e 0x13a02ec419150d 0xec125805d107a)) (q (w 0x1442027c01b00d2 0x1c8a025c04b05a6 0x1f5c33782c910b2 0xf94140827d029a) (w 0xe7418883fb11de 0x251409c81e90096 0x1ca409485630e5e 0x1bd41ad852b0906)))) (q (q (q (w 0x16e4204841d11e6 0x21c034801b0002 0x1ce439d824b0e6e 0xec02787410e7e) (w 0x114c09a404b88fa 0x1cfc027804b0e82 0x1cf439d873700d2 0x312a025c7390036)) (q (w 0x12c20d897b10d6 0xec034824b00ba 0xec12585230036 0x117c0e289288037) (w 0xec56f85128077 0x12e53c845f1252 0x2124027c51d0035 0x1a613985a080cb))) (q (q (w 0x113a043c0d31611 0x2c7407fc35f021e 0x2423e824511e6 0xc8428f8001010e) (w 0x13c125801b16ee 0x3ec4dc419580ca 0x18466f8bad0376 0x179c2ee8881100a)) (q (w 0x53c36186b90c06 0x1b5c2ea85ab02aa 0x2d34398870f0e5a 0x1bd40d2872f027e) (w 0x1042dc895d01a2 0x1ca400080870012 0x1ce439b848b0a3e 0x1d042af81290a32))))) (q (q (q (q (w 0x6c5bb83210e7a 0x18602780650496 0xb3c10d88891125 0x31b459040fb8b72) (w 0x3ec02d8451074e 0x1cfc2af8061021e 0x23cc18784851496 0x117422d84610e82)) (q (w 0x1cf40ca845308be 0x14645bb87390642 0x21c00487370036 0x402780650496) (w 0x2124027c5270037 0xa540f08d8480c3 0x24069810d0162 0xef4226844900b2))) (q (q (w 0x196030801b0002 0x3fc00483bf116d 0x556027839a81f7 0xef43218bf11aed) (w 0x16dc534850f07f2 0x11f447980fb0036 0x1920cac00100c2 0x1cf40ac83bd020a)) (q (w 0x6543a0855f0ad2 0x163c2ae84c1097e 0x1ab444087db0b1a 0xa6417d86290c5a) (w 0x1bd40aa872f03da 0x120c204841d0252 0x413185b908fa 0x1cec21980610932)))) (q (q (q (w 0x1ce429487290e7e 0x1b62000c01b0a42 0x18c46b9872f0532 0x1cf437a8a110d86) (w 0xc8c20287d301a2 0x6c094847b061e 0x114c39c873b00c2 0x117c3a0845b08ba)) (q (w 0x4744a74065809e 0x12140328728820b 0x23cc00d85290a42 0x1cfc000806108ba) (w 0x131c3e9842e8003 0x117422d830f0646 0x420d897d08be 0x13c12580610036))) (q (q (w 0x428d801a8003 0x253c1b384488003 0x13e000872a8037 0x186259814d0961) (w 0x1ca44dd8d730e5d 0x163435986310a52 0x10242dc87410abe 0x107437a828f0252)) (q (w 0x1cec027873f1092 0x47609f872e80cb 0x21143148d671376 0x66445586210c36) (w 0x1cec094804f057a 0x9400f821682ab 0x205425984b102c6 0xb54397814103da)))))) (q (q (q (q (q (w 0x55439680fb0216 0xfdc07c85290e52 0xe045348389089e 0x19401d88bb09ee) (w 0x1ce424b851b0e76 0x1024241873d0b72 0x1bd414788f3082a 0x25f439f847d083a)) (q (w 0x7e290804f1092 0x13ac28f88950e51 0x112407d83490016 0x89411383a70e5a) (w 0x5444498b21043a 0x1aa433688810d8e 0x29043a0855f0b1a 0xa3c47984090b72))) (q (q (w 0x1cfc23e841d0dea 0x122c027884912fa 0xee39b873d0e72 0xcd41c783cd060d) (w 0xf8c09a83511106 0x261c00b88f306de 0x22cc354866d0942 0x107437a828f0812)) (q (w 0x122c25a804f1092 0xec2032c73d0e72 0x13945908393066a 0x22ec5cf84f7074e) (w 0x5c03287410536 0x1b1c4c384a10622 0x22cc354866d1102 0x122c01d873b096a)))) (q (q (q (w 0x10241f1873d0e72 0xa3c479836f082a 0x1cfc23e841d0dea 0x1cdc027884912fa) (w 0x7ec3974017803e 0x1b3c292872913ba 0x146439d88b30d62 0x7c39b8017150a)) (q (w 0x106409486f5051e 0x120c204841d082a 0x1cfc02785b908fa 0x27f200bc84912fa) (w 0x1004473844d0036 0x1bd200dc84912da 0x13c147828b175e 0xee1ac88f2803f))) (q (q (w 0x1b6c27c81ef0115 0x1d743b0875b14fa 0x1aa4336880e80cb 0x1cf439b855f0fc2) (w 0x1cec032873702a6 0x1cfc3a085270002 0xfdc1ce852b014e 0x102401d8ae10892)) (q (w 0x5c28e897d0a4e 0xaf408f811080cb 0x29f408583768117 0xe74028808b0e5a) (w 0x2b84224844f07ee 0x107403284830076 0x19600b8523002e 0x113420080ab1711))))) (q (q (q (q (w 0x19423e408b8002 0x1cdc065832480cb 0x102428e873b0a4e 0x1d0453c864b0e7e) (w 0xd2400b80650e72 0x147411d40a78892 0xf4c51a83490a4e 0x192c39f8409014e)) (q (w 0x1ce43a0801714f2 0x32dc53a40a780ca 0x147402540cb802e 0x29e432580cb014e) (w 0x5e23e801700ca 0xa7a025c3650229 0x2bec5754065802e 0x157c12587e10d62))) (q (q (w 0x122c39d84b509f2 0x149c4ba873d0e6e 0x1ce439f824b00ca 0x5c3a08185002e) (w 0x19600b865112fa 0x19b4250815315d5 0x1cec45984b50d52 0x149c39b848b0a3a)) (q (w 0x11f42418409003e 0x1ce4027824b0e7a 0x19444be80170e7e 0x106454240a7802e) (w 0x29c4be847d082a 0x5e00b865100ca 0x9a400480bf13cd 0x15742ab821b0162)))) (q (q (q (w 0x1a0430b87db0b1a 0xa3c20485b90d0a 0x196027841d0dea 0x1944aa851b0e75) (w 0x113422480590692 0x1002032c017077a 0x194629808b1466 0xc344d184890926)) (q (w 0x1ce439f8741129e 0xef4226844900b2 0xec23e4065802e 0xef422480650117) (w 0x29e5038065802e 0x4a463386950239 0x2bac065c73b003e 0x147439d84f91032))) (q (q (w 0x120c00f80a70e6e 0x1d0439f87391092 0x19623e840900ca 0x1ca4053c19909d5) (w 0xb5444884890e5a 0x1aa43978b0b1102 0x47c2c6884d1282 0x1024094801f0aba)) (q (w 0x29a423e84830b6e 0x16e439c873f129e 0x112402c834900ca 0x22c00b83bd089a) (w 0x22e00b83bd0892 0x22c07dc51d1091 0x319c0388672822b 0x1cbc188813f073a)))))))) (q (q (q (q (q (q (q (w 0x12d40a989dd0fce 0x149c29587370e52 0x4a402788490b72 0x1cca0aac73b003e) (w 0x54c1358159914e 0x149c29587370e52 0x15742c686b30c2e 0x5541ac84251402)) (q (w 0x13c42485b9022a 0x120c00f847d0812 0x196045873f00ca 0x3ba045c11f1281) (w 0x1944be88490006 0x179404880e281df 0xfc444a8657016e 0x1bd44538285051a))) (q (q (w 0x73c0e987330e1e 0x15742d440b7809e 0x128c071c4b30b36 0x17f42ff88590ce2) (w 0x4a42dc8139016e 0x13c3948153074e 0x1ce427c80090016 0x38c29c400b8502)) (q (w 0x17f435688590d1e 0xc441ce807103a6 0x4fc36b8c670016 0x16e414082890e5e) (w 0x13c39481531092 0x1ce439d84f90dea 0x319c04881d28017 0x1b64397813f0dae)))) (q (q (q (w 0x21142f1862901ce 0x9ac30986151096 0x54c39d81290016 0x13c0ac86f50e52) (w 0x1d0404588628017 0x1cdc24980ef0016 0x112428e85270a56 0x10244fc842d15c2)) (q (w 0x2124241847d144a 0x2e032801712fa 0x1fdc47388f30035 0x5e0058017077a) (w 0x2c00b85231091 0x73a00bc2bb0017 0x4fc6338b9509be 0x54c2b184a10e5e))) (q (q (w 0x19b4367852b0e52 0x1acc35486b10c06 0x5c39b88b3096a 0x120c094851d0e76) (w 0xa3c20487390496 0x25f439f841d0dea 0x11f4005804f0ca2 0x2e005824b0a46)) (q (w 0x131c27c83b70e6d 0x168439d83a70aba 0x1cfc5258bdb0b3a 0x2c2298485003e) (w 0x5e14087410e7a 0x1f6c13580610b15 0x2fc36186bf0c2e 0xc8c39d84051422))))) (q (q (q (q (w 0x2c22985b90a36 0x1d042af8739009e 0x1860a987288037 0x2fc18888b10a3e) (w 0x23cc027833b07fe 0x19639b800b08ba 0x1cbc045c13f1699 0x1ca417d815303a6)) (q (w 0x12cc29e851f03ba 0x18c430186a90b16 0xedc35086c709ee 0x1cec03283a71642) (w 0x13c22985b9026a 0x117447984850252 0x2c22f87410abe 0x6c39c87370916))) (q (q (w 0x23cc22d830f08be 0xae200dc00b08ba 0xedc2ae859d01d6 0x2cac27c8737074e) (w 0x240439d84c717a2 0x121400d873f1496 0x1d0439e84530002 0xc3c39c8017092e)) (q (w 0x117c22e88f308b6 0x29642ce40178016 0x121400f873f0037 0x116c22e88f308be) (w 0x1f5a032c2810016 0x1ca40a9826b101a 0x1aa430b866d0a4a 0x1cec25a858b0d66)))) (q (q (q (w 0x16e429087370a32 0x5c22e88f3009e 0x117c3a0855f00ca 0x17da048c73d0016) (w 0x13c0a981d50116 0x1b5c0f789108117 0x1cbc27a813f09ee 0x18a404586d9031e)) (q (w 0x9ac309884b108a 0x2fc292872902a6 0x2cac39b84950886 0x240439d84c717a2) (w 0x4a4048873f1496 0x1d040278453090a 0x117418788f308be 0x19400b800b08b6))) (q (q (w 0x1d3c6418864802f 0x1d1400d80010b72 0x35c09d813d0e5e 0x14ac1ce80710046) (w 0xffc1df84430a4e 0x4187831f11ba 0x4a400b838d08be 0x117422d88f1090a)) (q (w 0x2f84005408b8016 0x1ab41678d2a8123 0xbec0a386290486 0xd1c3a2858509aa) (w 0x3a43ec872f0116 0x35c09d813d01d6 0x14ac1ce80710046 0xffc1df8443088a)))))) (q (q (q (q (q (w 0x148c187831f11ba 0x42dc851d0a4e 0x1941c6845b08ba 0x5c04884850252) (w 0x3ac5c440178016 0x2c2c4d180ad17b6 0x3d4479833b0002 0x116c22e830f08be)) (q (w 0x2ddc032c00b077a 0x207c2c5408b802e 0x19b430b86a904d2 0x7c25a89870cea) (w 0x1ca2048c04f0b72 0x22c40a980b79122 0x24439f8bdb0502 0x194244808b0e76))) (q (q (w 0x13c19d80bf01ea 0x1f4c19187370622 0x116c22e830f11e6 0x5e00b83bd0016) (w 0x21642d384f915d9 0xa3c39c858d0d56 0x102421286f50a46 0x1d0402784530b72)) (q (w 0x2c22e884908be 0x5c07d4065802e 0x24600f84848117 0x1ce435584f9141d) (w 0x1cdc25a85230b16 0x1d0442484530b72 0x1cec005845f0956 0x22c0488527002e)))) (q (q (q (w 0x212422f84ab00ca 0x6a071c0170016 0x1174071873f0c96 0x6e005845f08b6) (w 0x319c0ac8b3f1221 0x54c397813f027a 0xa0429587290c5e 0x148c39c84f90036)) (q (w 0x1cec26381290e6e 0x192c5258901090a 0x13c22980e30e7e 0xc3c424845f0e82) (w 0x5c005845b08ba 0x24421286f48037 0x13c005845d051e 0x22cc2e585548123))) (q (q (w 0x1cec29387370926 0x564291855d0a3a 0x13c204842500ca 0x6c005845d1092) (w 0x19600b873f0122 0x2e52048c017140d 0x19b434784850196 0x14ac39481530fae)) (q (w 0x1cdc424804f0622 0x1aba071c0170e76 0x121439480cb02a6 0x38c1ce852b00e2) (w 0x124c25a89a30886 0x1ce427c80910e6e 0x1d04027845b0b72 0x6c424800b08be))))) (q (q (q (q (w 0x22c39d80650e7e 0x5c4248523002e 0x14ac030826a80cb 0x25443978a4f02b2) (w 0x169c36186310c2e 0x16842cc82810aba 0x1d0402784530b72 0x1cdc242812908be)) (q (w 0x1174032864b0a4e 0x18600b88490016 0x472045c5fb1221 0x1214048cc6703da) (w 0x19428e873b0c96 0x14ac394800b08ba 0xe72065c0171092 0x1c42a980e38886))) (q (q (w 0x32c0eb808b0aba 0xcf4295872902a6 0x13e424980610966 0x114c39c851d0e76) (w 0x1cdc22f8741009e 0x6c032864b0a4e 0x2c22d845d061e 0x212429180171092)) (q (w 0x6e14f8017802e 0x1cec29381350e6d 0x1cfc22987390036 0x17441e87410e7a) (w 0x5c00586510496 0x17400b818480bb 0x1862dc888e80bb 0x86c29c890d04cd)))) (q (q (q (w 0x157409f855518ce 0x7c1a180610e5e 0x2c22985b90252 0x54c39f84b500ba) (w 0x17639d84f9009e 0x107437a828f049d 0x16e402e84850812 0x1cfc39d804f0ca2)) (q (w 0x319c2eb405d802e 0x1cbc364813f0dea 0x9ac42586290db2 0x121405f8129003e) (w 0x1d0441e841911ba 0x124c394815300ba 0x1cec293852b0e6e 0x13c125800b0036))) (q (q (w 0x5c39c86510e7e 0x6e00b824b0a46 0x74a00fcc490bbd 0x1cec02781530122) (w 0x1b6417f872e80bb 0x128c25985a10502 0x174038839d0622 0xdfc31886030cda)) (q (w 0x169c18786c30d72 0x13e42ae83df02a6 0x1cec2ef87370e52 0x1ce428e85270a56) (w 0x13c12584530b72 0x194420d84850252 0x2c41e87410036 0x5c1258523002e))))))) (q (q (q (q (q (q (w 0x3ac2f98b7e809f 0x148c1b6405d8266 0xc0118061873a 0x2a8446e805d01ae) (w 0x13c184831f150e 0x92c0058001090a 0x5c328801b0836 0x2e0a9880a8003)) (q (w 0x5e18683b9129d 0x25404d81c100dd 0x13e58d87d28037 0x39407380b90065) (w 0x24e42ec85548067 0xed441c40658b3a 0x1f8a037c41b139e 0x1bec3aa408b8002))) (q (q (w 0x170c2de87ca8123 0x32e0008d068173 0x1cec27c85bf16c5 0x1cd439887390e1e) (w 0x2d3439440e58002 0x16f42df87c881cf 0x3be465873a81d3 0xe9c07dc8610e69)) (q (w 0x4760008800822b 0x2a8a09ac0011381 0x556000834f18f6 0x58e00081011545) (w 0x1c9437989850e21 0xd3c0b141858002 0x65627c86ba82c7 0x69600080e90f5a)))) (q (q (q (w 0x6a600085bf0329 0x6be0008d0d13bd 0x1ce20aac19902a9 0x10ec33185dd110a) (w 0x31ec28d8977074e 0x147c394845316fe 0x6ce28c87350002 0x6642e08d090dad)) (q (w 0x1cc43a087390e5e 0x1ca40948139026e 0x6cc28c851f090a 0x7061088b828367) (w 0x75e28d811512ed 0x786000815316b1 0x34720ebc45303ad 0x7a610589c713e6))) (q (q (w 0x1c7a0fdc4cd14b5 0x1ce210bc7210352 0x8ee229873b0352 0x1cea122c101035d) (w 0x31ec0d7424b8366 0x6cc0748453035f 0x2b5419984fe849f 0x15ac2b4872f1476)) (q (w 0x18c422985ad0b56 0x44ac88590b76 0x6cc074824b049e 0xf8412742738e7e) (w 0x8ea127c73504e6 0x177a139c5210366 0xa562298b7f133a 0xbdc14dc12919b1))))) (q (q (q (q (w 0x15742ce872f0502 0x21642dd86310b56 0x114c14a800112b2 0x9cc000895910b2) (w 0x177a139c24f0366 0x2dfc63d8839106a 0x1e0a14ac00108a6 0x9cc14fc5bf0b82)) (q (w 0x148407242738366 0x39613983e10366 0xa962cc84a90aa5 0x3362158cb870e75) (w 0x39414a42bb8272 0x9cc1f081b3049e 0xad43068b8281cb 0x3942df824a8367))) (q (q (w 0x92e15283fe81cb 0x1cd2127c3d507be 0x4dc24240e581ca 0x396072874084e7) (w 0x6ba05cc0b90fa1 0x27120d7c41b10ce 0x1df438d8299025a 0x114c0d787b10e02)) (q (w 0x39420d8867083a 0x6be0728c270002 0x146c0748245042d 0x1eac28d81a4842f) (w 0x106c2298521042e 0x16f412241a581ca 0x85e3c687970e2e 0x1ca438f84fd1b05)))) (q (q (q (w 0x15a428f85190d7a 0x12d42c687210ad6 0x61446086a9051e 0x1c9438e86f30e22) (w 0x19c12289590fc6 0x58c3e141858002 0x147c28c88a90e4a 0xaf40c280e90b7a)) (q (w 0x13f43d54185842e 0x12ec3d687eb0a32 0x22342b58569097a 0xa3c2d685ab0b1e) (w 0x1f8c3ac88590d52 0x1ea42de806712b2 0xdbc0c287b10e02 0x6bc61388f3034a))) (q (q (w 0x1024229841b083a 0x1ce2072c00101ca 0x33b43944185941a 0x6be15985f4834b) (w 0x1d0210bc34f12a9 0x11dc39c40e581ca 0x44ac865b18f6 0x11c422987310e6a)) (q (w 0x17143cb429581ca 0x17143be43078ef2 0x325c3c143218f62 0x21a414a432590e6) (w 0x2c14056855a852b 0x40c243298802 0xbdc14c8bd6830b 0x1004397873f1a0e)))))) (q (q (q (q (q (w 0x196c318843b074e 0x31ec1f189590b76 0x11c443484530002 0x6943d6432b81ca) (w 0x1df400085190a4a 0x6965c982950656 0x19214ac1ed05e9 0x2aac02e855504e2)) (q (w 0x20f42638b2b0926 0x6942b885990be6 0x171c4f6406581ca 0x10ec397873b0cc6) (w 0x4a439a800118f6 0x114c41e84cb1556 0x17cc14085710b32 0x14845e88471074e))) (q (q (w 0x6942b8859900ca 0x664162406581ca 0x10ec33185dd0e72 0xe9c39a800118f6) (w 0x124c2aa85530436 0x114c28f87290a36 0x155c066823e834b 0x20f407240cd8802)) (q (w 0xcce0cc86828657 0xd0e3cb85c30f25 0xd163e185c30f7d 0xd463d885c30f59) (w 0x155c06680ad01ad 0x2522066c40112da 0xd7e39a800118f6 0xe9c1af85c30e7d)))) (q (q (q (w 0xb8c15e873b019a 0x154c1ee8492819b 0x1ca21afc30b0612 0x155448d84890666) (w 0xddc10d82c086ef 0x31ec0c286630bba 0xd141af83a706a2 0xcac06680670686)) (q (w 0x1940728453034a 0x11c407240cd8002 0x1cea066c8d1019a 0x12120c2c73f0b86) (w 0x19406685191ae6 0x6964c38736819b 0x3002195c73f0e76 0x31ec16043458b86))) (q (q (w 0x15c449c8a8886a3 0x39403280cd06bf 0x33620c883c80cb 0x263a032c0e500ca) (w 0x83c5c140e598f6 0xe2600086c486ef 0x219c3e885c50f11 0x1a5c11c897e8727)) (q (w 0x2dfc1c981d68737 0x124c08a89a283af 0x114c0eb83db0a36 0x4b438741d78726) (w 0x1cea1d8c72f0dea 0x43a08739032a 0x23042ae89a0832b 0xd3c4ac8d790d4e))))) (q (q (q (q (w 0x114c1c98194876b 0x194396419583ae 0xede20e848483af 0x18921edc3d51351) (w 0xbda1f1c92109d2 0xe4c39783e58dee 0x13d42a882ce87d3 0x2d3428b81d1031e)) (q (w 0x10ec07c83e90276 0x16ec32d86310c06 0x4a41c9845312b2 0x41c2837f074e) (w 0x248c07c894887d3 0x114c1f4839b09e2 0x11cc29287290726 0x11ec4bb8001074e))) (q (q (w 0x14841ed81d70a32 0x22321f4cb7f032a 0x1e1c3c1877f0122 0xe4c2dd863107ca) (w 0xfa424243938002 0x274468b88ee87cb 0x25fc27885571246 0x10741c982390736)) (q (w 0x149428c83e50812 0x65429083db03ae 0x10741f2419596fe 0x65639a81950762) (w 0x1cfa1c9c0010769 0x1d0407d839b8b7a 0x13644b8853c876b 0xe6e1cd874087cb)))) (q (q (q (w 0xf6c4d183a70769 0x2dfc229851b16ee 0x2e607480b8876b 0x1ce439d83930e61) (w 0xed422980b90e82 0x15a411740e98e6a 0x9ac25d824d013e 0x54c3f8884f0fca)) (q (w 0x1c1c3db875f051e 0x16ec30b84090f92 0xa3c446409f8002 0x1e5c37e878f0eae) (w 0x130460b422f8002 0x1ae43f887e5097e 0x1c0a1c9c0010fc6 0x2b1a1dac28f1952))) (q (q (w 0x12240a583b5041e 0xed600086cb0ce2 0xed427a82c70aa9 0xc1449388d105a2) (w 0x8bc22983930502 0x1024292853f013e 0x405c849a813f 0x1cfc04f8740845f)) (q (w 0x1941178485083a 0xe14292872906de 0x2e4050847306fe 0xf6c032872d0002) (w 0x14840ca8b7f0a32 0x45441c409f81d2 0x2dfc04f84530a36 0x1d042e0872e8143))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc2e0877c81d3 0x28607480a0822b 0x10dc398834f0e71 0x133442e41958002) (w 0x124c57281e90a7a 0x146c1c280a10e5a 0x2dfc032806f08e6 0x2df2037c09f0836)) (q (w 0x18a432c8437069e 0x18aa050c00105f2 0xe9c17c824b13d2 0x145c39888ed0142) (w 0x1d7a050c741053e 0x323c4a887070512 0xe9c2ae824a83d3 0x196442c81950b56))) (q (q (w 0x1cbc0f486290c56 0x24ea0cac741053e 0x44c0a58051037e 0x2a445148cff007e) (w 0x65452e8a570472 0x1ca439680a10276 0x2dfc03284530a52 0x93c239812900de)) (q (w 0x323a01fc09f0836 0x14a446a8729105e 0x1df43d587ad022a 0x1bc229803f0f66) (w 0x1a40b6403f8252 0x6fc0a281db09ae 0x14402b840505e2 0x33fc68b8113065e)))) (q (q (q (w 0x15d4296841b0e5a 0xf0420d85df0a9e 0x2dfc032803f1072 0x1cea01fc06f013e) (w 0x35cc01f40578b7e 0x27c20d806f090a 0x1b6a032c519007f 0x27aa034c6e702a6)) (q (w 0x1d042df806f8002 0x1942ef855d0e76 0x27c20d803f0a42 0x2e2201fc45316fe) (w 0x43004065993a 0x2861d38402813f 0x100420283a70cbd 0x48c24241138002))) (q (q (w 0x5b620d83e0822b 0x1a5a08acc270229 0x45401f419591a2 0x4566138484807f) (w 0x346a0f4c28b123d 0x8be00086cb105a 0x326a125cb4d03a1 0x1d7a127c3d507be)) (q (w 0x1b2a14fc7b702a6 0x278c117436f8002 0x1ca4229849301f6 0x1cbc39f828b0a3e) (w 0x8be39588690a36 0xf741d3832501f5 0x11a42368453019a 0x28ba1c9c03f045e))))) (q (q (q (q (w 0xcec2ad8617017e 0x114c35383a70b76 0x124c14587390002 0xcee192873f0e5e) (w 0x156a1dac00113b1 0xcec39a406580ca 0xe4c398822f08da 0x7a2117c72b007e)) (q (w 0x18b439b8153096a 0x1cec39f828b0db2 0x14642928729064a 0x1cac397822f0a42) (w 0x1c3c09786d683d3 0x4a40668484845f 0x75a0f4c03f03d2 0xfc0f4833b85aa))) (q (q (w 0xe4e000894883d3 0x29da1eecb510e71 0x17415c43e18306 0x20f42cc8b2b1556) (w 0xfc0f485710836 0x52c0c4834683d3 0x291c06888fb05b2 0xc8c25784a7080a)) (q (w 0x654249883d019a 0xae60eb81e9007e 0x1cd4195838f0871 0x323c31486590cda) (w 0x1cc439780010e76 0x326c39483b1074e 0xf8c2d980f901a2 0x122427880cd1246)))) (q (q (q (w 0x114c0ca85210a4a 0xae401f8519064a 0xfc23881e903ae 0x9ea066c03f0676) (w 0xb7463c85f313a2 0x75c2b882391936 0xfe01f81e9019a 0xfc4bb83db1755)) (q (w 0x7e4457863a819b 0x75e474827e832b 0x10f20f4c00107d9 0x421b41f98002) (w 0xc8e00083f28573 0xfba192c00107e9 0x4220432b8002 0xd1e00083968677))) (q (q (w 0x251a12fc00104bd 0x44b4438f8002 0xf8e000896a872f 0x16ea1f4c0010fc9) (w 0x44ac43ed8002 0xfc600086cc87df 0x27321f9c00113ed 0x455f43f58002)) (q (w 0x101e00087ee8807 0x257a208c0010bdd 0x44ad44158002 0x10de00089648867) (w 0x32ea21cc0011919 0x4276443b8002 0x10fe0008b26887b 0x2aba220c00110a5)))))) (q (q (q (q (q (w 0x467644578002 0x11d60008cc888df 0x34fa24bc0011119 0x43f8449b8002) (w 0x19e00080668947 0x332000c0011389 0x133455944a99206 0x133415a8ab90957)) (q (w 0x1202256c679028e 0xade15b842d156a 0x2ecc29e44bb827a 0x195419144bd88fa) (w 0x131e5bb85528983 0x1dea0acc1590e55 0x14f2269c7a70b82 0xc0e18189f30a1a))) (q (q (w 0x195c30b82690e55 0xc0c26981590656 0xa042cb84830c96 0x106c10d842d0812) (w 0x1d942e087548607 0x52c169823e89ab 0x17043bf44db84aa 0x21e40f444df8f7a)) (q (w 0x2fd42e0891489d3 0x135426f815309d2 0x12cc26684db09a6 0x106c20483030b36) (w 0xd1c39843038a3a 0x7a4269c6530c8e 0xe2c1a4873318ea 0x25140a58b4d0386)))) (q (q (q (w 0x166c32584cd0a76 0xc0c11980e9054e 0x146c28e851f0e52 0xe9c5bb8555016a) (w 0x29b420d8409098e 0x226c06c42338852 0xf40c6816f0c4a 0xd1c2718d00807b)) (q (w 0x7540b7c6470fda 0xc8c12f81530ca6 0xf462e81590e56 0x14f428682ef0296) (w 0x271c39c87370e62 0x15d463a8b4d0926 0x4e4399851d0a3e 0x3a428f8729128a))) (q (q (w 0x102428d864b0906 0x10a4536842d0836 0x146411985950b22 0x1adc2ba814a807b) (w 0xf601e847c8467 0x2b22073c20d01cd 0x108c23e425f84b6 0x24e201ec73d007a)) (q (w 0x337c3b343038ae6 0x145429e44c78f02 0x1ada26ac1450306 0x15c4234845f16ee) (w 0x106c5d3859889b7 0x19226dc57109b6 0x5b459b83bd16ee 0x2efc527830b0612))))) (q (q (q (q (w 0x5bc30940658996 0x1cac0a982690e86 0x1cc43998c750e72 0x156c10d8737169a) (w 0x2ac432b416d82b2 0x31d4395832502a6 0x5b41d387330e6e 0x14645bb851b02b2)) (q (w 0x2e7428f87290a3a 0x16841408bbf149e 0x136c07480650996 0x1cb2032c73d007a) (w 0x1cc439a873902aa 0xfc11982e505a6 0x147c49a87291206 0x19428e851916ee))) (q (q (w 0x136c07484530956 0x52a032c73d007a 0x15d42ca8155924e 0x3a45bb81c10d6e) (w 0x106c211873d09b6 0x333c01e806508f6 0x240a01ec03d00ca 0x14fc33c8ccf1496)) (q (w 0xc0429e4065807a 0x5be269832282db 0x34544c0825517e5 0x56463a816e8467) (w 0x1ccc29f84ad0466 0x120c5a6816d0b2e 0x29141a48381128a 0x1024211841b146a)))) (q (q (q (w 0x12ec394806508fa 0x147428c851b0a3e 0x19633c803d0a7e 0x17420b6cd0508f9) (w 0x35b431e87370636 0xcac1928409066e 0x1cac153827b017e 0x17c03180bb0436)) (q (w 0x3f408c82c1117a 0x179c2ee88510236 0x115420186630cba 0x1bd439683ad18f6) (w 0x1cd436b870f0e82 0x4f409c81290cf2 0x17e032803d027e 0x147406640bb8e66))) (q (q (w 0x168426280cd88fa 0x3f620d86791496 0x33208cc3d512f9 0x3f41578c3b132a) (w 0x2ec20d84011496 0xf429f80650cf2 0xf2c08c83c88177 0xf429f8065015e)) (q (w 0x146c19740658176 0x19e44b683ff1496 0x17c399803d0a7e 0x2ec20d87328177) (w 0x17e28e806500be 0xb4c032cc7315cd 0x14fc2568ae88177 0x1d0202fc05f007a))))))) (q (q (q (q (q (q (w 0x16fc3a0405780ae 0x3c601180f0819b 0x167207ec41b0909 0x2b0a08cc2a11792) (w 0x2c040ed416f81aa 0x2e3a119c1ab021e 0x2cac26b425984b2 0xa845e48cae84d3)) (q (w 0xc00380d8866f 0xf3405186348797 0xf365df80668147 0x120a255c08b0d71) (w 0x1ae450b44ad97be 0x17041f6808b0c62 0xbd404586288977 0x134e0948564898b))) (q (q (w 0x1df226fc5c50001 0x8dc62d44e39536 0x4340578b7289d3 0x13c62af878889db) (w 0x32e41788123089d 0x48e11c84930e26 0x1cea243c129090d 0x1cfa27dc72f0b8e)) (q (w 0x122c3e144fd8d6a 0xda61bf83688a0f 0x147428d84a908f9 0x1f0c2e287808a1b) (w 0x1446437877a8a1f 0x11da29dc51d09f5 0x192c3dd454f8cc2 0x21a22a8c77f0b8a)))) (q (q (q (w 0x1bdc04845578846 0x158e22f8a448123 0x196c49484530571 0x27ec1d6864f09ee) (w 0x158c190834f147a 0x3a447985510a22 0x143c29d83070812 0x143e2368a408643)) (q (w 0x143c28c851b0641 0xc8639e855701d2 0x6fc35a450f8c96 0xc842fc8591097a) (w 0xc86074850f08da 0xc8429f803d10d1 0x129c249432189f6 0x1de42e38792897b))) (q (q (w 0x2f442cc450f8a76 0x39a2a8c9950a23 0x142c265853d0a3e 0x14ec07484fd107a) (w 0x11f4434858509f6 0x2ab429e40e78642 0x11f422f80e889fb 0x51435a45578642)) (q (w 0x15a6074886909f6 0x1cb424583ad0665 0x44c16e87370e66 0x50439485a101d6) (w 0x114c238820d03fe 0x121423e84fd0a36 0xf407383210996 0xd3c27d80e910d2))))) (q (q (q (q (w 0x3a4190886a81cf 0x1ad427d89ad01ce 0x39e27d886901d2 0x3a41908bb110d1) (w 0xb74307876c8227 0x50414082ad0eb2 0x147c5cc886d0e52 0x146426584fd0f56)) (q (w 0x16142978471107a 0x146c3d48485007a 0x21a42b481130296 0x39c074832109f6) (w 0x39e190847d0aae 0x143a089c32108f9 0x1da2199c0e70a3e 0x15f4307814b05ba))) (q (q (w 0x21b42cc82810306 0x17143ab83330e52 0x132c27e87790b8e 0x44c28c8791107a) (w 0x143c1908307007a 0x14ec073878f01d2 0xab410681408667 0x7ec52885a10296)) (q (w 0x121427e84710666 0xc1c089883d0996 0xc84073850f0a76 0x39c287851b01d2) (w 0x3a60458a3081cf 0x234c3b784410ea5 0xc1e1d683248227 0xdba190c36508a1)))) (q (q (q (w 0x1cba199c5470d3e 0x115412244fb81d2 0x13f632a8324848b 0x472287c4ab0b51) (w 0x7b4074453b81ce 0xc7618e83ee8aaf 0xfc22b4c0e70711 0xa0400045798c22)) (q (w 0x96e12d8aba8afb 0xfc2157c2af1a45 0x2b7418145899172 0x13e42df850e8607) (w 0x163605a82428a1f 0x20f42c7c42b12c5 0x171c2ab459799ee 0x12b609984ac8aaf))) (q (q (w 0xfa22cfc2651995 0x2adc68945a7851e 0x70457445b9995e 0x15e61a785788b77) (w 0x8d611a8b771a51 0x1cf41d6834f0675 0x170639887350e72 0x115a2e2c9870efd)) (q (w 0x4bc2b445cb8202 0x130408e45d185e6 0x10522eac3170983 0x336405c44158abe) (w 0x39a2ebc48308e2 0x2e8c22645d9924e 0x106c25444498892 0x14416745e592fa)))))) (q (q (q (q (q (w 0x23322f7c1ab16c2 0xdbc2ea86710812 0xfba2fac3170916 0x162427545f781ce) (w 0x1dd414587668b13 0x13ee07384fa8bf7 0x1806242842b180d 0x53404fc09f03a5)) (q (w 0x1d0427084148c13 0x1ccc1d682b90e7e 0x196c0e887350e7a 0x1ce41f683ef0c06) (w 0x1caa20ac45301ce 0x2014145814d148e 0x18c430182f503a6 0x1cbc39f873907da))) (q (q (w 0x1054216872901ce 0x35bc0ee883b0a46 0x33dc242842d083a 0x1056295872900e2) (w 0x1cba270c4930d6d 0x77420a8281098a 0xdc5a2441581ce 0x25604a839d0a4e)) (q (w 0x10742128387082a 0x1056300848519ee 0xfb43018ae70225 0x2e403387290a46) (w 0x2540388527085a 0x121420e8425070e 0x25141078209042a 0x7742958601082a)))) (q (q (q (w 0x16d428a40959076 0x7b40e74113838a 0xa9c69a8304841f 0x10962df811c882b) (w 0x1c08689c316e5 0x106c65880d8898b 0x9f455b80230a2b 0x362300cc770302)) (q (w 0x2adc28a460d92fa 0x9c411b86008c1f 0x8e40b682390462 0xe24397460184e2) (w 0xc2c1a08d188c23 0x8c411c8c7709ae 0x9c428f85290c27 0x122c19946018c02))) (q (q (w 0x1ccc54d87348667 0x186e1b788510e7a 0x18b62fb88991749 0x1ccc39b85f50e71) (w 0x92a2fac0e70e7a 0x215c3c5424b8a2e 0x1e343ca87910f1e 0xf1c1e9859c8c5f)) (q (w 0x17d4398463b9876 0x14ac327c5290beb 0x194e316873c8ca3 0x109232cc59d0aba) (w 0x1cec3a08a9b0caa 0x102439e87330e6a 0x240c226416d82da 0x18ec16484d102da))))) (q (q (q (q (w 0xb4c16a814b18e2 0x9c406a80bb017e 0x8e406082370462 0x275c09b8cf48177) (w 0xac429c416d95aa 0xec231dc73b0e82 0x1ca232ec12919b2 0x1b3c29c81ed0ca2)) (q (w 0x1cbc3a083f10562 0x39c06a80bf0e76 0x31dc25980c10176 0x14e611882710472) (w 0x194622f846d06d9 0xe243c284e30ef5 0x16440a5818d03ba 0xdbc2db885105ba))) (q (q (w 0x102432589f90702 0x4a41ce865108fa 0x138e073852d1556 0x194666e84c91325) (w 0x1944271852b0be9 0x2fc11882390a72 0x7406a8bcd04ea 0x30405d82710056)) (q (w 0xda40d38a5289c7 0x11f40a5845f0b5e 0x168453d830f09a2 0x5020d3c64b0b3a) (w 0x120c1c1872f13b6 0xb7c3188a530762 0x11b428283ed058e 0x294a0d3c0e7034e)))) (q (q (q (w 0x2f2a0e3c1c70706 0x1cea04bc1c7012e 0x1cbc1c481c783da 0x63c125816d0762) (w 0x39c1f68603012e 0x184c26881870e52 0x148429181a718ee 0x7405d84e30a4a)) (q (w 0x8e40608bcd019e 0x11f204bc23104e2 0x134404b864b003e 0x148c0d38c770c26) (w 0x8c411c84e30a42 0x9c400e80cf179a 0x50204bc0c10176 0x52c16f853d0426))) (q (q (w 0x17e416e8aab0b22 0x10a4325883d0a12 0x14742fa416d90da 0x25c28c816d0b72) (w 0x30406780d50176 0x9c405f82310472 0xc4c50a8142812f 0xe9c0a783ff082e)) (q (w 0x1cc419783cf0ace 0x152c24f84a10bea 0x146443f851d0a8e 0x17dc1f888990fda) (w 0xb4c28f80e70e52 0x133439b814b036e 0x16e43a084b30996 0x2fc118821b18ee)))))))) (q (q (q (q (q (w 0x1cf413880970006 0xb7435a40bb8472 0x109c06c40bb8176 0x126c3c6414f882e) (w 0x16cc1fc892c82db 0x113c4d38cab08c6 0x25c08780550c02 0x53c59680fe834f)) (q (w 0x52c0c385a10b36 0x8e40d38233037e 0x25c0018231046e 0xf5c1e440ff84e2) (w 0x69c2948bd0834f 0x3fc20d859d0b42 0xc06c82710472 0x3fe3948237012e))) (q (q (w 0x8e432741a790f6 0x3fc0688271017e 0x3fe0d387290a4a 0x1e220d3c2f90f05) (w 0x1832109c7cb03da 0x1674681823390f6 0x8c404b80030c1e 0x92e1388239046e)) (q (w 0x2cb4189c5150b39 0xd8452943698006 0xe0e237873a86c3 0xc3078369090d) (w 0x8e411b8231012e 0x11544f743cf84e2 0x1c3c3a08735191e 0x16742ae873b0e5e)))) (q (q (q (w 0x258407380030c1e 0x16041e780030c1e 0x183c2ce8c3b089a 0x3fc1b482310006) (w 0x8dc13880970176 0xc11982c90472 0x8dc138809706d2 0x108c2bd42338472)) (q (w 0xc3c1b0852c86d3 0x2fe42d08a5d09a2 0x32ac1b483130b62 0x3fc0e482c70466) (w 0xc13882370472 0x184207fc0bb012e 0x1202119c07f0a2e 0x8dc1898bf91a06))) (q (q (w 0xda60948aaa86c3 0x25c001827106c1 0x3721b0c12906d2 0x11f406c883d08be) (w 0x8e41258bf910f6 0x3fc04b8003046e 0xc0878a988497 0x148c10d8658879f)) (q (w 0x8e4138824b0a4e 0xfec198427181fe 0x53c184835b073a 0x3fc001852704e2) (w 0x1ca2138c237012e 0x25c13880850466 0x39c1b080ff0176 0x1a3c31d40978496))))) (q (q (q (w 0x133463b40bb8116 0x31ac67140ff8556 0x52c15580ff04fa 0x3fe04b82310472) (w 0xf1a118c2d1194d 0xf845e9423387b2 0x7f4394424b82f6 0xd6e0be864084e3)) (q (w 0xc121b0c13719b1 0xc8a102c13f040a 0xb5420a43c7818a 0xf66295873087af) (w 0x2ac057844d0c35 0x11ec1778bf91aba 0xf3420481390836 0x260418281450302))) (q (q (w 0xa9c293892512ae 0x9d401480bf00ce 0x5565e08154879b 0xc1469c81bf1ac5) (w 0xf865dc82a71782 0xfee033808f180a 0xac4224847b0d21 0x20fa20ac73b0bd2)) (w 0x2fb423d89d117ca 0x10545e289bf0626 0x4e40568067054e 0x20acc670e82))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,70373106712608),(5,93696215596106098189680687),(11,8966171583096624423118),(12,130868802688602808906743815),(13,61661120461090940959932552),(15,623997044361407791259945992392),(19,16980123805),(25,381130874163315303672878127829024814317585),(26,14765531289),(29,986407629835854027),(30,136905371951218),(31,1094496220117393614),(37,8929210537655454359691),(39,73450766923757856256327884),(43,16913399937),(46,5050921696969553917388897048010903),(47,1121528811319730305),(48,8043712773423704948874),(50,75264561580615967167668396),(51,136352395354240),(52,8486322008206566809616),(54,544755278406032920444406988938),(55,70377133736028),(57,1892398),(67,69521315270132644193656966),(69,3383424),(70,117659959230615),(72,1116998272919207993),(74,932342440383422609),(75,1121499123834839191),(78,6494010606654292369548),(79,576487143736918030),(80,972895727079022663),(81,28110587807869520008265734),(83,13355924648406880313391),(84,534855084556336815274632355976),(91,1859630),(92,138555110064257),(93,9298240005711634169904),(94,1080959577744744497),(96,842273747645841542),(97,8486484144393913065499),(101,1116992771736477728),(102,16912490609),(109,12618090910408166268998),(110,9187568539678377894089),(113,8154447284910385840270),(114,104580717400719211002290235),(115,1572993),(116,576496490189815840),(119,16107307087),(120,1089990971020664967),(121,139104597401805),(122,14430052512),(125,8634058124473125273682),(126,16711868576),(127,9298280512273448853676),(129,102814874558598),(130,8634067138824709456011),(137,15906717917),(138,121510464585885),(140,1121515066753458342),(142,3506304),(145,181855564736484595030415944897156395955890571766284427),(146,14832279698),(147,11585037213481465929757),(154,68723839205408),(161,222104838832168),(167,9187455941986816770182),(168,13208413748962376736809),(170,7121271975400717942929),(172,117659959230487),(177,32342160285471893740666909),(179,75264635363083714307678375),(182,6937153602761000305435512970862614),(183,972895730905047175),(194,16644964481),(202,37783396492986988307562525),(206,13355924648406880313355),(207,17531343052985563827470346),(208,32038452888361113923944458),(210,13208904651218371756102),(211,96722920871087219277168672),(212,68727060914268),(215,869290946692645017),(217,1121515067424448672),(224,1121528811319795872),(227,131945757810735),(235,7932924208295196278922),(240,4722830383870988599310),(241,9298028296396704981071),(243,1139516820879048849),(244,1540279456911474758),(252,1558296054712582170),(253,1121528812863414441),(258,106115221545105),(263,11142342363015744405542),(265,9298239982621621100591),(267,109412398870107956041179215),(268,72542670448848202592682128),(278,76171477315281164759916679),(279,85771571175457),(280,7121285486199264608423),(281,1089988771729023122),(282,133606837543093),(285,131957100617853),(290,8965694149300729634845),(293,42041886280970012701146392644845707433),(295,1094496219781619895),(296,13208765039629923311714),(297,9187577560622870315190),(299,38689869442725882091987023),(300,75264487744095128223375527),(301,16712007861),(303,9335174031209408176300),(308,8855486620552029077654),(312,97318390079534),(313,14496800913),(328,11806492703664101392409),(330,11806492730053185962031),(333,16711393313),(334,36269877760486248263516184),(335,8855473083357954695207),(338,75264635376620353927921863),(343,1121529913448865973),(344,131957099831405),(347,9298280542510689550489),(348,1558296054712647754),(349,16711688349),(358,842270998598467723),(385,1121529913046376617),(387,12618090910408099020822),(393,9187577528181639495814),(398,576524531696025650),(400,986403781007851659),(401,1540279456911376406),(402,1540278906820018198),(403,1040450275608486038),(404,73450582442805770187129014),(405,1540279456911474710),(409,4722888963655520280626),(411,9187564043223428407462),(413,1558295504352788506),(417,1117024662808698958),(418,1116971881083052111),(419,1504245711217672206),(421,27506161805062804009533446),(424,1414216051008692274),(426,73148129640485127040745618),(427,32039412254177976394006534),(429,12416549031),(430,490938544106831888),(431,1139547611231617217),(432,16711393425),(436,16980582433),(439,3440768),(441,1630361895557636173),(443,1121502421430042769),(446,198465338834984),(449,131945757794336),(452,70373106647072),(455,563016481593032760),(457,576511335945879578),(459,576491542320398358),(460,85772108693537),(461,16913465473),(464,8929264569304701395113),(465,114852675792889122365546525),(466,378345254753468432),(472,105563586494497),(474,544971292731113504),(475,14429716633),(483,12617969311017995788313),(485,117657945956491),(486,4868290870390198858636826707681408),(487,8117553794562600878219),(491,1121502422638190752),(492,1433678),(493,8486497687635838484680),(494,128657490829387),(496,75262753551993265158619281),(497,4722911466257004249113),(498,74962293209710013011329184),(499,8080624277618901082254),(500,576527280542253112),(502,3539072),(503,3408000),(504,3473536),(505,7708172398800220013494626989596701),(506,38690238400125353480118301),(509,7121280982599033036928),(513,12765561280206010277917),(515,4722884455657577693222),(520,576524531696156754),(522,23021327195924237763839979415751654121098989010991),(523,136903762043084),(530,28723617905),(535,9298280542513307295960),(537,68727597850716),(539,70372704010266),(540,28455182449),(541,7708172342585058639872490431930394),(542,576519580135342127),(543,576487143736950822),(544,4722830383871055749134),(548,8117553796211801292946),(549,990912320115400731),(555,70372703944730),(561,139103053766856),(567,62126769430560),(570,576523978181894170),(571,12765628834750780792858),(572,73450914547251691101208776),(582,61479310120983581885907971940762877992),(583,1094495670428688586),(587,4722911480553876947000),(593,576527279736946744),(596,8486497688185728516296),(597,3121280),(598,1286297),(605,4612231016110881308737),(606,15705383139),(608,576509136654090262),(610,8634062628076712738963),(611,94909310780768273616486447),(617,16979828769),(618,76171219020335036996460713),(620,9150670557825929183400),(621,1139547611231822045),(623,66524816015392),(624,73753441168080973772538068),(628,842273747041968275),(630,70730241049204429214081162),(631,130305953980587),(632,9298023770806375309376),(633,13825351697),(637,105556874756128),(638,1932092074401251350),(639,37783101318056363772248104),(640,96723253146716106056540192),(643,9150638968851158327395),(646,132505648423112),(647,68727262290027),(648,75264635318065312367788238),(651,1080969473349263407),(669,3506368),(674,8486331036855090684078),(679,15827788350986566361114),(680,75264635367604908268863694),(683,508942495779250208),(684,16980304032),(689,626470808524551736640463814860),(690,16979853469),(692,105557478735904),(694,297140974715081595626671513649),(695,921139219441970303187357696050),(700,4722852930459380867114),(702,101713416036384),(707,7708226811946787259666526789640240),(708,576519582752784426),(710,1089987120515678387),(711,13490135185),(715,16979796113),(719,59822521210098784730594229708680224808),(723,4722911482202137485337),(733,1121528811319943328),(736,104581012674759272432328730),(738,886434588447054839993682411584),(740,213856219643910),(741,576510784042254365),(742,213308745809960),(743,222652312666118),(744,35737349365777),(745,224853617901608),(746,4722830402015615115286),(747,131952134037633),(748,101166680899713),(749,2810167),(750,3547451),(751,9187577558973267247304),(752,216057524879400),(753,3514649),(754,1121522765482541256),(755,3547421),(757,220455571390504),(758,9335174031760170688684),(759,6899915547366716153995),(760,218258695880776),(761,1139547611231617208),(763,3408064),(764,1139544862318362829),(765,9150449853946866901047),(769,3547439),(770,9334921796642510594208),(771,3186995),(772,752171509736661006),(773,119857236893723),(779,3547447),(780,128650578813027),(782,166579971440682),(785,2842939),(786,73450729886136376067539078),(787,136355885244595),(790,73148646198845036336930866),(791,7505090787060779112545627602010162),(792,3547457),(793,1441220604597829680),(794,3099395317538511470598),(795,1824024375511933004),(796,14497194187),(797,111230473644551595707138096),(798,224306009833544),(799,139101174333608),(801,8929174493463661822102),(802,284757342233196325944452268046),(803,3481935),(804,4722776353871411855374),(805,16711885004),(806,1099011915446534354),(809,8929278100444950724658),(810,3514711),(813,3416411),(814,136902083805217),(816,3514715),(818,126455515504777),(820,1310813),(821,113812339245120),(824,3449191),(828,139104932995265),(831,1094495120404332698),(837,37480832969660159670714408),(838,1925166),(841,8892199938872944361518),(843,1099011914909311159),(847,3449203),(850,11142099159290017587238),(851,4722848418613416312911),(858,139104932995244),(859,9003105606939157643476),(868,16980123801),(871,3481969),(874,1080949682140209180),(900,1974318),(930,783705505234690097),(931,9335146978823103701131),(932,7933050325029493072014),(949,9298212923639857995875),(975,106114953125934),(995,1094498968963309715),(1002,2941231),(1003,13208413754460270542886),(1008,13872496542763753201752),(1014,3481959),(1018,1974350),(1021,11142297321521979711530),(1023,9187564022332707479729),(1025,7121285486749557317782),(1027,1094477525801844870),(1028,1035907086716551247),(1029,11437526296992653131814),(1032,72842503516234865525325911),(1033,109962371203209),(1037,9003105606937009922230),(1040,9187564034427402395801),(1041,1139547611231568050),(1042,13490192537),(1043,16711418009),(1045,1085473625417785504),(1046,3449143),(1048,990912328639307915),(1049,3416379),(1051,76169447916704787734986908),(1054,16980353224),(1056,1139531116141191322),(1057,16980336800),(1058,3481903),(1063,11437765008663691845682),(1064,3449175),(1066,599232500292500697545736077446),(1067,111829881547431942942285874),(1068,3416445),(1069,9187573042176412975271),(1070,106115422912680),(1071,842269349062525062),(1073,1139547611231699122),(1080,1139547611231748312),(1083,139101174399144),(1085,136902151168153),(1087,133056611278947),(1091,4612208486566060294176),(1093,1135009373095297180),(1096,1859759),(1098,32340684347767820887670790),(1099,138555109056627),(1100,3416435),(1101,8966153571994233585811),(1102,11142315338119445266446),(1103,9150639008432972570679),(1104,1630414672786972770),(1106,13651153631026661179442),(1108,9150639005139001606187),(1110,13208332681418425950255),(1111,3121467),(1114,105561236906039),(1116,3481963),(1117,9335169527061367455956),(1118,1414193508872806426),(1119,109411771653779054783848495),(1120,3416427),(1121,8633913996085943459883),(1125,9664602191),(1127,132504036917312),(1128,16645005533),(1130,1711436585461702748),(1131,14765695187),(1132,76473745663672971553325268),(1134,118211393167510),(1135,14497259731),(1136,1745107),(1139,129207314825421),(1141,113813010833543),(1143,8486326530506415587462),(1145,14564384972),(1147,8966176068551893532811),(1150,14765711564),(1152,9298280542513307254996),(1153,14832853192),(1154,116010826260627),(1155,930969599781064652067789275161),(1156,8634112159971199967296),(1157,599232500034115663481835536518),(1161,106115020226720),(1162,8486466157489234174016),(1163,138555110105300),(1165,134156727500975),(1168,1094477526070509718),(1169,1094477526070542490),(1172,9335169527061367455961),(1173,15638012064),(1175,1103503417626951836),(1176,119310837670039),(1177,1094495120471548054),(1178,133605831188693),(1182,8892366572059559641222),(1185,1094498968359362743),(1186,14765531281),(1189,73450877460088965743984778),(1190,136903627784342),(1191,8634067138824709456076),(1192,1441220604597829664),(1193,8633918497494601515146),(1194,13356005721448725102666),(1200,14497259677),(1201,14496768145),(1203,1925198),(1206,118761685926023),(1207,106113609965617),(1209,1802273),(1210,1802329),(1213,9187577558973267239112),(1214,16711909591),(1216,8486331036855090659496),(1220,824256049930616982),(1221,869295345343209638),(1222,133605830647955),(1223,12766200854575686836250),(1227,1139547611231781084),(1228,1080992019110232231),(1229,828762948696744071),(1231,13208377723464228552774),(1233,9298276039463033012434),(1234,1121528814004240556),(1235,986403780672577675),(1237,9335147007963584700620),(1238,1974378),(1239,1085473625149415592),(1240,1310809),(1241,109412029908202684592807978),(1243,1040450275608510671),(1245,96718234826095207838384153),(1246,101167352135815),(1247,1121530462130938039),(1251,132504104632497),(1252,133605831123122),(1256,119861331779735),(1257,195164521971718),(1258,14765236369),(1259,13758603409),(1264,1121524415823511724),(1266,136903896260813),(1272,9187559539076595622088),(1273,136902151184556),(1274,968374537145409671),(1276,1121516718302814411),(1278,85222285721734),(1279,972895731106144394),(1280,9335151511563212128460),(1281,9335174027361318961352),(1282,114857140314786375599358009),(1285,12081045672),(1288,114852565094406983399596124),(1289,8929206035155875692742),(1292,869297544769044625),(1293,106114416181405),(1294,1085473625417711761),(1296,118207567044679),(1297,14698127515),(1301,8929066404872709161106),(1307,1090000317138518221),(1308,14765531293),(1309,11806479223655571660841),(1311,72544183289043224811126926),(1312,9335169527061703000269),(1313,599233709255209296722970951818),(1314,599233709292125307270466224332),(1315,1094477526137757862),(1316,8929061901822569136274),(1317,9298280542513911234761),(1323,1121529912375042229),(1325,1121523865061089449),(1331,1085497268139040913),(1332,130306826453197),(1333,9335174031209609765079),(1335,73450729886136926427529384),(1336,4206335084795594637352),(1337,819738705199775883),(1340,1089991520709894349),(1341,9335174029561080512725),(1342,113809252556943),(1343,9187564044322335940742),(1344,8929215044004330725581),(1345,13651153627726985224245),(1348,16980123816),(1349,1842034374364004401),(1350,777460801234050365134383431720),(1351,121510599155912),(1353,1121529913046376658),(1354,102266796662930),(1355,1094477525197996179),(1357,12618090910408166268950),(1358,11806479192864816627729),(1362,1121529362820833482),(1364,950361788171845811),(1365,16980582560),(1376,116009685147786),(1378,118210788794518),(1381,1058448728716075162),(1384,11806479223652350337056),(1385,1747432393037717551),(1386,14832697501),(1388,1819489987075645487),(1389,102816485294234),(1392,120960977551507),(1393,12953387165),(1394,1121529913046163637),(1396,12953542824),(1397,1695790),(1399,869295345343144086),(1403,1139531116342476954),(1404,124258908258418),(1406,11437499272096421175318),(1407,986407629500252314),(1409,98416425255046),(1410,8966135548799832473746),(1411,8486470663288824971398),(1413,1094498968963571890),(1414,1094498968963571893),(1415,73450582456316567458594962),(1416,8929066404873044705419),(1422,599232499111764944048062873734),(1423,31131758528153741401669642),(1426,111829918476942290041921591),(1428,11437499272096421175334),(1434,3947868971642804027406),(1438,1089992620221554834),(1440,8634058074443668545626),(1442,1035947225669755014),(1443,9335174031210079281335),(1444,837748703112060986),(1446,113259361722383),(1447,824256600088977543),(1451,9298276039463032791218),(1454,995415378779332754),(1455,139104597278893),(1458,9298276039463032750258),(1461,73146875099735434166681735),(1462,14430077088),(1464,73450730012249808406995078),(1465,8634062630277010899082),(1467,1974499),(1468,8486321992267675230262),(1471,1135028616763613340),(1472,1135026966354985116),(1473,1121502421899878560),(1477,6494042137350181625991),(1478,788223404620783751),(1479,9187577558973266985127),(1480,623997044361407791257462669479),(1481,1769505),(1482,13577348635934797389872),(1483,111225640025577860217970735),(1485,134705611301043),(1486,14497095825),(1488,1121528814205739184),(1494,13355929156955920621615),(1498,1121524415823773900),(1499,14497095833),(1500,1121502422369714342),(1502,136349643120727),(1503,1121523865061171383),(1504,869295344739156113),(1506,134704335896755),(1509,16107815056),(1510,101167351849095),(1512,8597218685024632193230),(1513,8929061902373466046630),(1516,13691519129),(1517,1121514518809747640),(1518,14698152093),(1520,121510733488343),(1521,1441220604597764128),(1522,102265051635847),(1523,13208386729564038815782),(1526,1121530461325631671),(1527,108202698242195238399959087),(1529,599232499111769452597506064552),(1530,9298194954321929101383),(1532,1121515614361501830),(1533,103371053301484930229534799),(1534,106113677533263),(1538,12953329680),(1541,9003105606939359002838),(1542,113262650990705),(1544,1099011915244781735),(1549,940910601334199779887437021270),(1550,13355924648408021327914),(1551,968375087236792473),(1552,76171477315281164759933111),(1557,1711455827921969268),(1561,1090003065044598898),(1564,842273747646120104),(1571,108203325485551235583762502),(1574,113643749955257346237980728),(1576,1099011914909573335),(1578,1058466323049701515),(1579,6899906535768945041562),(1580,1090000867967713355),(1582,1094477526137757831),(1583,6899911046515666509959),(1584,10403111055),(1585,85770296336475),(1586,118209782145048),(1587,131951059410991),(1592,76171514204269011489185972),(1594,126457662332999),(1597,85768014356507),(1598,1139547611231748280),(1600,128646820257835),(1601,9150620988537844391975),(1602,1094495120403939478),(1603,3431472739662302363654),(1604,1094502817254269129),(1607,11806492730053185888288),(1609,11437247068317056942099),(1610,1121523315305357481),(1613,1099011913835569335),(1615,124806113878154),(1616,37783396502000237560561704),(1617,69521278372144197561409710),(1618,98967926202513),(1621,16980074664),(1622,1914089222441812010),(1624,136905573728409),(1628,8966135553199758000274),(1630,1080981567977472079),(1631,14698422429),(1634,14765621401),(1637,891425031574052344718489354278),(1638,129205569593457),(1640,16711901344),(1641,136903896080529),(1642,121510733488281),(1643,16711778464),(1644,16711418013),(1645,139104932602001),(1646,1089998668676251814),(1647,1414189110826254383),(1649,623997044361407791257462661287),(1651,100615582834826),(1652,626472924366146514227314466984),(1653,1139544311555612853),(1656,12282405030),(1657,14698127505),(1659,14765203601),(1661,111830250545370408986271794),(1662,134154512908402),(1663,76169411027718040785748122),(1664,108202661326189092844003375),(1669,139104933027954),(1671,8043708243427744768027),(1675,119857237680263),(1679,12550733981),(1680,113813011087375),(1682,108203104088588605979025455),(1683,111834936590322284357967927),(1685,11142887365099632590862),(1686,8855491099955487432747),(1688,1134986279256989775),(1689,131954348662863),(1691,1085473625350676640),(1692,1089973376754573478),(1698,8965959893569615552647),(1700,69521167673662056447795350),(1701,9298276039463033053394),(1706,9298212957725321977899),(1708,1139543212446720173),(1709,76473745663672971553079447),(1710,76473745663680668939780263),(1711,1103514962096447634),(1716,1892430),(1717,12953198685),(1719,120407261913233),(1720,1035937327380496551),(1721,131955221340321),(1728,76171514204247570341306537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573787 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec4fc8be5089d 0x15c42f98d5b0626 0x4e42938493082a 0x148c0568067054e) (w 0x19c5dc82a71a72 0x105639483cd07f6 0x1f12213c4ab1855 0x15742138777087a)) (q (w 0x61c291859b18fa 0x105418282191a72 0xf345dc821b07f6 0xf363948067054e) (w 0x1ce21fdcc81039d 0xfec2fe883319be 0x4fc20acc670e5a 0xc140bd8a0a884f))) (q (q (w 0x95410d814d084e 0xa9c13d827d0e52 0x79a1e6c3cd00ce 0x5ec10c41e7827e) (w 0x148c1e64219860a 0x2f0412a8a0a879b 0x1cc2213c2a7060a 0x5521e6c3d9079a)) (q (w 0x16fc3cc813f05c6 0x15120aac2a70f26 0x81409f83050a4e 0x5561e68155054e) (w 0x109a243c1e70171 0x23c2438155180a 0x10543944155879a 0x9f413d821b029a)))) (q (q (q (w 0x55413e815b12ce 0x21fc05344158546 0x17f446087370e72 0x29c63383fa814f) (w 0x1ac325838b0692 0x51420d83cb0e5a 0x16c4398852301da 0x357452d82e90b66)) (q (w 0x6043948219171e 0x5540a6815b02c2 0x2102035c4150546 0xc0c1878bf917ca) (w 0x132429184931ab6 0x31f417485f30682 0x2ee45e980ad0e62 0xa8c0a3841500d6))) (q (q (w 0x51409c82ee80d7 0x20da053c06b028e 0xf3403580a70bae 0xf340c282a3028e) (w 0x1cec2df87411512 0x1ae398851d079a 0x34dc18287ff135d 0x8c413c40a7854e)) (q (w 0xa9c1698803012e 0x19c295834282ab 0x19a0aac06b02aa 0x25c13e4219830a) (w 0xa8e1538bb90463 0x149c16882d51721 0x86415182a70e62 0x148c4a9430380d6))))) (q (q (q (q (w 0x2fe439883cb0156 0xb4c13d885b0836 0xa8c181823918ba 0x55410c82a710f6) (w 0x226c5fc415580d6 0x317c28f8b770a36 0x216c33c80ff04f6 0x1ac0aa82d30546)) (q (w 0x1ac1698065054e 0xb541cd406582aa 0x19410cc06702ab 0xac490406580d6) (w 0x946a2402d805a 0x1ae0de84e8804b 0x6f649181bd06b5 0x2bc0358c9f1285))) (q (q (w 0x9fa035c00709d2 0x6f611c827b037a 0x263444884af0c49 0x14035827f037a) (w 0x259c249406b8472 0x8e413f84af0547 0xd0e27a8a3e8607 0x16542028cb9088e)) (q (w 0xb2c16e81c5045a 0xb44a181bd00d6 0x9740a58169004a 0x9fc13d817d0aaa) (w 0xf9c65c41698472 0x35a4312417d9286 0xf6418187f502d2 0x941f38d1682d3)))) (q (q (q (w 0x9762498943005a 0x36402c80510e91 0x3084156825d0012 0x149c24989811286) (w 0x1ac398852b0a46 0x8e416d8cff028a 0x976032814905ba 0x33c448d8c1102d5)) (q (w 0x220b5c14704c2 0xa8c65c430380d6 0x8e40358303021e 0x16c43a383428607) (w 0xa8c4a1855507fa 0x41c02c805105e2 0x5ac3fa825d00ca 0x5a418182cb0472))) (q (q (w 0x36202cc06b0012 0x53c07b41078e92 0x2344497812508ce 0x32e452383cf0cca) (w 0x41c06882a90246 0x14b44a185550296 0x16c47b81ab0926 0x164491800900a6)) (q (w 0x5a412e806b00ca 0x35a411c816b0fea 0x124c0be894a80a7 0x8e439885230a4e) (w 0x94016800300d6 0x5a402980d507b2 0x1e1442b877c805b 0x14e3c0877f0ef6)))))) (q (q (q (q (q (w 0x1e1202cc8570e71 0x39c3c0877f0666 0x41e2328a8081ef 0x9e2091c45f11f9) (w 0x57c15581258462 0xf0c1de80d8829f 0x5a60f68d2c81b3 0x117c23e80ed1085)) (q (w 0x5ae117872e81db 0x39a0bec5710aa5 0x121c073405f80be 0x97618689aa8463) (w 0x2902151c51b1279 0x14043430388ca 0xcce2e38c8e810f 0x4121a1c5bd0745))) (q (q (w 0x11540b141059062 0xd6e2de890682c7 0x2521c5c00709d9 0xf5c1f040958276) (w 0xf3618583da8747 0x1720c5c18b09a9 0x39c0d3405d885a 0xce0958032834f)) (q (w 0x4ae17980e705f1 0x9f4258893114b5 0x13240b085270556 0xbce2e1849682c3) (w 0x1ca21e7c2a119d1 0x132424942138426 0xb3608782cc87b3 0x14f21edc8b50e55)))) (q (q (q (w 0x235c2b143e1899e 0x1614181845f129e 0xc0c0918065071a 0x86c4c541238b0a) (w 0x17740ea8cdf029a 0xe6c03343038c06 0x19c22f839a87cf 0x1cea20ac48307f7)) (q (w 0x170c3754345868a 0x1f1c52044278dde 0x195a223c449129e 0x6640a581e90606) (w 0xd046ac8c7500ee 0x1ccc21887290812 0xef41d3851f08fa 0x48c2238ceb002e))) (q (q (w 0x146c28c84930e72 0x86439f872d030a 0x4f409c813f0dae 0x19c1fd83e7082a) (w 0x2bba00bc065071a 0x274447985f90c4e 0x2d41514123802e 0xf4c09183c5000a)) (q (w 0x19c1cd801713a2 0x23cc5fd412388fa 0x1a0423e88510812 0x290439e887f183a) (w 0x8660cc84dd0736 0x7541a3849d1839 0x188442286471172 0x8642ad821b058a))))) (q (q (q (q (w 0x147c39480770332 0xd3c39b80670202 0x124c03280170e6a 0x1cb210cc51b09ba) (w 0x19c1cd821905aa 0x1c3c6028123135a 0x133c43b41238272 0xc04171883d0a7a)) (q (w 0x16d409180670736 0x34cc09180670736 0x16f4377412380ca 0x70c0a542198de2) (w 0x2f0410a80991226 0x8620e1c1230462 0x19434980770c7e 0x48c69b80710386))) (q (q (w 0x86403b8708842b 0x70c032821505ce 0x1814394421580e2 0x109c05c807705c6) (w 0x48c03281c3042a 0x31d43eb41c380e2 0x1ccc39f873b0e6e 0x70e0e18066842b)) (q (w 0xb9c1728b8107c9 0x1dda10cc20b038a 0x862151c7750b7a 0x182200bc123002e) (w 0xbbc1828cf103ba 0x5c34981c31116 0x48c69b8ae90246 0x5c69b863f0736)))) (q (q (q (w 0x48c69b8a1b0246 0x33ec39f4017802e 0x8c41a241238e6a 0x5e032801700ce) (w 0x19e2df81e300c9 0xa9c0e1c5d905ce 0x2ff403241e3802e 0x5c153824a8433)) (q (w 0xb8c0a58231828e 0xa9c10c83d7060a 0x33c210cc499002e 0xf5c41b8261171e) (w 0x12640f1821900ce 0x19e08b8017054e 0xe8208bc15b0e51 0x1cdc0f1c4c918fa))) (q (q (w 0x5c15382d50296 0x5c15381e28433 0xb54032880903c7 0x92e171813f0296) (w 0x52c118c1e30461 0xf5c162c30505c6 0x5c15380cd0496 0x5c15381c300ce)) (q (w 0x6d40ed852c80cf 0x2fb40018bcd01e6 0x2f4c05685710626 0x1941c68bb904fa) (w 0xb8c0a581e3054e 0xb12066c01705ce 0x1cea0dac017054e 0x16fc390406780ce))))))) (q (q (q (q (q (q (w 0x52c17081c38e4e 0xc142ec817b036a 0x19c00b82a707ae 0x19c09c870e836b) (w 0x79c36a41b5836a 0x79e033806505d2 0x19439d85bf1a61 0x79c0e181390746)) (q (w 0x19e00b81b500ce 0x19c39983910981 0x95413d80bf00ca 0x9844df841b0812) (w 0xa9c18281bf0296 0x59c394809f002e 0x52c678814d04c2 0xa9c18281dd037e))) (q (q (w 0x1eda04fc067002e 0x20220b3c7a10baa 0x32f403284090baa 0x15340b081671782) (w 0x36045dc81870b36 0xc140bd827d017e 0x6cc204841b054e 0x1940338017013e)) (q (w 0x1cdc2ea8732813f 0x59e037874082c3 0x1cec0328bfd013d 0x1ccc3228734813f) (w 0x2bfc27a83490432 0x30cc56081b10156 0x12540af83cb17f2 0x2d3421484090b62)))) (q (q (q (w 0x106c394813f10f6 0x60452d852d1aba 0xb9c0a5815b171e 0xb5418280cd05c6) (w 0xe3400b82a7013e 0x182c21b41b180ca 0x242c10d80b115fe 0x1cb40d8827b163a)) (q (w 0x56c52d815f0852 0x3340a58d5d0302 0xa9c17182d505ce 0x5c04f82e900ce) (w 0x8c41e7887680cf 0x27c03382d5002e 0xb9c0f1814a80cf 0x27c03382e305aa))) (q (q (w 0xa9c28d854480cf 0x19a04fc067002e 0x4fc50e40b18a3e 0x19c0538016819b) (w 0x19c103809e814f 0x102420d8160813f 0x2fc13a83370232 0x52c00b805f00ca)) (q (w 0x19c05382110416 0x182413e409f813e 0x81c3948b4d013e 0x334032838d03ba) (w 0x29c00b805f054e 0x6644d6409f80ce 0xfb430181d50e5a 0x2c4394838d169a))))) (q (q (q (q (w 0x17c15380cd00ca 0x46600b8067014e 0x19c33c82d301fd 0x49c39c40ff802e) (w 0x1cd42ee872d0e1e 0x1464394805f07da 0x29c09c80ff0162 0x582093c01700ce)) (q (w 0x9f423e80bf0812 0x464093814d1206 0xe3429e84cb0bca 0x714153806500be) (w 0x95409c80ff05de 0x19c053809f0cf2 0x196033851b002e 0x31c45fc806b05dd))) (q (q (w 0x19c33c8bbf04b6 0x9e401480a70272 0x5c153806504f6 0x27c28f8a7e813f) (w 0x9ec13c802900ce 0x27e00b82a700ca 0x27c0a280b11301 0xa9c03380650a36)) (q (w 0x31d40f44017802e 0x19e2b982a480cb 0x1cbc04fc0170e55 0x2c60a7814a814f) (w 0x3fe1e0823d0ab5 0x1cfa08cc17b1311 0x17ec3a9412787b6 0x1cdc626873e82c3)))) (q (q (q (w 0x6060e2899682f7 0x6c639d81f70dad 0xc5c0f441b38e5e 0x113c59e8450836b) (w 0x7161d3832a8387 0xd9c20089fd0899 0x78e24783bd12da 0x68205ec0bd0711)) (q (w 0xb0415f80470372 0x1bd414c873e8343 0x79e1408c1f0373 0xec2103cc5d0c49) (w 0x235210cc2d505be 0x1cec39c84530956 0x1d0428f852519ee 0x21646b588d48463))) (q (q (w 0xe6c3a0873907de 0xad428f85250e76 0xb4416982050296 0xb3c0ec809a840b) (w 0x5fc0ae8ca50206 0x99c10d82d71a3e 0x1cac144836f105a 0x1cbc68f814d02b6)) (q (w 0x56e37a820501ce 0x21fc03e88070aa9 0x63c10b8b8d03b6 0x143c2bc88c10aba) (w 0x1cdc39a873907de 0x2f7439d82b10e62 0x224428f852b0a52 0x56420785d482bb)))))) (q (q (q (q (q (w 0x56c0ae417f8e66 0xb5c68f8ca50a4a 0x1d0410280e70762 0x2ba20adc1290432) (w 0x165c118415d835e 0x4a40ad815d01ce 0x5760bf86f482b7 0x1d020bfc9d716d9)) (q (w 0x6c41c441af88e2 0x81601e839a83b3 0x86641e823b0e81 0x31ec20186231179) (w 0x4a441383b08463 0x65611281948477 0x8f628d85210431 0x1cfa125c51d0951))) (q (q (w 0x20f43a084530866 0x157403742618e7a 0x39c13ac45300df 0x32c213dc83d0e82) (w 0x204439942a5855a 0x240c39a84090836 0x98439e823d0e6e 0xa9c2be859c854f)) (q (w 0x98413d82a50762 0x2b5400b872f01ce 0x1ca42928738854b 0xec435c846f11aa) (w 0x1cec00f842d0116 0x5c073872f054a 0x2b5441e874108a6 0x3162152c261047a)))) (q (q (q (w 0x7b43fd82b9031e 0x14943998729075a 0x1ce42ae84f712f6 0x180c46a85ab0b5a) (w 0x1ae439e84250cc2 0x1cec2df83ed0116 0x102403242c58e6e 0x27cc291859d05c3)) (q (w 0x25ec39983ad05a6 0x23542d587390aba 0x22c35c84250caa 0xb14397873b0b7e) (w 0x1ae42ee83f30e5a 0x109404583ed0cc2 0x1cd4229873b0b7e 0x1c3c41e87411206))) (q (q (w 0x98411e873d15aa 0x3ea162c2a50e56 0x1cd439983ad0a3a 0x1cf448184530496) (w 0x146416282a7047a 0x16ec396424b858a 0x3f439983ad0462 0x1cd4229824b00be)) (q (w 0x1cf456a870f1206 0xb14152872b04c2 0x39c15384848463 0x1402125c231058a) (w 0x92c09483ed0c62 0x39c397827b054e 0x1d0413082c50462 0x29bc3954231907a))))) (q (q (q (q (w 0x9143f6872d17de 0x1cc4399872907e2 0x133428e850d0a3e 0x240c39a85a10966) (w 0x1cdc56a870f0e82 0x11ec29f883d040a 0x1cba125c231047a 0x221c29e814b0416)) (q (w 0xa042ae85930aea 0x98428686b684c3 0xc3c1c2824b0316 0x11ec28c8493126a) (w 0x1d0448184530252 0x92e118823d107a 0x240c186851909c1 0x8f412580fd0462))) (q (q (w 0x114c037824b19ae 0x14fc41e82050e82 0x2ddc605406f8462 0x8c4481851d007e) (w 0x986122872c8497 0x92c1ef8583046a 0x240c39a820500de 0x2b54387883d0e82)) (q (w 0x9d2037c2310a7e 0x20f43a0873b0b7e 0x1224129420580de 0x54c3eb84a50e7e) (w 0x93c651424b84c6 0x92c39582611936 0x1c3c48187350392 0x1fb411e873715aa)))) (q (q (q (w 0x1d0439d85bf07e2 0x8c4102806f107a 0x1be0378218840b 0x1ca43998c750409) (w 0x1bc2918525007e 0x1be118823d1206 0x2f8c394851f0361 0x4e436b872f153a)) (q (w 0x4a422a870f026e 0xe62102c08b0c52 0x866236847117b2 0x8f623684691769) (w 0x311a125c48b0e6d 0x66422b424f862e 0x98641988bc84a7 0x1cd439e8c75060d))) (q (q (w 0x39c0ec872e84eb 0x1cfc63a81a483b3 0x93c3d441a58e76 0x9ee3d887ab0f36) (w 0x1292152c13d1049 0x1bba153c31b02ae 0x4b4097870b0b2e 0xb160028b70825f)) (q (w 0x1732177c53f1495 0xa0c1438ad30d4a 0x65c03c81e08607 0xc4e0638c92860f) (w 0xcde1b8837b09c9 0x5ce0bc81730941 0x167212fc25f0be5 0x2d1c17643459036)))))))) (q (q (q (q (q (q (q (w 0x1dba176cceb0302 0x1d721b3c7710916 0x6643fd437196f2 0xe864038aca870b) (w 0x97a1d1c58f1205 0xc6431a425f8302 0xebc1d48c1d008e 0x11dc1a38337066a)) (q (w 0x191c1a786a70916 0x47433083f11172 0xcde00b872e866b 0x2f9c29988a10739) (w 0x8bc1c44347829a 0x5c2b443a98216 0x1134119806c875f 0xebc094816b08c2))) (q (q (w 0x39c1d481c306b2 0xe340168017066e 0xe3419b852b0e8a 0x11841aa847e80db) (w 0xe3401681290216 0x29e401b801a8217 0x5c094810b0762 0x1b41c6802d0106)) (q (w 0x742be827c8037 0x39c01b80391026 0x267c272401d802e 0xfc445c87ed0916) (w 0x39c39b87390e7a 0x9f201cc349002e 0xd1c017410b91d6 0x22e43f680390622)))) (q (q (q (w 0x1cf4245810b07e2 0x5c07387370e72 0xa041c6802d0a4e 0xbdc00e80830e76) (w 0x5c07383ed0c62 0x1cf444b862c803b 0xa409282790436 0xe3401680170a4e)) (q (w 0x18c417b8281003a 0x147400b80e707da 0x6c19b806d0a46 0xe74015810a8037) (w 0x14001801a803b 0x24a428e85128037 0x117c16e847d0c96 0xb400d81070a46))) (q (q (w 0x33ec378401b871a 0x1d02014c6e50dde 0x225c0bd402f8246 0xe410c89728073) (w 0x1cf439d816b0536 0x22c07486a90252 0xcdc00b80e70a2e 0xa04293838d005a)) (q (w 0x8c085406d95d6 0x16439a401d803a 0x41e39980598e6e 0x5c07383ef1132) (w 0xb439e801b0a4e 0x86c4de4123871a 0x1474291806d0246 0x48e1c6802c80db))))) (q (q (q (q (w 0xc541bd85610749 0x36e06d8b970fc2 0x1034205835d172d 0x1cea10cc6ff0e0e) (w 0x8ce207829905e6 0x1c04383821901b5 0x1cf439b873f0466 0x195434786a90e66)) (q (w 0x5c073853b0116 0x1ca4036808f066e 0x147400d8123071a 0x4ec04a809a8037) (w 0xde0368083006e 0x6e29585270036 0x317428e82dd19c5 0x53c4c0812518be))) (q (q (w 0x5c32e406d8036 0x39c0e380e88107 0x147419b808f802e 0x20c394806d0502) (w 0x14ac293801b006e 0xde09a87408037 0xa04036c08f0e51 0x23e0f680368107)) (q (w 0x266a04dc6550655 0xdfc23940db855a 0x42c242847d0266 0x2f146af817d1526) (w 0x32c421680db1736 0x149c00280cf055a 0xd8407380bc81b7 0xdfc18784730996)))) (q (q (q (w 0x1684242847d0252 0x1d041028166817b 0x10a454784830e6a 0x5c073852b017a) (w 0x15c400e855d066e 0x147403640bd8ae6 0x165424281290a56 0x2f619b80bd0502)) (q (w 0x2f429385230c99 0x177a085c005078a 0x42c18584230a3a 0x2daa05ec0bd0a4e) (w 0xf3c01b410b800a 0x1cec5e981ed028e 0xcdc28e806d0502 0x2fca01bc7290a4e))) (q (q (w 0x57c140898104b2 0xcdc28e803700da 0x197405e852b0a4e 0x5ba01bc0db002e) (w 0xde01b806d8836 0xbe40948d6f0761 0x7205eccf301ce 0x11f4074828113f2)) (q (w 0x6c01b80e712e6 0x36e00b806d066e 0x36c230822f05f1 0xcdc1f68631017a) (w 0x6c00b80e7006e 0x16ac10940bd80da 0xa042ce855d0a56 0x1ae424281290002)))))) (q (q (q (q (q (w 0x2f400b80e70116 0xdc19b845f08a6 0x1174325806d0036 0x2f6036801b006e) (w 0x27e400e852b0105 0x2f4241847d0252 0x1b400d8037066e 0x2bc0de401b8a3a)) (q (w 0x8e44a18cb90166 0xde6b88404803b 0x1ca2036c41d1725 0x352c4b640818102) (w 0xbd429a85a88107 0x2d7c2f68492817b 0x15c423688d901e6 0xffa06dc64b0846))) (q (q (w 0x19e20b830f00ce 0x9aa079c13702fd 0x103c1e34123851e 0x5fe09e8bd882cf) (w 0x1c520e3c29909bd 0xeac2a542058202 0x1a242e485f10442 0x14d4281868b0d0e)) (q (w 0x11400881bb02ee 0x2f9c0ea843f0672 0xfc43f683ed0c06 0x16241ba83ef1132) (w 0x157c28740458916 0x97c11e88708377 0x86623884808427 0x85a110ca0512a1)))) (q (q (q (w 0x72c15f42178916 0x1cf2117c2251652 0x66439642339616 0x8f607382d50e72) (w 0xc1212cc2d101cd 0x9640a582110316 0x2e607380b905a6 0x15c0c5c9c701cd)) (q (w 0x96611e80e7060a 0x2e407382b510b9 0x39c1688259047a 0x26c454d40b98906) (w 0x19d212cc6150caa 0xc4153831b0032 0x33444a86dd00ea 0xa04142828d044e))) (q (q (w 0x31412c826b04da 0x660a9819901ce 0x39c00c82b70df1 0xf429f8cd10eda) (w 0x660cc876f0546 0xd9c00c80fd0e65 0x16fc3b9803d0a36 0x2e44618d550546)) (q (w 0x6640738017047a 0xb5407340198e72 0x1ce40cc872d00ae 0x17c0aa872c8063) (w 0x66400c803101ce 0x1f5469240198e72 0x16f43b140318ff6 0x17c1cd40b98eca))))) (q (q (q (q (w 0x634010832c819b 0x31f41ec817c8043 0x90417f80fd830a 0xb5454a80b504aa) (w 0x6120aac0e7002e 0xb9c0a581551706 0x55612a80e700ae 0x90405a80fd0295)) (q (w 0x95400b82d5152a 0x5540df80e705fa 0x16ec12040fd80ae 0x5c02f803d0a7e) (w 0xe6c07e825501ce 0x39c00b80b882ab 0x63622f844c8173 0x10c211ec51b0e6d))) (q (q (w 0x14f409e82c5099e 0x15dc23e84830a3a 0x124c2a985b30b62 0x62c0a586790a36) (w 0x90454a80b5015a 0xb9c07e801705aa 0x3f612a80e702aa 0x20b43fd896f1651)) (q (w 0xafc310861f108a 0x5560a980e7044a 0x2e40aa8b570e79 0x126424980fd0032) (w 0x62e28e87568173 0x3344388875902c6 0x1ce40aa876515c6 0x5c05c803d056a)))) (q (q (q (w 0x1cb407382ff0032 0x2e606680e7060a 0x2e418282b515d1 0x2e61cd80e7019a) (w 0x146c3de85bd0f75 0x17c0e0814a82ab 0x39c16982d102aa 0x17c48980e682ab)) (q (w 0xb944d2853c8383 0x58c45f871d09ee 0x22e40e0851d0f1e 0x8943d482bf0c42) (w 0x1dbc3ad87b519a2 0x17c01e851b0f7a 0x55400c80e7002e 0x1caa05cc39b0172))) (q (q (w 0x5c11e815582a6 0xd3c0c5416381ce 0xdc466884eb0eb2 0xf407380170eba) (w 0x12cc12d814a8317 0x1ce411e803d0062 0x73c2fe88c10316 0x82c108851b02c6)) (q (w 0x39c05c81dd019a 0x39a018c39b0032 0x39439a403d9512 0x39c54480308173) (w 0x44c1f0883c819b 0x39c01880cd0422 0x1dc6028482819b 0x5c0aa40e581ce))))))) (q (q (q (q (q (q (w 0x182c161411381ce 0x5562fe88330e5a 0x5540ea81130e6d 0xba4072851b0032) (w 0xc406680e705aa 0x54c11e41138fea 0x2fc642815882c7 0x1cf4161826b01f2)) (q (w 0x17fc1128833105a 0x58c0ea8b350bfa 0x1cb439f86f5051e 0x6400b872b0e72) (w 0x39409e82d50cf2 0x33407381131086 0x15c018c7f50062 0x12242a18af8819b))) (q (q (w 0x12f463e40e5874e 0x8466e411390c6 0x7540e8814d03ba 0x89404f80e68043) (w 0x2d2204fc73d057e 0x27c3b98769128a 0x16cc01085fd1066 0x44c2cd841b0852)) (q (w 0x3f400c82b5192a 0x39c06682d50062 0xb8c173814b0a4e 0xa7a010c0e7019a) (w 0x7540e8806903de 0xc400c80e7002e 0x139c2988d2480d3 0x1dc43a983670ede)))) (q (q (q (w 0x2304338809f0ee6 0x1a42fe85ff1066 0xad42cd85b3128a 0x124c431873d0296) (w 0x3f400c80170042 0xb8c17382d50062 0x2a92010c0e7019a 0x55422f847d13f2)) (q (w 0x61c182813f00d2 0x14b4431814b056a 0x3f400c81c90926 0xb9c17482d50062) (w 0x8407380cd05c6 0xb8c173802113c2 0x612010c0e7019a 0x8601080698062))) (q (q (w 0xc0404fcaab00ad 0x33603480e70062 0x1cac3fd82250c39 0x5c0f7872d0e6e) (w 0xb5439e86d701ce 0x2d3429380570226 0x334182873b027e 0x3f400c80e7056a)) (q (w 0x6603480210062 0xc4073863f00ad 0xb9c02b40198032 0x6601880e70032) (w 0x8600c8519013d 0x148c018cd7301cd 0x86010805f0032 0x17e01f8c891205))))) (q (q (q (q (w 0x8400c85190309 0x861d3809a8033 0xf2034c8230e79 0x39c00c87290402) (w 0x14ac33c8030813f 0x64394809f1706 0x612018c0e7007a 0x6439480310a3e)) (q (w 0xf65b2873c8063 0x15a04fc5550e79 0x64394851f0062 0xc61a2873c8033) (w 0x139435385a50821 0x641a783f11172 0x33654b873c80af 0x1e243c081bb0f05))) (q (q (w 0x1cbc0d884fa81cf 0x35ba089c12701fb 0x5561d8816b0252 0x5ac0b1c06f19ed) (w 0x6161d88b930856 0xa4c14b84ff0b0d 0x18f4545801905ea 0x1cbc3198740830f)) (q (w 0x6c600c82948317 0x4c636b81310de9 0x6820e0c5c50f05 0x6860ba82250506) (w 0x1cf20e7c3bd0e79 0x14fc2bf41ef8aa6 0x82e403873c8403 0x90a108c01905f5)))) (q (q (q (w 0x14fc1e4423d8a7e 0x90e00c858a8483 0x1cf212cc3b90e79 0xf0439e425b8786) (w 0xa3600c85a8850b 0xbda11cc2390e79 0x19fc39e42958032 0xa8e29f8900853f)) (q (w 0x1cf2153c9430e79 0x641cb42b59346 0xb16490873c856f 0x1cf2172c01907c5) (w 0x14fc45d425d84ba 0xbd629f8a1285d3 0xfa2045c0190115 0x641f642f78032))) (q (q (w 0xbee00c836e85f3 0x47217ec01907dd 0x641f8411d8032 0xc0649a873c85ff) (w 0xfca187c9c90e79 0x641fa43158032 0xd1629f8a44865b 0x1cf21a3ca6b0e79)) (q (w 0x295c39e434f8d6e 0xd76537873c86ab 0x95a1b7c53f146d 0x14fc49442578032) (w 0x37629f80dc86e3 0x1cf2148c0190521 0x14fc58e4375961e 0xdfe586873c86f7)))))) (q (q (q (q (q (w 0x1cf21cbc53f1491 0x14fc588439b95ca 0xea629f842e874b 0x10421d5c019080d) (w 0x218c39e43af8032 0xe2600c83888773 0x1cf21decc510e79 0x1a5c39e43c198ba)) (q (w 0xf1e63e873c8787 0x10da1e4cb050e79 0x321439e43d78032 0xf6e00c864887b3) (w 0x10f21efc0190875 0x14fc67143e18032 0x32e00c80ca87c7 0x306a1f2c0190881))) (q (q (w 0x11d21f3c53f0032 0x11e439e43e98032 0xfbe00c84a287db 0x1cf21f8c0190b59) (w 0x14fc07843f38c4a 0xfd629f864281e3 0x1cf21fdc53f10a9 0x14fc025422d845a)) (q (w 0x17602e873c8097 0x1cf2201c98d0e79 0x640f0403f807e 0xca6194873c83c3) (w 0x1cf2203c48f0e79 0x641c9404f809e 0x3ee00c80fa8727 0x91639e80190489)))) (q (q (q (w 0x1cf200fc53f003d 0x14fc52144119246 0x3a600c80e8882b 0x1cf2213c8d90e79) (w 0x136c39e417d82fa 0x10de00c85d4885f 0x1cf2157c2af0e79 0x14fc2e04235846a)) (q (w 0xb6016873c8877 0x18ba029c53f00a5 0x14fc07b443d8a7e 0x6f60de873c81ef) (w 0x18ea05dc0190175 0x14fc515443f8032 0x111e29f86528883 0xc72035c06b0e79))) (q (q (w 0x36439e431d8032 0x96012873c81b3 0x1cf20e1c53f0385 0x78c39e41818302) (w 0x112600c85ca83c7 0x572000c0190001 0x640bd415d8032 0x115e00c85a682f7)) (q (w 0x1cf2118c53f0461 0x14fc13a40ff81fe 0x81e103873c84eb 0x94a183c019060d) (w 0x6419a42538032 0x19e033873c866b 0xe2085c53f0215 0x6405e40398032))))) (q (q (q (q (w 0x97e12f873c817b 0x1cf21d0c3a10e79 0x14fc2c644679266 0x20e041873c88d3) (w 0x1cf2176c2ed0e79 0x36c39e401d803a 0x11600c804481b7 0x1cf2236c0190b0d)) (q (w 0x6411042138426 0x8861af873c8033 0x33da02fc05f0e79 0x20b417d435f8746) (w 0x11d647082408747 0x11de22a854f0239 0x223cc1cf16e5 0xf7c161447f8512))) (q (q (w 0x32b2161c10108aa 0xa321efc2ff0916 0xeac3b74481915e 0x18645d644878ee2) (w 0xf3a247c7370e72 0x34943a94147828e 0x3da1e7c7710ede 0x1d5224ac755044a)) (q (w 0x1a8c2b744979a4a 0x1dfc24b87808937 0x33f42ae82f6892f 0x12860ac8436893b) (w 0x2a6c251c85105f5 0x12ae10d8cfc8953 0xa32258c3a703dd 0xfa146c62b10b2)))) (q (q (q (w 0x1fb417f44bd88c2 0xf24201844c8983 0xa2c48a81e88793 0xbec428873305ee) (w 0xc0c03d85c88993 0xc1c189812f052a 0x320c3c38775113a 0x1c943e187970f76)) (q (w 0x185c301863104c6 0x25d4264412f85f2 0x147c3948733025e 0x2ddc1e483a7039e) (w 0xb9c175851d0a32 0x98c16e8b5f0aba 0x280a097c51b08be 0x60423281bf1742))) (q (q (w 0xf92097c50b025e 0x7740ff872900ee 0x3e41d38af68793 0xf3c11283e90a92) (w 0x12cc265851f0e52 0x1a7c338855d04c6 0x2d7c28d851905f6 0x14f4097845f05ba)) (q (w 0x210a232c50b037e 0x1d9c0b080010252 0x1e0400587b48993 0x89415f83e11152) (w 0xbe430b85dd0992 0x98c28f85190e52 0x4bc23282dd05ce 0x24ac29e400b8a36))))))))) (q (q (q (q (q (q (q (q (w 0x4a4285814509b2 0x132c533412f837e 0x4be1b4812e88cb 0xda61da83850efd) (w 0x1a8c33d859f0add 0xa0c14385eb0ba6 0x168c29780010993 0x1a7c338812f036e)) (q (w 0xb741b344cd85f6 0x133628c8585099a 0xb9c26682dd0ecd 0x5840008766899b) (w 0x133439b416185ba 0xb9c097826302c2 0x133e06183e8899b 0x40428c8b410991))) (q (q (w 0x14bc14a88bd0516 0x18c409781b70b46 0x1a7c33882f90bba 0xbac26684cf05f6) (w 0x4041f444d58016 0x2c17384d50efa 0x122c38f4101899a 0x428c828b0992)) (q (w 0x1a7c26781010e2a 0x14bc26682fb0ce2 0xbac09781b70b46 0x1df2080c00b05ce) (w 0x146c0804205840a 0x233c44f80008203 0x147c394851904a6 0x602264c2e7025e)))) (q (q (q (w 0x2fbc0614181885e 0x132433887331a1e 0x147417d84b300be 0x146c28f853d0e52) (w 0x60428582eb0016 0x1d41ab40c38202 0xf240cb80630446 0x46c16081f907ca)) (q (w 0x1dfc36f83690ff6 0x1df438a8787040a 0x180c2f385dd0cb6 0x2c17c82fd0712) (w 0x4040c082eb025e 0x1ca410681dd08a6 0x146c17380c303fe 0x13641a0853c8017))) (q (q (w 0x51400581bf08fa 0x58408081810a16 0x98c0808181025e 0x2b41ec400b85ce) (w 0x18e1ba82330806 0x47203ac55d0955 0x39c3c340c389fa 0x40627c83de81cf)) (q (w 0x42a08dc21b013d 0x2bc53e40d581aa 0x5ac0bf83988217 0xf9419980a6825f) (w 0x4bc633873b0e6e 0x1c422e84610216 0x2ef2053c44f0e52 0x6e0048ce70036))))) (q (q (q (q (w 0x6c1e581330909 0x1744428870f0656 0x2fc39481eb05f6 0x5c39780af074e) (w 0x102429586d70e66 0x1ccc17d88510656 0x10244b180bf074e 0x1ccc17d88510656)) (q (w 0xcaa085c0bf074e 0x42c1e5801b0946 0x1ccc05783a7017e 0x182c00c81ae8037) (w 0x22c1c986290d72 0x25f422984850252 0x182a085c735074e 0x12ec1c9874108e2))) (q (q (w 0x104c23e873508a6 0x1cfc0dc873b05e6 0xb406c872d0216 0x5c39783a7071a) (w 0x149c39b8c6501a2 0x6c1fc816f0a3a 0xe7463080a681b3 0x22c1b286290a56)) (q (w 0x149c28e80d905ea 0xfe40b7800907fa 0xfe446f80af0036 0x1fc1ce401b8036) (w 0x29e071847c80ff 0xe7422183591989 0x37c011802b011a 0x182046c01b015e)))) (q (q (q (w 0xc1e28023061a 0x2bc06f802b011a 0x319c1f2402b8036 0x1c40428a7d0e52) (w 0xe7431c836c80c3 0x258c0444085814e 0x14ac042802301ae 0xff41fc801b015e)) (q (w 0x155a011c5230056 0x21639d872f024e 0x1474094813b0225 0xc06b8bb7090a) (w 0xfe4057801b0046 0x3b405d40898056 0x2bc00d800301ae 0x23601185230a3a))) (q (q (w 0x234120805d00dd 0xf5428b85a10966 0x11f428e813b01d6 0x35c5db8729090a) (w 0x2bc00d80230006 0x14ac044802b07f2 0xae14082788047 0xfa02ec0cb0e5d)) (q (w 0xacc41540898482 0x29e0628122811b 0x41c483d10ad9 0x1a2057c50f0352) (w 0x195410d832b074e 0x1a6062811d056e 0x5241508c5f0249 0x32e1fb8b448177)))))) (q (q (q (q (q (w 0x35e4db8023064d 0x3664a881a117c5 0x105a06fc03f12f9 0x38e685825f0bf2) (w 0x38a058c0bb0161 0x4c400040bb807e 0x60c0c48093066e 0xf040a582810552)) (q (w 0xb5c16d8103004a 0x2e2a049c11f0242 0x2842a540e383fa 0xf3422640a1893e) (w 0x2b8408840eb8766 0x4c439740ed889e 0x78c47388f28207 0x4b414a410b839e))) (q (q (w 0x1ec03c85c88223 0x1ee27782e880f3 0x47e10d855d013d 0xae419d8043190d) (w 0x1034205834b07b6 0x5d45464043875a 0x18c42ee812b052a 0x29e0a980a68243)) (q (w 0x209a091c3a700e9 0x24c208412b827a 0xbdc03a82b68127 0x2260448b5c80eb) (w 0x131a096c01705d9 0x148c477821b08de 0x1cec17e88330a4e 0x6c1c6802d0006)))) (q (q (q (w 0x1ca400b8109030a 0x4d200dc51d0a56 0x4be36b874103d6 0x1ca2098c4610309) (w 0x4ce28e852b0706 0x113c19b80170262 0xf5c396413186ca 0x86c1c6802d01f2)) (q (w 0x148c293849315f2 0x19aa00dc1310036 0x4cc3b3801704a6 0x3e400b852b0e52) (w 0xec404a80988263 0x134098812902d6 0xdea026c01700a2 0x1c00184510046))) (q (q (w 0x149c028c01b06ca 0x142026c52b009a 0x13429585270212 0x14646e8902809b) (w 0xd9422789a70046 0x6c026804b021e 0x69c199872e8037 0x11840b582f90c62)) (q (w 0xd9428e8517089e 0x30a025c52b0e52 0x1ccc188804d82b2 0x1174028839d02fe) (w 0x114422783a70046 0x12e025801b06ca 0x32c00f8a110e7d 0x1fc3a0873b0e72))))) (q (q (q (q (w 0xc22984630a4e 0x22c35c832106ca 0x113c291804b0a3a 0x10cc3e1401f86ca) (w 0x1fc18f81c280a3 0x12c1b28007003e 0xe9c2c7804c803f 0xcc4188801b0e66)) (q (w 0x1fc293829f0006 0xd94025801f08a2 0x7e0948bdc8007 0x12e01a845d02fd) (w 0x147439580610e6d 0xc293801b000e 0x1ce4129872c8007 0x3e429587290a46))) (q (q (w 0x1132001c003021e 0x3fc0314007839e 0xbcc51087d68037 0x7ac03b81d0809b) (w 0x1de2608be680c3 0xadc08e85410135 0x1fe14780c508ae 0x1cca04acbbd05e5)) (q (w 0x1574258409984ea 0x67204dc7e1036a 0x11c16040c586a6 0x1141ef4047857e) (w 0xf65bb803c808b 0xbca065c28f07dd 0x318c21940ff851e 0x4c60ca870e8213)))) (q (q (q (w 0x2e7420c806f1289 0xe6409481148267 0xedc09484830266 0xe9c57c41158252) (w 0x13405f826a8277 0x3cc081414582a6 0xe439d41498762 0x58630583e88073)) (q (w 0x1ca2059c0b30481 0x8c1ff416f83b6 0x522011c8dd063e 0x90a036c06d022a) (w 0xc2c02740bd817a 0xeaa033c41700ce 0x1ca2007c00f0022 0x86c07240118346))) (q (q (w 0x3960a98d0104da 0x8608e802100e9 0x1cdc39882570e69 0x128439841158e66) (w 0x12a40b641498e6e 0x60e1ca895482db 0x15a0c4cad30711 0x1cd43a08739075a)) (q (w 0x36202bc7330c32 0xbf4419808b0c52 0x4ee10d813a81b3 0x1242090c1df0241) (w 0x5a40e9419593a6 0xa64088416983aa 0xbe409081348223 0x4de09b85648243))))))) (q (q (q (q (q (q (w 0x13a00fc01f02a9 0x13e22d845d17c2 0x35c027803b080d 0x534140804c8077) (w 0x2c1c1fd83f5120a 0x8a458f404d81aa 0x13dc1468294809f 0x35e1c08a0081ab)) (q (w 0x3524204828105e5 0x2f20cbc1cf08ce 0x70205ec2930ad6 0x7d4108419d9212) (w 0x107c17741a1850e 0x3e424082c08347 0x7bc226821b0aba 0xd1c2a841a795f2))) (q (q (w 0x1f120d7c1cf1a16 0x29a42db41b581b2 0x152c2ae83a71402 0x279403341c18a8e) (w 0x87c1f04067839e 0x756080804483a3 0x8740ea831b1129 0x9b424384b9044e)) (q (w 0x1d4c3b78153079e 0xbec338882d0ee2 0x76e11283e083ab 0x65406480e50185) (w 0xc5c68083070626 0xbe430b84dd02a6 0x59a0cac2fb0ce2 0x18fa0b3c0a70bb6)))) (q (q (q (w 0x1cfc39b815d011a 0x23633c80170e62 0x78e1dc8aa902f9 0x32a0f7c1db0e11) (w 0x1b2424286f50812 0x1cec065c737096a 0x7d639d8ccd0e7e 0x89457e80bf0141)) (q (w 0x19c417c86170c32 0x27a050c2fb0d3e 0xb8c1948285047e 0x2ef42ae87330142) (w 0xa3c179817b0812 0x1aa4065813d0dea 0x12d40fa84930116 0x1cb439d87370e7e))) (q (q (w 0x103c03f40a1802e 0xd8c00180ec8197 0x319c5a683e482f7 0x4e40bd8c0c83eb) (w 0x5ee39d845f1086 0x11f20fcc1f50d19 0x8e20d802300de 0x36e13080db0441)) (q (w 0x182c06d802303f1 0xbf40bd8aab0272 0x5ee396873719b6 0x78c30c82250381) (w 0x1cb400b845f05c6 0x8c30580da8383 0x70439682fd0576 0x124c17d869f0e6e))))) (q (q (q (q (w 0x336c36b84f302f6 0x5fa06dc0a10e76 0xa3c1d386f511ce 0x1cfc1128039114a) (w 0x22c354872d0e82 0xfb20bdc2fb0d3e 0xd7c07740f581ea 0x1cdc39f801702ba)) (q (w 0x9441ff417f8e62 0x73c07a848908f6 0x148c0bf80630216 0x1fb439f801702f6) (w 0x1cec39b87410872 0x1ccc1db86f481eb 0xe409c8b25051e 0x1d043968131112e))) (q (q (w 0x1a7c04586a90e7e 0x3cc0fa403985f6 0x149412287290e1e 0x1ccc5f7868c8217) (w 0xe429187310216 0x12d43f680f50e6a 0x1cdc3a0873f0872 0x36c01cc72d0e76)) (q (w 0x1cdc30c8d2681eb 0xbec34f81318e5a 0x7cc147803282f7 0x1b5c37a8159177a) (w 0x114c22c8945006a 0x32fc38783f10686 0x1d0439f82b1172a 0x4742f1873b0e6e)))) (q (q (q (w 0x1ccc04586b90d1e 0x124c00b817b00c6 0x5ee66a80348067 0x121437a840901fd) (w 0xb0c3878139095a 0x1d0439f87390e6a 0x1984396873b0e6e 0x1ae417c85dd023a)) (q (w 0x572019c0330116 0x1b5c03781330856 0x2ff41cf8483090a 0x1cec39b873f0e62) (w 0x3d401940ff802e 0x584122403381b6 0x334c0fc40f58e6a 0xaec387417f8e6e))) (q (q (w 0x5fc39a8741062a 0x1ccc0ca87288383 0x1cd40e0810b0a4a 0x1cb4291873102fe) (w 0x17743a084250cc2 0x1cdc04586b905f2 0x3d4387410b8e76 0x5fe1b78cd681eb)) (q (w 0xe1c0a582090139 0x27c426b8473055e 0x33644a283771702 0x19a41f8409d8256) (w 0x152a095c7410562 0x8941f489550896 0x230417d869f0c32 0x3b20e0c73905fa)))))) (q (q (q (q (q (w 0xe9c170800313f2 0x18c0d380310e66 0x143c229855d0382 0x1c3c16183f10e6a) (w 0x1ce4158812b0272 0x1cb439d87370e82 0x198432a8493002e 0x1ae417c85dd023a)) (q (w 0x36c019810b0116 0xc62ac808c8007 0xce39c81ef0e59 0x147c19d813b109d) (w 0x18c39a83dd0c16 0x1bd40ae828f0066 0x1cc4018813d0272 0xbe433086170a3a))) (q (q (w 0x1cb439b873f023a 0x146424980170016 0x146400140318006 0x12c031815c811b) (w 0xfc51c40db802e 0xb0c38784ad02ba 0x147439880db0e6a 0x177435c869f0262)) (q (w 0xbe404582fb0cc2 0x1d0439f8739023a 0x124c00b872d0e6e 0xc60188003011a) (w 0x120c6688b8100dd 0x394394408d99b2 0x56428f8c750186 0x1cc401980630e66)))) (q (q (q (w 0x1c3c16187350a3a 0x185c2ee86b90ce2 0xbec09e81390cc2 0x23408e82f90116) (w 0x1cb439b87410e72 0x14642498679002e 0xe00180310067 0x1ccc0ac81c500e9)) (q (w 0x1bd4147838f0076 0x12143a0840902f6 0x5c08e86551086 0x319c5a68d2a8063) (w 0x48c22b403b8e52 0x1024172807f0656 0x2e7439981590dea 0xe7c36b813306be))) (q (q (w 0x1cfc39d80310e62 0xc600b811d0caa 0x14a430582530e51 0x1cb439c8031004e) (w 0x1d0433481a8804f 0x9e39c873b004e 0x180c29385290075 0x9e013813f05f2)) (q (w 0x1ca2018c1ad0e51 0x6ac394403b82ca 0x1d603e872880c7 0x14b203ec2030e51) (w 0x7241ae407f8392 0x36e1d287288187 0x1ca2076cb8d0e51 0x27d4394410b969e))))) (q (q (q (q (w 0x4ae0e489808247 0x254a098c1c907e5 0x75c39441398392 0x5960e484c48277) (w 0x1ca20bdc5ef0e51 0x56c39441a7859a 0x6a60e4820682b7 0x1ca201bc1c9006d)) (q (w 0x217c39441ab8742 0x38e0718728835b 0x1cca026c04d0e51 0x6544b341c180da) (w 0x7262938002832b 0x28201cc5190071 0xe2050c5210a32 0x3ba01cc0a10a42))) (q (q (w 0x724398867919b6 0x334c46540a18072 0x3d20f7c73b03af 0x1cc439681ef19b2) (w 0xe405087410392 0x724398873b17fa 0xc01380398a32 0x2f2a001c0030a36)) (q (w 0x9e0018cdb0392 0xf741968cd90e1d 0xac439d81d70e6a 0x1cc439d8bfd0e82) (w 0x9c01c81c90e5a 0x146c01940278006 0x5c3958003004e 0x9e000872e8007)))) (q (q (q (w 0xce131800300b9 0xe609482190309 0x12ec05e8379030d 0x1b3c42c86290d52) (w 0x17dc045840b081a 0x1cbc39b82f30872 0x3d625681848143 0xbe430b826b02b2)) (q (w 0xcc036815304c6 0x98c39b81270d1a 0x275c1d841878006 0xe4216864b0206) (w 0xc1c1872e8073 0x1dca0ebc68d0393 0x7be001876708de 0xc4c136800d0b91))) (q (q (w 0x12342e6815307ca 0xa0c02382bf0322 0x7040f681b1050e 0xe40eb400d844a) (w 0x1cba01cc1870006 0x3643a041918006 0x1cb401c84dd0322 0x23e047873a81b3)) (q (w 0x36606c80390322 0x5fe036812902fd 0x1cb40bf8cd902c1 0x17220b0c129030e) (w 0x9b418980c9008e 0x58406c40478606 0x23e047872e81b3 0xe601c80030d1a)))))))) (q (q (q (q (q (q (w 0x36439b81950e59 0xe634680390382 0xe206cccd90309 0x68c2f240398a32) (w 0x5fe25686f482c3 0x1c3a01cc5210071 0x8bc3194187826e 0x65631886170bba)) (q (w 0x185c2ae811b04cd 0x1ce208dc2f905ee 0x11fc37a41a38072 0xc1af81d883af) (w 0x25ea0f9c19103ae 0x215c2ae873301ba 0x7dc1c440dd8a8e 0x1cd409b835083f3))) (q (q (w 0x44e13180030226 0x44c0fec0dd0e69 0x177439b81a30916 0x7cc17d869f05f2) (w 0x1e1a089c72d044a 0x242424a80dd0abe 0x1dfc3c4877d0f02 0x225a06ec2fb0d3e)) (q (w 0x1cdc245854703fa 0x3740da82fb0d3e 0xc13181f3044a 0x37639680390226) (w 0x41a089c41b0a21 0x44c17d869f044a 0x151c1d3855d0066 0x89439c824b0a96)))) (q (q (q (w 0x1cb406e82fb0d3e 0x1e0206ec03903e6 0x1e0c3bc877d042e 0x162089c77f0f12) (w 0x210c0e0872d044a 0xe417d869f0252 0x12dc051405981ba 0xfa446a834d02ae)) (q (w 0x3144aa83ab093e 0x152c398874118ea 0x19c404586b90916 0x8940e082fd1182) (w 0x1cdc39d82fb0d3e 0x1643968aeb0e72 0x126a02cc03901ba 0x28e44a85eb044e))) (q (q (w 0x2eb206ec1ef00b1 0x242424b83850a6a 0x98c3bf87830f02 0x55c23787be82af) (w 0xbf4460805901ba 0xbe430182fb0ce2 0xf840d1c0030072 0x37602c80dd044a)) (q (w 0x180c00181570ecd 0x230417d867105f2 0x55e02c803905fa 0x22542a5824d075d) (w 0x324063820f07d6 0x7540a988ad0972 0xd9c1e787710ee6 0xbe430182630ede))))) (q (q (q (q (w 0xe417d869f0ce2 0x6c2063c15700b2 0x18a43df800d0516 0xbe42ee86170116) (w 0x16401c82fb0d3e 0x70406385a302ae 0x70406381db01ba 0x1da2006c05901ba)) (q (w 0xd241ca8071073a 0x22b44aa81690622 0x1dc43b9877702a6 0xbe4301876f06ce) (w 0xbf446082fb0ce2 0x340ab80590072 0x54c02381c080e3 0x1f143da81a3032a))) (q (q (w 0x34038822503b6 0x185c2ee805902ae 0x1cc01c82f90c06 0x11e0018084801b) (w 0xe411283e10e71 0x78a006c00d0e5a 0x3413183b904aa 0x164039849280b3)) (q (w 0x1ce2038c0390066 0x2163a0873b015e 0x1c401980c78b0a 0xce01c800d0322) (w 0x11e0198263008d 0x1ccc14080690de9 0x102420d842d078e 0x1642498213094e)))) (q (q (q (w 0x23c0238039001a 0x143a006c0330006 0x15940c24033823e 0xc0068129008f) (w 0x18f425f83ee80b3 0xf4465083730c6e 0x7c42878a8b0286 0x28ec05e88d50932)) (q (w 0x1ce43a080a10316 0x49c39f872f0e76 0x17dc42c88c104c6 0x22c35486290006) (w 0xa6c01c800d0382 0x1640068003030a 0x1b5a02cc709001b 0x1cc42248061030e))) (q (q (w 0x4a4421851d0e6a 0xbe43148603052a 0x49c39c81990116 0xc01c82630e5a) (w 0x18602c8191001a 0x88c13280791139 0x180c1c483e115a6 0x130a034c28305f2)) (q (w 0x6bc05d407186fa 0x3400586b480f3 0x13c407b400b80c2 0x2c3a040618f0e) (w 0x1ce403487308017 0x254400680590a3a 0xe404586290016 0x5fa005c1910e5a)))))) (q (q (q (q (q (w 0x185c39f8737014e 0x61402c81c105f2 0x61466c80030016 0x2e00581290006) (w 0x2e005851b0019 0x5ac0d984d3087d 0x1caa006c73b096a 0x11bc39740398016)) (q (w 0x1a60e48aea80b3 0x7b425a8047087d 0x1cec39f872f0e6e 0x1a4045868f0252) (w 0x14740018aeb0a46 0xa6c11d40478a4e 0x1474023800300d2 0x5340438396808f))) (q (q (w 0x1ce412780770e66 0x1cfc25a87310d1a 0xbfc3f6873b0e6e 0xba034c0470072) (w 0x2ef402185970452 0x85408a8013062e 0x1cd402680990e66 0x17dc44c865b00d2)) (q (w 0x47432a82ff0fda 0x1cfc1cf86d70072 0x11c39687370e62 0x3192009c0030e76) (w 0x1ce41278733038e 0x1cc4397873f0d1a 0x1fb400187370e76 0x4c023803905fe)))) (q (q (q (w 0x117c00c87408027 0x18c420d897d08a6 0x64404586b905f2 0xeac39c40198026) (w 0xfd4188814d0d1a 0xe420d894d080a 0xc5439a402f8026 0x10e396870f0e82)) (q (w 0x258423a8bd10545 0x10e023841b0086 0x114c23880b90e59 0x34c021868d12fa) (w 0x1ae42ee8661005e 0xe404582f9023a 0x1cdc00c8013008e 0xbe02387308033))) (q (q (w 0x9f4021c2810001 0x16841408294809b 0x13405f84370812 0xeac24f814d0966) (w 0x1ce4245802f062e 0xbe431882ff0fda 0x1ccc0c880390d1a 0x4e39b80130032)) (q (w 0x6602381f90dc1 0x344017c1b90001 0x2ef2026c73f032e 0x694244809b06be) (w 0xe7c36b804d0e66 0x4743f686a90caa 0x1cbc39882ff0116 0x11c01c80030e7e))))) (q (q (q (q (w 0x117c096404d8026 0x161401c8361010a 0x232c00c40398322 0x1a3405b81910072) (w 0x9e200cc013009a 0x6439b40398076 0x44437a40198e76 0x1cbc0798cf70e1e)) (q (w 0x18c40018047007e 0x6e404a404d85f2 0x163c0b140698e7e 0x1ccc042c06900ef) (w 0x1cec1cf86d7009a 0xc39f872f0e62 0x13600c8013008e 0x64009804701bd))) (q (q (w 0x23e12e8426810f 0x21c04780c70321 0x64026868d0926 0x1b5a009c7370026) (w 0x724009401980ee 0xc02c401380e6 0x37a009c73b0026 0x2140e0404d80ce)) (q (w 0x4c00187370e5e 0x166023873101de 0x4dc0c540678a42 0x18a439783b10372) (w 0x21600180130116 0x1d040c582b108d9 0x1cc0f680850b2e 0x22c36788590c52)))) (q (q (q (w 0x1cfc03382ff05fa 0x232c02c80030e5e 0x16639d80470e62 0x19e067803b04f9) (w 0x4a4042c00301b1 0x146c009c01300b2 0x21e384801280b3 0x1cbc1c481eb0031)) (q (w 0x40dc80030033 0x23e00180870e5e 0x256047800301e9 0xbdc2ae8b77069d) (w 0x2754230846b022a 0x40c1d881b9177a 0x1cbc39f8013012a 0xc047806d0382))) (w 0x23e009851b008e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362534944),(1,1581242),(3,990912328974418034),(5,1523767),(6,911196413097157756873721307169),(7,517972787932028935),(8,102815948431406),(9,1966266),(11,1581239),(12,105563384307744),(13,8338914727844826472562),(14,8338910223695779127410),(15,14698414113),(16,36574212297355938035589142),(17,16711868623),(18,842273745229897842),(19,12885360672),(20,7505115550092362133623752429551632),(21,100617260679225),(22,102816619053134),(23,136349642924064),(24,129205167022126),(25,8338491333949885603891),(26,14765531289),(27,69521204589647310141702191),(28,828762948696596526),(29,100616522227758),(30,9298276038360434098290),(31,995415378846400626),(33,12415672352),(34,307043890308155370335036063782),(35,1695930),(37,14698422425),(38,1121523315238355058),(39,2332732137901609417499431710023690),(40,9150638971599937421404),(41,7505070978810781986962331767668786),(43,76170960693850508305948751),(44,1892538),(46,136352328237088),(47,1049460223642288242),(48,623996741834759925529190072370),(49,102815813951534),(50,12618608887587232473170),(51,828762947018874926),(52,9150269669832617812033),(53,102816619323506),(54,1761313),(55,1810632),(56,36271907132028932963270696),(57,1892398),(58,79724190720046),(59,1253521),(60,9335174030109829611634),(61,626472621396740794924316057715),(62,97318121644078),(63,1080992568866095151),(64,79724190687278),(65,76171477238713925323776114),(66,136901681217569),(67,1523758),(68,8154442781860782784658),(69,413),(70,16913473696),(71,2031802),(72,1116998272919207993),(73,842273747042017394),(75,1121499123834839191),(78,5111783786803820727254096341508210),(79,134155586650226),(81,33798608172834084827045338062267115496124772057094),(83,93696215596118192817561625),(84,534855084556336815274632355976),(87,37783359595007339110342688),(88,1121499123834781831),(89,981901281160552563),(91,1859630),(96,842273747645841542),(97,69520134538887692943245359),(98,13355924648407215857675),(101,544998782669348889),(102,842266599142613106),(106,8744319704667785723936),(107,76473561182727483963441355),(109,6899902023371278147630),(111,1121516168412774514),(113,6383339152709354840110),(114,7261870192064704909931283600498710),(115,76171477301774764259303488),(116,35737886392352),(117,8486488680436583743642),(118,765704855117422638),(119,16107307087),(120,981902925864427635),(122,12886155297),(125,1053962173397303378),(126,1080969473349320736),(127,1117024664419942593),(128,4612203994514123972650),(129,105563317993505),(130,1053963273782313099),(131,111834272426527470155358258),(132,702630269467648091),(133,824256598612434990),(137,60152678570769512973758263831053623360),(139,100616656707630),(140,100617193595030),(141,68308773433751125872795686),(142,428),(144,309519466605546557306485162016),(145,968374537145081902),(146,1121499123901980838),(149,8486331036855090610223),(151,1134986275297026080),(152,69520134534365949092315183),(153,14429986961),(154,68723839205408),(156,8633918497493259206703),(157,7932924208294592069678),(162,7261870225915882372859095769604143),(163,9335174029561080242357),(164,69521130762146314231414871),(167,1121499123834757255),(168,13208413748962376736809),(170,120409409421345),(172,117659959230487),(173,102814068359201),(174,7896026202250874249295),(176,76171514199764313826771059),(178,8634062628076712517679),(179,36573806464473370882072601),(182,846820508149536170096974290966),(183,792727004046802990),(185,1612345298024603689),(189,6899915547366313254958),(190,1139547610090717298),(192,1139547611097047154),(193,896306371543924375888534757391),(194,12886179873),(196,1747432393037701152),(198,139102919475354),(206,7261696920056801808792437280784448),(207,17531343052985563827470346),(208,11806425149669825126432),(211,986391134677852206),(212,69520134538887691735285807),(213,71031291678273249297186862),(214,842267148361449518),(220,136349642924089),(221,563016481593237611),(222,842273745968218226),(224,704545),(225,8080637785666051260531),(226,1540347076943732758),(227,66524815818777),(231,120410953375858),(232,517972784979550255),(235,83567246237728),(236,131954281414688),(240,463901001343385614),(243,9150553435097082110009),(244,1540279456911474758),(250,8855364976075572961327),(253,1121528812863414441),(256,1117027411990839411),(261,842271545871089778),(266,108208011521560239842902054),(278,76171477238698530349047922),(280,14832697459),(281,1017933926738837618),(282,132503701987442),(284,102816619585650),(286,819754100241612915),(288,981901281160478835),(300,120410819158130),(301,120410684416114),(302,1139542662825287794),(303,1139547609688113266),(308,8855486620552029077654),(312,97318390079534),(313,14496800913),(317,59487983428382150590640564383324520527),(328,1441187618443493401),(330,175926222979104),(334,36269877760486248263516184),(337,9298280537014675341427),(338,13490462873),(339,1017928977057505394),(346,9298276030116244635762),(354,842273746773524594),(370,544983387359035417),(378,8043753311868605218931),(379,66528238829624),(380,432),(381,420),(382,416),(383,424),(384,124259646742642),(391,124259109585010),(398,63779392602162),(401,1540279456911376406),(402,1540278906820018198),(405,1540279456911474710),(409,1441214007527989280),(410,34760565381073707878440974),(418,579422437386274564424498511987),(423,9003029041347177382002),(426,1121515066753458290),(429,113643639274792352479641625),(431,14698094737),(432,16711393425),(440,9335169523761758806131),(443,1121502421430042769),(447,1017933926738862194),(449,131945757794336),(452,4362469408),(453,8634062628076712550547),(455,563016481593032760),(460,85772108693537),(461,1121520564580032626),(465,311),(468,9298280537015010918515),(469,517972787932479526),(471,63779392733266),(472,105563586494497),(474,544971292731113504),(476,1139547610090455154),(478,1099002568590942322),(480,842274297670066290),(481,1099002566443196530),(485,117657945956491),(492,986406526230118514),(496,58827831918639),(497,623997044287575753677247668339),(498,463901001410535438),(499,114857251139413284261429334),(509,569518312461471699435135221875),(513,124255217016946),(520,842273747041992818),(522,579422134970316159343226077299),(541,104580717454789895864901658),(542,7505070978810781986970028349177906),(544,6899902032168378056819),(547,8634112159971267207218),(562,9187564045973415370897),(564,950359589014364275),(567,62126769430560),(571,4612167953620597448730),(572,70730241089747271422132338),(583,109416420787241579843117103),(590,7748434218219788238904),(598,1286297),(606,995413728974577778),(631,130305953980587),(643,9150638968851158327395),(683,508942495779250208),(715,16979796113),(743,222652312666118),(752,216057524879400),(754,1121522765482541256),(763,3408064),(769,3547439),(771,3186995),(779,3547447),(780,128650578813027),(787,136355885244595),(792,3547457),(810,3514711),(813,3416411),(814,136902083805217),(816,3514715),(824,3449191),(837,37480832969660159670714408),(838,1925166),(847,3449203),(858,139104932995244),(900,1974318),(949,9298212923639857995875),(975,106114953125934),(1014,3481959),(1029,11437526296992653131814),(1040,9187564034427402395801),(1046,3449143),(1064,3449175),(1098,32340684347767820887670790),(1099,138555109056627),(1100,3416435),(1116,3481963),(1120,3416427),(1125,9664602191),(1130,1711436585461702748),(1153,14832853192),(1162,8486466157489234174016),(1163,138555110105300),(1186,14765531281),(1190,136903627784342),(1192,1441220604597829664),(1194,13356005721448725102666),(1206,118761685926023),(1210,1802329),(1214,16711909591),(1223,12766200854575686836250),(1228,1080992019110232231),(1241,109412029908202684592807978),(1245,96718234826095207838384153),(1279,972895731106144394),(1292,869297544769044625),(1297,14698127515),(1325,1121523865061089449),(1336,4206335084795594637352),(1337,819738705199775883),(1341,9335174029561080512725),(1345,13651153627726985224245),(1378,118210788794518),(1384,11806479223652350337056),(1388,1819489987075645487),(1389,102816485294234),(1397,1695790),(1404,124258908258418),(1409,98416425255046),(1465,8634062630277010899082),(1467,1974499),(1471,1135028616763613340),(1473,1121502421899878560),(1481,1769505),(1502,136349643120727),(1510,101167351849095),(1517,1121514518809747640),(1518,14698152093),(1520,121510733488343),(1530,9298194954321929101383),(1532,1121515614361501830),(1538,12953329680),(1551,968375087236792473),(1564,842273747646120104),(1578,1058466323049701515),(1579,6899906535768945041562),(1584,10403111055),(1586,118209782145048),(1594,126457662332999),(1621,16980074664),(1637,891425031574052344718489354278),(1641,136903896080529),(1644,16711418013),(1656,12282405030),(1662,134154512908402),(1669,139104933027954),(1679,12550733981),(1680,113813011087375),(1682,108203104088588605979025455),(1716,1892430),(1717,12953198685),(1721,131955221340321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573787 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1084410803704f9 0x132c1d44037855a 0x25f42f284bd08e2 0x25620d8013008e) (w 0xd341f082490d15 0x664000817309d6 0x6dc39c8619091e 0x14bc2d186b50a32)) (q (w 0x1cc4397872d0026 0xc2fb88c10e6e 0x26602382ff0fda 0xde37a8c65006d) (w 0x11c009809902c1 0xa042ae80d48137 0x5042d0859908ca 0x179404a805f0296))) (q (q (w 0x11f41aa808d0e82 0x106c0fd809b00f2 0x11c043803701c2 0x1cac001872f0026) (w 0x13a01bc08f0016 0x7441f083ab018a 0x77c28c87390c32 0x4c04c8741026a)) (q (w 0x17dc460872f0e5a 0x23c63a80870006 0x1ccc39b80470e62 0x60435a404f806e) (w 0xa4453884a480bf 0x77c0f281990396 0x1dc09a81210dea 0x13c02f812f0e82)))) (q (q (q (w 0xbfc31487ed010e 0xdc3998c750116 0xc396872f0e6e 0x23c00980470016) (w 0x214047400380b2 0x5b2001c0030252 0xeaa005c11d0caa 0x4e3de87c517ea)) (q (w 0xa01bc2bd0005 0x11a45b9404785aa 0xc56d82cf01b6 0x1660808740809f) (w 0xa02fc2d10005 0xc4001407985b2 0x21610580028063 0xa043c10f0005))) (q (q (w 0xb24001408f821a 0x26616f8002812b 0x8aa04dc2cf0005 0x8e400140a1806e) (w 0x4600880028173 0xa031c0630005 0x8dc00140bb85a6 0x3161638002817b)) (q (w 0xa063c2dd0005 0xa9c00140c98596 0x34e1628002819f 0xa061c0c30005) (w 0xe6c00140cd819a 0x36606d800281ab 0xa06dcc390005 0x315400140dd98ae))))) (q (q (q (q (w 0x3de1e1800281e7 0xa01bc037033d 0x286400141019a3e 0x43e0988002821b) (w 0xa088c22d0005 0x104400141158272 0x4861c58002823f 0xa093c1650005)) (q (w 0x5ec001412d846a 0xb60168002825f 0xa098c1a70005 0x53c00141379956) (w 0x49609280028273 0xa04bc0970005 0x11040014141837a 0x9601280028287))) (q (q (w 0xa0a7c15b0005 0x6ac00141578352 0x7600e800282b7 0xa0b0cadb0005) (w 0x6b400141638782 0x306060800282cb 0xa058c0b10005 0x1ac00140938126)) (q (w 0x21412d8af88007 0x3141dc406b82ca 0x6c0418008810b 0xc04082401b839e) (w 0xef40e7801b0b06 0x2bc397401b86fe 0x20e39d87410e72 0x2be15581170249)))) (q (q (q (w 0x5ba082c3e30249 0x240df803b004a 0x5a628387ba804b 0x5a42af876b0f79) (w 0x1cdc4d9873482d3 0x1eb20b5c7390e62 0x2ca0b6c78d04f6 0x592059c40114f6)) (q (w 0x2dca058c0110162 0xc60188165077e 0x1ee22f807b089d 0x5ce22d82590899) (w 0xad424980f302b5 0x1c0c68be112da 0x1aa003c173039e 0x2bac07f406b80c6))) (q (q (w 0x113a07fc70901e7 0x117c38485b701ae 0x1cdc02c873881af 0x22e40b540598e76) (w 0x3cc02e415b85fe 0x27e48b809e80bb 0x165c36b40f3818a 0x176384805c82e7)) (q (w 0x5520bdc9150339 0x53c00641559446 0x1a3c006c7370e7e 0x1a3407f87090116) (w 0x15c398405d80ba 0x35cc5c140578e6e 0x2bac05d879f0296 0x3fe02e870900be)))))) (q (q (q (q (q (w 0x1cca0a7c0950771 0x196204841b00ca 0x19423e845f00b1 0x2dcc02783a7031e) (w 0x1a3408e865515d6 0x13e38480d900ba 0x3b400440658192 0x31c03c814b03b2)) (q (w 0x3fc0278087011e 0x12401b404f80ca 0x4d44aa828303e2 0x1d0430c81a112a2) (w 0x1ce402c872f0e76 0x18c402787370e56 0x1a342fb82f91182 0x5aa024c70901fe))) (q (q (w 0x1a342fb88c1031e 0x13e575804901fe 0x2b405a894d020d 0x13c0a1809b0436) (w 0x1a342fb889900ba 0xbd2027c04901fe 0x25f418583a9067a 0x15c032c41b0bca)) (q (w 0x52c09789fe815b 0x1e4120823d17b6 0x2cc53d80ab0bca 0x1cca055c0c70836) (w 0x2bac05580b38876 0x1a342fb865b00ba 0x13c07c804901fe 0x2bac03280b28157)))) (q (q (q (w 0x196c02780f90156 0x3fc02e868d0bee 0x35a024c7090092 0x2dc3468d0b029e) (w 0x3fc2c28082809f 0x124027868d0e12 0x334044404f80ba 0x2140be825d04be)) (q (w 0x2dc3468aeb0e12 0x1c2407f85850106 0x174024868d009e 0x10b40a4873280cb) (w 0x97a041c4090836 0x2160be825d0112 0x11dc38783611195 0x1cc439a873b0e82))) (q (q (w 0x3e420180850e72 0x2dc027808300ca 0x1243848aeb0d1a 0x25141cc404980ba) (w 0x10a421689030762 0x13e0948bdd1726 0x2a032cb930091 0x1024216815915d6)) (q (w 0x70402e8065009e 0xc12005c04900da 0xd3c2ca865d0f3e 0x13c5c98423085a) (w 0x1b400580b701aa 0x2e02e80490252 0xa0414c8c1f0de9 0x12600b80e70002))))) (q (q (q (q (w 0x26a02ec26f07c5 0x5a418e406581b6 0x48c1d3821b0a96 0x18c018807b16e6) (w 0x1c17d869f01d6 0x40405440318016 0x9f41978117067e 0x19c068841d158a)) (q (w 0x414082990dea 0x80410d80d700c2 0xc439f81610136 0x5c036800701d6) (w 0x42c21840078016 0xdc418480c500d6 0x11f4277836b07a6 0x124c005845f089e))) (q (q (w 0xc60318b73000e 0xa7437881bb0dd1 0x11f2030c0e106be 0x14203dc9030862) (w 0x114c1f3801311aa 0x18403d8309068a 0x53408b814b048e 0x5d40f881f704ee)) (q (w 0x98c00083890502 0x1c04586b90e76 0xeec09080c10022 0x39c0318b7302ca) (w 0x1ac018800b002e 0x2c00b801f0926 0x442028c68d15d6 0xc40288005082a)))) (q (q (q (w 0x1c249800b00c6 0x35a002c68d15d6 0x1c12003c18d0c4e 0x7dc030870d0376) (w 0xa5c14c829303e2 0x39c00f80010712 0x47c39f809b000e 0x1a3400b8263000a)) (q (w 0x2002c00b0e76 0x56c00e40078056 0x1e40a581170276 0x2bac0058493018a) (w 0x440c780050d1a 0x1a3402c401f80c6 0x3ca015c01f031e 0x2c01580b9061e))) (q (q (w 0x7e00f868d0926 0x22014c0290dc5 0xbc397402b8076 0xbe036801701a2) (w 0xfec08c80f102dd 0x5aa017c117005e 0xe2414981f1006e 0xc617f88b90002)) (q (w 0x2c34680170019 0x2f340208b02806f 0x7740b7803104fa 0xdc00083890502) (w 0x5c408b802f00a6 0x26c10d80bd01b6 0x1439d8017018e 0x1a7c045868f0e7e))))))) (q (q (q (q (q (q (w 0x2c00f811f05f6 0xfea017c68d15d6 0xa6437a806701a2 0x12405e80010502) (w 0x22e4089873f00da 0x600b811f05fe 0x37408480130f4d 0x4e08f814d022e)) (q (w 0xc603e827101b5 0x5bc04080750181 0xe7c01480310026 0x5b404d821b087a) (w 0x1fb434f802f0002 0x47c39f82ff05f6 0x1a345758005003e 0x162000c00b0e76))) (q (q (w 0x2c40a58003028e 0x2bc346818f0022 0x9a415140058016 0x5ba008c41b01d6) (w 0x70c20a805500ba 0x36c06381bf0022 0x2bc04d80bd012e 0x31c0324011823e)) (q (w 0x1408f8011015a 0x2bac0058001015e 0x1e1a000c7090d1a 0x48c004401182f6) (w 0xa0401c80088027 0x5c0098011052a 0xbfc3f682f90c62 0x21c047868d0016)))) (q (q (q (w 0x1c39740118002 0x52c08b8037002e 0x22c347809500f2 0x1e00580c70002) (w 0x5c57581550021 0x15a008c00b0002 0xbe4318829503ce 0x1c0088aeb0226)) (q (w 0x5c34682ff1172 0x1a3c00b800d0016 0x36346800b0116 0x86c008c897088d) (w 0x1a340058017001a 0xc3c04f400d800e 0x2c003800d0172 0x1e384868d0926))) (q (q (w 0x2bc09b4005800a 0x31840df816e801b 0xac678827f05e2 0x5c511808f010e) (w 0x140068001015a 0x2bac346800b000e 0x4c406f801c801b 0x100c57582f1004a)) (q (w 0x3406a83b90126 0x43468493002e 0x36002800b000e 0x13c06080e301f9) (w 0x40028017010e 0x31c082826f0502 0x1c05c80af01b6 0x31c056800d0016))))) (q (q (q (q (w 0x3405c80db15d6 0x2c00380af0d1a 0x263a000c0730e12 0x1d0439a870f08aa) (w 0x8741418266800b 0x5dc0c98070800f 0xd6a005c3e503c2 0x2ec0a5400d8502)) (q (w 0xddc10a401386ee 0x52c0fa813f0266 0xbfc3f680bb0a46 0x17c39b872b02a6) (w 0xc9200fc0010a32 0xccc39d402581ca 0x22c314801f0e5e 0x5ca00fc0010a32))) (q (q (w 0x2252014c6f5073e 0x157c0a88547044e 0x1a7c54181e10016 0x54c1d5833905f6) (w 0xae17f87ed1a4a 0x349439d853707c9 0x7c17f87ed0e72 0x3484017c0010e6e)) (q (w 0x147439d89550692 0x1d0430c82ff1172 0x7c39c83ab0622 0xc6000873702a6) (w 0xc6429783910055 0xae00081530756 0xac39d8183005d 0xbfc45c80310e62)))) (q (q (q (w 0x1ce41d587410c32 0x439b8153003e 0xbe02283aa8057 0xed407481790145) (w 0x349434f800f039a 0xbc0c982fb0ce2 0xbe430b8153000e 0x89c00a85ce801f)) (q (w 0x2c145880b04d6 0x3c0e981ed15b2 0xbe430b8603000e 0x349419c802f0336) (w 0x54c1d582fb0ce2 0x2e023872e800f 0x1cdc39c8619000e 0x7c000802b0b46))) (q (q (w 0x26ec01440078e56 0x22c00586290002 0x2e0038d690e76 0x1cac005851b000d) (w 0x3e29080068017 0x1dc086800d0de9 0xa94118400d827e 0x17c0094015806a)) (q (w 0xe7c09986d68027 0x3ea00fc7310e76 0x3bc39a83ad1ad6 0x7c3998cd30e62) (w 0x1cca014c73101de 0xa439f801f001a 0x1cec237872f01de 0x3c000808b0d52)))))) (q (q (q (q (q (w 0x146c398800b0e82 0x1e0038527000e 0x296c09284d11331 0x11bc000400b8556) (w 0x1cec00380170e5e 0x32007c51b001b 0x31c35a401f8a32 0x114402d809a8053)) (q (w 0x10d419a402b96e6 0x1cc407c802b0e6a 0x4aa017c3a70e72 0x2409c89510502) (w 0x1cbc093802b010e 0xd840024009802e 0x86c1d3802f0012 0x4743308447075e))) (q (q (w 0x7ac36b82f90c62 0x186401487410712 0x3428c800f0e6e 0x1c00b872f0002) (w 0x5340218124800b 0x159c2f086771996 0x77c17d86710b0a 0x5aa015c38903ca)) (q (w 0x86c1d381cd0012 0xac22383af000a 0x230401487410712 0x186417c82fd0c62) (w 0x1cbc006852f0a32 0x1cdc0008007002e 0x71c37a4005801e 0x1cbc0f586d70b2e)))) (q (q (q (w 0x1c002873f002e 0x5c39783890002 0x622004c741000e 0xebc05280a10c0e) (w 0x168c2af8ad10022 0xbe430c86310012 0x1cdc002873f003e 0x98c000872f001e)) (q (w 0x9ca002c007002e 0x147400640078812 0x2643a04005800a 0x1cfc0dc8bbd071e) (w 0x1cbc0c28cd9095a 0x2600281c10252 0x4a400480470119 0x54004400d800a))) (q (q (w 0x3c06586f4801f 0x5c395800d0e7e 0x1600281c10012 0x1caa004c3170049) (w 0x1cbc01386f50512 0x19540038322801b 0x54c18b826b0c2a 0x56466c80910e6e)) (q (w 0x61439581030e62 0x34094806d0382 0x2003c0010a42 0x3e28c873b0aae) (w 0x58c005800317f1 0xa040dc80c302ae 0x1484000872f001e 0x1e00280070a32))))) (q (q (q (q (w 0x1cbc39b80690e75 0x4a40e0818519b2 0x1e2908519000e 0xf6423c812114e5) (w 0x3e0eb872a8017 0x86c32a81c50939 0x1cfc5de82e5023a 0x7040c2815919b2)) (q (w 0xa24007812900da 0x1437a872f0e56 0x43c0af814a801f 0xfe401e80c701a6) (w 0xc3c044847d12fa 0x2ddc09680cf0466 0x2e400080030a36 0x79c2ab4003800a))) (q (q (w 0xc026807e8023 0x1cbc0088001000a 0x403680030e76 0x1c00780050172) (w 0x5041e581148007 0x4600280b90002 0x7a200ac3830001 0x111423e86550812)) (q (w 0x33c00e811d074e 0x5428d8b7718ea 0x3c00880050cba 0xc399872f000e) (w 0x2fc25780d28023 0x3dc1d384930656 0x4742ae865519fa 0x1cfc0dc8bbd05ee)))) (q (q (q (w 0xc39787330022 0x14003800f0172 0x1e00280de8007 0xc1c6802d0019) (w 0xe8c053400d800a 0x1bd42938737001f 0x704395865d0e7e 0xe340168001001a)) (q (w 0x11c001c0050006 0x1cdc09981f4801b 0x5c28c872b0002 0x2008c5210006) (w 0x334c04e40098012 0x1cec1cf86d7180a 0x1464290800d0e62 0x1cfa00ac003000a))) (q (q (w 0x1bd463a873702ce 0x4439985210002 0xc00b872b002a 0x3bc09f80128023) (w 0x4e001851b0e62 0x5c00580950465 0x124c0028003000e 0x1ccc0ac8008800f)) (q (w 0x20b44288671000e 0x1cc4395873705f6 0x4400180170026 0x5642078020800f) (w 0xa3c07781330e66 0x1bd4398872b0e7e 0xc00b80050a36 0xfc4ba4009800e)))))))) (q (q (q (w 0x574147801b0236 0x1cac39b873f02a6 0x2424986f50e62 0x40068011000e) (w 0x1e0018017000a 0xcc13640098a4e 0x8c0ac4005800a 0x1d0439d8153000a)) (q (w 0xbec41687370e72 0x124c28e800d0002 0x5c00380090a46 0xc00b872b0006) (w 0x14740a2873a800b 0xa3c41686710e66 0x1cdc39f82fb001e 0x1400380010dea))) (q (q (w 0xc00b872b0012 0xc00c80008007 0xa000c00301ea 0x1ba002c0010096) (w 0x1424184ad16fe 0x4001813d008e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h40 h55 h59 h61 h79 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573787 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1213,(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z332,Z1394,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3805⟩,⟨Z628,(R u94 Z1646 94),Z2768,Z3930⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R Z3016 u114 114),Z4074⟩⟩,⟨⟨(R u65 Z118 65),Z1245,Z2259,Z3594⟩,⟨(R u1 Z423 1),Z1424,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R u94 Z705 94),Z1779,(R u127 (R u119 Z2843 119) 127),Z3957⟩,⟨(R Z1046 u17 17),(R u40 Z2027 40),(R (R Z3122 u123 123) u128 128),Z4120⟩⟩,⟨⟨Z194,(R Z1283 u81 81),(R Z2302 u61 61),Z3665⟩,⟨Z516,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2665,Z3877⟩,⟨(R Z824 u79 79),(R u98 Z1839 98),Z2922,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1114 82),Z2106,(R u63 Z3268 63),Z4159⟩⟩,⟨⟨Z261,(R u94 (R u82 Z1332 82) 94),(R u112 Z2359 112),Z3739⟩,⟨Z565,(R u94 Z1538 94),Z2710,Z3906⟩,⟨Z952,Z1888,Z2968,Z4047⟩,⟨Z1185,(R u98 Z2161 98),Z3349,Z1185⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1222,Z2223,Z3560⟩,⟨(R Z347 u79 79),Z1400,Z2488,Z3813⟩,⟨Z653,(R u98 Z1735 98),Z2793,Z3937⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R Z3092 u59 59),Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1254,(R u112 Z2266 112),Z3614⟩,⟨(R u65 Z440 65),Z1428,Z2623,Z3858⟩,⟨Z777,Z1790,(R u127 (R u119 Z2850 119) 127),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1059,Z2070,(R (R Z3199 u30 30) u61 61),Z4127⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z532,(R u94 Z1479 94),Z2682,Z3882⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨Z1129,(R Z2115 u97 97),Z3317,Z4163⟩⟩,⟨⟨Z283,(R (R Z1364 u31 31) u59 59),(R u112 Z2367 112),Z3765⟩,⟨Z596,(R u94 Z1542 94),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨Z963,(R Z1900 u97 97),Z2977,Z4053⟩,⟨Z1189,Z2181,Z3488,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1226,Z2239,Z3575⟩,⟨(R u40 Z360 40),Z1406,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3827⟩,⟨(R Z665 u79 79),Z1746,(R Z2801 u114 114),Z3944⟩,⟨Z1025,(R u40 Z1965 40),Z3111,Z4109⟩⟩,⟨⟨Z146,Z1262,Z2273,Z3619⟩,⟨(R u65 Z449 65),Z1436,(R Z2644 u123 123),Z3862⟩,⟨Z794,(R Z1796 u97 97),Z2870,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1070 u81 81),(R Z2089 u33 33),(R u94 Z3221 94),Z4131⟩⟩,⟨⟨(R u65 Z231 65),(R Z1311 u30 30),(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z548,(R u94 Z1527 94),Z2693,Z3886⟩,⟨Z926,Z1867,Z2958,Z4033⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3327,Z4167⟩⟩,⟨⟨Z300,Z1370,(R u112 Z2371 112),Z3787⟩,⟨Z610,(R u94 Z1552 94),(R u119 Z2739 119),Z3917⟩,⟨Z970,(R u40 (R u34 Z1906 34) 40),Z2992,Z4060⟩,⟨Z1197,(R Z2194 u59 59),Z3495,Z1197⟩⟩⟩,⟨⟨⟨Z113,Z1231,(R u112 Z2254 112),Z3582⟩,⟨(R Z403 u104 104),Z1413,Z2594,Z3832⟩,⟨(R Z694 u30 30),Z1765,(R u127 (R u119 Z2834 119) 127),Z3950⟩,⟨Z1038,(R u119 Z1996 119),(R (R Z3118 u123 123) u128 128),Z4113⟩⟩,⟨⟨Z174,Z1274,Z2298,Z3635⟩,⟨Z471,Z1441,Z2654,Z3873⟩,⟨(R u112 Z819 112),(R u34 Z1802 34),(R Z2881 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u18 Z1077 18),Z2096,(R u63 Z3235 63),Z4155⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2349,Z3733⟩,⟨(R Z560 u79 79),(R u94 Z1533 94),(R Z2697 u114 114),Z3900⟩,⟨(R Z941 u17 17),Z1880,(R Z2962 u123 123),Z4040⟩,⟨Z1167,(R u98 Z2152 98),Z3335,Z1167⟩⟩,⟨⟨Z316,(R (R Z1389 u95 95) u123 123),(R u63 Z2399 63),Z3799⟩,⟨Z618,(R (R Z1630 u30 30) u31 31),Z2755,Z3924⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1916 34) 40),Z2998,Z4067⟩,⟨Z1203,Z2200,Z3521,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R Z2220 u123 123),Z3543⟩,⟨Z333,Z1395,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3806⟩,⟨Z650,Z1649,(R Z2779 u50 50),Z3934⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R Z3017 u114 114),Z4075⟩⟩,⟨⟨(R u65 Z125 65),Z1247,(R u112 Z2261 112),Z3595⟩,⟨(R u1 Z424 1),Z1425,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u94 Z713 94),Z1780,(R u127 (R u119 Z2846 119) 127),Z3958⟩,⟨Z1051,(R u40 Z2030 40),Z3177,Z4121⟩⟩,⟨⟨(R u1 Z205 1),(R Z1285 u81 81),Z2307,Z3670⟩,⟨Z521,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2673 u50 50),Z3879⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),Z2932,Z4019⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2109,(R u63 Z3269 63),Z4160⟩⟩,⟨⟨Z262,Z1341,Z2361,Z3741⟩,⟨Z587,(R u94 Z1539 94),Z2719,Z3907⟩,⟨Z953,Z1892,Z2969,Z4048⟩,⟨Z1186,Z2170,Z3437,Z1186⟩⟩⟩,⟨⟨⟨Z88,Z1223,Z2226,Z3564⟩,⟨(R Z350 u79 79),Z1401,Z2499,Z3817⟩,⟨Z654,(R u98 Z1736 98),Z2794,Z3938⟩,⟨(R u82 Z1011 82),(R Z1955 u104 104),(R Z3093 u59 59),Z4103⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u17 17),(R u112 Z2267 112),Z3615⟩,⟨(R u65 Z443 65),Z1429,(R u119 Z2627 119),Z3859⟩,⟨Z788,Z1792,(R u127 (R u119 Z2852 119) 127),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1063,Z2074,(R (R Z3200 u30 30) u61 61),Z4128⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1296 18),(R Z2324 u111 111),Z3691⟩,⟨Z541,(R u94 Z1481 94),Z2690,Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1854,(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z1130,(R Z2116 u97 97),Z3318,Z4164⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1366 u31 31) u59 59),(R u112 Z2368 112),Z3774⟩,⟨Z597,(R u94 Z1546 94),(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨(R Z966 u81 81),(R Z1901 u97 97),Z2978,Z4054⟩,⟨Z1190,Z2185,Z3489,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,Z2243,Z3577⟩,⟨Z400,Z1407,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩,⟨(R Z666 u79 79),Z1752,(R Z2802 u114 114),Z3945⟩,⟨Z1027,Z1969,Z3112,Z4110⟩⟩,⟨⟨Z158,Z1265,Z2276,Z3620⟩,⟨(R u65 Z450 65),Z1437,Z2647,Z3864⟩,⟨(R u112 Z816 112),Z1799,(R u40 Z2871 40),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2091,(R u94 Z3222 94),Z4132⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2329,Z3721⟩,⟨Z554,(R u94 Z1528 94),(R Z2694 u114 114),Z3895⟩,⟨Z935,Z1868,(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3328,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z303,Z1375,Z2380,Z3789⟩,⟨Z615,Z1606,(R u119 Z2742 119),Z3918⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2994,Z4061⟩,⟨Z1198,(R Z2195 u59 59),Z3496,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1235,(R u112 Z2255 112),Z3589⟩,⟨(R Z404 u104 104),Z1414,Z2598,Z3833⟩,⟨(R Z695 u30 30),Z1766,(R u127 (R u119 Z2837 119) 127),Z3951⟩,⟨Z1039,(R u119 Z2000 119),(R (R Z3119 u123 123) u128 128),Z4114⟩⟩,⟨⟨(R Z188 u66 66),Z1277,(R Z2299 u61 61),Z3639⟩,⟨Z472,Z1446,Z2655,Z3874⟩,⟨(R u112 Z821 112),(R u98 Z1827 98),(R u119 Z2886 119),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2097,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4156⟩⟩,⟨⟨(R u65 Z239 65),(R u94 (R u82 Z1325 82) 94),(R u112 Z2356 112),Z3735⟩,⟨(R Z561 u79 79),(R u94 Z1534 94),(R Z2699 u114 114),Z3901⟩,⟨Z948,Z1882,(R (R Z2964 u123 123) u125 125),Z4044⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),Z3337,(R Z1176 u95 95)⟩⟩,⟨⟨Z319,(R (R Z1390 u95 95) u123 123),(R u112 Z2474 112),Z3800⟩,⟨Z624,(R Z1631 u31 31),Z2761,Z3925⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),Z3003,Z4068⟩,⟨Z1210,Z2205,Z3536,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,(R (R Z2221 u111 111) u123 123),Z3547⟩,⟨Z342,Z1397,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3809⟩,⟨Z651,(R (R Z1657 u95 95) u128 128),Z2787,Z3935⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z3071,Z4076⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R u112 Z2262 112),Z3596⟩,⟨(R u1 Z426 1),Z1426,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u94 Z716 94),Z1781,(R u127 (R u119 Z2847 119) 127),Z3959⟩,⟨Z1052,(R (R u40 Z2033 40) u48 48),Z3194,Z4122⟩⟩,⟨⟨(R u1 Z207 1),(R Z1286 u81 81),Z2309,Z3683⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2678,Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z4022⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2112 u97 97),(R u63 Z3271 63),Z4161⟩⟩,⟨⟨Z276,Z1343,Z2363,Z3756⟩,⟨Z588,(R u94 Z1540 94),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨Z960,Z1893,Z2971,Z4049⟩,⟨Z1187,Z2171,Z3439,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,Z2231,Z3572⟩,⟨(R Z351 u79 79),Z1402,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823⟩,⟨Z663,(R u98 Z1739 98),Z2795,Z3939⟩,⟨Z1021,Z1958,(R Z3094 u59 59),Z4104⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u17 17),(R u112 Z2268 112),Z3616⟩,⟨(R u65 Z446 65),Z1430,(R u119 Z2632 119),Z3860⟩,⟨Z789,(R Z1794 u97 97),(R u119 Z2855 119),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1064,Z2076,(R (R Z3201 u30 30) u61 61),Z4129⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z542,Z1490,Z2691,Z3884⟩,⟨Z917,Z1855,Z2947,Z4031⟩,⟨Z1132,(R u34 Z2122 34),Z3321,Z4165⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R u112 Z2369 112),Z3784⟩,⟨Z598,(R u94 Z1547 94),(R u119 Z2729 119),Z3915⟩,⟨(R Z967 u81 81),(R Z1903 u97 97),(R Z2989 u50 50),Z4055⟩,⟨Z1191,(R Z2191 u59 59),Z3491,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,(R u112 Z2250 112),Z3578⟩,⟨(R Z401 u104 104),Z1410,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨(R Z670 u79 79),Z1754,(R Z2804 u114 114),Z3946⟩,⟨Z1032,Z1971,Z3113,Z4111⟩⟩,⟨⟨Z159,Z1268,Z2283,Z3632⟩,⟨(R u65 Z452 65),Z1438,Z2652,Z3866⟩,⟨Z817,(R u40 (R u34 Z1800 34) 40),Z2872,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2093,(R u94 Z3223 94),Z4153⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1319 82) 94),Z2339,Z3722⟩,⟨Z558,(R u94 Z1530 94),(R Z2695 u114 114),Z3896⟩,⟨Z936,(R Z1874 u33 33),(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3331,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z306,Z1381,(R u63 Z2394 63),Z3792⟩,⟨Z616,(R (R Z1628 u30 30) u31 31),(R Z2751 u125 125),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z2995,Z4063⟩,⟨Z1200,(R Z2196 u59 59),Z3506,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1239,(R u112 Z2256 112),Z3591⟩,⟨(R Z405 u104 104),Z1418,Z2610,Z3835⟩,⟨(R Z697 u30 30),(R Z1768 u33 33),(R u127 (R u119 Z2840 119) 127),Z3955⟩,⟨Z1043,(R (R Z2006 u104 104) u111 111),(R (R Z3120 u123 123) u128 128),Z4118⟩⟩,⟨⟨(R Z189 u66 66),Z1280,(R Z2300 u61 61),Z3641⟩,⟨(R Z510 u66 66),Z1447,Z2656,Z3875⟩,⟨(R u112 Z822 112),(R u98 Z1828 98),(R (R Z2911 u104 104) u128 128),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2102,(R u63 Z3265 63),Z4157⟩⟩,⟨⟨Z244,(R u82 Z1329 82),(R u112 Z2357 112),Z3737⟩,⟨(R Z563 u79 79),(R u94 Z1535 94),Z2700,Z3902⟩,⟨Z949,Z1886,Z2965,Z4045⟩,⟨Z1182,(R u98 Z2157 98),Z3339,Z1182⟩⟩,⟨⟨Z329,(R (R Z1392 u95 95) u123 123),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3801⟩,⟨Z625,(R u94 Z1643 94),Z2762,Z3928⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3004,Z4069⟩,⟨Z1211,Z2211,Z3538,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1217,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z345,Z1399,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3810⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2789,Z3936⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3086,Z4077⟩⟩,⟨⟨(R u65 Z127 65),Z1251,Z2265,Z3613⟩,⟨(R u65 Z434 65),Z1427,(R u119 Z2621 119),Z3854⟩,⟨Z719,Z1789,(R u127 (R u119 Z2849 119) 127),Z3960⟩,⟨Z1058,Z2064,(R Z3198 u61 61),Z4123⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2320,Z3684⟩,⟨Z528,(R u94 Z1478 94),Z2681,Z3881⟩,⟨(R u82 Z907 82),(R Z1850 u104 104),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨(R u82 Z1121 82),(R Z2114 u97 97),(R u63 Z3273 63),Z4162⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),Z2364,Z3763⟩,⟨Z590,(R u94 Z1541 94),(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨Z961,Z1898,Z2972,Z4050⟩,⟨Z1188,Z2175,Z3458,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1225,Z2233,Z3574⟩,⟨Z353,Z1404,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3826⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1023,(R u40 Z1959 40),(R Z3096 u59 59),Z4108⟩⟩,⟨⟨Z139,(R Z1260 u17 17),Z2269,Z3617⟩,⟨(R u65 Z447 65),Z1433,(R u119 Z2633 119),Z3861⟩,⟨Z791,(R Z1795 u97 97),Z2859,(R (R Z3966 u15 15) u79 79)⟩,⟨Z1069,Z2083,Z3220,Z4130⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3718⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2692,Z3885⟩,⟨Z924,Z1866,Z2948,Z4032⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3325,Z4166⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R u112 Z2370 112),Z3786⟩,⟨Z601,(R u94 Z1551 94),Z2736,Z3916⟩,⟨(R Z969 u81 81),Z1905,(R Z2991 u50 50),Z4059⟩,⟨Z1192,(R Z2193 u59 59),Z3493,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1230,Z2252,Z3579⟩,⟨(R Z402 u104 104),Z1412,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨Z671,Z1763,(R Z2805 u114 114),Z3949⟩,⟨Z1037,(R Z1984 u55 55),Z3117,Z4112⟩⟩,⟨⟨Z172,Z1273,(R Z2297 u61 61),Z3633⟩,⟨Z460,Z1439,Z2653,Z3868⟩,⟨(R u112 Z818 112),(R u34 Z1801 34),(R u40 Z2878 40),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1076,Z2094,(R (R Z3224 u125 125) u128 128),Z4154⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2348,Z3724⟩,⟨(R Z559 u79 79),(R u94 Z1532 94),(R Z2696 u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨Z937,(R Z1875 u33 33),(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R u119 Z1162 119),(R u98 Z2151 98),Z3333,(R u119 Z1162 119)⟩⟩,⟨⟨Z310,(R Z1388 u95 95),(R u63 Z2396 63),Z3794⟩,⟨Z617,(R (R Z1629 u30 30) u31 31),Z2753,Z3923⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),Z2997,Z4064⟩,⟨Z1202,Z2198,Z3517,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,Z2257,Z3593⟩,⟨(R u1 Z420 1),Z1421,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u94 Z700 94),Z1777,(R u127 (R u119 Z2841 119) 127),Z3956⟩,⟨(R Z1044 u17 17),(R u40 Z2021 40),(R Z3121 u123 123),Z4119⟩⟩,⟨⟨(R Z191 u66 66),(R Z1282 u81 81),(R Z2301 u61 61),Z3644⟩,⟨Z512,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2664,Z3876⟩,⟨(R u112 Z823 112),(R u98 Z1829 98),Z2912,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2103,(R u63 Z3266 63),Z4158⟩⟩,⟨⟨Z249,(R u94 (R u82 Z1331 82) 94),(R u112 Z2358 112),Z3738⟩,⟨(R Z564 u79 79),(R u94 Z1536 94),Z2707,Z3903⟩,⟨Z951,Z1887,Z2966,Z4046⟩,⟨Z1184,(R u98 Z2160 98),Z3341,Z1184⟩⟩,⟨⟨Z330,(R (R Z1393 u95 95) u123 123),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3803⟩,⟨Z626,(R u94 Z1644 94),Z2767,Z3929⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R Z3015 u114 114),Z4073⟩,⟨Z1212,(R (R Z2217 u111 111) u123 123),Z3539,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
