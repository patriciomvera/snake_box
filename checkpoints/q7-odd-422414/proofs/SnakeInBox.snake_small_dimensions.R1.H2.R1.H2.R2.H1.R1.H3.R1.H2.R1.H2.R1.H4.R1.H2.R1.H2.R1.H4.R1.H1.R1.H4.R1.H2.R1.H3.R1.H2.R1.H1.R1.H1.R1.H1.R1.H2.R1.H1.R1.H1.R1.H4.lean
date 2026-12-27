import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133605092925651) (lf 16241279022) (lf 9518817198302440800262)) (node (lf 10537361547) (lf 123709890977949) (lf 10537361547) (lf 10537361547)) (node (lf 11879686315) (lf 9298276040562678857908) (lf 11879686315) (lf 11879686315)) (node (lf 103916399599773) (lf 3424633) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 13745036271623) (lf 1761367) (lf 138550679928886) (lf 13745036271623)) (node (lf 990895282651873420) (lf 15101264080) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 133603213631667) (lf 139104060407996) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115557171377) (lf 105562780467216) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 79174434898054) (lf 123709622509781) (lf 123158187999296) (lf 79174434898054)) (node (lf 53330676293657) (lf 16712016073) (lf 53330676293657) (lf 53330676293657)) (node (lf 101167352135846) (lf 3408207) (lf 101167352135846) (lf 101167352135846)) (node (lf 4899528713) (lf 100066027552796) (lf 4899528713) (lf 4899528713))) (node (node (lf 1237015) (lf 990912328639266970) (lf 16242221170) (lf 1237015)) (node (lf 1026919682631073954) (lf 1666395641519685682) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 103916399648939) (lf 3375457) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738507) (lf 1876131) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1204363) (lf 981902380739747986) (lf 105565330604086) (lf 1204363)) (node (lf 14698111123) (lf 139103322218653) (lf 14698111123) (lf 14698111123)) (node (lf 11879686285) (lf 136905641107641) (lf 11879686285) (lf 11879686285)) (node (lf 139101174472885) (lf 3375485) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 9597722763) (lf 1540278906820018198) (lf 119859250413626) (lf 9597722763)) (node (lf 10335993998) (lf 133056209641634) (lf 10335993998) (lf 10335993998)) (node (lf 8929061900174174208146) (lf 3383707) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12953518256) (lf 10469212184) (lf 12953518256) (lf 12953518256))) (node (node (lf 936845489248256140) (lf 136903762043081) (lf 12885770304) (lf 936845489248256140)) (node (lf 1466531) (lf 68726792478797) (lf 1466531) (lf 1466531)) (node (lf 1515577) (lf 3359063) (lf 1515577) (lf 1515577)) (node (lf 14564335817) (lf 119857237147676) (lf 14564335817) (lf 14564335817))) (node (node (lf 118209782145171) (lf 1810525) (lf 118209782145171) (lf 118209782145171)) (node (lf 7046766631) (lf 134156727894194) (lf 7046766631) (lf 7046766631)) (node (lf 103366643826858) (lf 3514795) (lf 103366643826858) (lf 103366643826858)) (node (lf 1504246261309063182) (lf 12214255662) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 1105927) (lf 14832804051) (lf 119858981978166) (lf 1105927)) (node (lf 120409073868939) (lf 1843297) (lf 120409073868939) (lf 120409073868939)) (node (lf 12953460909) (lf 136904768684216) (lf 12953460909) (lf 12953460909)) (node (lf 9298023808193998979228) (lf 3506557) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 11476885643) (lf 118761685827734) (lf 12483117114) (lf 11476885643)) (node (lf 10335993998) (lf 1941733) (lf 10335993998) (lf 10335993998)) (node (lf 12685090997) (lf 3326245) (lf 12685090997) (lf 12685090997)) (node (lf 1679561) (lf 12482723864) (lf 1679561) (lf 1679561))) (node (node (lf 12013723795) (lf 1117012018962530504) (lf 16643981390) (lf 12013723795)) (node (lf 1417379) (lf 1941713) (lf 1417379) (lf 1417379)) (node (lf 106115288719529) (lf 3490135) (lf 106115288719529) (lf 106115288719529)) (node (lf 15638012041) (lf 1335342) (lf 15638012041) (lf 15638012041))) (node (node (lf 963870385950048390) (lf 51133398294557) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416589993) (lf 68727597867123) (lf 12416589993) (lf 12416589993)) (node (lf 1548349) (lf 3506535) (lf 1548349) (lf 1548349)) (node (lf 44535523123217) (lf 639022) (lf 44535523123217) (lf 44535523123217)))) (node (node (node (lf 13355835527) (lf 14564368533) (lf 12214648886) (lf 13355835527)) (node (lf 85837127663781805736280084) (lf 123709890961617) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816619602099) (lf 139104664395965) (lf 102816619602099) (lf 102816619602099)) (node (lf 483383) (lf 10939924496) (lf 483383) (lf 483383))) (node (node (lf 1171471) (lf 53332287348761) (lf 12885450816) (lf 1171471)) (node (lf 53328528777233) (lf 1908841) (lf 53328528777233) (lf 53328528777233)) (node (lf 1499191) (lf 3293509) (lf 1499191) (lf 1499191)) (node (lf 1876181) (lf 1875992) (lf 1876181) (lf 1876181))) (node (node (lf 14161436819) (lf 1558296054712647706) (lf 136353804124246) (lf 14161436819)) (node (lf 1876137) (lf 129757943038128) (lf 1876137) (lf 1876137)) (node (lf 136902151184553) (lf 3473755) (lf 136902151184553) (lf 136902151184553)) (node (lf 120410282221707) (lf 12886237248) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 84628054252200188107210760) (lf 68725987057693) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102815948431499) (lf 136905641320629) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115557187757) (lf 3391859) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728595) (lf 827438) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1138823) (lf 133605361377491) (lf 16643981358) (lf 1138823)) (node (lf 12550643867) (lf 139103322218709) (lf 12550643867) (lf 12550643867)) (node (lf 12684992683) (lf 2039929) (lf 12684992683) (lf 12684992683)) (node (lf 139100906021037) (lf 3449251) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 40133852274697) (lf 1540279456911474758) (lf 105565599039546) (lf 40133852274697)) (node (lf 8117414155484147122316) (lf 1859683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133602945163411) (lf 3162371) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115490054320) (lf 15369109520) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1187857) (lf 136903762043093) (lf 12885729344) (lf 1187857)) (node (lf 53330676293649) (lf 16712016041) (lf 53330676293649) (lf 53330676293649)) (node (lf 101167352135830) (lf 3440975) (lf 101167352135830) (lf 101167352135830)) (node (lf 99135754527527676485877768) (lf 102265050841116) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 47832447000599) (lf 120960977617050) (lf 16644874360) (lf 47832447000599)) (node (lf 1368103) (lf 1666395090623021106) (lf 1368103) (lf 1368103)) (node (lf 103916399648923) (lf 3408225) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832771277) (lf 16241680498) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1335435) (lf 1089988771796639890) (lf 12214362166) (lf 1335435)) (node (lf 12550627467) (lf 9298167940976811344028) (lf 12550627467) (lf 12550627467)) (node (lf 15906250925) (lf 136905574121688) (lf 15906250925) (lf 15906250925)) (node (lf 106115557073053) (lf 3391869) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10403045515) (lf 119311441748119) (lf 123157785346106) (lf 10403045515)) (node (lf 1261718) (lf 860261) (lf 1261718) (lf 1261718)) (node (lf 12416622771) (lf 3522833) (lf 12416622771) (lf 12416622771)) (node (lf 614467) (lf 1335320) (lf 614467) (lf 614467))) (node (node (lf 936845489248239752) (lf 136904298930389) (lf 133053792796736) (lf 936845489248239752)) (node (lf 1859747) (lf 16980484269) (lf 1859747) (lf 1859747)) (node (lf 66524816023577) (lf 3408215) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638077641) (lf 15369207836) (lf 15638077641) (lf 15638077641))) (node (node (lf 12282159239) (lf 68725987057755) (lf 12282159239) (lf 12282159239)) (node (lf 11879653543) (lf 134156727763122) (lf 11879653543) (lf 11879653543)) (node (lf 103366643826842) (lf 3539297) (lf 103366643826842) (lf 103366643826842)) (node (lf 1504246261309030414) (lf 12482723886) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 9597689991) (lf 16443416787) (lf 123157516910646) (lf 9597689991)) (node (lf 8043618171440365453450) (lf 1585320401323098144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953460905) (lf 2072701) (lf 12953460905) (lf 12953460905)) (node (lf 532539) (lf 3383707) (lf 532539) (lf 532539))) (node (node (lf 13624369291) (lf 118211594469526) (lf 133053390143546) (lf 13624369291)) (node (lf 18143888220177) (lf 2007269) (lf 18143888220177) (lf 18143888220177)) (node (lf 16443187381) (lf 3162431) (lf 16443187381) (lf 16443187381)) (node (lf 1745097) (lf 12885426200) (lf 1745097) (lf 1745097))) (node (node (lf 14161207443) (lf 1117015867454554312) (lf 16912449614) (lf 14161207443)) (node (lf 1482915) (lf 1941681) (lf 1482915) (lf 1482915)) (node (lf 136902151184567) (lf 3359067) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033081294923) (lf 12214255651) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 48929945346069) (lf 68725718605901) (lf 48929945346069) (lf 48929945346069)) (node (lf 15637815465) (lf 68727597867093) (lf 15637815465) (lf 15637815465)) (node (lf 68723570860061) (lf 3309929) (lf 68723570860061) (lf 68723570860061)) (node (lf 53331750412305) (lf 14362001454) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 11208417415) (lf 16443482325) (lf 12214681654) (lf 11208417415)) (node (lf 85837127663781805736280076) (lf 123709823844560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 133602945179827) (lf 139104597410012) (lf 133602945179827) (lf 133602945179827)) (node (lf 483375) (lf 9664053264) (lf 483375) (lf 483375))) (node (node (lf 43433863553039) (lf 48934106505241) (lf 12885540928) (lf 43433863553039)) (node (lf 53330676293661) (lf 66527500755017) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107957927) (lf 3342661) (lf 101717107957927) (lf 101717107957927)) (node (lf 125358554317000) (lf 16643981336) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 15944596496403) (lf 1558296054712582170) (lf 15369715802) (lf 15944596496403)) (node (lf 1482925) (lf 1990771) (lf 1482925) (lf 1482925)) (node (lf 1116994424628740264) (lf 3490139) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 13691871370) (lf 14362632278) (lf 13691871370) (lf 13691871370))) (node (node (lf 1269787) (lf 123709890978005) (lf 1269787) (lf 1269787)) (node (lf 102266125508770) (lf 9298276040563618513076) (lf 102266125508770) (lf 102266125508770)) (node (lf 106115557187741) (lf 3424627) (lf 106115557187741) (lf 106115557187741)) (node (lf 50033618231379) (lf 1876014) (lf 50033618231379) (lf 50033618231379))))) (node (node (node (node (lf 1204359) (lf 133605092909203) (lf 16912449582) (lf 1204359)) (node (lf 14698127515) (lf 139103322218701) (lf 14698127515) (lf 14698127515)) (node (lf 15906218155) (lf 1693419988130136120) (lf 15906218155) (lf 15906218155)) (node (lf 139100906021021) (lf 3506553) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 109962438189190) (lf 1540279456911474710) (lf 12482887738) (lf 109962438189190)) (node (lf 990895282651824268) (lf 63229100089443) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 133603213598867) (lf 3350935) (lf 133603213598867) (lf 133603213598867)) (node (lf 12953551032) (lf 136349106503696) (lf 12953551032) (lf 12953551032))) (node (node (lf 82209907356971112272592904) (lf 123709622509769) (lf 15369502784) (lf 82209907356971112272592904)) (node (lf 1368227) (lf 1117020815994978472) (lf 1368227) (lf 1368227)) (node (lf 101167352037526) (lf 3457359) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027399367) (lf 105563585773596) (lf 14027399367) (lf 14027399367))) (node (node (lf 12282159251) (lf 120960977551514) (lf 16913309820) (lf 12282159251)) (node (lf 100616656707719) (lf 134706483585203) (lf 100616656707719) (lf 100616656707719)) (node (lf 102816351084699) (lf 3440993) (lf 102816351084699) (lf 102816351084699)) (node (lf 8707854109071898132620) (lf 16644333688) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 1335443) (lf 1089990970819895442) (lf 12214452278) (lf 1335443)) (node (lf 14698111115) (lf 9298167940976811278492) (lf 14698111115) (lf 14698111115)) (node (lf 12684992653) (lf 136905574121656) (lf 12684992653) (lf 12684992653)) (node (lf 139101174472877) (lf 3416479) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11476787339) (lf 118761685926086) (lf 15369453626) (lf 11476787339)) (node (lf 1261710) (lf 1876195) (lf 1261710) (lf 1261710)) (node (lf 12685058227) (lf 3522841) (lf 12685058227) (lf 12685058227)) (node (lf 680003) (lf 376856) (lf 680003) (lf 680003))) (node (node (lf 10134659219) (lf 136904298930377) (lf 136352327729216) (lf 10134659219)) (node (lf 10773348927599370633250) (lf 139104127393965) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 106115288719541) (lf 3424599) (lf 106115288719541) (lf 106115288719541)) (node (lf 14027399305) (lf 136349911810076) (lf 14027399305) (lf 14027399305))) (node (node (lf 14429642887) (lf 53332555816989) (lf 14429642887) (lf 14429642887)) (node (lf 12416524455) (lf 133605831098546) (lf 12416524455) (lf 12416524455)) (node (lf 103366643761306) (lf 3408231) (lf 103366643761306) (lf 103366643761306)) (node (lf 1504245711217672206) (lf 12885426222) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 10134610055) (lf 14832836821) (lf 12214640694) (lf 10134610055)) (node (lf 51129505521691) (lf 1585320401323032608) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953460881) (lf 1711436585662906428) (lf 12953460881) (lf 12953460881)) (node (lf 532535) (lf 9663873040) (lf 532535) (lf 532535))) (node (node (lf 13624500363) (lf 1777753) (lf 136351925076026) (lf 13624500363)) (node (lf 35736342732825) (lf 1612345848116297798) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058197) (lf 3547567) (lf 12685058197) (lf 12685058197)) (node (lf 1876169) (lf 14362001432) (lf 1876169) (lf 1876169))) (node (node (lf 12013756563) (lf 1794139) (lf 123159664394326) (lf 12013756563)) (node (lf 1417385) (lf 1908945) (lf 1417385) (lf 1417385)) (node (lf 136901614297257) (lf 3391835) (lf 136901614297257) (lf 136901614297257)) (node (lf 58829979639883) (lf 12215148598) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 48929945346057) (lf 51133398229021) (lf 48929945346057) (lf 48929945346057)) (node (lf 15637749897) (lf 68727597867061) (lf 15637749897) (lf 15637749897)) (node (lf 68723839311901) (lf 3391851) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206733) (lf 14630469678) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 13355901063) (lf 14832803989) (lf 133053121708086) (lf 13355901063)) (node (lf 846763051944411276) (lf 15101296856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 133603213615283) (lf 139104597409980) (lf 133603213615283) (lf 133603213615283)) (node (lf 450607) (lf 100065222246416) (lf 450607) (lf 450607))) (node (node (lf 9731956875) (lf 66526426882073) (lf 117660629778496) (lf 9731956875)) (node (lf 35736342700049) (lf 66527500754985) (lf 35736342700049) (lf 35736342700049)) (node (lf 101717107957911) (lf 3375433) (lf 101717107957911) (lf 101717107957911)) (node (lf 56630687948871) (lf 10940022812) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 46731190542357) (lf 1558295504352788506) (lf 15369764960) (lf 46731190542357)) (node (lf 1876141) (lf 1666395641519816786) (lf 1876141) (lf 1876141)) (node (lf 1116998273120764072) (lf 3539291) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 14631395466) (lf 14631067738) (lf 14631395466) (lf 14631395466))) (node (node (lf 50031738724379) (lf 123709890977997) (lf 50031738724379) (lf 50031738724379)) (node (lf 94569476931722) (lf 9150688575524852891828) (lf 94569476931722) (lf 94569476931722)) (node (lf 139101174472891) (lf 3506547) (lf 139101174472891) (lf 139101174472891)) (node (lf 63228026216531) (lf 835630) (lf 63228026216531) (lf 63228026216531))))) (node (node (node (node (lf 1335431) (lf 1089990970954121427) (lf 102266795671606) (lf 1335431)) (node (lf 12550627475) (lf 123709890863261) (lf 12550627475) (lf 12550627475)) (node (lf 12685025453) (lf 1693419987324829752) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138589) (lf 3187075) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1138699) (lf 1540279456911376406) (lf 117660227125306) (lf 1138699)) (node (lf 10335993998) (lf 15302680738) (lf 10335993998) (lf 10335993998)) (node (lf 8929043885775664726162) (lf 3449251) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12953551024) (lf 138548129792016) (lf 12953551024) (lf 12953551024))) (node (node (lf 792713258540826760) (lf 136904298930391) (lf 12885737536) (lf 792713258540826760)) (node (lf 1400995) (lf 1630361895557480490) (lf 1400995) (lf 1400995)) (node (lf 100617260679318) (lf 3539279) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564270279) (lf 10469621788) (lf 14564270279) (lf 14564270279))) (node (node (lf 14429642899) (lf 120410617757850) (lf 138555109113976) (lf 14429642899)) (node (lf 92370185240710) (lf 134156727894226) (lf 92370185240710) (lf 92370185240710)) (node (lf 846779546229620890) (lf 3490145) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1504246261309063238) (lf 16912769148) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 89070240874630) (lf 14564368595) (lf 117659958689846) (lf 89070240874630)) (node (lf 14698373275) (lf 9298154428528259072156) (lf 14698373275) (lf 14698373275)) (node (lf 15906349229) (lf 136905573990584) (lf 15906349229) (lf 15906349229)) (node (lf 9298010295745849426076) (lf 3441021) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 13624270987) (lf 118761685926038) (lf 12483084346) (lf 13624270987)) (node (lf 1228942) (lf 1908965) (lf 1228942) (lf 1228942)) (node (lf 16443154611) (lf 3522845) (lf 16443154611) (lf 16443154611)) (node (lf 11953940565911115726914) (lf 12214255640) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10403111059) (lf 1008925627905638600) (lf 138551351017536) (lf 10403111059)) (node (lf 1384611) (lf 1135037413527748780) (lf 1384611) (lf 1384611)) (node (lf 136901614297269) (lf 3473751) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638143177) (lf 376867) (lf 15638143177) (lf 15638143177))) (node (node (lf 14429905047) (lf 68725718605909) (lf 14429905047) (lf 14429905047)) (node (lf 15637749927) (lf 2007157) (lf 15637749927) (lf 15637749927)) (node (lf 102816283967642) (lf 3424615) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712209) (lf 548910) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11208351879) (lf 16443449557) (lf 15369420854) (lf 11208351879)) (node (lf 51129237069837) (lf 1585320401054597152) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466419) (lf 1711436585126035516) (lf 1466419) (lf 1466419)) (node (lf 532527) (lf 85771570872336) (lf 532527) (lf 532527))) (node (node (lf 95118293049483) (lf 66526963769431) (lf 138550948364346) (lf 95118293049483)) (node (lf 53328528777241) (lf 1612345298024710182) (lf 53328528777241) (lf 53328528777241)) (node (lf 16443220149) (lf 3178821) (lf 16443220149) (lf 16443220149)) (node (lf 1745101) (lf 15033171992) (lf 1745101) (lf 1745101))) (node (node (lf 14161240211) (lf 1558296054712647754) (lf 15369683030) (lf 14161240211)) (node (lf 1482921) (lf 1908913) (lf 1482921) (lf 1482921)) (node (lf 136902151184565) (lf 3440987) (lf 136902151184565) (lf 136902151184565)) (node (lf 50033081278475) (lf 12483584058) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 84628054252200188107210772) (lf 68725718605853) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1400875) (lf 139104933028083) (lf 1400875) (lf 1400875)) (node (lf 106115557187765) (lf 3482023) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101206729) (lf 15033172014) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 13356032135) (lf 16443416725) (lf 136351656640566) (lf 13356032135)) (node (lf 990878240020267148) (lf 15101296848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102816619585683) (lf 139104597278908) (lf 102816619585683) (lf 102816619585683)) (node (lf 1432179869768663086) (lf 102264245534736) (lf 1432179869768663086) (lf 1432179869768663086))) (node (node (lf 9731956871) (lf 66526963769369) (lf 119859653066816) (lf 9731956871)) (node (lf 53328528744465) (lf 13282196222757233557544) (lf 53328528744465) (lf 53328528744465)) (node (lf 100617327796375) (lf 3359055) (lf 100617327796375) (lf 100617327796375)) (node (lf 13423403142) (lf 10469359644) (lf 13423403142) (lf 13423403142))) (node (node (lf 116560313360530) (lf 120960977617098) (lf 136354475212896) (lf 116560313360530)) (node (lf 1876149) (lf 1666395641519816754) (lf 1876149) (lf 1876149)) (node (lf 1531963) (lf 3318163) (lf 1531963) (lf 1531963)) (node (lf 7315496973) (lf 15033720928) (lf 7315496973) (lf 7315496973))) (node (node (lf 10537361555) (lf 139103322218715) (lf 10537361555) (lf 10537361555)) (node (lf 1417261) (lf 9298262528114529304756) (lf 1417261) (lf 1417261)) (node (lf 139100906021045) (lf 3375481) (lf 139100906021045) (lf 139100906021045)) (node (lf 50033618214931) (lf 868398) (lf 50033618214931) (lf 50033618214931))))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa2234c3830701 0xd92235c197032a 0xa5c1c0846d8706 0x3b40a1446f860a) (w 0xed611f83b488e3 0x5a21dbc23d076d 0x66c1f644738242 0x65c0c983ea88eb)) (q (w 0x324092800e88ef 0x11ee03780b088f3 0x8c223ec1330601 0xd8a23fc1c50392) (w 0x3a1b1c38b071a 0xda41b3448187b6 0xd161bb83448907 0xd4a1bbc1130351))) (q (q (w 0xf7400744858726 0x121e1f3800e87bb 0x3a1ecc3d9001d 0xf5c00743df87be) (w 0x6bc192833a87af 0xa0c0dd43258662 0x42c0d34331850a 0x3a19dc18d0642)) (q (w 0x23400743e187c2 0xacc18d44898112 0xe0c1a6448b8562 0xd261c98348891b) (w 0xd0a1eac3d5001d 0xd241b0448f891a 0xe2e1c6838a8923 0x382077c0ef01c1)))) (q (q (q (w 0x6ba1edc45707b6 0xacc18e4457866e 0xf9c07044938562 0xbe407743e788ca) (w 0x31418783110566 0x125615982e881df 0x51a24bc08f0161 0xfb224cc0c50192)) (q (w 0x224055449b833a 0xe4c19f408980ca 0x7ac1c9c361067f 0xd561c68354893b) (w 0x128612c849f8696 0x634251c111034d 0xefc0ba8404894b 0x129e1e8800e82eb))) (q (q (w 0x39a24cc499001d 0x4640b440e7818a 0xacc18644a982ee 0x8dc20144ab855e) (w 0xe0c1bd44ad87e6 0x99c0f081da86f7 0x4c40c741e184c6 0xc54193838e895f)) (q (w 0xac416743278702 0x4ac098816a8563 0x5bc08180fc859f 0xe1c191438182d6) (w 0xe3e1c683788647 0xadc1bc838d06d9 0x214056437985c6 0x12ce0c781a28963))))) (q (q (q (q (w 0x35406b84b58226 0x12e60478262896f 0x2c225dc2f10629 0xab415444bd80c2) (w 0xb405642a98196 0x130610b82fc897f 0x82a1bac38d06e9 0x23c0b7438d8426)) (q (w 0x131610d83208987 0xe02263c2ef0609 0x6fa1c0c16f018e 0x8cc11781c7838e) (w 0x132e00b80ae8993 0xdba266c20304cd 0x11c4073436f8706 0x6c00f82328707))) (q (q (w 0x90412281ba88e3 0x93612681ba899f 0xa7a268c0d502b9 0x8f418244d383ea) (w 0x51a26bc2f109ab 0x136e02a84d98706 0x3a26ec0650156 0x4c40d343ab8756)) (q (w 0xe2418b44df8352 0xc8c19b43298652 0x84000c1af0002 0x1e402e805b0046) (w 0xc02010c0b300ee 0xa3a02dc319026e 0x6ea02ec17d02f6 0x84414e407783ee)))) (q (q (q (w 0x33e067800e8647 0x69c0d280f102b5 0x138601e80ac866f 0xa72271c121028d) (w 0x9440f1c2a103c6 0x5ba272c1b1036e 0x5440d244e78242 0x33619280cc89d3)) (q (w 0xc960d481070349 0x13ae14f81c90539 0xb440dd82170635 0x4dc0c842d183ea) (w 0xab415344ed8632 0x13340298070854f 0x6dc14644ef84ce 0x484176428b8516))) (q (q (w 0x74c0eb8000851b 0x97c01981da89e3 0xca41a9403384c6 0x124414b41db84ae) (w 0x7ec000425f844e 0x92c126400183fe 0xca60fa8076849b 0x12c02480130049)) (q (w 0xd4e09082e88027 0x13ce14b839303cd 0xd361a6846d0525 0x29a236c23f0525) (w 0x3ac07340a7807a 0xd461b4835089eb 0x13de10b821b0539 0x122227cc02f0159)))))) (q (q (q (q (q (w 0x7411743d187a2 0xe4418b401d845a 0x8b218bc36706d2 0xc4200ec01d037e) (w 0x6c073436782aa 0xfaa1c8c1410286 0x83c1914489811e 0xbe408d82e88647)) (q (w 0x13f609b816a89f7 0x50a244c1990911 0x18405744ff8612 0x6be19c81ae8a03) (w 0xb9c176812f0601 0xadc07482be8673 0x91c00e40e9856a 0x7a41c98294857f))) (q (q (w 0x127624e829683d3 0x99a1adc36906b5 0x6641f543698122 0x11dc090846a8a07) (w 0x141e02a80aa8a0b 0xa82284c06f08d5 0x143614f850b842a 0x2ba287c1bd03cd)) (q (w 0x144e05585118056 0xa9a28ac153061d 0x32409442a78196 0xbf615982fc8253) (w 0x49a17fc2b305fd 0x31c07d41278192 0x3f606380fc81f7 0x11f217dc2b305f5)))) (q (q (q (w 0xacc180447d8566 0xabe15782c48603 0x16a162c2b30981 0x674244405b8436) (w 0x6ae0d584f08913 0x214cc29905a1 0xccc0cf4001835a 0x6b619e81c2833f)) (q (w 0xcb20e1c3350655 0xcd419742d1866a 0x67e1c3819e8657 0x3a0d7c35f035d) (w 0x34c00740c5818a 0x32e065800e81a7 0x3a063c0c7001d 0x34400740c98192))) (q (q (w 0xcb61f1800e81a3 0x3a197c3bd001d 0xe64007433387ca 0x1e00380e0801f) (w 0x382005c00b01c1 0xacc02d400d801a 0x3860fb829880b7 0xfc414cc1d50a1d)) (q (w 0xa9c27b82e6866b 0xfec0dd83238646 0xd7e1aa8340867b 0xfa219ac1ef0669) (w 0xe1e0cc83ed02a6 0xe660cc806f07d1 0xba21dec2a705cd 0x58c19b43e380b2))))) (q (q (q (q (w 0xa1c049811d0242 0x2ac1f681f5053e 0x8ac17485050a26 0xa9c1f1820903c6) (w 0x5c0a3411d836e 0xcf408e83bc87cb 0x2c00380c8823b 0xb9c1f18208877b)) (q (w 0x78c08e824707c7 0x47619e81b7054e 0x134a260c1e30679 0xa9c1fd8339050a) (w 0x332278c33d036e 0x1c2066c2bb057a 0x58c05680ab002a 0x6940c78121024a))) (q (q (w 0xc241f68287064a 0x78c28284d3048e 0xa9c17682f705f2 0x49608e84f1067a) (w 0x50c0a0806b09e9 0x6641f683e90352 0x3f215ec3eb08ee 0x5a406d82f98062)) (q (w 0xcc402d830102d6 0x16c23e82bc80b7 0x16e14f83fb0662 0xc9600480570701) (w 0x91c1848209057a 0x6dc0fa84c100b6 0x47409282e5067a 0xcf413e84d280b7)))) (q (q (q (w 0x123c0f6405b80b6 0xba410982ec823b 0x7d624f825c824b 0x2040568029013d) (w 0x1c0c581a6848f 0x13409a805e857b 0x136055809f0142 0x5bc0bc802d01f9)) (q (w 0x129a04fc0ad02d6 0x4d6005800d000e 0x50a175c1f905d5 0xd0a091c12300ca) (w 0xcd416ec2dd06f6 0xfcc0fe83ff054a 0xff402d8401003a 0xcf61af82568613))) (q (q (w 0xbc410882150611 0xa0c202805b0802 0x6ec13d83f50806 0x142c0dd430987f6) (w 0x127c112435f87f6 0xc241af438184b2 0x5a404381268613 0xd6c1b8435f82da)) (q (w 0x7540de82b504ae 0x7f41ff83f1054a 0xad415f83f2856b 0x16c200830b0572) (w 0x9ec1fa821104d2 0x6ec10d821507fa 0x4d210ac30907f6 0xad61fd815702b2))))))) (q (q (q (q (q (q (w 0x7b215cc39907d5 0x11dc1c342bf868a 0x194253430987d6 0x85414e430b80d6) (w 0xc9e193830486b7 0xcd415282f105b9 0x3841ff83fd080a 0xfcc0fe83fb053e)) (q (w 0x90410a805b0802 0x100c1ad83fb0376 0x90601f80ae81c3 0xfd41ad820f0065) (w 0x8541fd81bb01c2 0x1ec03080aa8067 0x4440bc81a681c3 0xcc125835a842b))) (q (q (w 0xd5a019c3fb0376 0xb4401042dd86f6 0x4d61fd81348043 0x2a603d80390151) (w 0x8c411680530419 0xcd608a81a6845b 0xeb21adc1d507fd 0x4540d44387816e)) (q (w 0xc541b182928733 0xe1e1c383be86c7 0x13060b7818301f9 0x88a14fc329053d) (w 0x16419244d3837a 0x13c60908140864b 0x4a227ac0390159 0x13de0a381450256)))) (q (q (q (w 0x90e12482430375 0xca124c11f028d 0x134a019c1b3036e 0x13fc17441b783fa) (w 0x13fe087831e89a7 0xc72285c12102d5 0x5e40d1450f8596 0x146609083908a2f)) (q (w 0x9620e2c1c50541 0x62409a40e181c2 0x54c0d2451b831a 0x147e11b82968a3b) (w 0xdf2290c20f0419 0x7f4112452386a2 0x14960fe8222844b 0x8a2293c0650155))) (q (q (w 0x692294c257093e 0x4cc18e452b8a36 0x9e418b82928a5b 0x14be10b82fe862f) (w 0x1940944531861a 0xd8a299c141028a 0x2e41b1453584f2 0xbc4193436384f2)) (q (w 0x14e611c83f28a6f 0x105c006800b07a9 0x83c173453b800e 0x83c104453d842e) (w 0x14940fe84a08a7f 0x150604180ac8a4b 0x1082279c1f309e5 0x4740db4543863e))))) (q (q (q (q (w 0x7d40db411d837a 0x127c11141f583fa 0x9dc2a1449f84ba 0x21c1ea454384d2) (w 0x105c29d45458116 0x61e0c381a48a77 0x12c07a81d10025 0x41c08583208027)) (q (w 0xb4c296853a8097 0x5f40d381a50226 0x22c07e452d842a 0x14ec095809f02d2) (w 0x8540d381a50226 0x11a426382e88a8f 0x96c29b8357083a 0x23c20881d504ee))) (q (q (w 0x106c206809f00f6 0x5c42968421054e 0x6a40a4817b0782 0x151c0bb853b0226) (w 0xb2401044c7842a 0x7e412b81db06ba 0x9dc19382ef05ce 0xe74277841103aa)) (q (w 0x11e4013803d005e 0x1840288015024e 0x131c0b180ad0156 0x44c0d48149075e) (w 0x5ec0bb83c10a76 0xa9c210854702e2 0x854296840d0836 0x101c20a83d30816)))) (q (q (q (w 0x107c0cb819b0812 0x5dc29d402187d2 0x24038402782f2 0x41c096819080e3) (w 0x76e29082308323 0x4a2164c0510191 0xc9e0a38145029a 0x50a033c0670155)) (q (w 0x39c06b80ed0252 0x12ac231440b89ee 0x8bc00c81c688f3 0x5c27b41c78466) (w 0x194240440b8816 0xc038448180d6 0x1306260816a80e3 0xda4105821104c9))) (q (q (w 0x120624080b086d3 0x5140a0806b0591 0x35407584b2898f 0x50403580e701ae) (w 0x141c0a144b38286 0xb3419044f780ca 0x102624d8408859b 0x20c055446b88d6)) (q (w 0x141e13c82928937 0x1002296c08f02d9 0xcb22a3c3e9051a 0xcb6230800b000e) (w 0x10b4005800707ad 0x140e0ce85028a93 0x4d21bec48306f9 0x9e0138179033a)))))) (q (q (q (q (q (w 0x5b22a5c00d0a91 0x86c17e454d8116 0xf62190c321063a 0x1114003800b001a) (w 0xba4092847c888b 0x21c04583d88a9f 0x7cc0ea81e88aa3 0x11d623a842283d3)) (q (w 0x154e22381bd0879 0x5a22aac13102d1 0x60c1af4557824e 0xbf626282fc8ab3) (w 0x51a18dc4ff0635 0x4ac2aa405580aa 0xbee17e82fa898b 0xbf603784db0931))) (q (q (w 0xbf223ac47708e9 0x127217ec06f0a22 0xbf4055447783e6 0x54423a42fd80de) (w 0x94c0da82bc893b 0x66c0c58548857b 0xaf4122805b034e 0xa1c05242bd800a)) (q (w 0x10b42a484cf0212 0x296122805b0336 0x94c0da8111000d 0x17c15e81a1014a) (w 0x8c410182010126 0x2bc0558019038e 0x5340028003064e 0x1bc17e849d08ea)))) (q (q (q (w 0x29617e806f0996 0x296052815308e9 0x4262a481990a75 0x103420981e90739) (w 0x66421641b58836 0xfa2100c00d0a76 0x66405282458336 0xa1e281840684a7)) (q (w 0x19a052c0a504a6 0x9e40da4067810e 0xf0420884210826 0x94e15f8358836b) (w 0x1a15ec06f0931 0x7a215fc15702b2 0x65c09a42fd84d6 0x132c24c4327888a))) (q (q (w 0x4ec0b7808b010e 0x4ee235806f014a 0x76e00c81db038d 0xfa6045808f0932) (w 0x4ec12484e30156 0x2bc052846b00de 0x126209dc46b00de 0x51a20dc02d0032)) (q (w 0x22c0b2849908e2 0x1bc119841b08f6 0x4ec192841b80ce 0x2aa192c0a508d6) (w 0x1116235842180de 0x11c60ae80db01f9 0x83423882a709a5 0x3b400f8231041e))))) (q (q (q (q (w 0x23c0b28499028e 0x106c19284450116 0x294235806f0276 0x14ec0ce82b48277) (w 0x5960ac815702a6 0xe74206803b0369 0x8540b241b5833a 0x7b2192c13b014a)) (q (w 0x674208433d867a 0x7a41f8441b87ea 0xf520f4c39b07fe 0x104a1eac4a7033a) (w 0x153a209c3f7033a 0xc72222c121054e 0x138c0ad813305a6 0x8cc118820f041a))) (q (q (w 0x2ac00c8017011e 0x3c4033806d015e 0xaf615e83d485a7 0x22c056802d02d9) (w 0x11c608080fc87ab 0x69c1ea82d30579 0x19c192813b02fa 0x111429042d3814a)) (q (w 0x131419b82330462 0xb4c03383250276 0x2ac04780af0032 0x69a19bc0a500da) (w 0xc09d833708e2 0x83415382e8866f 0x8cc118820f08fa 0x64047833702c6)))) (q (q (q (w 0xc9403680af0156 0x6616980a500ce 0x1b614e81e3051d 0x1b20b1c1e90825) (w 0x9dc05981630066 0xeb41cd83bf080a 0x84400e41638836 0x6d414e806d0366)) (q (w 0xe741d783c10166 0xf401c8163033a 0xbc27783d502f6 0x22c055806f015a) (w 0xce2059c067057a 0x2cc11582a70a7a 0x5bc0ad812701b2 0xb4c192813b059e))) (q (q (w 0x2ac03780ad005a 0x19c00c82bd0116 0x6741f94019814a 0x1c407e40a5881e) (w 0x6406d812b02d2 0x9dc11a83808167 0x1ec04183bf00da 0x1b6019840504aa)) (q (w 0x69c07882150269 0x4ae059812788d6 0x14ea09dc2f70639 0x6740d380f1042a) (w 0x2ce23580b30256 0x6b2095c34d0449 0x8c15d81eb067e 0x94c12d402383e2)))))))) (q (q (q (q (q (q (q (w 0x4250822282b7 0x8c0ad81d703a6 0x4cc20f8543047a 0x6f40888007057e) (w 0x10541e98417075e 0x155a000c0f10022 0x8e15f81570202 0x29423580010831)) (q (w 0xf042a2807b0032 0xe7404784110106 0x2bc01c803f081a 0x151423580b3034e) (w 0x107c11e80208003 0x40bc82bf0043 0x64052846b0a8a 0x82000c417075e))) (q (q (w 0x2ac059817902ca 0x2941d7846b0002 0x6ac1f840018032 0x1e4113825b0382) (w 0xd841688349090a 0xa4c0ff81fb06d6 0x52411c83870702 0xeb403183cf07f2)) (q (w 0x20c03d8019014a 0x129c00884890836 0x21c000819d0116 0x36c07e84c48023) (w 0x6c4275805d024e 0x11ac244808b00b6 0x86000819d0066 0x8f40d380230805)))) (q (q (q (w 0x7f4036838102fa 0x18c1fd80210802 0x1ec00c80a5075a 0x21c0ce808b094e) (w 0x11ac00084890836 0xb12008c0110826 0xa7401082b50266 0x104c0be833b063e)) (q (w 0x9a413b826d080a 0x20c20d83bf0022 0x40ce846b0912 0x54164809e8003) (w 0x11ac05580ad00e2 0x9a000c0010032 0x6a4089846b02ee 0x11ac0d2846b0002))) (q (q (w 0x3240b740018002 0x8617782ea8023 0x79a011c1590351 0xb62013c223091e) (w 0xabc16c403f8582 0x176121853e80b7 0x502036c1530a2d 0x7f4294407182a6)) (q (w 0x27e25683f680f3 0x2ce21a823d0761 0xc42078c1990489 0x314263412782a6) (w 0x56e11b83b68267 0x56c1dd823908bd 0x58e1da845482b7 0x15603280550a4d))))) (q (q (q (q (w 0x4bc17280590251 0x56c0b1845880b3 0x8bc02c814282b7 0x9f40ec826082c7) (w 0xfcc037847e82cb 0x72c0938403047a 0xcc0f182a10376 0x58a0ccc3fb046a)) (q (w 0xfcc184851500de 0xfdc11f82390806 0x3c423a83ad0332 0x58e0cd815f046a) (w 0x7f4112852305c5 0x6ae0de825e8333 0x4220d6c00d0779 0x11ec24041098402))) (q (q (w 0x33615580cc836b 0x6f40f9803b03d5 0x74e216854a8383 0x75e092830105d1) (w 0xfda0ecc0390979 0x73c1cd82a103e6 0x43c16c805b0026 0x54c09a83f1021a)) (q (w 0x6a40d384df02a2 0x4e0f780f10336 0xe6c1fb81f307e1 0x114c0f983a680b7) (w 0xe5c0f983c683c7 0x58c0b9831683cf 0x57c009847482e7 0x7a60af84748027)))) (q (q (q (w 0x7c60a8814d0269 0xc1c0ef80cd07f9 0xbd419584690136 0xd940b9827905e6) (w 0xa5c202846f06d6 0xe1c28d840301fe 0x5440a981f102e2 0x58c0d481a70292)) (q (w 0xf3c0f4801301e2 0x1ec0cd83bf07de 0x7c204dc19b07ee 0x3360d481a70316) (w 0x146c272828f053d 0x1ac0a8815307a2 0x2bc0d481a70572 0xfec066809b0066))) (q (q (w 0x3c40cd815f015a 0x14073409b83d2 0x4b40a140cd8252 0x4a60d481e881ff) (w 0x241fa83d103c1 0x100420581b7000a 0xbbc0fc806105ce 0x12341828223044e)) (q (w 0x6f40f5834308d2 0x640a983f30806 0xff41f881290292 0x57c04d8039054e) (w 0x4c07881630336 0x6fc118401383d2 0x4a600a81448137 0x31a03fc07f0a4d)))))) (q (q (q (q (q (w 0x7c40d2416380ca 0x69409684b282e7 0x44c09a81870a56 0x3c4009811103e2) (w 0x66c0af819307da 0x3c616b830c8027 0x1c005800d0665 0x75412e415f88c6)) (q (w 0x66e0ea82c68327 0x920dfc0190285 0x44403641d183a2 0x77e027816a80db) (w 0x36c25482f902d5 0xbec28741e182ee 0x3ac27841e98596 0xbc423241eb8a32))) (q (q (w 0xcb20f8c46308c2 0x34199848705e2 0x7c60f880070016 0x1c005800d0195) (w 0x4640d640cb855a 0x7fe00680c483f7 0xb9a100c21305fd 0x13c0b742118406)) (q (w 0x13c400d8142809f 0x7ec0a142138242 0x89200dc01b01ca 0x5c0944225847a) (w 0x72c0e48310802f 0x48408c82fe8253 0x72e1a482248393 0x8612c80210629)))) (q (q (q (w 0xb0c093c531024d 0xc342978310845f 0x5fe0bf816a8463 0x133211fc4fd06a5) (w 0x99a121c031006a 0x1da122c08d09f2 0xeaa03bc27d04f6 0x1c1dc800b001a)) (q (w 0x1c06342538772 0x32c0eb425b801a 0xfaa12ec15302a2 0x4c0e9425f8026) (w 0x63413ec17d04cf 0x8a147c1a50312 0x5a2011c28f0226 0x67429d428f82fa))) (q (q (w 0x8c0ab815902a6 0x8c0ac8157026a 0x1c1ef4023894a 0x3a0abc00b001a) (w 0x34003832f0172 0x2dc1ca400f8016 0x11740ab40b98172 0x5660c481a482af)) (q (w 0x134214bc00d0659 0xdf416f42ab81b6 0xabe04084e0855b 0x82617681250411) (w 0x861c583550041 0x109a15ac2f7063d 0xa9417142b98026 0xaf6126829c8577))))) (q (q (q (q (w 0x5b215fc1530721 0x7cc22841918322 0xa561498295046e 0xa5414982370749) (w 0xf340f3851e852b 0x119c0f1851e83cf 0x78e14a81e704f2 0xeb20f3c21b0391)) (q (w 0x96a10dc3b3032e 0x118414b425b8016 0x11040cb83f6852b 0x129c0cb83d8852f) (w 0x10040db83fc858f 0xe420dbc3f507e2 0x7ec0bf42c983f6 0x6f415b417f8016))) (q (q (w 0x1c006832e85a3 0xa941bc42d38016 0x44c0d642d7837a 0xe7a16fc17d0926) (w 0x68a172c42f0382 0x1c1ee42e78222 0xba622d800d0016 0x124c0fd825b051d)) (q (w 0xea405f839683f7 0x2dc16940b98172 0x13c4093428f84a6 0x54406b80eb01e6) (w 0xbae0a8837681d7 0xf2a176c08302d9 0xa3e1478253016e 0x274050821d00bd)))) (q (q (q (w 0xe4427d81ac80bf 0x11e40d6409d854e 0x87622285188143 0x514119801f0991) (w 0x6cc10b801c803f 0xc0ee401d88fa 0xa2c0a281e501ce 0x43c115805d05aa)) (q (w 0x1454186818b021a 0xe4408880590346 0x8140a984ab013a 0x5340d6825c80b3) (w 0x2760a6825c80bb 0x4840a181530889 0x12ac03682c883bb 0x4640f041e582a6))) (q (q (w 0x54406b822e83c3 0x6360c682e6840b 0x7fe005800703fd 0x14ca10bc20503c9) (w 0xb4a066c391019a 0x44c133422b8796 0x6940d4818b045f 0x80c02c4233830e)) (q (w 0x6d202cc06f003e 0x39c00180170126 0x1bc00f81450406 0x12d2091c1230442) (w 0x8e423b41b581aa 0x1094213803b037a 0x4c217829100b2 0x46c0da8013073e))))))) (q (q (q (q (q (q (w 0x109a02cc2330966 0x48c212833f05ca 0x16421a846d06c2 0xec421b83c304f2) (w 0x12cc08d81b50026 0x33202cc2330172 0x48e0c381a90226 0x4b40d1812f01e1)) (q (w 0x48c25984b7019a 0xbc4156846c81e3 0x10cc21a82a504f2 0x10dc218842f0786) (w 0x45c07880130762 0x16409180b90966 0x109c172842480b3 0x48e035824081e3))) (q (q (w 0xf5a02cc39900b1 0x68e03f812f8026 0xa402f818b0139 0x20405580ad027a) (w 0xbf204ec07f029a 0x10a42128431017e 0x4c1d88437073e 0x2bc01c80ab010a)) (q (w 0x16404e81a300d6 0x844101801c810b 0xe4c0f1401d854e 0x2e4009842701e2) (w 0x140738054813b 0x2bc015809280ab 0x274037801d0156 0x54402a808502a6)))) (q (q (q (w 0x34402e401d80b2 0x9202ec3e102a2 0x960238049039a 0x153c02e813d0a25) (w 0x1540918153054e 0x7600e805902a2 0x99c024c18b0945 0x27402c8151029a)) (q (w 0x2ba02ec05902a6 0x1bc02a80858816 0x7402c815100ba 0x1fc157812e803b) (w 0x154097405d8246 0x12bc0868025007a 0x54419a811500ba 0x7600e812300b2))) (q (q (w 0x6c409482b105b1 0x7ac16180ef049e 0x54c0f2806d00e2 0x7740eb812500de) (w 0x9609081e1054e 0x6fa02ac0f503a1 0x4c0cf405980de 0x14602881de80bb)) (q (w 0xafa036c119047d 0x8c10240938586 0x2e609880fe813b 0x49a068c0db03d1) (w 0xbc1b440ef82a6 0xe8c007853481e3 0x8ac1ed823706c6 0x4541f3815f03e2))))) (q (q (q (q (w 0x5c40bd81770226 0x3e10a81a50352 0x3d6115828f0a0d 0x4f401480c702cd) (w 0x2b4055805f002a 0x3d4041817b00fe 0x56c18283850906 0x5341f3815f03e2)) (q (w 0x85c007814902a2 0x7410a8291004a 0x2ac1f480ae801f 0x94007806f00ce) (w 0x58a007c01d0522 0x54078801100d6 0x23c05680ab0a4e 0x7609e80aa8023))) (q (q (w 0x42c07e82df02d1 0x14740be81e10642 0x3c0be83d5034e 0x6a40c4822e804b) (w 0x99a033c1a5031a 0x19c0a8814d094a 0x96012800f00cf 0x11cc0d383d508e1)) (q (w 0x5340ac407f82fa 0x3fe175826681eb 0x3c012807f00cd 0x13dc00b8498801f) (w 0x1bc05580af0056 0xae00480f0804b 0x55a033c27f07c5 0x1fe175821503c2)))) (q (q (q (w 0x3c03f80130855 0x3c6152819880ff 0x48e150850d04a1 0xe241d881cb0851) (w 0x10da093c4bb0026 0x2cc21341298026 0xf0a059c0130a6e 0x10d2097c42904ee)) (q (w 0x9dc11541518026 0x2ac03d808304b2 0xd24242822500c2 0xf6c26a81fd06fe) (w 0x94c0f8815f05d2 0x5240a6829507ce 0x1214070822482b3 0x7f425d83890692))) (q (q (w 0x57c17483db04ee 0x8ac14a83e704a6 0x6940b8817b02ee 0xbac10a801102b2) (w 0x534088826681c3 0xbac0acc1a5034e 0x41c07f415b81c2 0x4c09740ff8352)) (q (w 0x4a40308127025f 0x2e60a881710172 0x49e0358017015d 0x3fc0c380b90571) (w 0x10ca05cc0e102b6 0x38405c80ff8026 0x4a409780b28173 0x5c4133804902a2)))))) (q (q (q (q (q (w 0xbac0a4814d01fe 0x12605c815b01c2 0x94410c82470081 0x12c4140829d09d6) (w 0x82c12280d28083 0x83c13040b38a1a 0x9ec056829d005e 0x2e61eb8329011a)) (q (w 0x234056802f04c1 0xa74128820f01a6 0x37c05981f700ee 0x41c08a8041031e) (w 0x2240d281a9024e 0xb640e781228083 0x1ac04240778542 0x1dc00980b8810b))) (q (q (w 0x4440d3810f010a 0x1040a6826701ba 0xbac07080490112 0x314038404180fe) (w 0x284003800b001a 0x12ac181817701d6 0x3ba005c10702a6 0xc32024c0d701e6)) (q (w 0x54c09681370126 0x2c02480cd00e3 0x1040a9851d0352 0x12940fd82668083) (w 0xbac13e80f505d6 0x10602080f5094a 0x104274821d02b1 0x74c08d83908093)))) (q (q (q (w 0x87402481a9020e 0xca203fc04105d6 0x74c08780770646 0x10b403f814d0342) (w 0x874024800f0856 0x126009804105d6 0xacc0dc80670915 0x82413f829e80cf)) (q (w 0x19c0d6800d024a 0x129417582a702ae 0x104007804901ea 0x3e08f80c8801b) (w 0x97c0bb81790269 0x97a020c2eb02e6 0x360068041042a 0x34012c0190049))) (q (q (w 0x10605f83a0801b 0x75a024c0c10755 0x19e09082a700da 0x1b6090838309c5) (w 0x1a608f806909b1 0x1de08f83830491 0xd4c104831904c9 0x5ac0b782a7006a)) (q (w 0x5b40c1817e80ff 0x226136812a810b 0x29a03fc12100fd 0x3e40bf408d8aa2) (w 0x2403f4085810a 0x5ac08f80c680ff 0x13841ca409382da 0xeca053c0c30182))))) (q (q (q (q (w 0x10605384e10082 0x2041e280b70765 0x2ec04083a8814f 0x34c0ae40818182) (w 0xf62059c133019e 0x20405340498092 0x10fc0c9843a8103 0x1fc03340a78892)) (q (w 0x10ec0e081b6816f 0x23419f83490742 0x224149806106c2 0x10fc225844704da) (w 0x7cc0ea80268113 0x10f40fe843b0aa6 0xf1422482af0742 0x10fc21e82370112))) (q (q (w 0x12440db40898896 0xa4404f83f30526 0x65c1df408d832e 0x65c1fa40b984da) (w 0x2dc04680b90177 0x6f40ea84f2811b 0xffc1f983f10736 0xa440cb83fd013e)) (q (w 0x28e10f80a2813f 0x22404682af013d 0x22405d800d016e 0x26a044c0b7001a) (w 0x23610681b3041e 0x11ec037806d038e 0x1da044c0890012 0x26e00682c700ca)))) (q (q (q (w 0x26a04fc1fd0575 0x23426440898112 0x340448474811b 0xd400483688113) (w 0x42049c52d0126 0x3423a80890842 0x19c00684748023 0x90c03f40678022)) (q (w 0x11d409084e70982 0x34044801100ce 0x2ca033c08b0023 0x440068067010e) (w 0x122008c00d08ea 0x4400685270082 0x20426e80b28083 0x460088041001a))) (q (q (w 0x112421d82a50335 0x76a020c44b087e 0x2441b44049800a 0x2f41cb40678012) (w 0xb0c1b3407f816a 0x75401d81ec8103 0xee21d84490742 0xa1a044c0bb087d)) (q (w 0x84a04dc0010026 0xc423940b38556 0x5402440318a16 0xf601e8046802b) (w 0x1002005c17d0015 0x1002023c41d033a 0x7b2024c44b032e 0x7541a7834509ea))))))))) (q (q (q (q (q (q (q (w 0xd2c1aa80a700f6 0x2de12a81bd0452 0x115c1a2803b00b9 0x127c031823b06b2) (w 0x2c403d83b3014e 0x18412a84390886 0xecc03a80448077 0x25c11a829b03de)) (q (w 0x12340538223012a 0xd041a181c306aa 0xec01c81ed068e 0x10c134827504e2) (w 0x126c1e2403b84aa 0x18400984230076 0x3dc15a80408077 0xd040b6844d06ea))) (q (q (w 0xa640c28083046e 0x7cc22783c5004e 0xec220826b04da 0x9540ea80130846) (w 0x9e13480b7037a 0xe8405582410aa1 0x1840098423004e 0x140405b4027816e)) (q (w 0x754013833d0072 0xf9426c4027837a 0x10608f804e8077 0x11aa021c1fd004d) (w 0x19c21f404580ca 0x1ac1ec82210086 0x108c2048449008a 0x10ec223844b0026)))) (q (q (q (w 0x139c02283d9005e 0x108c204806b0aa2 0x1ac2a880ad0026 0x12fc00984230812) (w 0x1024035855107b2 0xbe0098423008a 0x4c211808f0156 0xbc0574043887e)) (q (w 0x10ec0138448808b 0x9e02181fd088e 0x108c23581210075 0x112c01780450026) (w 0x940004027804e 0x4c2118027087a 0x3f401a8066804f 0x47405481f4805f))) (q (q (w 0xb8416e8258806b 0x3ea01dc11700f6 0x22c042402f805e 0x1160fe82288087) (w 0xb32010c2770041 0x54c006404f8306 0x4203405d8352 0x75401a40638026)) (q (w 0x19e0c282ec806b 0xc3a03ac09d03c9 0x216100820b041e 0x13a022c1bd0089) (w 0x1ac007404f850a 0x79c05181c8801f 0x60401b805e812b 0x6b4007808b023e))))) (q (q (q (q (w 0x12ac09082310586 0x6aa02fc119027a 0xfcc1fe83f100b6 0x9c14b807f032e) (w 0x41c01ec03d0436 0x154030824b0a9a 0x3e4037800300ea 0x8c416181ad001e)) (q (w 0x48409e81190956 0xfd202dc05f046a 0xfcc1ff83fd01e2 0x65c013405f8802) (w 0x59402fc05f00ff 0x25e11a81bb049e 0x25c02d810d02d9 0x2140458061022e))) (q (q (w 0x1bc03a82c1023e 0xb0c0d6800f01f2 0x4f408c84ab0462 0xa4056405b8242) (w 0xa5c03f8538810b 0x22c0c840978436 0x6b400780f900ea 0x46425582310586)) (q (w 0xf204ec13d0242 0x184042809d012e 0x1bc00180550116 0x464118800f00ea) (w 0x25201ec13d0242 0xa6a01bc181006e 0x79c01b803d05aa 0xb0c0d6805b061e)))) (q (q (q (w 0x12ac08c81210462 0xde007808b027a 0x19c27684b900bd 0x8c037806102da) (w 0x24c02f403d846a 0x8d41c6803d02c2 0x3541618081061a 0x22c01b80430046)) (q (w 0x48408b84ab00de 0xc09e8061023e 0xb3c12d400f801e 0x41f5402381da) (w 0xde0098139033a 0x14740d4800b0849 0x1fc00681530026 0x2e01b83f100c6))) (q (q (w 0x142007c00f0289 0x125201bc0410206 0x139c08180230196 0x8e09880ed0242) (w 0x24020803701f9 0x51c011850a8013 0x1b2011c1210286 0x1562004c0050012)) (q (w 0x3c0a0403781b6 0xf60728155001f 0x1a2020c54704bd 0xcf40054043800a) (w 0x16002807680a3 0xaa008c3030021 0x7fc0a0402b8122 0x54c18184790142)))))) (q (q (q (q (q (w 0x1c428e4055801a 0x34088811300aa 0x374126400d80ba 0x1f40b6843080ab) (w 0x1fc020405b80f6 0x10409c835e8083 0x3401b404181b6 0xaa400984330082)) (q (w 0x41c085813b0202 0x12c13f80888083 0x5a423a405d801a 0x17e00682e1022e) (w 0x96412b81d500b5 0xd5c1bd805e80b7 0x1740fe800b00b6 0xc7417782690202))) (q (q (w 0x16e083810b0096 0x5b40b481fd0075 0x40402d83c30792 0xbbc13f828904d2) (w 0x41c085804b063a 0x4ec08080368077 0xec14381070216 0xa0c10380410026)) (q (w 0x9fc083810b0276 0x1fc1f940138096 0x4e00980a5001a 0x4c11681c50661) (w 0x41c08580dd0276 0x4e025827f0506 0xde02780dd0579 0x36c01b82c50539)))) (q (q (q (w 0xca401f40378636 0x15400982830662 0x37401b80d10596 0x2ca009c183009e) (w 0x2408280c70276 0x60c00984730062 0x340004009801a 0x15c02980228003)) (q (w 0x4e090828d0412 0x11d4200812100b2 0x126c23a402380fe 0x134014830a8063) (w 0x20c01985410156 0xa603f847507ee 0xce02881d90a51 0xd0c1b9836f01d1))) (q (q (w 0x8ec11e81ed035e 0xa9405880350072 0x7f4019826f04e6 0xd600581d5037a) (w 0x8a201bc1bd00f1 0xcac246809900e6 0x149412c835d06ae 0x7c1f9403983fa)) (q (w 0xffa00fc1f903fa 0x2341f9803b85ae 0x1400b811701c6 0x2c400f8143028a) (w 0xff4235800b04aa 0x7e16d847500fe 0x6f40fe835b0065 0xff4005850907e6))))) (q (q (q (q (w 0x1fc1df8277004e 0xfcc01a83fe8067 0xff4019801f0032 0x1fc1d683ef07f2) (w 0x11ac1538022803f 0x7e12a801f0067 0x38c1f9836d05a1 0x138c15180590042)) (q (w 0x95420080230a0a 0x5d41df83fd0016 0x22c185807b004e 0x11ac1898475003e) (w 0x6f401c402180fe 0x941f940238016 0x7c03d80210046 0x5d413b83ad016a))) (q (q (w 0x11ac0138313077e 0x11ea00fc07f07fa 0x1bc021808d002a 0x11d403f846b07e6) (w 0xa200ac03305b6 0x7c235826904d6 0x1841ad80368043 0x54005807f07fa)) (q (w 0x11d400f80830066 0x7c018802104aa 0x7e006809a802b 0x340234015802a) (w 0x9fc13140218092 0xa610980208047 0x82015c2db0055 0xb6c017403189ce)))) (q (q (q (w 0x4e0098020805f 0xfd2010c195004d 0x42200ac405002a 0x36406f80210002) (w 0xc9a000c41701ba 0x8606e80df01b2 0x6010800d0001 0x400d4007800e)) (q (w 0x606d814f001e 0x11d2003c03d000d 0xac24b400d803e 0x7f401d401b801a) (w 0xfcc00d802187ea 0x2c03f83fd004a 0xc26c8117003e 0xfd401784c28037))) (q (q (w 0xadc1b88351008a 0x18409f83ff054a 0xc07380d50036 0x941f981bd001a) (w 0x2c00f807f07fa 0x125c006400381c6 0x50c00b81170042 0x38c001830b058e)) (q (w 0xff401283f30016 0xa5a001c01f00fe 0xfd40fc80230022 0xffc152809f05c6) (w 0xe3c1bf84d7080a 0x8f4113834b0692 0x22c08b821b0296 0x504201806100d6))))))) (q (q (q (w 0xc0078145098e 0xfcc0de800d004e 0x7c03f83fd004a 0x12fc01840038016) (w 0x1fc01484a70116 0xe001800d003e 0x3400180650009 0x6415380128007)) (q (w 0x1a002c00d0006 0x8f400484030002 0x64006807f012e 0x600f80030436) (w 0x14000835b03e9 0x2c163801507ea 0x23c045807b00fe 0x600f800d010e))) (q (w 0x400f807f07f9 0x7c00c807f07e6 0x1605680018006 0xb418580010155) (w 0x1600f807f000a 0x4002801d02dd 0x4d8003001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h120 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2093,(R Z4031 u87 87),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z646 79),Z2359,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u82 Z1103 82),Z3017,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1534,Z3860,Z1534,Z1534⟩⟩,⟨⟨Z146,Z2170,Z4049,Z146⟩,⟨(R Z721 u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1274,(R (R Z3227 u125 125) u128 128),Z1274,Z1274⟩,⟨Z1643,Z3903,Z1643,Z1643⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z2250,Z4070,(R (R Z349 u87 87) u103 103)⟩,⟨Z796,(R u120 Z2690 120),Z796,Z796⟩,⟨(R (R Z1389 u95 95) u123 123),Z3682,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1803 34),Z3944,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z512,(R Z2324 u111 111),Z4148,Z512⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2935 u59 59) u61 61),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1478,Z3758,Z1478,Z1478⟩,⟨(R u98 Z1936 98),Z4004,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2112 u97 97),Z4035,(R u65 Z28 65)⟩,⟨(R u79 Z657 79),Z2371,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u82 Z1114 82),Z3113,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1539,Z3873,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2196 u47 47) u59 59),Z4055,(R u65 Z221 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2538 u97 97) u115 115),(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1286,Z3341,Z1286,Z1286⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3918 u76 76),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z403 u80 80),Z2257,(R Z4074 u117 117),(R Z403 u80 80)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2761,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1394,Z3716,Z1394,Z1394⟩,⟨(R u98 Z1836 98),Z3951,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z554,Z2329,Z554,Z554⟩,⟨(R u18 Z974 18),(R (R Z2960 u123 123) u125 125),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3763,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4017 u87 87),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z2148 98),Z4040,Z88⟩,⟨Z664,Z2435,Z664,Z664⟩,⟨(R u120 Z1223 120),(R (R Z3122 u123 123) u128 128),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1552,Z3878,Z1552,Z1552⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2221 u111 111) u123 123),(R Z4060 u117 117),(R u65 Z237 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R u82 Z2586 82) 98),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1325 82),Z3496,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1735 98),(R Z3924 u76 76),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2273 u76 76),(R Z4112 u103 103),(R u65 Z446 65)⟩,⟨(R u82 Z902 82),(R u120 (R u119 Z2888 119) 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1425,Z3722,Z1425,Z1425⟩,⟨(R u98 Z1841 98),(R Z3982 u87 87),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R Z562 u76 76),Z2336,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u82 Z1007 82),Z2966,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1500,Z3791,Z1500,Z1500⟩,⟨Z2018,(R (R Z4022 u87 87) u103 103),Z2018,Z2018⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2158 98),(R Z4044 u115 115),(R u65 Z127 65)⟩,⟨Z694,Z2472,Z694,Z694⟩,⟨Z1262,Z3222,Z1262,Z1262⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3899,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z300,Z2230,Z4065,Z300⟩,⟨Z792,Z2647,Z792,Z792⟩,⟨Z1341,Z3639,Z1341,Z1341⟩,⟨(R u98 Z1742 98),(R Z3933 u76 76),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2299 u47 47) u61 61),Z4122,(R u65 Z452 65)⟩,⟨(R u82 Z909 82),(R (R u120 Z2911 120) u128 128),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1438,Z3738,Z1438,Z1438⟩,⟨Z1887,Z3988,Z1887,Z1887⟩⟩,⟨⟨Z590,Z2345,Z590,Z590⟩,⟨Z1057,Z2995,Z1057,Z1057⟩,⟨Z1528,Z3835,Z1528,Z1528⟩,⟨Z2064,(R Z4026 u87 87),Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2102,(R Z4032 u87 87),(R u65 Z24 65)⟩,⟨(R u79 Z647 79),Z2367,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u82 Z1107 82),Z3071,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1535,Z3861,Z1535,Z1535⟩⟩,⟨⟨Z159,(R (R Z2191 u47 47) u59 59),Z4050,Z159⟩,⟨Z722,Z2488,Z722,Z722⟩,⟨Z1277,Z3317,Z1277,Z1277⟩,⟨(R (R Z1654 u95 95) u128 128),Z3911,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z353,Z2252,Z4071,Z353⟩,⟨Z797,(R u120 Z2691 120),Z797,Z797⟩,⟨(R (R Z1390 u95 95) u123 123),Z3683,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1824,Z3945,Z1824,Z1824⟩⟩,⟨⟨Z522,(R (R Z2325 u111 111) u125 125),Z4150,Z522⟩,⟨Z917,(R (R Z2938 u59 59) u61 61),Z917,Z917⟩,⟨Z1479,Z3759,Z1479,Z1479⟩,⟨(R u98 Z1942 98),Z4012,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2114 u97 97),Z4036,(R u65 Z29 65)⟩,⟨(R u79 Z658 79),Z2378,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u82 Z1115 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1540,Z3874,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z231 65),Z2200,Z4056,(R u65 Z231 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 (R u18 Z2557 18) 34),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3399,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3921 u76 76),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z405 u80 80),Z2261,Z4076,(R Z405 u80 80)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u120 Z2794 120),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1413,Z3718,Z1413,Z1413⟩,⟨(R u98 Z1837 98),Z3954,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 Z555 79),Z2332,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u82 Z997 82),(R (R Z2961 u123 123) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3764,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4018 u87 87),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z2151 98),Z4041,(R u65 Z115 65)⟩,⟨Z669,(R (R Z2458 u47 47) u64 64),Z669,Z669⟩,⟨(R u120 Z1226 120),Z3177,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3881,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2222 u111 111) u123 123),Z4062,(R u65 Z238 65)⟩,⟨Z788,(R u98 (R u82 Z2587 82) 98),Z788,Z788⟩,⟨(R u82 Z1329 82),Z3606,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1736 98),(R Z3925 u76 76),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2275 u76 76),(R Z4113 u103 103),(R u65 Z447 65)⟩,⟨(R u82 Z903 82),(R u120 (R u119 Z2889 119) 120),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1427,Z3733,Z1427,Z1427⟩,⟨Z1854,Z3983,Z1854,Z1854⟩⟩,⟨⟨Z569,Z2337,Z569,Z569⟩,⟨(R u82 Z1009 82),Z2977,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1510,Z3799,Z1510,Z1510⟩,⟨Z2020,(R Z4023 u87 87),Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2160 98),(R Z4045 u117 117),(R u65 Z128 65)⟩,⟨Z695,(R (R Z2482 u111 111) u128 128),Z695,Z695⟩,⟨Z1265,(R (R Z3224 u125 125) u128 128),Z1265,Z1265⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z3900 u87 87),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z310,Z2232,(R Z4067 u103 103),Z310⟩,⟨Z793,Z2655,Z793,Z793⟩,⟨Z1369,Z3641,Z1369,Z1369⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3938 u76 76),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z460,(R (R Z2300 u47 47) u61 61),Z4126,Z460⟩,⟨(R u82 Z910 82),Z2912,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1444 u76 76),Z3739,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R (R (R Z1901 u97 97) u103 103) u117 117),Z3996,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R (R Z1901 u97 97) u103 103) u117 117)⟩⟩,⟨⟨Z618,Z2356,Z618,Z618⟩,⟨(R (R Z1071 u87 87) u117 117),Z3013,(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z1529,Z3837,Z1529,Z1529⟩,⟨Z2065,(R Z4027 u87 87),Z2065,Z2065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2106,(R Z4033 u87 87),(R u65 Z25 65)⟩,⟨(R u79 Z648 79),Z2369,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u82 Z1109 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1536,Z3863,Z1536,Z1536⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z2193 u47 47) u59 59),(R Z4053 u103 103),(R (R Z191 u66 66) u76 76)⟩,⟨(R Z723 u80 80),Z2499,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1280,Z3328,Z1280,Z1280⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3916,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z375,Z2254,Z4072,Z375⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2697 u115 115),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3684,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3946,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2326 u111 111) u125 125),Z4152,(R u79 Z550 79)⟩,⟨Z951,Z2948,Z951,Z951⟩,⟨Z1490,Z3760,Z1490,Z1490⟩,⟨Z1955,Z4014,Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2115 u97 97),(R Z4038 u103 103),(R u65 Z31 65)⟩,⟨(R u79 Z659 79),Z2379,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u82 Z1119 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1541,Z3875,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2217 u111 111) u123 123),Z4058,(R u65 Z232 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 (R u82 Z2577 82) 98),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1319 82),Z3439,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3922 u76 76) u87 87),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z434 65),Z2266,Z4077,(R u65 Z434 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2799,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1421,Z3719,Z1421,Z1421⟩,⟨(R u98 Z1838 98),Z3959,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u79 Z556 79),Z2333,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u82 Z998 82),(R (R Z2964 u123 123) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3786,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4019 u87 87),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z2154 98),Z4042,(R u65 Z125 65)⟩,⟨Z675,(R (R Z2459 u47 47) u64 64),Z675,Z675⟩,⟨(R u120 Z1228 120),(R (R Z3200 u61 61) u64 64),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z3895 u76 76),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z2223,Z4063,(R u65 Z239 65)⟩,⟨Z789,(R (R Z2615 u55 55) u59 59),Z789,Z789⟩,⟨(R u82 Z1331 82),Z3620,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1737 98),(R Z3929 u76 76),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2276,Z4115,(R u65 Z449 65)⟩,⟨(R u82 Z906 82),(R u120 (R u119 Z2891 119) 120),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1429,Z3735,Z1429,Z1429⟩,⟨Z1866,Z3984,Z1866,Z1866⟩⟩,⟨⟨Z574,Z2338,Z574,Z574⟩,⟨(R u82 Z1012 82),Z2978,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1516,Z3803,Z1516,Z1516⟩,⟨(R u120 Z2051 120),(R Z4024 u87 87),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2161 98),Z4047,(R u65 Z129 65)⟩,⟨(R Z718 u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1268,(R (R Z3225 u125 125) u128 128),Z1268,Z1268⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3901,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨(R u79 Z328 79),Z2233,Z4068,(R u79 Z328 79)⟩,⟨Z794,Z2656,Z794,Z794⟩,⟨Z1370,Z3652,Z1370,Z1370⟩,⟨Z1763,Z3942,Z1763,Z1763⟩⟩,⟨⟨Z472,(R (R Z2302 u47 47) u61 61),Z4134,Z472⟩,⟨(R u82 Z912 82),(R (R Z2933 u59 59) u61 61),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1446 u76 76),Z3741,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R (R (R Z1904 u97 97) u103 103) u117 117),Z3998,(R (R (R Z1904 u97 97) u103 103) u117 117),(R (R (R Z1904 u97 97) u103 103) u117 117)⟩⟩,⟨⟨Z628,Z2357,Z628,Z628⟩,⟨(R (R Z1072 u87 87) u117 117),Z3015,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1530,Z3840,Z1530,Z1530⟩,⟨Z2076,(R (R Z4028 u87 87) u115 115),Z2076,Z2076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2111 u97 97),Z4034,(R u65 Z26 65)⟩,⟨(R u79 Z656 79),Z2370,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u82 Z1113 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1538,Z3866,Z1538,Z1538⟩⟩,⟨⟨Z194,(R (R Z2195 u47 47) u59 59),Z4054,Z194⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R Z2537 u97 97) u115 115) u117 117),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1285,Z3333,Z1285,Z1285⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3917,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z400 u80 80),Z2255,(R Z4073 u115 115),(R Z400 u80 80)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2726 u55 55) u61 61),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3688,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),(R Z3949 u103 103),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2328 u111 111) u125 125),Z4167,(R u79 Z551 79)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R Z2959 u123 123) u125 125),(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨(R Z1494 u95 95),Z3762,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4016,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z2145 98),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z660 79),Z2380,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u82 Z1120 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1551,Z3876,Z1551,Z1551⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2219 u111 111) u123 123),(R Z4059 u115 115),(R u65 Z233 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 (R u82 Z2583 82) 98),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1323 82),Z3458,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3923 u76 76),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2271 u76 76),Z4078,(R u65 Z443 65)⟩,⟨(R u82 Z901 82),(R Z2804 u117 117),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1424,Z3721,Z1424,Z1424⟩,⟨(R u98 Z1839 98),(R Z3981 u87 87),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u79 Z557 79),Z2335,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u82 Z1000 82),Z2965,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3787,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2011,(R Z4020 u87 87),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2157 98),Z4043,(R u65 Z126 65)⟩,⟨Z680,(R (R Z2460 u47 47) u64 64),Z680,Z680⟩,⟨Z1235,(R (R Z3201 u61 61) u64 64),Z1235,Z1235⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3896,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨Z281,Z2229,Z4064,Z281⟩,⟨Z790,(R (R Z2620 u55 55) u59 59),Z790,Z790⟩,⟨(R u82 Z1332 82),Z3632,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1739 98),(R Z3931 u76 76),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2297 u47 47) u61 61),Z4117,(R u65 Z450 65)⟩,⟨(R u82 Z907 82),(R u120 (R u119 Z2892 119) 120),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1433,Z3737,Z1433,Z1433⟩,⟨Z1867,Z3986,Z1867,Z1867⟩⟩,⟨⟨Z588,Z2339,Z588,Z588⟩,⟨Z1023,Z2992,Z1023,Z1023⟩,⟨Z1527,Z3830,Z1527,Z1527⟩,⟨(R u120 Z2054 120),(R Z4025 u87 87),(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2163 98),Z4048,(R u65 Z130 65)⟩,⟨(R Z719 u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1273,(R (R Z3226 u125 125) u128 128),Z1273,Z1273⟩,⟨(R u31 (R Z1574 u15 15) 31),Z3902,(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩⟩,⟨⟨(R u79 Z331 79),Z2242,Z4069,(R u79 Z331 79)⟩,⟨Z795,(R Z2673 u56 56),Z795,Z795⟩,⟨Z1381,Z3680,Z1381,Z1381⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),(R Z3943 u87 87),(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z2323 u111 111) u125 125),Z4139,(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z914 82),(R (R Z2934 u59 59) u61 61),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1447,Z3756,Z1447,Z1447⟩,⟨(R u34 Z1924 34),Z4000,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨(R u79 Z645 79),Z2358,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1076,Z3016,Z1076,Z1076⟩,⟨Z1533,Z3858,Z1533,Z1533⟩,⟨Z2077,(R (R Z4029 u87 87) u117 117),Z2077,Z2077⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
