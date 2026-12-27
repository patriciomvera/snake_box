import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2576438 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362632278) (lf 90119) (lf 90119)) (lf 88858040197222780681601030) (lf 1679555) (lf 1908841)) (node (node (lf 2080514063) (lf 1966275) (lf 2080514063) (lf 2080514063)) (lf 4094042157) (lf 14027432139) (lf 133605831098546)) (node (lf 84023517546404981246148614) (lf 133602810945683) (lf 14832804051) (lf 3211559)) (node (lf 121508719730829) (lf 136901614297241) (lf 990912328639266970) (lf 16107307024))) (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 56630687883271) (lf 59930565173323)) (node (node (lf 114908697059469) (lf 128657491050586) (lf 114908697059469) (lf 114908697059469)) (lf 26941189349415) (lf 5369315342) (lf 66528306077785)) (node (lf 101715094462601) (lf 4094074901) (lf 48384350666774) (lf 3178821)) (node (lf 2214846493) (lf 103916399648939) (lf 121510733389981) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 117659958689846) (lf 110511187435657) (lf 110511187435657)) (lf 12416524425) (lf 14027399367) (lf 7315742765)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 3288719405) (lf 50033618231379) (lf 7852630109)) (node (lf 50029859659795) (lf 30239992635415) (lf 66526426882073) (lf 3211609)) (node (lf 88521223381137) (lf 4094124077) (lf 106994141352965631956762658) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (lf 117108525703317) (lf 1080961228892078224) (lf 133605361377491) (lf 3293443)) (node (lf 981886983818403986) (lf 3825655861) (lf 1117012018962530456) (lf 3219847)) (node (lf 1482915) (lf 4026925088) (lf 57731273482311) (lf 1875998)))) (node (node (node (node (lf 1335431) (lf 1335397) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 1876169) (lf 13282196222757233557544)) (node (node (lf 3154239499) (lf 16644595832) (lf 3154239499) (lf 3154239499)) (lf 11879686315) (lf 14832771277) (lf 66528306159669)) (node (lf 118207768879239) (lf 133603213598867) (lf 16443449557) (lf 3244331)) (node (lf 8117414157133615939724) (lf 1116994424628740248) (lf 6241869901) (lf 10200793112))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 127007083520135) (lf 59380809351210)) (node (node (lf 7674566190327676371080) (lf 15435874405) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26391433527310) (lf 663629) (lf 66528238960728)) (node (lf 6789122479188201341064) (lf 12148170901) (lf 119311441649815) (lf 3293509)) (node (lf 2214846489) (lf 846779546229620890) (lf 121510263619740) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 126456051843126) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 14564335817) (lf 132507057873069)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 50033618214931) (lf 7785513052)) (node (lf 50031738707987) (lf 30239925518358) (lf 5973286937) (lf 3309923)) (node (lf 1335331) (lf 499757) (lf 8929260084949279064226) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 129207314768011) (lf 63228563054643)) (node (lf 17044108140563) (lf 63225878454323) (lf 8043744303020015894674) (lf 3277077)) (node (lf 3394471143134332141588) (lf 66524279136297) (lf 51133398278171) (lf 10939924496)) (node (lf 1482925) (lf 614467) (lf 57181517660198) (lf 16241279006)))) (node (node (node (node (lf 1597579) (lf 15704342563) (lf 1597579) (lf 1597579)) (lf 127004935774343) (lf 1026937276964864194) (lf 136904835915977)) (node (node (lf 3154370575) (lf 126458199326806) (lf 3154370575) (lf 3154370575)) (lf 12685025453) (lf 14832738445) (lf 8121131061)) (node (lf 819738705199775878) (lf 8929061900174174208146) (lf 16443416725) (lf 3211569)) (node (lf 18144022421519) (lf 33539064487979) (lf 6241869901) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 1646665) (lf 130307900137643)) (node (node (lf 7674638256168252833928) (lf 1966181) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524477583) (lf 5436416017) (lf 16712114393)) (node (lf 7969822190145161576584) (lf 16443187381) (lf 118761685926038) (lf 3342663)) (node (lf 2214830105) (lf 846779546229620890) (lf 5973352481) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 32438747488267) (lf 8560262142083443769480) (lf 1080994218402152620)) (node (lf 14161240211) (lf 97318524493969) (lf 102158438002440724053245970) (lf 2040049)) (node (lf 120407060603027) (lf 100617327796375) (lf 136903762043093) (lf 3309929)) (node (lf 811043) (lf 103916332548268) (lf 860261) (lf 11677319198))) (node (node (node (lf 112711552835723) (lf 1876035) (lf 112711552835723) (lf 112711552835723)) (lf 6862972516324592599178) (lf 1053962173196812426) (lf 63228495937586)) (node (lf 47832447000599) (lf 92484965266054652776169490) (lf 1744981) (lf 3326235)) (node (lf 121506840682651) (lf 3825541145) (lf 50583642390554) (lf 9664225296)) (node (lf 1368103) (lf 1663171) (lf 128108608643239) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 56630687899719) (lf 8855486620552901755048)) (node (node (lf 95667176464522) (lf 136353804124246) (lf 95667176464522) (lf 95667176464522)) (lf 15906349229) (lf 5436432399) (lf 134706483601589)) (node (lf 3246879176145877778452) (lf 7852171315) (lf 48934106488855) (lf 3309875)) (node (lf 17594266599438) (lf 32989308665898) (lf 761933) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 5973352521) (lf 129758144315562)) (node (node (lf 3422740499) (lf 16643981413) (lf 3422740499) (lf 3422740499)) (lf 96768768688270) (lf 114912656949392) (lf 16712016089)) (node (lf 17044376608779) (lf 1499191) (lf 5973401685) (lf 3162451)) (node (lf 2214797329) (lf 4094124077) (lf 5906235424) (lf 13087506460))) (node (node (node (lf 10403029131) (lf 119859250413626) (lf 10403029131) (lf 10403029131)) (lf 90068884478223274941366282) (lf 7181393995) (lf 132507057856689)) (node (lf 10182981059645284720658) (lf 132503030800529) (lf 118211795902611) (lf 3195139)) (node (lf 120409073868947) (lf 828762948696850582) (lf 136903762043033) (lf 3285391)) (node (lf 1859747) (lf 4094042145) (lf 1908965) (lf 1597470))) (node (node (node (lf 774704907479523466) (lf 15436636262) (lf 774704907479523466) (lf 774704907479523466)) (lf 1417261) (lf 6241787981) (lf 133605898215603)) (node (lf 47830836371463) (lf 100617462112403) (lf 7852466261) (lf 3260709)) (node (lf 121506572230797) (lf 101717107974297) (lf 120960977617098) (lf 9664503824)) (node (lf 30239724199943) (lf 696397) (lf 127558852821158) (lf 1597475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 1745091) (lf 66527500755017)) (node (node (lf 3154255887) (lf 16241279043) (lf 3154255887) (lf 3154255887)) (lf 3288702989) (lf 14832738507) (lf 2007157)) (node (lf 100615582834835) (lf 102816619585683) (lf 16443416787) (lf 3260711)) (node (lf 6936696433977169445004) (lf 136901614280857) (lf 120410617757850) (lf 133050571571216))) (node (node (node (lf 2617434119) (lf 102266258800686) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 98531217821732469624815622) (lf 59930565173291)) (node (node (lf 114908697059465) (lf 16107913306) (lf 114908697059465) (lf 114908697059465)) (lf 26941189349391) (lf 5369282574) (lf 66528306077753)) (node (lf 119307280507017) (lf 7852236853) (lf 47834259308566) (lf 3195205)) (node (lf 2214846493) (lf 103916399648923) (lf 121510666338508) (lf 128653061865496))) (node (node (node (lf 110512261177481) (lf 119858981978166) (lf 110512261177481) (lf 110512261177481)) (lf 15637881001) (lf 14564270279) (lf 7315497005)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 63227757764691) (lf 7852630077)) (node (lf 32437673615371) (lf 30790016974886) (lf 8120901717) (lf 3318163)) (node (lf 10805805208) (lf 4094124061) (lf 106994141370980030466244642) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 16107651130) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 129207314784459) (lf 1990771)) (node (lf 954862087250813074) (lf 1466419) (lf 120410953375891) (lf 3326211)) (node (lf 981886983818403978) (lf 3825655849) (lf 1117012018962432152) (lf 83572547584016)) (node (lf 1417385) (lf 3758489632) (lf 57731273482279) (lf 15435874334)))) (node (node (node (node (lf 1597575) (lf 1876131) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1745101) (lf 136905372803303)) (node (node (lf 25840603750407) (lf 119861129461846) (lf 25840603750407) (lf 25840603750407)) (lf 12684992683) (lf 15906513101) (lf 7852679253)) (node (lf 118209782161559) (lf 6863008549520194945170) (lf 14564368533) (lf 3309867)) (node (lf 8117414155484147122316) (lf 1116994424628641944) (lf 761947) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 119858445107246) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 127008023044231) (lf 59380809154602)) (node (node (lf 7674638247921714299016) (lf 15436914790) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26391433494542) (lf 663625) (lf 66528238960696)) (node (lf 7969714099905612644488) (lf 16443154611) (lf 118211661586583) (lf 3342661)) (node (lf 2214846481) (lf 103366643826858) (lf 6241853521) (lf 10469228572))) (node (node (node (lf 1138699) (lf 128655075131446) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 15638077641) (lf 130307900154029)) (node (node (lf 12013723795) (lf 16242311282) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 63227757748243) (lf 7785513020)) (node (lf 85231410240267290920763402) (lf 101717107957927) (lf 8120901657) (lf 3342691)) (node (lf 319523) (lf 499741) (lf 8929278099347788546210) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 1053962173263995074) (lf 63779392733266)) (node (lf 17044108140551) (lf 32439284424723) (lf 8929188018558074372242) (lf 3211543)) (node (lf 3394471143134332141580) (lf 66524279136281) (lf 51133398212635) (lf 95667175669776)) (node (lf 1876141) (lf 680003) (lf 57181517430822) (lf 16643981342)))) (node (node (node (node (lf 1335443) (lf 15704809578) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 1630279) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 128657222615126) (lf 96216999387275) (lf 96216999387275)) (lf 11879686285) (lf 15906480269) (lf 112434528969722038816768052)) (node (lf 963853893275631750) (lf 1482805) (lf 9003002018649834406036) (lf 3244337)) (node (lf 17044242358287) (lf 33539064487963) (lf 6241869853) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 5436416071) (lf 129207851638955)) (node (node (lf 1204243) (lf 1966309) (lf 1204243) (lf 1204243)) (lf 96218744414351) (lf 132505178579089) (lf 16712114361)) (node (lf 7969822190145161560200) (lf 12685058197) (lf 118761685827734) (lf 3244363)) (node (lf 2214830105) (lf 102816283967642) (lf 6174736464) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 58827831894059) (lf 1663051) (lf 1067481769849749676)) (node (lf 14161436819) (lf 132503030849705) (lf 102158438020455122562727954) (lf 2031856)) (node (lf 102814874558603) (lf 828762948696850582) (lf 119311441764505) (lf 3342697)) (node (lf 1368227) (lf 103915929829532) (lf 893029) (lf 12214255646))) (node (node (node (lf 95118293082253) (lf 1597541) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 1679437) (lf 134706483716307)) (node (lf 30238650327059) (lf 92487031301390908245950482) (lf 5973385299) (lf 3178789)) (node (lf 103914386186389) (lf 8120639529) (lf 50033282596890) (lf 13087408144)) (node (lf 30239724216359) (lf 1728707) (lf 128108608413863) (lf 12215148598)))) (node (node (node (node (lf 1006706695) (lf 16241680498) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 6912925767) (lf 9150634525732254580904)) (node (node (lf 95667176464518) (lf 14630559834) (lf 95667176464518) (lf 95667176464518)) (lf 15906218125) (lf 5436399631) (lf 1103514964915290292)) (node (lf 3246879176145877778440) (lf 4094107701) (lf 47834326425623) (lf 3326259)) (node (lf 17044175241230) (lf 32989308665882) (lf 6241755165) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 7047094345) (lf 129207784521898)) (node (node (lf 5570224147) (lf 16644874360) (lf 5570224147) (lf 5570224147)) (lf 96768768655502) (lf 131955422757008) (lf 16712016057)) (node (lf 32437673631771) (lf 31339772796967) (lf 5973401673) (lf 3277139)) (node (lf 2214797329) (lf 4094124061) (lf 1859683) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 6107521035) (lf 16175177905)) (node (lf 86321931657363) (lf 1080961229026328744) (lf 133605361361107) (lf 3227907)) (node (lf 120409073868939) (lf 101167352037526) (lf 136903762026649) (lf 3309941)) (node (lf 10773348927599370633250) (lf 3825606689) (lf 1941733) (lf 14362001438))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 7315529805) (lf 134156727894226)) (node (lf 47832447049751) (lf 133602945179827) (lf 5973385237) (lf 3309861)) (node (lf 121508719730843) (lf 136901614297269) (lf 990912328639266970) (lf 15369109520)) (node (lf 56628540203047) (lf 827477) (lf 1044962122311188646) (lf 1335363))))) (node (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 1679561) (lf 66527500754985)) (node (node (lf 25840603750411) (lf 16241942642) (lf 25840603750411) (lf 25840603750411)) (lf 7315267629) (lf 15906480331) (lf 8121131123)) (node (lf 118207768879251) (lf 133603213631667) (lf 14295916693) (lf 3309863)) (node (lf 8117288054694580748428) (lf 136901614182553) (lf 1810525) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 11677491246) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 127008023060679) (lf 58830516477995)) (node (node (lf 114910844559497) (lf 133055537627226) (lf 114910844559497) (lf 114910844559497)) (lf 26941189316623) (lf 4966629390) (lf 66528305946681)) (node (lf 119307280490633) (lf 12416622771) (lf 119311441748167) (lf 3227973)) (node (lf 18144022437905) (lf 103916399583387) (lf 121510666338460) (lf 16107372568))) (node (node (node (lf 900803498022609030) (lf 12214640694) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637749897) (lf 15638012103) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 16108044394) (lf 12013707411) (lf 12013707411)) (lf 3288719377) (lf 63228026200147) (lf 7852499005)) (node (lf 50029859659787) (lf 30790016974870) (lf 5973385241) (lf 3162467)) (node (lf 10805805200) (lf 4094074909) (lf 133606435250403) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 120410282221707) (lf 64329148555347)) (node (lf 954862087519248530) (lf 32439284441139) (lf 133605092909203) (lf 3350935)) (node (lf 981886983751221386) (lf 3825655833) (lf 1117012018828214424) (lf 85771570872336)) (node (lf 1482921) (lf 1597507) (lf 56631493189671) (lf 15704342558)))) (node (node (node (node (lf 1204363) (lf 15435874339) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 1876173) (lf 132506789404873)) (node (node (lf 2080497671) (lf 14362124374) (lf 2080497671) (lf 2080497671)) (lf 11611234445) (lf 14027432077) (lf 7852679221)) (node (lf 118209782145171) (lf 8929061901273753084066) (lf 16443482325) (lf 3326251)) (node (lf 8117414157133615890572) (lf 1116994424494424216) (lf 6241869853) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 3288670217) (lf 963880284776317062) (lf 58830449360938)) (node (node (lf 7674638256168252850316) (lf 15704342629) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 25841342136334) (lf 663569) (lf 66528238829624)) (node (lf 7969822190145161576596) (lf 12685090997) (lf 118761685926086) (lf 3162439)) (node (lf 2214846481) (lf 103366643826842) (lf 6241853473) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 16107618358) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 15638143177) (lf 132507057627309)) (node (node (lf 14161207443) (lf 16644964472) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 63228026183699) (lf 7785381948)) (node (lf 85232590957988797898440714) (lf 101717107957911) (lf 66526426767385) (lf 3178857)) (node (lf 352291) (lf 103916399665309) (lf 1876069) (lf 286750))) (node (node (node (lf 9887797121270329483274) (lf 14630469699) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361715851) (lf 981896882577490058) (lf 63779392733234)) (node (lf 30238650343447) (lf 63225878470707) (lf 8929206032956583854226) (lf 3277079)) (node (lf 3394471143134332092428) (lf 3825639449) (lf 50583642456138) (lf 100065222246416)) (node (lf 1876149) (lf 811075) (lf 56631426072614) (lf 11677319203)))) (node (node (node (node (lf 1597587) (lf 1966115) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 5839069255) (lf 132506789159081)) (node (node (lf 96216999387271) (lf 16107880534) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 8707854109071898132620) (lf 136905641320661)) (node (lf 963870385950048390) (lf 3825639475) (lf 1761367) (lf 3162419)) (node (lf 17594266632214) (lf 33539064422427) (lf 761941) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 16107552814) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 5973286983) (lf 129758144512202)) (node (node (lf 1812111379) (lf 16241279077) (lf 1812111379) (lf 1812111379)) (lf 792729753094504590) (lf 132505178546321) (lf 136905641238745)) (node (lf 1269787) (lf 16443220149) (lf 118211594469526) (lf 3293515)) (node (lf 2214830097) (lf 1548349) (lf 6174736416) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 13087752250) (lf 5033385995) (lf 5033385995)) (lf 58827026554891) (lf 6107537483) (lf 1080994217999302828)) (node (lf 7748434236364146507923) (lf 132503030849681) (lf 120410953392339) (lf 3162371)) (node (lf 120407060603019) (lf 101167352135846) (lf 136903762043081) (lf 3244397)) (node (lf 1400995) (lf 4094107697) (lf 958565) (lf 12482723870))) (node (node (node (lf 112710479126669) (lf 1876163) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 5436448843) (lf 134706483716275)) (node (lf 47830836371475) (lf 92487031319405306755432466) (lf 6241820755) (lf 3195173)) (node (lf 121506572230805) (lf 8120639513) (lf 121510733439179) (lf 117657408552976)) (node (lf 56628003282983) (lf 1859779) (lf 127008828350631) (lf 12482723875)))) (node (node (node (node (lf 1543626759) (lf 16643981347) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 5839052807) (lf 9150666052578913616040)) (node (node (lf 1187857) (lf 15369715802) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 5033746447) (lf 1117027413064843444)) (node (lf 84122774184073) (lf 3825639445) (lf 48384350765126) (lf 3211577)) (node (lf 1318945) (lf 32989308600346) (lf 761885) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 7047159881) (lf 1941613)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 96218677297294) (lf 131955422724240) (lf 16711884985)) (node (lf 50029859676187) (lf 31339772796951) (lf 8120901719) (lf 3293523)) (node (lf 270361) (lf 499771) (lf 63229100089443) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 15369453626) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 7181262859) (lf 16175145169)) (node (lf 117108257235091) (lf 1080961229026328720) (lf 120410819158163) (lf 3260675)) (node (lf 837755303000948874) (lf 100617260679318) (lf 136903761928345) (lf 3252619)) (node (lf 1384611) (lf 4026990640) (lf 2007269) (lf 14630469662))) (node (node (node (lf 17043571204103) (lf 15705071722) (lf 17043571204103) (lf 17043571204103)) (lf 4094009387) (lf 5436448781) (lf 134156727894194)) (node (lf 47832446984199) (lf 102816485367955) (lf 7852499029) (lf 3326245)) (node (lf 121508719763613) (lf 101717107875993) (lf 120960977617050) (lf 126453501706256)) (node (lf 56628003266567) (lf 11953940565911115726914) (lf 127558852591782) (lf 1597603))))) (node (node (node (node (node (lf 1204359) (lf 1876003) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1745097) (lf 13282128667113555558440)) (node (node (lf 2080497675) (lf 16643981379) (lf 2080497675) (lf 2080497675)) (lf 7315365933) (lf 13758980237) (lf 66528306159701)) (node (lf 100615582834823) (lf 133602945163411) (lf 14832836821) (lf 3162411)) (node (lf 8117414157133615939732) (lf 1116994424628740264) (lf 6241869909) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (lf 2751782921) (lf 118210990497927) (lf 59380809351242)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26391433527334) (lf 1712209) (lf 66527500640313)) (node (lf 119309428007061) (lf 12685058227) (lf 119311441748119) (lf 3260741)) (node (lf 2214846489) (lf 102816351084699) (lf 121510666272924) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560118009301034123400) (lf 13490512009) (lf 132507057873101)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 3288702993) (lf 63228026216531) (lf 7315628093)) (node (lf 50031738740763) (lf 30790016876566) (lf 8120901705) (lf 3228003)) (node (lf 10805772432) (lf 499765) (lf 8634112179769926238370) (lf 16107405340))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 129204227498123) (lf 129206375243915) (lf 64329148555315)) (node (lf 1237015) (lf 63225610018867) (lf 133605361344659) (lf 3178765)) (node (lf 1286173) (lf 8120639543) (lf 1794139) (lf 9663922192)) (node (lf 1876137) (lf 581699) (lf 57181517660230) (lf 1966110)))) (node (node (node (node (lf 1335435) (lf 15436374118) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 1876181) (lf 132506789404841)) (node (node (lf 3154239495) (lf 15369683030) (lf 3154239495) (lf 3154239495)) (lf 15906218155) (lf 15906611405) (lf 8121131093)) (node (lf 118209782145159) (lf 8929043885775664726162) (lf 14832803989) (lf 3178801)) (node (lf 18144022454287) (lf 1531963) (lf 6241869909) (lf 95667712540696))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 1035937878814244998) (lf 130307900334283)) (node (node (lf 7674638256168252850312) (lf 15705350250) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524510375) (lf 5436448785) (lf 66527433523256)) (node (lf 7969822186296669536392) (lf 12416622741) (lf 972895731106496662) (lf 3211591)) (node (lf 270367) (lf 103366643761306) (lf 6241787937) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 133053121708086) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 14564270217) (lf 1080994218402152652)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 7248511036)) (node (lf 102814874558611) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3211625)) (node (lf 417827) (lf 103916399599773) (lf 827491) (lf 1335326))) (node (node (node (lf 86321394720907) (lf 14631329882) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 1053954476615417994) (lf 63779392602162)) (node (lf 47830836387863) (lf 63225610002451) (lf 8929206034056095482002) (lf 3244315)) (node (lf 103914654638235) (lf 8120639541) (lf 50583642456090) (lf 102264245534736)) (node (lf 1026919682631073954) (lf 1630403) (lf 128108608643271) (lf 11678277678)))) (node (node (node (node (lf 873787397950750854) (lf 1966243) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338427527) (lf 6912811079) (lf 136904835670185)) (node (node (lf 79174434898054) (lf 133055269191766) (lf 79174434898054) (lf 79174434898054)) (lf 12684992653) (lf 5436432455) (lf 136905641320629)) (node (lf 1253401) (lf 4094074931) (lf 48934106587159) (lf 3277107)) (node (lf 17594266632206) (lf 32439015923739) (lf 6241820701) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 7047028807) (lf 129758144512170)) (node (node (lf 1812127763) (lf 16242221170) (lf 1812127763) (lf 1812127763)) (lf 96768768688294) (lf 131955422757064) (lf 136905641238713)) (node (lf 17044376608787) (lf 9002857885867424759956) (lf 1777753) (lf 3342667)) (node (lf 270365) (lf 4094124085) (lf 6174670880) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 117660227125306) (lf 9597722763) (lf 9597722763)) (lf 90067113590792198824411146) (lf 7181279307) (lf 16175177961)) (node (lf 46732801187861) (lf 132503030833297) (lf 133605092925651) (lf 3187075)) (node (lf 120409073885339) (lf 101167352135830) (lf 119311441666201) (lf 3309933)) (node (lf 1466531) (lf 4094107681) (lf 1876195) (lf 548894))) (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 8633913991695749628042) (lf 6241755211) (lf 134706483585203)) (node (lf 30238650327047) (lf 102816619602099) (lf 7852433491) (lf 3227941)) (node (lf 103914386186381) (lf 94300641405253634983526424) (lf 120410684874907) (lf 119856431841296)) (node (lf 56628540153895) (lf 630857) (lf 127558852821190) (lf 12483584058)))) (node (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 6912794631) (lf 1925227)) (node (node (lf 44532435656719) (lf 126458467762266) (lf 44532435656719) (lf 44532435656719)) (lf 1433647) (lf 5369315398) (lf 2039929)) (node (lf 119307280507029) (lf 7852204085) (lf 48384350765078) (lf 3350935)) (node (lf 18144022470681) (lf 32438948806682) (lf 121510733455517) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 15637815465) (lf 3837319128084159971336) (lf 7315742797)) (node (node (lf 5570256915) (lf 16108011622) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 1728595) (lf 1121530463204868280)) (node (lf 32437673615379) (lf 31339772698647) (lf 5973401625) (lf 3342675)) (node (lf 270353) (lf 4094124085) (lf 106993846205060452603936802) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 58829979607051) (lf 16175145137)) (node (lf 99516339658901) (lf 1080961229026295952) (lf 133604958691475) (lf 3285391)) (node (lf 981870491076804746) (lf 1515577) (lf 1117012018962530504) (lf 3187075)) (node (lf 1417379) (lf 4026990624) (lf 1892455) (lf 827422))) (node (node (node (lf 25840603766799) (lf 1966147) (lf 25840603766799) (lf 25840603766799)) (lf 7315234859) (lf 7315628109) (lf 134156727763122)) (node (lf 84022336846697872777953286) (lf 133603213615283) (lf 14564368595) (lf 3162407)) (node (lf 121508719730837) (lf 136901614297257) (lf 120960977551514) (lf 128652524994576)) (node (lf 56628540137479) (lf 1646787) (lf 127008761233574) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1042468c4e10a59 0x152c3d048d38892 0x23342a587a491ab 0x23660a3819491af) (w 0x17da46ac8d51185 0x155c20848db8b8a 0x237e0d785b891bb 0x1872470c35f06ad)) (q (w 0x120446948e38472 0x40c183835691cb 0x1a042fa835c91cf 0x9ac15e48e9860e) (w 0x23b60fd82a691d7 0xeaa477c30506ad 0xeec3e348f1860a 0x1f4413587d491e7))) (q (q (w 0x23de073835691eb 0x65a47cc1090a65 0x23f60d788fb828e 0x1f5447fc2530551) (w 0x240e10b85fc9203 0x24160eb8309002d 0x1bcc38ac75f0e29 0xd0a483c1db05e6)) (q (w 0x17cc30d490986ce 0xef41ee490b888a 0x243e198869c921b 0x244622084490a65) (w 0x18e2489c441085d 0x192448ac2b900c6 0xc2a48bc261059e 0xef41ef4919864a)))) (q (q (q (w 0x17e248ec1af1237 0x200400b491f842a 0xdf4094492190d6 0x5440aa80169247) (w 0x21543fb8859124b 0x21bc4028016924f 0x55c0a78153100b 0x1fdc00b4927924e)) (q (w 0x1b9439547f790aa 0x2372494c6fd07fa 0x340b048dd8aa6 0x202c00b416182c6) (w 0x15e2405c41102c7 0xe6a495c3f107e6 0x1fcc00b492d85c6 0x97c15c47f3907e))) (q (q (w 0x21041b38898925f 0x24ce10a835c9263 0x24d6420853d10a1 0x76c38e87610de9) (w 0xbd436f87168e3b 0x20040f746df8df2 0x1c841fe46f9911e 0x76c37286fc9003)) (q (w 0xff418e872b0dcb 0x1bf62ee867c863b 0x1941d549378bae 0x14c249dc3ad1273) (w 0x75c1ae493d89c6 0xfcc29a493f83a6 0x9ac31c494187de 0x251606780169287))))) (q (q (q (q (w 0x1a024a3c5c50c6d 0x183c2fe49498b8a 0x5fc072494b8416 0x17f24a6c3330a1e) (w 0x85415e494f842a 0x2304263889e92a3 0x25561e583e092a7 0x17fa4abc3cb0f61)) (q (w 0xdda4acc3ef07ea 0x5a1bbc8b90e3a 0x5a38ec7ef104e 0x1f9249fc941127e) (w 0x25763f4895b8b7a 0x6124afc32901c9 0x177433d49618b42 0x9a415c49638bae))) (q (q (w 0x259e26c853092cb 0x74c10e49698aa6 0x40c1818356843b 0x19c31c85ca92d7) (w 0x14f441c496d8022 0x1834228496f9052 0xa2c14c863892e3 0x25d6129839c92e7)) (q (w 0x7941c449778786 0xb141f143898716 0x16c03080a68717 0xfbc1f9852e92f3) (w 0x25f6121845092f7 0xeb24bfc5db0ca5 0x1b524c0c325065a 0xc37989838ebe)))) (q (q (q (w 0x93412a898583b6 0x262630086aa930f 0xeb24c5c6850fd5 0x94c156498d876a) (w 0x26462278046931f 0xa4c9c3671191 0x19ba36ac6d70daa 0xa2413a46d78d0a)) (q (w 0x265e28085a8932b 0x26661b283670f51 0x266e43382531071 0x14ba4cec3671041) (w 0xdac3c4452f8826 0x26860fd85ec933f 0x17260ec85d70b91 0x268e03280670c75))) (q (q (w 0x269603080630c75 0x76c39c875f0de5 0x26a60ac857c934f 0x26ae14582910571) (w 0xe6a4d6c2330571 0xb4415d49af85da 0xfc41f985829363 0x1ce63af87389367)) (q (w 0x111412349b58e42 0xb143c049b7888e 0x26ee12483b29373 0x14d24dec4e10b05) (w 0x10424dfc0350072 0x244429889c18a0e 0x110c29849c38912 0x271e241857c938b)))))) (q (q (q (q (q (w 0xd724e4c1e905c1 0x78c1c649cb85c6 0xb7c0f182dc939b 0xb7e11a821c85bb) (w 0x27461ae89cf86ae 0x1e363cb878d002d 0xff400189830e41 0xb9417589849307)) (q (w 0x275619a869c93a7 0x19f20eec1dd002d 0xc141ae49d78b76 0x276e1af835493b3) (w 0x76a4eec3050765 0x175c2e349299252 0x79c02184108b8f 0x277e221842c8087))) (q (q (w 0x16962d2840b0b4d 0x23e22d3c4e10a61 0x143433d49e191ba 0x279626d857d13c7) (w 0x76a4e2c9c50a69 0x124405546df8dbe 0x271c2c149e78912 0x27a61828680938f)) (q (w 0xe6a4f5c5f50b91 0x1a1435649ed877a 0x27c62c5856c93df 0x27ce22a845b1305) (w 0x112e22584410bf9 0x15f42bc806708dd 0x27de1e583de93eb 0x144a329c48f0ca5)))) (q (q (q (w 0x1aa2289c52b0a52 0x17dc33d86010d06 0x27ee31983b293f3 0x27f601684470091) (w 0x130626484c11305 0x27fe22c813d0ae1 0x28062da83d70d59 0x82c00b825f03dd)) (q (w 0xcd41d54a03842e 0x2040cb4a058656 0x282609d8194940f 0xfc420884d508d9) (w 0x28362c585709417 0x19f24d6c9ad0579 0x192430e4a0f860a 0x284634c869503de))) (q (q (w 0x17e2509c26f13b9 0x285e1078a158c1e 0x16d250cc4ab0b71 0x162c2da4a1b8a96) (w 0x287e119821c943b 0x164c1da818b0f61 0x16d2510c6c90d96 0xdf41ad4a238b3a)) (q (w 0x1cac1fe4a25841a 0x289e2c586c88e57 0x8340f74a298d06 0x20d4073835b0c92) (w 0x1a64356852106be 0x28ae41787ef0d06 0x2852516c03b0251 0x28560f786550422))))) (q (q (q (q (w 0x17dc517c0390bf1 0x1a6450a81e31422 0x284620585c50cf6 0x2872518c3bd1045) (w 0x154c519c78f037a 0x28de2968537146b 0x148251cc6d11069 0x20843e88a3b81f6)) (q (w 0xef43674a3d8836 0x28f41828823147f 0x18f4514867f0b16 0x28f613789049453) (w 0x28e4414896f1451 0x20ac413842f146e 0x10bc2964a379062 0x208c1e1839a9483))) (q (q (w 0xb8c067801702b6 0x209c49287b1026a 0x15e4286867f0fde 0x2882492ca370b06) (w 0x20ac236805d00ce 0x1a0c205863d104e 0x18bc33d850d0a22 0x11a44a2857c9443)) (q (w 0x19ec340850d1442 0x249431788270fde 0x14b401b8530924b 0x288429b8a351443) (w 0x28de0de85b4946b 0x28d44148a291061 0x25ba514c82b124a 0x249451a8a439472)))) (q (q (q (w 0x16d2514c82b1452 0x288452187b1036e 0x15e42c2859f0a0e 0xf7a51aca29124a) (w 0x1f444ab8a43835e 0x1fbc4ce830b02ae 0x106c41c896f1456 0x1a6441886951052)) (q (w 0x27942848a21000e 0x28d4317867b0d02 0x289a492c9251452 0x171433d86830c7a) (w 0x25124abc82b124a 0x255c4f2857900ce 0x284433d86810a1a 0x20bc3f789250b8a))) (q (q (w 0x28845204925904e 0xe401b835a928b 0x1044323883492af 0x24964178827124a) (w 0xd5c508c0350439 0x7945084a2786aa 0x1f42508c35506ae 0x106c28e4a29835e)) (q (w 0x20a4368896f1457 0x20d4323841109ae 0x249425f8827105e 0x3ec0ca4a359062) (w 0x1d143af87209483 0x3341ab472187fa 0x291e138863a948b 0x184c524c20f0bf1))))))) (q (q (q (q (q (q (w 0x1a5c17d867c9497 0x1c9639283fc949b 0x17dc2fc80390859 0x17dc47185fe949f) (w 0x294619a83ac91c7 0x17fa523c46d148d 0x291c002842d0436 0x183c0f782fb05fe)) (q (w 0x140c33e85c5149e 0x191c20884db09ae 0x20bc3f788350c92 0x28d42e28925104e) (w 0x28d601d80a8924b 0x19fa30cc2390c31 0x1592523c69705f6 0x294e29685350216))) (q (q (w 0x15e2394c72907f9 0xcac34e4a5588c6 0x182252bc67b0d02 0x29662f385ed0452) (w 0x152c29881050f1d 0x28a42da4a5b8a6e 0x209c4a2853714bb 0x29864b78a5c94bf)) (q (w 0x298e51c858b14be 0x118c2bc858514bd 0x209c2088a631056 0x26d41fe4a5f905e) (w 0x16d2532c4d3136b 0x1ec40db8a5f12de 0x118c2bc85850b42 0x20d4531882b0da2)))) (q (q (q (w 0x297e41788270822 0x208a531c15b0b05 0x4d4533c3a7073e 0xb8c31c85830492) (w 0x29ae07d834494d3 0x2982536c8271289 0x11b2530ca390b16 0x29be31b863500d2)) (q (w 0x29b429b88dd1465 0x297c2058827105e 0x12a45324a3394c2 0x179c24f80bb0c06) (w 0x298620d85210a3a 0x20b44128a6908a6 0x25bc41584f10cc6 0x249433d867f0b76))) (q (q (w 0x20c451c883914be 0x2982532c8291466 0x13c4331882d104a 0x114c51c883914be) (w 0x299a530ca331062 0x1a0431b82e30492 0x4d44b78a610b76 0x299428685790afa)) (q (w 0x20ac51c8a5f124a 0xf7a530c8291466 0x29963d881571462 0xdd40de85b50b3a) (w 0x141c46e857d0f1e 0x209c41789450a6e 0x298451c88390816 0x28ce52f8a331056))))) (q (q (q (q (w 0x127a52fc58b0b6d 0x18043544a618836 0x209c527896f14cf 0x33c00b8a211072) (w 0x1a0c41387ef13ca 0x19ec34a85090d02 0x102c034882708da 0x24942e28635128e)) (q (w 0x1b4452b47ef9466 0x171441787ef106a 0xfd42e447ef9466 0x257e062895e8b93) (w 0x171a4f5c3ef13d5 0x75c18845c783b2 0x86e0e9821a8623 0x1a6a274c3f309d1))) (q (q (w 0x7642e5469b8bba 0x10b61f7842c8b97 0x13b2187c1d7061d 0x75413844ed87e6) (w 0x9d60ea827484e3 0x11b2139c1d504e5 0xfcc275446d87e2 0x13be1f984ee89d7)) (q (w 0x242a10fc1d3043d 0xfbc217490b8bb2 0xc360eb830c885f 0x243a185c1d70615) (w 0x177434e490f8bba 0x9de0ea82768d3b 0x11aa237c3f108dd 0xfc4238446b87e2)))) (q (q (q (w 0x23961f888e488e3 0x195230ec5d90c39 0x176c32746558bb6 0x19462ed86508c9f) (w 0x246230dc5d90c35 0x7544ca491983ae 0x277e1f789de932b 0x9624eac50d13a9)) (q (w 0x17443034259839a 0x108e1f384228c0f 0x96a230c3e908c1 0x1744304425b839a) (w 0x1a4e2ea86928c13 0xbca17ac1cf05e9 0x73c17842f3839e 0x8060e5820085e3))) (q (q (w 0x134a322c5d30c89 0xfac26744d387d6 0x13461f584d0899f 0x81212bc1cd04ad) (w 0x72c10142058396 0x17060e885c08407 0x170a2dfc1d10b7d 0x4144b445c383a2)) (q (w 0x28960838a2492d3 0x241a489c3ef1225 0x20741bb4907839e 0x270e4a089c286ef) (w 0x25b2501c1d51405 0x7344c3496d83b2 0x27ce1f489f2930f 0x2852260c3eb0981)))))) (q (q (q (q (q (w 0x1b840014a158012 0x1b8e37180028dc3 0xa36cc6d90005 0x1b7400146db8db6) (w 0x1b7637981da8007 0x76a379c6f503b5 0x1bec0ed46f58dee 0x1bde39183fc83b7)) (q (w 0x1d121fec72707f9 0x1d7c39646fb8ebe 0x1bfe3af86fe8e47 0x1b62383c75f0e0d) (w 0x1d8437946d98ec2 0x1bde3b086f68de7 0x1b6a393c75d0e8d 0x1d7437a46db8eba))) (q (q (w 0x1c963ae87248deb 0xa381c7590e05 0x1d641fe40038eb2 0x1cb63a1873487fb) (w 0x1b8239ac7430e79 0x1d0c39446e18e86 0x1bc638f86f08e53 0x1c6a386c71f0e19)) (q (w 0x1c7c371471b8e3e 0x74e0e980168dc7 0x5a0f0c1e1002d 0x72400b41d983b2) (w 0x7560ea80168393 0x5a0ebc1d7002d 0x1fec00b41df83be 0x1cf640480168e3f)))) (q (q (q (w 0x5a3a1c7cf002d 0x206c00b4745901e 0x1d6640b80168e8f 0x5a3aec7af002d) (w 0x204c00b475f903e 0x5e3b480168ec3 0x7ba004c00903dd 0x4c0f7400f801e)) (q (w 0x7be3fe81ee8027 0x16fa2e0c3ed0b81 0xfb42e145bf87da 0x17062e785c08b87) (w 0x170a2dfc5cf0b7d 0x21d40b145c38b9e 0x1da61fa85c682c7 0x242a2e5c5d70b95))) (q (q (w 0x17744ea47af8472 0x7661fa81d88f9f 0x1c7a0e4c7f90391 0x21cc39e471f87ca) (w 0x7be43a81ee8e7b 0x1d123a1c7d90e85 0x22143a3474590f2 0x1d6644087588e8f)) (q (w 0x1d7a3aec7b90eb9 0x21f43b0475f9112 0x5e3b980168ec3 0x281a3fdc06512d9) (w 0x176c50a47fd835a 0x148c0c984a49013 0x864185480f8ae6 0x75c21584e89027))))) (q (q (q (q (w 0x1164530481781a6 0x207e1a689189037 0x75a485c02b0439 0x15ca48cc00f0012) (w 0xeec1ef496d88b2 0x285622c856c93ab 0x24a2519c4391251 0xd72530c6030c0a)) (q (w 0x3344e84a6985be 0xa2c1394a6d800e 0x344538c3b3075a 0x1b8438c4a73801a) (w 0x278e28089e294eb 0x29de33e85030d01 0x66407c80f50dc5 0x29ee1e486e494f3))) (q (q (w 0xd6a53ec0d309d1 0x1b8c39f4a7f8432 0x4c004871c9503 0x12fc33f4a83801e) (w 0x275e17189d6950b 0x2992543c2e311c1 0x12fc2be4a6593ee 0x147c545c1351513)) (q (w 0x2a3e2158534951b 0x1b22548c4cd13e5 0x2a4e2b6866b0c42 0x164c54ac3cb0d99) (w 0x1f4254cc685152f 0xa3c32a4a9b832a 0x14ca54fc63b153b 0xc40e94aa181ce)))) (q (q (q (w 0x23de17188f69547 0x1d5a1b5c36b0d59 0xa1c552c6450e52 0x1bcc3a78606954f) (w 0x2884064871c9553 0x39c54d4aab8a62 0xd7c4ce83571537 0x1c72532c13514ca)) (q (w 0x15e42be80c900ce 0x15fa556c5311442 0x2ac62298aaf826a 0x14c2559c4530af1) (w 0x34c5364ab5897e 0x4d417183ac94db 0x2ae60198534956f 0x1342541c82f1505))) (q (q (w 0x842114abb936a 0x2afe0f885f8957b 0x1ab435482310c0d 0x16dc0c787d09583) (w 0x2b0e22c85710942 0x12fc31a84530ad9 0x2af2562c7ef0b8a 0x1bdc250849f0e5e)) (q (w 0xf7a563c5470b56 0x1a143644ac9837a 0x2b3646f87d09597 0x14cc29680cd09d9) (w 0x1b341438644959f 0x1d543224ad18d92 0x1b342548aa695a7 0x2b562db8aa78d92)))))))) (q (q (q (q (q (q (q (w 0x20b45148ad78d0a 0x20e42a18547104a 0x109430685f695b3 0x129404686e295b7) (w 0x14b43e88413028a 0x12a439587ed104a 0x15c425f84cd1586 0x150c56c8459142a)) (q (w 0x20b429b896f0a8e 0x1b3256cc839104a 0x2b64500c6851402 0x12fc2b74ad99072) (w 0x2b662c58ad895bb 0x134256fc4250bed 0xff43e881410e76 0x285456184a90ae2))) (q (q (w 0x2b0e412882d08b2 0x1342570c5c515b5 0xf240ed4ae3817e 0x2b9e570892495cb) (w 0x170426887350e91 0x2834571856c95d3 0x128455e849e95c7 0x170c24b85e6957b)) (q (w 0x1ca439d874915c6 0x16dc35084a907fa 0x18f457388310d92 0x20cc41b8825105a) (w 0x151c29e85431586 0x2bae15f83e295cf 0x179c30086a70cc2 0x20c42538aed892e)))) (q (q (q (w 0x12fc4f88ac50b6e 0x10ac47c4ac58fde 0x1d242e18ac491f3 0x135c20884730e52) (w 0x20b441788270fde 0x2b0c4198837104a 0x2b9c2a3853d0a86 0x1cec5768ae2958b)) (q (w 0x16dc25384a907fa 0x2b8453788310b76 0x20cc5738ac5080a 0x209441688271586) (w 0x14f42a388370ace 0x25bc41a8a290a86 0x2b0e52e8ad91072 0x18d2562c5c514ad))) (q (q (w 0x162c5614ad98b8a 0x2b8e08585329587 0x802573c4250bf9 0x1abc113801b067e) (w 0x180c21f84a30bd6 0x20b438183fd0956 0x1ca45724201904a 0x1b2c11886030636)) (q (w 0x134c34289ef0d52 0x18f42cc82010e76 0x13d43f68825105a 0x106c28e85210176) (w 0x11e423b849e844f 0x14400e86e2887f 0xf82381c4a3093e 0x198415f836f15ca))))) (q (q (q (q (w 0x1cac38184a70b5e 0x8c430086030e52 0x134c34289ef0d52 0x89c21f82010e76) (w 0x147429084f50176 0x1fb4412882d0836 0x25bc4148ac31072 0x148405d84d28403)) (q (w 0x6443e842278a3a 0x134c381873e8323 0x8c628e85210176 0x17144198ab30c4d) (w 0x20dc41584bf13f2 0x183446d47038826 0x189c4194925924a 0x89c2098497124a))) (q (q (w 0x20043a487390b82 0x209441684ab0e52 0x2b3441b863d1062 0x76c2558728924b) (w 0xdbc1eb83c90b72 0x1a144f786cb06e6 0x18f42cc8595124a 0x20e43f68825105a)) (q (w 0x8044b788291586 0x12ac20a8230924b 0x146c0cc87d093f3 0x9e417d8a829567) (w 0x19840ed83570c1e 0xafc115835f133a 0x1a4436283e107be 0x2acc28f80e71582)))) (q (q (q (w 0x20b425385af0936 0x1f424cec8310fda 0x20cc22e86e301ea 0x644250845315b2) (w 0x2b0436087030a3e 0x89c20e899d0b72 0x1d3c3a487390b82 0x1bdc394872b1002)) (q (w 0x20dc4188585105a 0x166441287ed13f2 0x1bdc3a78ac08e07 0x14840c884a28e9f) (w 0x1d3c25584150b72 0x20b438185990d0a 0x20a45618839104a 0x1654492820112de))) (q (q (w 0x806234857e8323 0xcf4178470382aa 0x6460c88834924b 0x19b433580c1099d) (w 0x138457087ee933b 0x118c46e8aaa93f3 0x209c2bc857d08d2 0x118c31a4a83905e)) (q (w 0x55438e4ab38c8e 0x2b962bc857f09c6 0x1a143a784ab1599 0x2b362ef8825105a) (w 0x10ac576c1090a69 0x544555871d0aca 0x15f4202840b08ca 0x13844fc89f50af2)))))) (q (q (q (q (q (w 0x20e44138acd106e 0x2b0c41581910b0a 0x16743d885950b32 0x1b2c14283e093f3) (w 0xdbc0ed83c9159b 0x2bbe3f6882d0b5e 0x128c24f805108c1 0x26742f085bd15e3)) (q (w 0x2004399873915de 0x181430187250e52 0x20b44f786850d52 0x2bbe2ca8599104a) (w 0x2374579c4870151 0x3a4016878f0382 0x21c07386e30a6a 0x1cac0cb819500f6))) (q (q (w 0x209c25384ab0b5e 0x1fb4412882d105e 0x16743d885950b32 0x2bb43c74af58032) (w 0x16e424f81a90826 0x2aac3fe876b15ea 0x19c0a887d10e3a 0x15e42be8453026a)) (q (w 0x16743d8858509c2 0x27e457788308ed7 0x1dac41b85151072 0x20d4561882b0322) (w 0x27e60878a8e8ed7 0x2b1c22988f915c9 0x1454412882d1062 0x14dc2a5878f0a86)))) (q (q (q (w 0x138c38e4a8f8b0a 0x20bc4138a8313c2 0x2b92541c46908c6 0x104c2998a830212) (w 0x2a3c2de883315e2 0x20b439287330b56 0x1e3c2a38543104a 0x20ac2c285370a96)) (q (w 0x26742ce87b10b32 0x166434288010e72 0x151c28a8825105a 0x104c29947258a86) (w 0x189a555c5e7151f 0x642563c47f08ee 0x20e43b58ac30e4a 0x2ab62708aac8e4b))) (q (q (w 0x14dc5568725106d 0x20ac2c281910ed6 0x1b943a941919586 0x1ab41eb86cc8e4b) (w 0x26f40aa85a88ed7 0x29760c88a5c95cb 0x1ec441183c30d99 0x11a42c1815502b6)) (q (w 0x14dc52d8a210e3a 0x1d5c56848238d0a 0x16ec33547578e52 0x1d5c239841115b6) (w 0x187c41184bf09aa 0x2094416882f104e 0x1a1441585430a8e 0x167c09b87b08eaf))))) (q (q (q (q (w 0x271c04684110daa 0x4d4252804b0afa 0x2a6c209871d0fa2 0x296c298852d1442) (w 0x1fb4412882f104e 0xeb451847ed8a6e 0x12fc33782e314ca 0x16c41da86850fda)) (q (w 0x1ce44ce8621157a 0x18fc37b88010e5e 0x172c56d86c90d9a 0x209c2ef87571066) (w 0x151c4158825105a 0x20dc34285430a7a 0x1c742138a828e5f 0x208c27185751416))) (q (q (w 0x118c2a5878f105e 0x1b2431e863508d2 0x26d44ce47578d0a 0x1d5c41985bd0c7e) (w 0x1cbc41885c90d92 0x209441688370d0a 0x150c29e85471056 0x10142038ae48e5f)) (q (w 0x1d5e27087ef08d2 0x16dc0cc84990fd9 0x14dc3e8853101ce 0x1b2431f88011452) (w 0x150c2a38825105a 0x1fb629b852d084a 0x19fc3f7c2e30689 0x295a411c6830d4a)))) (q (q (q (w 0x208c3f685c713c6 0x1c7441087571066 0x14c451080e70216 0x1cbc2708aad14b6) (w 0x14dc0c8882f104e 0x1e3c561882b12de 0x20d441c8a5d0a96 0x1c760aa89bc8323)) (q (w 0x91a100c15b0401 0x11a42c0472f807e 0x11142fc475782b6 0x243c508478f8bfe) (w 0xcd434e47ed8d3a 0x2b642418a6e9047 0x39c29a48278b8a 0x20be2158532905b))) (q (q (w 0xebc418c327061d 0x109c29948338766 0x25be03483ae906b 0x9bc4dac153075d) (w 0x28c606d80d49453 0x24b252dc3bd0d95 0x29762be867f026a 0x13a2532c3bd07c1)) (q (w 0x27ca541c46d001a 0x12fc28e4a9b81f2 0x2af635286cc955b 0x1952539c0d314e5) (w 0x2b0e31d863504ca 0x15fa568c0e71569 0x340688ae588de 0xd52576c9f509d6))))))) (q (q (q (q (q (q (w 0x16643954aef860a 0x16842cf841095eb 0x18ec2478a9c95ef 0x1c2412c4a9d8c6a) (w 0x1b0431342598dea 0x17dc01c821a8e13 0xc941884af98bf2 0x14ca57dc35d06b6)) (q (w 0xf8a57ec4250aaa 0x3d42914aff86be 0x15442084b018996 0x1941384b038aaa) (w 0x2c1631a863b0c96 0x20ba56fc61115bd 0x156c2084b07821e 0x12244694b098aba))) (q (q (w 0x5442be48d38a0e 0x125c384899c9617 0xc3a384ca590836 0x29661d583af019e) (w 0x1a6a586c30306b9 0xfc0984b0f866a 0x2a462628a909623 0x1a02589c4c71455)) (q (w 0x3b40ca4b1589ce 0x123c2428578962f 0x29fe0838a7e9633 0x2aba58dc4890821) (w 0xc141d64aaf8b0a 0x1a5c17f867e963b 0x64651c8190963f 0x29a51cc7210b85)))) (q (q (q (w 0x29f433e4b2180e6 0xc145134a7d8cf6 0x170c37d86dc9647 0x2c9e1478270964b) (w 0x1c42594c2231251 0x15fa379c2cb0de6 0xb9c336471195ee 0x37406a4b2b8d1a)) (q (w 0x2cb634286cc81bb 0x17a2597c4bf0a69 0x662598c60503ee 0xc544834b3381f6) (w 0x1ca43ad8692966b 0x1d6e24189c08d27 0x2cde19184f90d25 0x14c259cc15b1425))) (q (q (w 0x19ea59dc4e5021a 0x1b2234ac4d70d2a 0x160a59bc6cf166e 0x14c259ec4e702b2) (w 0x102c2af4b3f89ca 0x3ec46c4b41880a 0x2d1631e86609687 0xc2a5a3c44d0abd)) (q (w 0xc241d94b49864e 0x2d3638b82f09697 0x1d3a5a7c53d0b71 0x2c2a3a7c6a90876) (w 0x13fc2764b0b89ce 0x17dc22688e296a3 0x2d56119821a96a7 0x14725abc4c70a3d))))) (q (q (q (q (w 0x24141d64b59898e 0x2d76171835496b7 0x2d7e178871b0e55 0x2d86226823f0c39) (w 0x74a471c5c511c5 0x171a5b1c035019a 0x171e13582bb042e 0xae25b2c5850b69)) (q (w 0xeba5b3c6390cb6 0x13ec18e4b6984d2 0x5a4115828308fa 0x6bc3e9416982d6) (w 0x214218eca1d02d7 0x14dc2dc447d86ea 0x9ac1d944fb8a62 0x2db62e2863a96d7))) (q (q (w 0x16da5b7c4590ae1 0x2f44834b71895a 0x4fc0a186e296e7 0xdbc1e383de96eb) (w 0xf7c18f86cc96ef 0xb0c36e4b79878e 0x5143704b7b8582 0xdb41ef4b7d8282)) (q (w 0xb0c0ed4b7f876e 0xc9c1d94b818582 0x3c3f94b83875e 0x1db25c2c8470026) (w 0x1b444264b87895a 0xc41588b549713 0x2d560048b848563 0x2e1628484ff0cf5)))) (q (q (q (w 0x16025c5c0950575 0xb5415c4b8d82a2 0x2e4613583ae971f 0xae25c9c5c51709) (w 0x198c4f54b95859e 0xaec4ca82bc93d7 0x2e5e16a82ba932b 0x11ba5ccc20b0bf1)) (q (w 0xecc4e3858304d6 0x2e7622c862c9737 0x18ec31b848508d9 0x15842038562973f) (w 0x158e4238b548ac3 0x6325aac3090759 0x2a7a5d0c1890186 0x2c5254fcad90b8a))) (q (q (w 0x2e8e41f87f3120a 0x2e9617f86970cf9 0xada22bc4570c55 0x33c1d54ba78416) (w 0x4f40cb4ba9875e 0x2eb61e187aa9757 0x14ca5d7c1f10555 0x15f25d8c52d16c6)) (q (w 0x2ece4e384110a0e 0xa445dac32707a5 0x2ee65a88532976f 0x2c6a5ddc0cb03ad) (w 0x2c6e2c1857f0a02 0x1a0433d832b0615 0x2efe32086ca977b 0x14c45e0c443085d)))))) (q (q (q (q (q (w 0x2f162718bc38a6a 0x1a025e3c4e10d01 0x2f26270867b0656 0x1a025e5c27d1309) (w 0x2f362708bc90616 0xd6a5e7c2691065 0x74c15e4bd1842a 0x8e410d4bd383aa)) (q (w 0x19525eac5f70bfe 0x2c9c31a4bd7891e 0x10942084b278c76 0x8d4188835697b3) (w 0x2f6e57d821d03ca 0x2f760fe81f51309 0x18e25efc5bd0cd5 0xbb41a14be18c7a))) (q (q (w 0xfb42e7898497c7 0x1134222853297cb 0x14c40198bc097cf 0x2a742bf4bc18a6a) (w 0x2fae14c865497d3 0x2fb65ed803115f5 0x2fbe01880330bfd 0x2eca5f8c6850d55)) (q (w 0x250429a8531084a 0x2fce21285329767 0x15fa5fac0370bfd 0x2fde53184eb0a02) (w 0xa9c1cc81f116b9 0x2fe6066867e96bb 0xe625fdc60b0bf1 0x272a172c2e5077e)))) (q (q (q (w 0x16f433643bf83e2 0x18dc242863a9397 0x20c048876697fb 0x2ffe20d84a28107) (w 0x147a600c0910331 0x4ec3e34c0381f6 0x18da602c8630fce 0x106c2524c078c92)) (q (w 0xeba605c8bf1813 0x2fae5fe863717d6 0x1c2a606c3bd0731 0x1d1a607c2570dc2) (w 0x304645b800f0012 0x217400780090fed 0x7540e982b69827 0x30560f7800f0012))) (q (q (w 0x2a8a60bc05f012d 0x2a8e15c82b700be 0x2a8a609c0131825 0x4c60a4c199752) (w 0x306660c83ae982b 0x106c3f14c1b84ba 0x240078742983b 0x307e3f080130fc2)) (q (w 0x3086109810706b9 0x308e33e8a77121d 0x17fa612c78f0859 0x17142fc4c278b8a) (w 0x30ae19683aa9853 0xada616c0d10cfd 0x17fa617c23b046a 0x14042744c318826))))) (q (q (q (q (w 0x160c4e3846e9867 0xaf41308994986b 0x30e629e8a2a986f 0x30ee12e89ab075d) (w 0xaf2615c3251855 0x180c51c4c3d8426 0x12e620584b89473 0x30fe3e5854b0f0d)) (q (w 0x3106453854b0f35 0x17025f3cbe70c35 0x127a621c6e50e96 0x13945e14c4588b2) (w 0x3126109835c988f 0x15ba625c4ad0b71 0x16743de4c4d8b16 0x16f44244c4f8b16))) (q (q (w 0x314e03189bc98a3 0x18ea5cfc26b173d 0x1a0c5424c5584d6 0x160c06983ac950b) (w 0x30b45aa4c5782b2 0x14c45108110985b 0x2fbc10b82ba98b3 0x31761048b8a98b7)) (q (w 0x97413481d5183e 0x24c0e94c5f8fb2 0x317c15c82b7012a 0x24c3a14c5f8fb2) (w 0x25415a4c61812a 0xaea631c2d10412 0x307a632c02f006a 0x301a633c2d3059e)))) (q (q (q (w 0x5542bf4c6984c2 0x12e620384b898d7 0x12ee25d84050979 0x12f615d806104e9) (w 0x8ec11a81e3185e 0xb5c16c8c1e98db 0x31c6020812a98df 0x249618a80b91249)) (q (w 0xae2639c4590941 0x19c0ae4c7580f6 0x2ca623a8b2898ef 0x1f7263cc4a70b6d) (w 0x12d42084c7b88b2 0x31fe0ab857c98fb 0x13b45678007085d 0x320e12986289903))) (q (q (w 0x236a642c58b0fb9 0x295a643c44d0886 0x32262e28b930fc2 0x82c185800d164d) (w 0x184c2fc4c8b841e 0x1eac1da818a991b 0x183c64585f8991f 0x2a7c1478a3d183e)) (q (w 0x17143ec8ad90c76 0x322e3078660947b 0x3224097899f0d55 0x1fac2e2867b0d06) (w 0x17e43008243048a 0x171460f82710416 0x102c52b499f80d2 0x11142168bb308da))))))))) (q (q (q (q (q (q (q (q (w 0x267c0f1826115f2 0x33c06280cb0fa6 0x1c0698301060e 0x267e03485c50fc2) (w 0x295a644c24306b5 0x205e236840b102e 0x17143ec80690fc2 0xe640c58bac9923)) (q (w 0xa34145839f026a 0x14441858c89183e 0x278c26d867b0d32 0x293c64884630822) (w 0x10ac2148039006e 0x1f643ea899f0e86 0x1a412485c50fc2 0x2794208428d85c6))) (q (q (w 0x17143f087d908c6 0x24141d38429102e 0x17143f087d9051a 0x1c274428d80d2) (w 0x13943a14817885a 0x118c40b499f8856 0x139c3a14bad8822 0x2eb4202842914de)) (q (w 0xa343408a77133e 0x1f843ec863100d2 0x11a43a1428d8b8a 0x295c5418a6f89ce) (w 0x1f8420384250852 0x2a0e2e2828d17fa 0x33c0658bb30859 0x301c30e4bad800e)))) (q (q (q (w 0x10ac4048a4f03c6 0x19ec34c8bad0e86 0x29dc31b846909b6 0xa345fe8a830822) (w 0x2eb62e287d90fc2 0x1b243658593191d 0x135c33d86830a22 0x1402e8067085a)) (q (w 0x278c5d687dd08da 0x2ff431e8a830822 0x1f843ec828d0c6e 0x1a6451e428d8b8a) (w 0x102c53b84d70cf6 0x308c1ab4a3d8b8a 0x187457c82fb1507 0x32242fc4bad83ca))) (q (q (w 0x307c33e830b041e 0x295c2958bad0d3a 0x10b451e84110c8e 0x14006826d04de) (w 0x2b6414787e10fb2 0x2eb62e2828d0c76 0x10ac4cf8a3d14ad 0x267e14685c50fc2)) (q (w 0x205e2e2881714ad 0x196417f82bb04e1 0x2b641478a9f1012 0x29dc2058bef0c76) (w 0x10b42f988170b8a 0x1f645d6899f149e 0x205e14685c50fc2 0x136c33d86991011))))) (q (q (q (q (w 0x2acc3f348098816 0x1f6421688090822 0x18ec56c828f0fc2 0x202640b85c5051a) (w 0x20244de8065133d 0x1714146863b102e 0x20c15f80aa9013 0x1f4440bc2ad054e)) (q (w 0x9244d2826d00b6 0x111c220828d0c76 0x1714404878f03e2 0x267e2738a56851b) (w 0x15041b583570fa5 0x2d8c063812f0f12 0x1a0c52b890f01a6 0xa343a1899f14fa))) (q (q (w 0x10a4223878f0fb6 0x20242038443084a 0x17143f087d90fd6 0xa3636887e6825f) (w 0x1aec1ad412f825e 0x2026205846c86d7 0x267e323860d0821 0x267c30e8405153d)) (q (w 0x19f453b8697133f 0x2b645ea8c1f05f6 0x14034826d04ce 0x17fc11c87e10fb2) (w 0x28f609788db0b8a 0x9c406982170e85 0x1a5c5d2867b0cfa 0x1d0c10b827094fb)))) (q (q (q (w 0x19ec33e80d305fe 0x2a7c34c899e953f 0xa3c3188c1f14fa 0x17fc11c87e10fb2) (w 0x28f409788db0b8a 0x267e38a86dc8c63 0x10442408487102d 0x1f9c3f087d90c1a)) (q (w 0x1f445ea8bef0056 0x2b6412481f111b6 0x295c5b183570c62 0xcc43ec87e10d32) (w 0x7a453e8a9f0656 0x171409785ff147a 0x29bc4f887dc8fa3 0x295c25f87d1042e))) (q (q (w 0x7a453e8a9f0d32 0x4bc2e285ff0fc2 0x18c456c8453147a 0x1adc1ab8bd48fa3) (w 0x19dc274869d000e 0x1f4460f82610a06 0x17fc5b188db0472 0x1f6451e85c5025e)) (q (w 0x204e40987428d6f 0x2ec435b481781a6 0x184435a841108c6 0x205c33e8a770d3a) (w 0x2b6451e87e10fb2 0x1f4460f82650c62 0x236c2e285ff0472 0xc1c5ea4631825e)))))) (q (q (q (q (q (w 0x1ad62ff8813000e 0x99435a86310d01 0x28f43e88c1f04c2 0x236c2e285ff0472) (w 0x195c3f34631825e 0x18c431b812f11b6 0x19c0b2412f8b8a 0x6f41b283e28c63)) (q (w 0x1ade2de85ec8d6b 0x1f4629e853f0f51 0x1e22409c54b0f31 0x101c21748178a96) (w 0x204c44c4a3d89da 0x24fc49047d18fa2 0x14b422289449027 0x29f603082b694df))) (q (q (w 0xd6c1aa80cb0621 0x2eb62178532953f 0x1f6a644c53d0fb5 0x4240984c8f8216) (w 0x9b448a4c91807a 0x29f653e82ba922b 0xaea649c12f0fd1 0x2c5a64ac23f0472)) (q (w 0x82c60a419f833e 0x2eea58bc5d70ed2 0x325e1d683af04d2 0x32662c2857d189d) (w 0x326e0d781bf0ecd 0x1dae2c5876b1439 0x1b8a64ec0df0265 0x159264fc72b010a)))) (q (q (q (w 0x3272285c50b01be 0x172a650cb090706 0xfcc5b145cb87ea 0x2c3e2868b0e96c7) (w 0x1862329c5db0ca5 0xfc43ad46198bb2 0x246600989188eb7 0x3122651c2611729)) (q (w 0x175c3fd4c49821e 0x2f960e88be48ff7 0x27d24f0c00b13c1 0x258c52b49f59256) (w 0x2aee1f58aba94af 0x2c6a349c5d50d25 0x7346074b1b9366 0x32960db8a22981f))) (q (q (w 0x2f72650c1ed1941 0x17445304bdd8396 0x2bb64958aec94c3 0x26604c80050135) (w 0x18d431b806908d9 0x24660f789188137 0x2f3a616c3091859 0x2c2e34bcf801a)) (q (w 0x304e42e8c128b8f 0x329e53b869d0cf9 0x2bea55cc02f1571 0x1c0ae4ca98426) (w 0x16142be4cab800a 0x1714517842c995b 0x16f42f44a2f91b6 0x32c62568764995f))))) (q (q (q (q (w 0xd72659c32706ad 0x1945514cb5860e 0x17e43c7861c996f 0x32ee33c85c89973) (w 0x18dc31a806904e1 0x32fe01b8bba997b 0x330631b8bfd0ca9 0x1d7a661c01317a5)) (q (w 0x22ec004800f0026 0x309661285fe998b 0x331e2e586790b05 0x57a664c685112d) (w 0x98415b4ccb8192 0x333e06483ac999b 0x1e22668c10b06ad 0xc146114c8f991e))) (q (q (w 0x329c107876899a7 0x19aa66ac30515de 0x1a1445b4cd7898e 0x1a146084cd99176) (w 0x2400780130ebe 0x4c0ec4cd999b2 0x336e2eb8009001e 0x74a66ec2f71231)) (q (w 0x140c34d4cdf8026 0x338e34288ca99c3 0x33963e58593114d 0x140e2828503066d) (w 0x57a673c68510a1 0x33a65d483af00ce 0x1722675c26b1831 0x10045614ced842e)))) (q (q (q (w 0x19ea561c3f507e2 0x13845104cef89c2 0x4e409b86e299e3 0x33ce07586e2826f) (w 0x3fa67ac1570afd 0x298a67bc6d90dd6 0xf3c66e4cf988d2 0xea267dc3b3075e)) (q (w 0xaf267ec3cd05ee 0x1b40b64cff812a 0x340606483b280db 0xc14577803506ad) (w 0x83466e83569a07 0x2543a14d05806a 0x342663287429a0f 0x270257ac6e515e9))) (q (q (w 0x14c429a89410886 0x343621585fc9a17 0xbc1ad4d0f8ed2 0xbdc34d4d118062) (w 0x17c4d54d13860a 0x54c67e4d158766 0x345668a83aa99fb 0xf4a68bc10b0f11)) (q (w 0xa5431b4d1985ee 0x114c2c14d1b9982 0x347e08683569a3b 0x32b2690c21506a9) (w 0x2a143664cad897e 0x32b43374a858ade 0x3496087835a9a47 0x17b2693c1591545))))))) (q (q (q (q (q (q (w 0x106c1184d298836 0x1fa409787e48463 0x34ae1768344825f 0x34b66158c2f19b5) (w 0x34be1bd837f19b5 0x283a65fccbf06a9 0x1a44de4a5194a2 0x29cc33f4d3180ca)) (q (w 0x34d612e8ba89a67 0x34de009800903a9 0x1ef269cc2f906a9 0x65c47d8d3b8276) (w 0x34fe129862a9a7b 0x34ea6a0c4b30821 0x92415b4d3b828e 0x3b43cc4d4383e2))) (q (q (w 0x286c3c94d4581f6 0x352650d87a69a8f 0x6ce0da81b30ec5 0x35143c880ef1081) (w 0x4c0048744836b 0x30426a2c8ab001e 0x7ec4614c118026 0x342c2be4d4b90a2)) (q (w 0x23426a6c4e1138e 0x2342226c445089a 0x29ba224c4410892 0x1d6c4f188d10bde) (w 0x26cc4de844d0822 0x1136270857d138e 0x29be008801502c9 0x106c6a7c0910949)))) (q (q (q (w 0x354e07d83469aa3 0xeca6aacbbb0a61 0x56c137863b1976 0x1a0c4eb4cbb94c6) (w 0x275e35589090bd2 0x139c1d9863313d1 0x283a59ec159167a 0x23c26abccd30d66)) (q (w 0x1acc33f4d5984ca 0xebc12482a69ab7 0x357e23186389abb 0x35861b281a707bd) (w 0x358e31b865b1a35 0x2fe26b2cd0506b5 0x124c32a4bf99776 0x41408481d48927))) (q (q (w 0xe0c1bd81108cab 0xaaa6b3c00d000a 0x1d42d14d698122 0x22f26b5c1870306) (w 0xaac47f884b03f6 0x2a411e82da9adb 0xd9c1f14d6f815a 0xfcc2018a569ae3)) (q (w 0xc1433f4d7387ea 0x35de06585309aeb 0x7a44e64d7981a6 0xa6c14a80ac939b) (w 0x35f62c281889af7 0x2f926bfc2090575 0xb040288ca70626 0x2e400e82e30586))))) (q (q (q (q (w 0xd1c48482a7055a 0x16ec420893103f6 0x28446534be58d3e 0x303442b4a119846) (w 0x2f9450882e3060a 0xa7c31285bb0d3e 0x28462de88970bbe 0x18f431086351125)) (q (w 0x127a310c4530b76 0x18845f2c661094e 0x2982310c6c90c7a 0x150c2cc85ad16ee) (w 0x1ffc43486a10c42 0x17862f086011132 0x188636186a507bd 0x1ca42e1847b1595))) (q (q (w 0x16dc36e81db0df6 0x36062a3854316ee 0x36026c1c1af0fb5 0x151c6c18b7715ea) (w 0x1ffc44688690a86 0x360c2da4d859132 0x1aa434285c29b0f 0x362636e8a610df6)) (q (w 0x36241b786910d59 0x36146c385990b2a 0x223443482c30582 0x215a6c2c8990ffe) (w 0xef43418cc9141e 0x6bc6c3c3df0d56 0x19f46644d8b8fb6 0x242435582e30d06)))) (q (q (q (w 0x36346c588409b1b 0x2264302822306e6 0x1a143488b249b17 0xef46758856964b) (w 0x2c926c7c86b076a 0x364636686cf050a 0x1a946c9c2850d95 0x1ca45bb83df03b6)) (q (w 0x150c6c885990b5a 0x22344348d8b0a8e 0x20a46c788990ffe 0x16ec44982bf1b0a) (w 0x365e2ca87289b2b 0x28e26ccc3751591 0x1c8251cc6af13de 0x1b2c34285c30956))) (q (q (w 0xf6c6c485b9050a 0x16642ca8a3906de 0x22344348d8b1b22 0x20a46c788990ffe) (w 0x16ec44982bf1b0a 0x190c36747219b2a 0x170c3a487290b32 0x151c2a18685164a)) (q (w 0x190c2d686cc8c87 0x6fc53245ad87c2 0xb54135877510ae 0x360c1f046439ac6) (w 0x16ec3218d8f1473 0x190e39088951126 0x9241da88f11991 0x215c15383dd0d56)))))) (q (q (q (q (q (w 0xdcc6c6890d1082 0x22642dd81f50c0a 0x7d632188290e42 0x36041eb85e10d55) (w 0x2c940ed87290b32 0x21a42d683c70792 0x7d439087ff111a 0x226444a85470a86)) (q (w 0x29ee1e38a7a8bc3 0x1aac2cc83d71b01 0x2c940ed85e30e52 0x9241e383c9054e) (w 0x151c2f08d630b5a 0x1ffc44688690a86 0x1c8444988990b76 0x16b6321882903ea))) (q (q (w 0x222c2f181571ab9 0x215c592876b0d52 0x28e41da83bd0792 0x7d42d68ca50f76) (w 0x1ffc44686431052 0x2aea0fac7211132 0x283c66445ad8d1e 0x92431545e18d06)) (q (w 0x1c861a188408c87 0x2c523b5cd8307c5 0xef451c4b258612 0x24840ad84e89473) (w 0x25ac6538a5114ee 0x215c1828d0313d2 0x24c41ba87991472 0x357644c876b06be)))) (q (q (q (w 0xef46c0cd8307bd 0x16dc5948d8c9b0b 0x188436288410c56 0x1aac6c385430a8e) (w 0x1ffc44688690d5e 0x18861ef828116ee 0x18f43638c790cc1 0x31e62cc8a609653)) (q (w 0x12b42dc85b70a86 0x181437a87130596 0xa0460c82490c42 0x360c5bb83df076a) (w 0x1ffc4468869053e 0x361442b82bf10d6 0x21040fd8d8c8c43 0x1c826c3c6ab0bc2))) (q (q (w 0x9241d588f105c6 0xf645948a110c56 0x18042f18d81076a 0x215c31088291b0e) (w 0x357415f88991b0a 0x7d42de8897112a 0x2dcc1ce46218b76 0x1c863118285181a)) (q (w 0x1ca412984b10595 0x9ec37a81db0e26 0x19f42dc82e3181a 0x1a0c34786a50b32) (w 0x16ec39086cb0d9e 0xdbc1ea837306ce 0x194502471387b6 0x27a46538a5116c6))))) (q (q (q (q (w 0x2bbc507830511de 0xd7c498871310ae 0x22344348d5d0c42 0x225c44c85bb0ffe) (w 0x28120fac1f50b7a 0x23bc6538b6304d2 0x283c18289e915de 0x16642ca872a8c43)) (q (w 0x1c8636888948e27 0x11a431d41f583ea 0x2dce61183549423 0x28626aec58b1115) (w 0x16646cb4d818a8e 0x361e51c88569b0b 0x24826c4c1f31211 0x21043cc896b14fe))) (q (q (w 0x1b94514836306e2 0xf1c1e583c90f76 0x1dac1af83e1076a 0x361c6c187ff111a) (w 0x16fc3a588931122 0x151c3034d8b83ea 0x29f465f4d8d8d56 0x24c410a8bd10bfe)) (q (w 0x20a46c183df06be 0xafc44885bb10d6 0x7d46c58721077a 0x2dec6c18b76997f) (w 0x22343908899197e 0x7d42df86fb0ffe 0x8544984cbf9b16 0x9ac6c782b707be)))) (q (q (q (w 0x360c5bb8b7b1052 0x215c44a86d11132 0x22443ff888d197e 0x7d42df86fb1126) (w 0x2a7a65fcd8b057e 0xc1c5b94d8b8cc6 0x29f415d80331242 0x22442dd82150bfe)) (q (w 0x1a446214b7383ea 0x24c41ef4c438d0a 0x2dec4148d8316e6 0x1a1434885c10df6) (w 0x7d43ff888d1992 0x24c25b9c2bf1132 0x360c1ef835f1a42 0x365621d86a89b23))) (q (q (w 0x36143ed854711be 0x223443482e91702 0xc4c3724d978ffe 0x225c2e08ca70e96) (w 0x364441482c31b2e 0x188c1428c0d05c6 0x1ffc44686cb0d9a 0x32fc0fa88910b76)) (q (w 0x1b4444c8a3916e6 0x28e642b83bd112a 0x8546328a7d1241 0x36542dc4d9197a2) (w 0x2e043668d850a8e 0x24c44b58d911052 0x1e6415f8b7306be 0x36641f08b7707be)))))))) (q (q (q (q (q (q (q (w 0x21a439088991b06 0x7d444887ff111a 0x11045274b739472 0x197c6c84d958bee) (w 0x7d444885bb123e 0xaa400f82049b2f 0x55c6ae4d9b854e 0x92431183af0d92)) (q (w 0x1bfc6cb88291b36 0x17843cc86dd12d6 0x24c41ba836706e6 0x223444a876b06be) (w 0x1c8444c85bb0ffe 0xf1c1e483cb0f76 0x32fc51c8b73076a 0x183c5cc45e183ea))) (q (q (w 0x53c17e83ac8c47 0x32fc62d8920997f 0x9a412e86230df2 0x22442dd886b1832) (w 0x1d4c6c64d5d83ea 0xb0c62186e50d5a 0xf5444a8d5d1052 0x1c8444c85e1057e)) (q (w 0xf1c1e583c90f76 0x223451c8b73076a 0x80a0fac1f50ffe 0x325465c45e18046) (w 0x2e417a47218bf2 0x2dce1348d149473 0x2aea68ac14f1241 0x1bc0c14d5d817e)))) (q (q (q (w 0x365e0a783ac9b1b 0x367636e86ff1b35 0xbc26cfc4bf0cd5 0x10d45784da1933e) (w 0x16dc2c585990e26 0x1cdc44688690b72 0x2bc627389a88e6f 0x26946d1c26d0571)) (q (w 0x222c58587ba9b4b 0x369e2c2858b0b3a 0xd7c498821515dd 0x36ae04989649b53) (w 0x1eea497c093125d 0xed41e583ad029e 0x36be2348cba9b5b 0xdcc1e480c11b41))) (q (q (w 0x1dac1f08b770cda 0x1ffc446866b1ae2 0x24ec4904da183ea 0xd7c1da8dad1a06) (w 0x21043b583e1060a 0x360c36888991ae2 0x36823b5c8951b0e 0x225c6c38d83071e)) (q (w 0x1b4444c876b1992 0x84c15d476b912a 0x129c5a24d879a22 0x1a9c35185b90d96) (w 0x29f40f885e90c02 0x36444488d871242 0xd7c498879911ce 0x22640fa83df1b32))))) (q (q (q (q (w 0xef43b582bf0da2 0x1a9e44a8d8310ae 0x26741158285134d 0x16545bb83df0d96) (w 0x225c6648b2d0b16 0x1ffc4468d830d4e 0x1dac368889903ea 0x1a9e44a8857077a)) (q (w 0x1c4c3cccabd0b69 0x2ddc1ef8d810dca 0x22344348d83134f 0x364636888990ffe) (w 0xb041618857077a 0x22543b586a71052 0x564542888a8d4f 0x24845b58da7026a))) (q (q (w 0xadc018886b120a 0xafc353826b0572 0x297c4454da18ed6 0x1dd42e28cbb095a) (w 0x36846d58da500c6 0x1dac15f826b0572 0x188265dc6a71b06 0xd7c6d489310ed2)) (q (w 0x360c3688cbb07be 0x3642310c8950d4e 0x188441482c10586 0x16d2310c8950ed6) (w 0x24c66c287290a86 0x21a439b8d810952 0x2e046c186d11132 0x363c41482c30dca)))) (q (q (q (w 0x22343b582bf1126 0x18841e387ff0792 0x26245944737912a 0xa841a149898d86) (w 0xeac414884105c6 0x18a41248c1911e2 0xed41ea87371312 0x22640fa886b0c42)) (q (w 0x360c3b582bf0da2 0x1eea310c8950d4e 0x167425f888b18fe 0x1e6433585850b16) (w 0x1a9c6c181f507be 0x225c36888991992 0x76a0fac8950c42 0x1b246c286ab045e))) (q (q (w 0xf5435689890a8e 0x33240fa83c70792 0x1dac15f8d830c42 0x22643ff888d10d2) (w 0x1b520fac8950da2 0x82c64646218286 0x1bd637a8ad28d4f 0x357a39bc2bf1219)) (q (w 0x104208476b8c8e 0x1a0453b84e88f33 0x1eec2ce8b709053 0x2b4e03d82ba9083) (w 0xad2594cd8503b5 0x3dc36a4c8d83e2 0xf0c09d839a9977 0x17b421b86089abf)))))) (q (q (q (q (q (w 0x4fc3104d8f8bd2 0x32ea6c8c6dd0c43 0x151c2d94cbb81e6 0x369e12983989b43) (w 0x19b26d4c6fb0b7d 0x1d240ed85bf0d12 0x36c62bb863a9b5b 0x36ce04580850dc1)) (q (w 0xc2a6dac24b054d 0x6d43ed4db781a6 0x162c0a38a849b73 0x36f66c28b809b77) (w 0x36ee0a3892d1b75 0x153a6dfc2610c71 0xa9a2a7c6f70e82 0x1bde4838bdd0586))) (q (q (w 0x2cd23a0c4b318f9 0x2cd61ce8399017a 0xd5453e8c651775 0x19c263ec21517a2) (w 0x40c4904dc18b7a 0x29261218a489b87 0x18826e2c1c10311 0xab40cb81990046)) (q (w 0x1d4c6c74dc78122 0xd526e5c6e51b93 0x23ea6e6c327065a 0x36cc5c04dcf8122) (w 0x2c561838b149ba3 0x1f226e9c0df07a1 0xd9c3d94dd58d0a 0x376653a82f49baf)))) (q (q (q (w 0x26d26edc58b114d 0x54c67d49b584d2 0xecc14583d29bbb 0x1bbc0a64ddf875a) (w 0xfac2914de18db6 0xaec0c84de387ce 0x1ec0f882a51bcb 0x2f46ec4de7857e)) (q (w 0xb241f14dd9839e 0x37ae2c586cc9bd3 0x2682325c64b0c71 0xd8436e4ded8836) (w 0x21c0468de09bdf 0x33fe1358cfe9be3 0x1e12325c2650c95 0x37ce5b885b50a7a))) (q (q (w 0x16743e58cb1169d 0x12b43c04df39be6 0x66428c84a29beb 0x184c2fe4df78b72) (w 0x37ee15f83e09bf3 0x6626fec50d1a25 0xb3415c4dff8102 0x2443e94e0184ba)) (q (w 0x266423e87909c07 0x6d4078878888fb 0x3bc6004e058a2a 0x7bc0078d369c0f) (w 0x382628b856e9a6f 0x327a705c1fb0555 0x133427984750116 0x10e42b785711756))))) (q (q (q (q (w 0x4f42c685b70b6a 0xb5c16c89189757 0x21ec4088baa993f 0x383646387c5115a) (w 0x38262da8e090329 0x16d40ca85690a3d 0x38464b188b69c1f 0xd52608c8b71821)) (q (w 0x162c3bb4e1383a6 0x385e1e587c69c2b 0x1f1c70cc13d1145 0x246469b83b29c37) (w 0x387e2568a5e9c3b 0x165e2cd85970e55 0xfac4368a1510f5 0x2ebe5d7835a8b37))) (q (q (w 0x3822710c3cb1659 0x9246034e09828e 0x6640738bae9c47 0x2a7e1078a9e975f) (w 0xaa2712c433044d 0x38a60cb8e27872a 0x38ae2ea85d10d51 0xf8c0f8835f06b5)) (q (w 0xd9c1ef4e2d8556 0x38c63f587d31c5f 0x38ce44580fb1085 0xab271ac1411305) (w 0x83c5774e378492 0xfd41f785f69c73 0x38f613183ae9c77 0x57a68ac1531a29)))) (q (q (q (w 0x225a71fc005000e 0x1ffc44587bb1756 0x2c2720c869111a 0x29ec3894e43894e) (w 0x391e19589189c8b 0x612724c1471075 0x374c0c24e4b80ea 0x2e843184dd38312)) (q (w 0x3840c24631892a 0x37c0944ba18b3e 0x384e0eb8e129c9b 0x38a24cdc99b1191) (w 0xdf45884e29835e 0x40637581009623 0x3342375ccbb16f5 0x4b2727c37905f6))) (q (q (w 0xe546e34e5181be 0x6bc7148b7b032e 0x2a21cac3b70122 0x192414e4dc780de) (w 0x18e2714c07304ca 0x8d42fc4e5388da 0x18c631881889cab 0x52e36d86ef0295)) (q (w 0x1bbe0db81bf0ec9 0x368272bc5bb0bd9 0x2a442b74da18956 0x14f43574a918ae2) (w 0x13c3704e5986ce 0xf3c1e68c1e9cb7 0x375e6eb87ca9cbb 0x158e2b183671989))))))) (q (q (q (q (q (q (w 0x3c00480130eb9 0x286629d8a189cbf 0x3c00480130eb1 0x200c43689289cc3) (w 0x21fc4944e639136 0x2b2732c8151162 0x8dc4854e6780f6 0x39a62c588a09217)) (q (w 0xa5e1e882970309 0xfd400883f1164d 0x39b626189829cd7 0x148428e80bb19ed) (w 0x27fe2c689fe99ef 0x117e0a2845f0ae5 0x32ba737c2891a6d 0x21043ba4e7183f6))) (q (q (w 0x21065b887768eeb 0x32e2739c53d0d59 0x12fc50a421b8436 0x1fac09d89769ceb) (w 0x23124bbc8670f96 0x160273bc86304a6 0x2443ea458188a6 0x39ee0d18a089cf3)) (q (w 0x39f60d781bd0f11 0x383e29f80ef1c1d 0x22fa730c8b31cc1 0x152c4334e7f8836) (w 0x1e142a587629d03 0x3a0e2da85b7095a 0x6cc3c381bb0ec9 0x2db41478ad88367)))) (q (q (q (w 0x1d9674087928377 0x1f1a740c59d0f95 0x162c7414e858b3a 0x235e46b85b49d0f) (w 0x3a2644c8cc90d99 0x60c0c4850f01c5 0x3bc54681948a1f 0x14fc0d485b50b0a)) (q (w 0x3a2e01789d8951b 0x13ea746cb8514ad 0x310462544fb9bea 0x3a1e7418e871c2a) (w 0x30fa747c5f50a69 0x168a73dc7651cf6 0x113c2b24e918912 0x43408781d89d27))) (q (q (w 0x25de4bb88c89d2b 0x65a74bc4ad0f05 0x3a6604282ad00a6 0x29b457d803917b5) (w 0x2a7e0f28a9e9d37 0x17da74ec6850d95 0x9bc31d4e9f8bb2 0x246400489d09d43)) (q (w 0x7bc0048cde9d47 0x14a44ef4cdf801e 0x4f442c4529806e 0x42c1ad4ea58f6a) (w 0x4b4282895e9d4f 0x257e0858cd10a62 0x232c4628ce31395 0x3aa670688a09397))))) (q (q (q (q (w 0x37825d7c07f175d 0x8fc2fc4eab8996 0x37cc3ba4ead841e 0x397e3e08e5e8eeb) (w 0x16d42dc859d1961 0x3a0c2ce8c3e9d5f 0x6ce0d98e839d5e 0x3ac63d2853f1129)) (q (w 0x1944327848b1af5 0x35ee6a388668c9f 0x124a759c4e11571 0x1764226429b8536) (w 0x124e1e68cbe889b 0x3812497c2cd125d 0x32c6674cbf8672 0x294617b8a50999f))) (q (q (w 0x2fe259ec3091679 0xb5c7144bf9800e 0x32ce1968cb29c0b 0x310a552c5d31549) (w 0xc246994c4383a2 0x1bd62e986f49a67 0x274a388c9b30e21 0x79466a49d3839e)) (q (w 0x19ee2e2867a99ab 0x38125fcc01517f1 0x17546214e05879e 0x2eae0d18baa9887) (w 0x2fda714c4ad0941 0x102c5724eb580c6 0x2b9661a84eb0a02 0xf9c4418b5910d1)))) (q (q (q (w 0x2ae40198bb89d6f 0xa3e1478d369773 0x2982144c28904e5 0x18fc32084c305d2) (w 0x16f4641866b0cda 0xc1c63b4c838d0a 0x3ae6340857d0af2 0x33026f1cde310d1)) (q (w 0xc0c0eb4ebb8532 0x3afe10a8cb89d7b 0x306242bc53d10ad 0x2d32561c26b1586) (w 0x256463e4b4d8006 0x16746ea4c7d842a 0x1ed2760c6cf0d96 0x100c5294ec39446))) (q (q (w 0x104c5504a5387de 0x3b1627085789543 0x300255ac5371569 0x278c52b4ec781ce) (w 0x125275cc4e11d72 0x12f415b407180e2 0x1be429e8cc4897b 0x233429e88949d93)) (q (w 0x215e42b88669d97 0x28242de80e71555 0x30fc3c487a70f46 0xefc2f64aab8a6e) (w 0x12fc2098671077f 0x347a766c5310a66 0x97469b4ecf8606 0xffc1f98a529da3)))))) (q (q (q (q (q (w 0x294e2de8ecc87ff 0x347a769c20714f9 0x2a8c6294ed5860e 0x368a629cd310572) (w 0x7546604da38126 0x24f6086893c9983 0x329a10ec2370439 0x284c76bc76914a2)) (q (w 0x273c4ec4a13860a 0x4344e84ed9860a 0xb7c5864edb8606 0x1bc6e242df92d6) (w 0xb7e08182de9b8b 0x29ec76ecb8107c1 0x3b7e2da87131b0a 0x294a409c10b1025))) (q (q (w 0x54c5094a538216 0x6dc0d787430f56 0x7646698e129dc3 0xef44324ee39ae6) (w 0x1a943428ee587be 0xd740698afa9dcf 0x24c03780ac9dd3 0x273c5864eeb8382)) (q (w 0x2eac3d349cf8606 0x1e543c487870f36 0x2302776c79d0f16 0x1f8c3e1889f1756) (w 0x2eae40688771152 0x3bbe1d982490551 0xebc1d6830303a9 0x370e0858dc29de3)))) (q (q (q (w 0x1eaa720ce410fb5 0x29b42be4ef382a6 0x36c0e081289deb 0x3be629881f49def) (w 0x1e3277dc5370a7a 0xaf277ec0c91b86 0xafc53e4eff86a2 0x42c73d87889e03)) (q (w 0x23646204e7b81ce 0x39c08587890eca 0x3c161368a109e07 0x323e0738195191d) (w 0x60a409c8130f19 0xc0c1d94f078382 0x45c1c64f0984d6 0x204c70981dd03c2))) (q (q (w 0x1eaa785c51507fe 0x36340dbc1b7035e 0xc441938329033a 0x3c360d787e29b1b) (w 0x264609689910251 0x53c787c1af0e85 0x28643954f11836e 0x3c4e00e80f50dc6)) (q (w 0x396e0ed801d1cb5 0x62a78ac3b51de1 0x2b745e14f178652 0x16d455a856e95bb) (w 0xcbc093838c956b 0x2cec1ae80d5040e 0x43418384e51daa 0x6540738ab4824f))))) (q (q (q (q (w 0xe6c0738a869677 0x2c4a543c1951486 0x1f743ed87e90a7a 0x2eb276aca130fc6) (w 0x2eb6276840709fe 0xb8c25f898b0cdd 0x1e2408589d10a62 0x1fa42da85370a96)) (q (w 0x152c68b8ecc9e33 0x1fa44ae85b50a6e 0x18dc32d8da49a2f 0x1b4c78c82691a2e) (w 0x321468bc5c90fc6 0x36643c44da59daa 0x9a41da8ed90216 0x369418283b3075a))) (q (q (w 0x301c68c4da59daa 0x346613783b3075e 0x3b560e781d10ce1 0x3d420c872b0dc6) (w 0x131c5ab8b5901f2 0x133423d8b5e9e33 0xf1c54986c90cda 0x22344348e891992)) (q (w 0x14f40fa4a93912e 0x288c3de4e89943a 0x3c6e744888b0a7a 0x19ac30180c116bd) (w 0x165434286a90cda 0x16f42da8ac716ee 0x21b41c783391142 0x222c29e889f1136)))) (q (q (q (w 0x18f41da8e9c9e3b 0x3a7613786371452 0x3a244528f1b1e3a 0x1f2278dca130b92) (w 0x152c09e8eed14a6 0x313c2da8b3b0a6e 0x2eae0c88bab1c1a 0x1f0c3e48a530f89)) (q (w 0x14dc2a5813d0f0e 0x346462785b51676 0x3c6c6d286d30b92 0xe2c1af8bae94a7) (w 0x3b1c7664baf858a 0x2b5a706c5370b7a 0x3834456887b1cd2 0x62a56bc5470a86))) (q (q (w 0x13b428283cf0a02 0x27442988b1119ba 0x62e037810b0382 0x3445b87830f4e) (w 0x23540c5877c9c1b 0x2ebc7068ad71156 0x64450e85370a96 0x294c78d8da5001a)) (q (w 0x1df60498b8e8317 0xae410382cf001d 0x6643cf807b057a 0x14ca56bc0e70216) (w 0x2b5c2988a3d947a 0x1b4c50e85370a96 0x33f478d8da5001a 0x62e529818b04d2)))))))))) (q (q (q (q (w 0x37aa56bc03f0155 0x28745218e0d8d4a 0x62c5298a29076a 0x3b1c76c418b9b4a) (w 0xc141d982690322 0x2f0a0c5cda50316 0x30040738ecd16a2 0x294e2de889f114a)) (q (w 0x343698d191d52 0x346644f88a50b92 0x22940068a531141 0x369478d818b113e) (w 0x369478d8d191d3a 0x294e0c588a50b92 0x34663de8c4f1c41 0x2cb439a8595099d))) (q (q (w 0xea417883b50e32 0x19b433582e30182 0xae26d2c685071e 0x22846b1c9a51ac6) (w 0xce45bb8da50b7a 0x2294529882b04d2 0x227c78d85150b92 0x2a4a0c5ca130316)) (q (w 0x151c44888930b7a 0x16d42db853d0a86 0x3b6c7854a53989e 0x16f454985b69b4b) (w 0x224444b88930b16 0x287429e85430a8e 0x3702734c3391527 0xe3c7344dc1898e)))) (q (q (q (w 0x2b52734c18b1b4a 0x21a44468cc90b16 0x14f42a1854715ab 0x3694734861f143a) (w 0xfc40eb4e698316 0x3c2413583b30c76 0x62c2e48a931d3b 0x39a67348339071e)) (q (w 0x3b3c1af8f1507bd 0x62c73483ff1e16 0xecc1358ed69cd3 0x1a0c6f54ea9860a) (w 0x3aa476c8ee317f2 0x39a418283ad076a 0x180c76f4e698316 0x27bc5bb86a906e6))) (q (q (w 0x222c29e8ed78d0a 0x226c436882b1b4a 0x22940c5889f1006 0x180c5af4eed9cd2) (w 0x2ddc2ca86a90cda 0xce42da8ac70d0a 0x2cc44d886d071e 0x3b32563c89f0b7a)) (q (w 0x14f4620888b1b86 0x22842de8ac70a6e 0x17244528eed1d3a 0x39a40c58805113e) (w 0x1f741ba8a42958f 0x2d5416f83b50f36 0x39a44028ac71d52 0x18b8316))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(33,7822338328240803946633),(54,44531004028663239178086170507574640650),(56,71334740861516989502693515),(65,9664061455),(76,11678122127),(77,1062978719844090060),(110,64383048328715367900954771),(128,118477903405421912725274630),(147,74962366902101368617779347),(151,127001244287006),(155,123615100178952994481725446),(165,1338782645162543749576811622776838),(176,119859250954395),(177,125903880405126),(180,9135411188751258165245873797788206449078548275226),(181,12214255649),(197,5030607100017042615589632507584544),(200,1425454),(207,247715023881977881),(217,136349912072336),(218,963870386016215063),(219,1277985),(221,1094503917571096749),(228,80273610948643),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(250,1753174),(256,1058466873409495179),(257,10847144907794660253702),(258,10847144912192706764806),(269,614090803558139169737283010694),(270,1035923583015133318),(271,1035927981128999046),(275,102158438020457321854566470),(280,2312449737668461176812097617018914),(299,10994520702001000833034),(300,2150183021712667094620374800023562),(301,10994736881380184383498),(312,837765199746654346),(313,1053937981860438154),(314,1053944578930204810),(315,1053944579064422538),(324,1053939631262097546),(326,2039838),(327,1067478468093370536),(331,544750745893543643508466991252),(333,16108069005),(344,100067437764751),(366,131953275027600),(367,69520134534379144507187334),(370,32439284441130),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(389,837769598330101906),(390,1089973376620331187),(391,1089971177462849682),(392,1089973376486105234),(398,100061665755190),(437,1121524412602171542),(443,614054529363309102598229131288),(452,136351858475160),(453,30789479956497),(458,30225580735335475045482527),(479,6752183927553227538483),(510,14794739153262386675778),(511,136353871847607),(529,12027736550504451858438),(534,117661167575174),(535,126457260597382),(543,6241755206),(548,1094495120404390089),(549,127007620407462),(550,1094502817254269082),(555,59380809179178),(559,481935193410887691),(560,12175328519691929477130),(565,128657491853515),(566,119860459298954),(567,128656552321162),(568,128657491845258),(574,136351656902713),(585,102816485187731),(604,14295900304),(605,16107839632),(606,8633913992795529773222),(608,2028466291749516060052333485178886),(615,12470404365078758055954),(616,12470512451469814947858),(617,12470512453668838203410),(628,981902380739747986),(629,1089988771796639890),(630,1089990970819895442),(631,1089990970954113170),(637,8855405544759257858080),(641,7859263338288086687922),(645,9150562451642387767445),(647,465519862336850895076083253388),(649,73752592532275843088703636),(660,14564253847),(663,972895731106103367),(679,2434136767347830231678982132613144),(688,136354006220952),(689,9150404814659709632569),(704,990912328638873675),(715,15052993575241854238749),(717,128657490935875),(722,14832844956),(723,1094495120471548054),(726,2454461274469120495468819977404434),(735,194620672491619),(736,194621209362531),(737,194621209395299),(739,68613440138143526198296711),(740,16242229475),(741,16242262243),(752,10847144907794660253719),(771,1621353597059530792),(772,1621361843598065704),(780,1080992019110232231),(781,1117020816129196200),(782,1117024664621220008),(784,117570471193471488694116358),(785,1085494518957334697),(792,39216688545572550453213186462837874828),(801,94015492808778),(802,1639370194860736556),(805,1058458625931436205),(807,8855504637145870639246),(808,131957302050988),(809,130307833176236),(810,7932973744041330139274),(829,1099011915513651410),(841,297140974714950986839901093940),(842,1121529913046393045),(845,134706416484532),(846,136355885252788),(851,1121523315976298665),(858,3691380761),(859,517972787932479526),(874,14351864145614343323654),(875,66528171671602),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(885,16616688722534411586584996290064736266),(887,10470162465),(888,3350811),(889,247603725700719154157431570448),(890,32947139636544433371283490),(891,1271282689268105665773014433680436027744993290),(892,963869287847886934),(893,3187043),(894,133606032556210),(895,3186983),(897,1058466873409249419),(899,3186987),(900,32887555829238513279856572366180244096503817838664),(902,3350827),(904,8412701696994047139994),(905,1837523629790265410),(906,3186995),(909,3350835),(910,8966104026352293486731),(911,80273610948675),(912,74962256293718159898493070),(913,3187015),(914,13318999609771288756258),(915,3252579),(916,14942313105852063088706),(917,15052993570294320398402),(918,3318091),(919,70124486732194071539032209),(922,3318099),(923,11878752312),(924,3187027),(926,80273610948709),(928,8892357580805304238225),(929,80273610948638),(930,1035908187906162790),(931,1089951383434608754),(935,2454458794962264474872132001169474),(939,8670960626972128403595),(940,131951194357894),(941,1026942225639629000),(942,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(946,1116994972370542650),(948,15705358563),(949,1085496717511073962),(954,1117010365802217504),(958,1085463728873414795),(966,684627416971264024),(967,127008761258150),(972,68916594056362102688456841),(983,136355079839911),(999,136355885326525),(1000,136353804386393),(1014,74962440756647601322213550),(1015,98410049232918),(1017,819735405792378934),(1019,837749804301860922),(1021,1090000867430719627),(1022,2080587793),(1024,14315123807345938333762),(1026,981864992377716826),(1028,119861063278730),(1029,64080595611984007657504902),(1031,3357699279667662995487),(1033,64986514970218716728049688),(1035,83571004612638),(1037,481941791085092944),(1039,837771247530205330),(1041,136355885252797),(1043,73450951463264434129682626),(1044,8966135553199758000274),(1046,118211594469399),(1047,1040450275608019079),(1048,1089975025887764626),(1049,8929066404872709161106),(1050,972895730502123655),(1056,981863889778720800),(1067,1117010367815032890),(1128,1094495120471548102),(1129,1026942225639678146),(1130,1117019161626460249),(1131,1117024659184517152),(1132,409860003831472150),(1133,1094503917638443206),(1134,8412692696941886718105),(1135,5906235423),(1136,100617260548153),(1137,614091710584585833374241325254),(1138,1026940026280878283),(1139,1094475876802961555),(1140,73450766883216111613165715),(1141,1058448728514674830),(1142,463901001410535466),(1143,1094477526137757846),(1144,1094478076094898346),(1145,131951864815675),(1146,1058439924568932382),(1147,101167351095319),(1148,1040450275608043655),(1149,409860003831472142),(1150,50031738740750),(1151,481917598943272974),(1152,6862670706971515273230),(1153,1044962120431952007),(1154,8965991420966902775942),(1155,282280554095039643588122443794),(1156,66524144877606),(1157,126455515504777),(1158,3959881776),(1159,136355885252793),(1160,118211527385238),(1161,126457864577158),(1162,1062978716488294539),(1163,1085496714558021771),(1164,1026919683100868776),(1165,3959881760),(1166,3959881759),(1167,1044962122311065775),(1168,963850593868234838),(1169,55314591967526261657600136),(1170,1378133375638200343),(1171,707150362641645626),(1172,2028448957264014187371642338213922),(1173,14765744323),(1174,98410317701146),(1175,96218878451851),(1176,122408203798448790661775392),(1177,1040432131183337622),(1178,1117010367546597430),(1179,16309330098),(1180,846779546229497995),(1181,103366643826827),(1182,986407080079843475),(1183,7932924192900087103622),(1184,14430003350),(1185,1062978718233223343),(1186,8486475169637500256450),(1187,1094504467595583658),(1188,1094503917571162290),(1189,1085494517078286505),(1190,121508719665298),(1191,1044962120432017583),(1192,1040432130981970062),(1193,8929260079443331440723),(1194,3221487645),(1195,109413756493959),(1196,15503745190),(1197,1053905541636317214),(1198,1089999759597133854),(1199,65289927187904618030137497),(1200,66196252509633430609363084),(1201,16309330130),(1202,842269899086741643),(1203,972895731307430035),(1204,118211795427475),(1205,842274297670213779),(1206,58829979664410),(1207,914334090999840907),(1208,72846304000435343800713352),(1209,129206173802669),(1210,481918149437284378),(1211,9150639005137793646639),(1212,6494024117452704669832),(1213,118761685803158),(1214,65289669010057027776749704),(1215,130307833036972),(1216,102816753819802),(1217,2028448957264014187361744988487686),(1218,2028404384168011861222355525255174),(1219,2170465435547780508135207559380998),(1220,72844274430690835927859232),(1221,136347294523422),(1222,102816283836477),(1223,481917598876090382),(1224,455612715245090992391564951686),(1225,1117021357562339383),(1226,8633913992245169733770),(1227,121510196510876),(1228,136349642858551),(1229,9150639005139001606187),(1230,102158511920029105136517204),(1231,11326751249810657181730),(1232,463924642386993199),(1233,129207784136843),(1234,129207784038539),(1235,299611715087792850154199203872),(1236,990912328639144083),(1237,103915594293390),(1238,96218677321870),(1239,517946946456313882),(1240,788222854663643278),(1241,14698438810),(1242,846779546028187787),(1243,7416487435123968778406),(1244,131951059410991),(1245,102816283836459),(1246,1094495120404332698),(1247,118211594215559),(1248,8412710712439907877058),(1249,8412710711340798976150),(1250,118211594494102),(1251,120410617782426),(1252,1080963428250878096),(1253,8929305124236973367346),(1254,136351858401432),(1255,69520134534379144305860742),(1256,8486326530506415587462),(1257,2028404386284037923462673126735878),(1258,32439351377949),(1259,73446708122085549928800294),(1260,1094477526070509718),(1261,100617260679225),(1262,1094477526070542490),(1263,119311374540934),(1264,8412683683694915035271),(1265,133605831188693),(1266,1094498968963555482),(1267,8154384215269987958920),(1268,1094498968359362743),(1269,124807925784691),(1270,3959832602),(1271,66528171720760),(1272,6107578442),(1273,247615514018863101733507317766),(1274,1053963273782313164),(1275,3758358557),(1276,1040449725516931207),(1277,8670992143371883397274),(1278,109412682498185),(1279,58829979246621),(1280,66528171753560),(1281,571997214079711165617330774162),(1282,134702725243050),(1283,17594266632209),(1284,265729972281516054),(1285,68916704768357243251392650),(1286,6107512858),(1287,1099011914909311159),(1288,1058470171944239243),(1289,74962366969657562588463243),(1290,58830046847058),(1291,1085494518957400233),(1292,5839069216),(1293,66526627758105),(1294,6107627552),(1295,1035925232752582790),(1296,118761685926023),(1297,5905842205),(1298,100616656593031),(1299,8486331036855090659496),(1300,1058449279075721355),(1301,56630755123282),(1302,55616491349509745386070151),(1303,8966176093294126874824),(1304,63475173277808086433841299),(1305,16617155289764583561958767352223170594),(1306,62870046267194771252543623),(1307,6174736409),(1308,11289920815357093109783),(1309,396364600662482975),(1310,4908912642396202648348749385056390),(1311,7248511035),(1312,391843406298734618),(1313,4026990623),(1314,950360688727310483),(1315,1121529911972389045),(1316,1040455771153162409),(1317,1121523315976364201),(1318,1121529913046130869),(1319,8560329705974331408578),(1320,8966135536155247419546),(1321,22655974087340532602529637947527884444049233854496),(1322,1058466873409683661),(1323,1117026313418997970),(1324,8929070911221921120426),(1325,7785513019),(1326,73753441105024531137265723),(1327,6107562016),(1328,2454431560583041301546289728946210),(1329,986403780672577675),(1330,3959816224),(1331,128101225758808),(1332,69520060747405050101547142),(1333,391843957598208031),(1334,1035943925054292115),(1335,119859855179931),(1336,8633918497494601515146),(1337,1053958323832209555),(1338,11326598117525976858630),(1339,133605831123122),(1340,1012661248707141040763291418634),(1341,1842027227269890082),(1342,96768768655499),(1343,1040432681274515591),(1344,12507189738243388162054),(1345,9150679559526484951190),(1346,8965919311140156309530),(1347,6751778579393078878234),(1348,120960977158227),(1349,120960976576539),(1350,120402361966617),(1351,118761685434439),(1352,284756435575738605669514952710),(1353,41210976791881935280197873068109381664),(1354,7785381917),(1355,7785373725),(1356,66528171745309),(1357,16617195862012337758510131421869432850),(1358,1080993118353596618),(1359,8929264565456276480169),(1360,118761684787223),(1361,7158129430352400441490),(1362,32947139672586426409041964),(1363,287234129338191203542279716930),(1364,259998239548003133278107533346),(1365,2765621836833256719039871279576584653195444248),(1366,116004383023174),(1367,120410079993883),(1368,120960976511003),(1369,1085496717980950733),(1370,7932775542222854815770),(1371,103366642786331),(1372,118211594018951),(1373,282280555275775397087943393298),(1374,544986138419888185),(1375,127558852821031),(1376,13282200732404309229640),(1377,8855495604659660652719),(1378,74962366992199753001500882),(1380,4026990617),(1381,66528171884636),(1382,63775701311520),(1383,8929206035155875692742),(1384,118761684885527),(1385,96768768655375),(1386,4908872998994435548313901324632096),(1387,62870636635067122243977356),(1388,1094504467595583690),(1389,1085494518957662409),(1390,69521167403406490212196378),(1391,1121523315976626377),(1392,8966203116541158547657),(1393,972895730301067417),(1394,73148646149317537614151818),(1395,1044962121573015718),(1396,34458149440711615975153682),(1397,11878727712),(1398,73148646153823890047664332),(1399,1094477526137757862),(1400,1094495670428459155),(1401,62871706699349633019265160),(1402,2028471242602572963445848871862306),(1403,8412710713539151020189),(1404,8560329705972183711912),(1405,8929061901822569136274),(1406,1121523315238314134),(1407,12415533088),(1408,517961790601289747),(1409,9187505488733838868674),(1410,71032730754029767500349595),(1411,1040450275608289415),(1412,9187505488733100589209),(1413,1094495670428213395),(1414,842273746773524627),(1415,134706416558269),(1416,65288746528717261354746001),(1417,517970588104065111),(1418,1094498968963309715),(1419,70730536080009972552138919),(1420,130306826453197),(1421,8412701700842472407194),(1422,1094478076094898330),(1423,1121529911972421813),(1424,53199119357155448965939336),(1425,73450729886136926427529384),(1426,1094498968963342483),(1427,8670987639222433071242),(1428,247616118039010507887974088738),(1429,63228495716405),(1430,66528171753532),(1431,118210788769875),(1432,544992186337779753),(1433,391843406298734606),(1434,2312442300960211771139970346336296),(1435,2434171435411844410366175868420162),(1436,8966176086144348250251),(1437,7932514332890752081946),(1438,8966176086144348250259),(1439,1094493471136465043),(1440,136354006221005),(1441,3357699267022003896351),(1442,1085495067505197165),(1443,1117020815256895700),(1444,851282596369686674),(1445,1094477525197996179),(1446,1338782651207984607975840436797446),(1447,66526292607008),(1448,1089990971155439762),(1449,74962256293719262833090758),(1450,1094478076094660755),(1451,517963990832963606),(1452,517963990832963654),(1453,73449401725068866288173190),(1454,55617339480852336189235242),(1456,1117024664621359281),(1457,116009685147786),(1458,14831779872),(1459,8892389100502855794830),(1460,846779546028163211),(1461,1058448728716075162),(1462,1094503917571096746),(1463,58830046847002),(1464,6174277649),(1465,842270998598623371),(1466,123615100291544634567647238),(1467,8120606752),(1468,6174449696),(1469,14315123789751940145186),(1470,122407096840658888262115334),(1471,32439150051353),(1472,14905419600110645796898),(1473,102816485294234),(1474,133605831155925),(1475,100065222467638),(1476,16711598134),(1477,792729752825897095),(1478,8117553796212875042963),(1479,1085463728873414798),(1480,1058449279075868826),(1481,1094503917571219669),(1482,1085463729074946190),(1483,1085463728604979342),(1484,1044962122311000233),(1485,66196437098682903925309578),(1486,58830449500202),(1487,8670987648018593210506),(1488,66196547657538609962229900),(1489,601707171482019217629267410998),(1490,1121529913046163637),(1491,1040428282691272873),(1492,103366643761299),(1493,2698708711537370375007082708890334571830444063),(1494,599232500292500700294515146886),(1495,824184572479791121),(1496,7969961822627082592394),(1497,69823878784448976383066262),(1498,103915862720668),(1499,103915862761628),(1500,73148055835457595490033799),(1501,873796744135131270),(1502,8966135548799832473746),(1503,63778855551021),(1504,1035946125889290383),(1505,1035946125889290374),(1506,8486488680432355401862),(1507,1094498968963571890),(1508,1094498968963571893),(1509,16616688737389691836617105506075492358),(1510,73450582456316567458594962),(1511,8929066404873044705419),(1512,1040432681274695830),(1513,7158124910807975280774),(1514,8523413684433464967302),(1515,131957301944492),(1516,69823878766432928203858114),(1517,599232499111764944048062873734),(1518,2089335797133173826439968242941962),(1519,522480785875066962),(1520,129206173646957),(1521,517946396499173414),(1522,8892393620595223904326),(1523,9150634525731381903510),(1524,8855495625552529277082),(1525,8855495625550381531290),(1526,599232499111764944048062873743),(1527,127008760782983),(1528,66528171851832),(1529,1040450275608436886),(1530,1040455769877831815),(1531,599229175598864247485581377675),(1532,1099011909875818634),(1533,1121528813870399654),(1534,129207784546474),(1535,56630687957006),(1536,25840670990358),(1537,396364601467789343),(1538,131953878859803),(1539,1085496717980573866),(1540,56630687907854),(1541,1080990360245190670),(1542,3959832618),(1543,163425616307353245215308726278),(1544,1089970077414260850),(1545,837768498281513018),(1546,8412526042313250930856),(1547,85221816000646),(1548,7158183480145401471146),(1549,7158183480145401471149),(1550,126449676247070),(1551,98967590600734),(1552,824256600088977543),(1553,1117026313418776754),(1554,1040455773099180166),(1555,1094503917571063974),(1556,1094503917638443174),(1557,102816753819818),(1558,1099011912359174291),(1559,101716571013289),(1560,127008760971335),(1561,995415378779332754),(1562,1053962723422060682),(1563,6862977020473640075402),(1564,66527366406226),(1565,842269349196808334),(1566,824254950485901447),(1567,1116978479696125980),(1568,1117012564556595289),(1569,4464639043075850993704),(1570,58829979648070),(1571,8966153565944704819334),(1572,968374537145409671),(1573,5905842193),(1574,6107578394),(1575,14631010397),(1576,8486321992267675230262),(1577,601705055714292461339875098763),(1578,1058470170803527855),(1579,986399381686542483),(1580,7969961829223346929810),(1581,1040455770549117063),(1582,792729753027223687),(1583,56523923687580200839815198),(1584,788210208870621214),(1585,788223404620783751),(1586,96768768532615),(1587,1085466478122491934),(1588,1085496717980590253),(1589,990912328102027403),(1590,1053944579802652841),(1591,1085466478122246174),(1592,65289410570967669760229521),(1593,58829979648014),(1594,96768768688143),(1595,914332989407846546),(1596,2454431560583373378968413519839266),(1597,119853948690462),(1598,1040432681274704047),(1599,990912328639144093),(1600,599232500292505206097327055048),(1601,20106906178302179030026227204479115298),(1602,14630494238),(1603,1094503917571219657),(1604,117655865073694),(1605,8892393620047616409769),(1606,792729753094307879),(1607,6752188421802576527384),(1608,65289927187896921448718471),(1609,129208119345182),(1610,128104850071694),(1611,58639839069350577686372486),(1612,115459191160925),(1613,1179681),(1614,65288783476248604570755208),(1615,8892357563211104788625),(1616,616555801939071663091001532552),(1617,1085496714558021774),(1618,720925),(1619,1117026313418735794),(1620,73146875099735434166681735),(1621,102265051635847),(1622,120406858768467),(1623,517972787999858726),(1624,85771571306524),(1625,103916131229846),(1626,1094475325906272403),(1627,7158129430351393734795),(1628,9150666051479267508390),(1629,117570471175457090184601610),(1630,8707921672960638042284),(1631,83568722632727),(1632,594282251587687005627819835526),(1633,4624869764775942602002249773301894),(1634,1116991675178483832),(1635,8634098664021563957402),(1636,1089988765688963158),(1637,981870491076845706),(1638,1058442681200779430),(1639,103366643605651),(1640,968375087236792473),(1641,9150679559526753444023),(1642,74962366987671961165291689),(1643,522480785270988887),(1644,9150675030637351862389),(1645,124806650757288),(1646,8412557571359201657000),(1647,1026919682631073959),(1648,134706416476340),(1649,133057014079605),(1650,1117012564825276509),(1651,1116992770998689846),(1652,8043694750228364476572),(1653,8670843516337842946223),(1654,1089995916138832007),(1655,1099011914909573335),(1656,1094495120471548039),(1657,1012654900665982928595003260938),(1658,990912328102273181),(1659,14623272696601147065647139783452999686),(1660,1058466323049701515),(1661,68915671624569631903293594),(1662,6899906541816393212043),(1663,8670811983992216232071),(1664,842270998262898835),(1665,1094477526137757831),(1666,68915671629080378624761991),(1667,6457018031068129869854),(1668,6494042126903478927390),(1669,8412710711340798935190),(1670,1044962121572728967),(1671,8634121186418619629703),(1672,101167351849095),(1673,1103498469489172659),(1674,7896048723000072126550),(1675,2765621836168642797909066245331985885422682142),(1676,981870488794849370),(1677,1080993118353236138),(1678,120410617364555),(1679,968375087236792467),(1680,1040432681274720431),(1681,8080367522406791356466),(1682,968375087236694151),(1683,66195846802871445708161179),(1684,56631426211878),(1685,517946396499173398),(1686,8375664084311025746090),(1687,1121521114201645228),(1688,1094495120404078731),(1689,9003105611335123452051),(1690,846779546028318867),(1691,1026919682631098536),(1692,828762948898177171),(1693,981870484633411611),(1694,8043483010116975058958),(1695,486447588594638895),(1696,72846193301957052722593937),(1697,96768767647783),(1698,1035926881885814886),(1699,6862873409089941487648),(1700,8928908745346887942176),(1701,9150620988537844391975),(1702,8966144560948835467414),(1703,40686628233247),(1704,463918595341410335),(1705,391843957598109727),(1706,65289927305004256930644102),(1707,1094498966815842487),(1708,8966176069101918019757),(1709,1121529911972405426),(1710,282280555275775397087943393307),(1711,32438948716573),(1712,32989040074777),(1713,1058470168991449227),(1714,68915671629080378624622727),(1715,1121498024188764299),(1716,26391433494559),(1717,539805937133561809179447034001),(1718,70730646769417284110114830),(1719,594274089419844137426158207116),(1720,66524144861216),(1721,16644989123),(1722,1099011913835569335),(1723,972895731106341011),(1724,118761685672083),(1725,9150422813659686715424),(1726,6936696433977169379421),(1727,792729753027199111),(1728,8120770592),(1729,14362001441),(1730,1824012830908153922),(1731,828762948562706567),(1732,544965794837422121),(1733,6863017558368784269427),(1734,599219200669364146312515248161),(1735,13282196221657587449894),(1736,16616688732437931716369072554770653190),(1737,63775701344301),(1738,8560329705974331482306),(1739,846779546229514387),(1740,8120664089),(1741,88859811120687052400967720),(1742,16949685320931284596141119062757670946),(1743,116006262300770),(1744,8120926281),(1745,1058442681200550027),(1746,614087780653118682969928712326),(1747,481918149437308975),(1748,213862125977699),(1749,842269899086766219),(1750,67128468243458542767206983551720685602),(1751,1058472370967634059),(1752,8670987648569959596187),(1753,122406174417886809864421391),(1754,265738769448411174),(1755,950361788171845811),(1756,963870386016665623),(1757,1094424741257109535),(1758,247616118039010507888309690402),(1759,1062978718233125037),(1760,4243233078744281964594),(1761,6752197464743073595478),(1762,66497856761726133561598091),(1763,62870046285209169762017416),(1764,15053083652733704405030),(1765,2434144198313054525625848377425954),(1766,103916131229862),(1767,409860004838113311),(1768,2028404384168196360188290884845583),(1769,544749838682580024830702329996),(1770,1089956879851757596),(1771,1116992773615460380),(1772,282270278373146871828672757766),(1773,136354072559709),(1774,68915671624569631903293579),(1775,842272098311438490),(1776,1825580289944514897476308764278790),(1777,14361845782),(1778,96768164479022),(1779,3288653839),(1780,30789077303313),(1781,7785373756),(1782,463924643527843887),(1783,117269494108169190139822114),(1784,1825580289944514910987658006249487),(1785,1116978479159238688),(1786,16107307089),(1787,391857150194081806),(1788,1121523314097201318),(1789,11878760480),(1790,1103503417291497651),(1791,17594266599441),(1792,842269349196734606),(1793,100059182391311),(1794,8892389092256384262289),(1795,391839008252223513),(1796,3394610784961363705887),(1797,463901001410535438),(1798,544985588664074297),(1799,409875396994261017),(1800,15369650290),(1801,7158165463545855164550),(1802,119856431865872),(1803,16107405373),(1804,1080983759416959003),(1805,1080983767805583387),(1806,8412557569709464420506),(1807,6107168785),(1808,66528171753501),(1809,1085496717980573739),(1810,836881924263586380632608612425),(1811,2250768515762013560846),(1812,4966195214),(1813,8121000024),(1814,6752183897313234911246),(1815,66524480462880),(1816,1116992767172804638),(1817,8043744286519219970071),(1818,136128068440738034159215693611858126782470),(1819,94011398602766),(1820,8966158054153451397289),(1821,15571148995),(1822,846779545893945483),(1823,119857237680263),(1824,73148055830957290370228256),(1825,6493974569610130817105),(1826,30226576909058900492615714),(1827,1103507265045233832),(1828,6863008500583537827867),(1829,66498483964537087903039633),(1830,55617266144289887205113992),(1831,1094492919233421465),(1832,65288783476248604570755222),(1833,8707921668563799457930),(1834,1044962122311082153),(1835,124801482539046),(1836,66527433515063),(1837,16616688715104353277841031299877453839),(1838,851283145185796126),(1839,810742502202245148),(1840,131953476337832),(1841,539769061058762446553242501160),(1842,72538648572195291275821096),(1843,7674638256168252833807),(1845,129205704016046),(1846,156546505898354161178027518096747805097990),(1847,1026919682966642856),(1848,4243233079294842822703),(1849,66528238821432),(1850,116005658132571),(1851,1080992565912002603),(1852,102258474082319),(1853,614083246111365942591909208088),(1854,1245217),(1855,131956831084615),(1856,136349911810141),(1857,1116978479696576544),(1858,16107405405),(1859,1117012564557037600),(1860,117655865090080),(1861,8965959893569615552647),(1862,1117026313419038930),(1863,8523418197380820164758),(1864,121510666338513),(1865,1117012018827821193),(1866,1022435325195247754),(1867,133050571571281),(1868,211690075355078667),(1869,599232500034174211926862971030),(1870,581900129672843494267743715462),(1871,127008962789574),(1872,1058470170803527819),(1873,569521333595312034896233693334),(1874,8043618171433854951451),(1875,968375087236694169),(1876,74962366969657562588635290),(1877,156544844363359427010355186348799643697158),(1878,1040455771018895529),(1879,85771571363872),(1880,131955757875289),(1881,1094495120403849351),(1882,599229175598796675348692066443),(1883,1089988763675459651),(1884,614091710068004932917424218268),(1885,8855504637700055998634),(1886,7158178974346951868550),(1887,74962256293718160435437736),(1888,1089956879851683900),(1889,837755298503933984),(1890,1094495670428688586),(1891,83016282275871),(1892,9150548929847785488473),(1893,136355549724761),(1894,65289927183382873440575586),(1895,968376736571383955),(1896,8412557569709665771688),(1897,824255500577480843),(1898,7718191139),(1899,2454456319384417359005341609902112),(1900,73450729886136376067539078),(1901,69521167570066619963170950),(1902,122105197400136856654594080),(1903,2028458859575181226817184011141152),(1904,614091710215434752724153974817),(1905,74962366776000577105117318),(1906,1089973372055912480),(1907,8929061867734419841056),(1908,8929174493463661822102),(1909,62870636662090919568351371),(1911,6899884008966661201934),(1912,58639839069354975732777094),(1913,842258351797813276),(1914,69521352181622545134600339),(1915,55616380669045303061651592),(1916,118761349890134),(1917,115458788237401),(1918,55314075418151553732362264),(1919,6752314571529672384654),(1920,96218408640561),(1921,5030577388549368508262263340400664),(1922,1058470171944280203),(1923,56825306493165181198278796),(1924,8670811988390866796691),(1925,9150553435094935224454),(1926,15435874337),(1927,80273610948641),(1928,842258351731556385),(1929,136127403826740139886709911658467290112010),(1931,66497856869826268782346380),(1932,156547004622543716036911080874093131849738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576438,get4 s2576438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c7818a3d1df5 0x10cc2604a3d8a6e 0x148428f88190842 0x10865ab88c116ae) (w 0x3c0c563cbad1785 0x2eb658987e896bf 0x2064734cf1311f5 0x16242c38f1910ca)) (q (w 0x3bb60258bad0b6a 0x1f8c4068e6910bd 0x3adc71584211dda 0x16d42dc85870b12) (w 0x10860fa853d0096 0x28726f4c3731bd1 0x62c210800d147a 0x73c1cf87f48843))) (q (q (w 0x14f450e4a3d839a 0x3ade1b78b809cd3 0x218450a85ab1889 0x3c4e50a87e49ddb) (w 0x3bb42c58ab5028e 0x3bec29984bf0826 0x3a2429b854b1e06 0xf8a776ca1d0316)) (q (w 0x2a9c39486a51702 0x2ddc4f885b708ea 0x3c562a385430b16 0x215c7818efb097e) (w 0x214c3fa8a1d0a96 0x3c660c8861f10b6 0x303278dc2c31669 0x19e431d8f1d8492)))) (q (q (q (w 0x27c422989d105c6 0x152c7818efb097e 0x3c6450e853d03ea 0x3c660c584211dda) (w 0x1df478fce1f0edd 0xb4c7694f2184da 0x358e1368d629da7 0x51c791c58b1675)) (q (w 0x152c0fa8e4f0f12 0x336c7908a1d0a7a 0x3c6476989171ac6 0x62c36984211dda) (w 0x245e29b8ecc8843 0x3bea536ca6d1785 0x7d478185331d36 0x287429b853d0a96))) (q (q (w 0x75c6534e9b8316 0x2f0a766c1d903c2 0x3b3474484e5021a 0x62c7768e9b1cd6) (w 0x19243304e9b8842 0xde44308c13059e 0x21943b289130d6e 0x246a609c41310be)) (q (w 0x1ebc6098eed86be 0x3ba468f81f1040e 0x14dc77d853301a6 0x3a24785810d143a) (w 0x1b4c74d84210316 0x49e0938f0a8f5f 0x108474d87af1d12 0x1b2c1428a608843))))) (q (q (q (q (w 0xef45328b770d52 0x16d423c85950d0a 0x200c43687af8b72 0x304e4528859113e) (w 0xada74dc1f50a7a 0x36f278cc2d3040e 0x29945bb8b2d0a8e 0x398a790c3bd1dae)) (q (w 0x150c2a3859906e6 0x2cb41ef86cb050a 0xef453287af16ee 0x3c96401886d0d0a) (w 0x227a793c10b158d 0x2164792c8a51e4a 0x3892794c18b0842 0xb0c5c08edf0e6a))) (q (q (w 0x16d4532859516ee 0x21b4712c53d0b72 0x198c42c88031136 0x17ae21985ea9e57) (w 0x200c4368a611cc6 0xb1c77587769e5b 0x129c53e81f11e5a 0x239c4024eeb857e)) (q (w 0xd7c1b9879b1dd6 0x16545bb83df1b32 0x16e45328c4f0b32 0x644775c3bd0b6a) (w 0x227c0fa853d1e56 0xa847964f2b90b2 0xf7c16082c3166a 0xef45328b770b2a)))) (q (q (q (w 0x16d42dc84791136 0x3cb644f86630672 0x2e043528d850d99 0xef45328b7707be) (w 0x6447968f2f8a8e 0x2164401889b10da 0x18f448986609e5b 0x3c0c365853317ce)) (q (w 0x14dc2a582bf0d4a 0xef47758a651486 0x3cb40938ed30fba 0x227c42c8f291e56) (w 0x49e369818b0842 0x62e034800d17ed 0x2fda210cb691de1 0x3c2474e891388d2))) (q (q (w 0x1ffc76b889696d3 0x2f9e28f8de31122 0x269e4418819134d 0x206476f4eeb8d0a) (w 0x1aa4337843b1106 0xb0471585b91dd6 0xf7c1b783e10586 0xebc1d983b505c6)) (q (w 0x3b5c3a34edf80d2 0x3c263a281c90e3e 0x38ac25f8a731dbe 0x16d42c2857d0afe) (w 0x37ec15c4f298322 0x2fdc03180691e63 0x18045a24f33801a 0x26ea5a2c6a90d96)))))) (q (q (q (q (q (w 0x231c3a3862b0606 0xafc5a286850d82 0x16d42dc83e1094e 0xed4369857f08a6) (w 0x2d9409389b30842 0x3ca421083b51e66 0xeba4ddc1271366 0x62e4d98ef10316)) (q (w 0x3c22489c00d1225 0x161477a4f098e7a 0x2d1277ac6850d9a 0xafc16082c31dd6) (w 0x22d42dc83e1094e 0x244c0c88f091dea 0x26ec5b4818b076a 0x244e09385c90da6))) (q (q (w 0x15f42bf84bf1dbd 0x36940c885b50b0a 0x3cc24ddc913024e 0x138c785826900c6) (w 0x16d42c2857d0afe 0x26cc4dd8421076a 0xf82489c913024e 0x2ddc1da86cd1b7a)) (q (w 0x1ffc434888d1992 0x1ffe2a3853d0316 0x1e0c6a482d915ad 0x129c5d786d71822) (w 0x12fc2c285b71a2e 0xb8c17b85830afe 0x98c034805b00c2 0x1ffc36983af075a)))) (q (q (q (w 0x269a4ddc1271226 0x1a41d982e30cde 0x174c2be857f097e 0x1a9436686cb0b0a) (w 0xf841ef82c10586 0x1ffc6d289bb076a 0x1ffe48981270322 0x16f42c28a890cd5)) (q (w 0x225c6648893165a 0x2cb474b48919122 0x18c2bf85850b6e 0x3c2c134877d1e62) (w 0x10841da8891127a 0x49c4d986d30ffe 0x2246489853d0a6e 0x1ffc74e826b1421))) (q (q (w 0x1ffe09385c91122 0x2f6a448c447085d 0x38ac5f3891381ce 0x1ab24d3c4bf0322) (w 0x16d41ba8d990d8a 0x1e543c58f209377 0x26ec3c987a10f4e 0x269c5ed8e2b0216)) (q (w 0x1e2e3ff8191001a 0x1e8636b81cf1dad 0x217c5328b771b79 0x206471249a7901a) (w 0x10cc4d387a110ca 0x16d40fa851d07ce 0x3c223d0ce2b0b72 0x12fc3c587a109c6))))) (q (q (q (q (w 0x159c2da85850afa 0x1e2e09387ff0322 0x21823d0c41b134d 0xef442f886517be) (w 0x16144ddcee70d9a 0x28462c1857f097e 0x173c2de8f2110c1 0x1b5c33581cf07da)) (q (w 0x220c40c8f2e9513 0x269a56bc865116a 0x19ac54483ed0b9e 0x151c77389bb15ae) (w 0x2cb41de8764934f 0x15f477d85850216 0x7d456b89a7097e 0x11a43c649bb8a7a))) (q (q (w 0x152c77d85830216 0x14dc29e81f5127a 0x161477386c89513 0x2b5e31a857f0c7a) (w 0x72438f8f210e8d 0x2da63a287f70e7a 0x26ec5b4846915ad 0x14dc29e81f5127a)) (q (w 0x1ffc0c885c90f16 0x2b34372478b824e 0x7441f6871314f6 0x15f421d84bf0cd6) (w 0xdbc1b986a91c56 0x16d42dc89ef0b0a 0x17ac6c249bb8d0a 0x93c15b81db03e2)))) (q (q (q (w 0x1a8c229862b0492 0x2d142bf83730d82 0x16142538b7707be 0x29942da85b9057e) (w 0x220c40c88c7077a 0x26ec43288c1116a 0x13743cc8ef68bd7 0x11a43a38e97019a)) (q (w 0x15f42bf87a706be 0x16143e48d9907be 0x26cc2da85b91446 0x26ec43283bd116e) (w 0x13762f585c91566 0x1e2a2f5c0d31489 0x1b4c09387ff09ba 0x1e660408e2889bb))) (q (q (w 0xafc53287d50ede 0x18c0348b8f0572 0x358c50849bb88a6 0x24f478589bb0b92) (w 0x137429e81f50a6e 0x1b4c09387ff0f16 0x16f4350866a89bb 0x23543d387a31556)) (q (w 0x3b8a3b2c54b0eca 0x1e840fa478b9426 0x147421987a187ce 0x14f42da85b91c56) (w 0x2a0a3ffc19103ea 0x39c4dd81d903ae 0x1e2c0fa89b30a3e 0x7d429e87ff0da6))))))) (q (q (q (q (q (q (w 0x12fc27384e10f16 0x49c26e857d0afe 0x139c3e78d748fff 0x2356182878b075a) (w 0x39ec3b4859f14ad 0x7d427085311512 0x16d429b853d0a96 0x161409384dd11aa)) (q (w 0x10c22841278ffe 0x235457840438c2a 0x323c29844518f16 0x14dc29e854b1c82) (w 0x54c62781910b6a 0x287440244dd826a 0x53c62785b48c2b 0x225a30ac6150fff))) (q (q (w 0x14f468a888b14a6 0x49c19c8da50c2a 0x34644524615871e 0x13bc68b8bab11ab) (w 0x340a984dd189e 0x7d226ec1270c2a 0x14f42a58efb1e06 0x227c76b88a48c2b)) (q (w 0x284650e8e2b10da 0x18540fa80d116bd 0x28f4508853d0a96 0x49c09a84dd0322) (w 0x28463be8eae89bb 0x1374093806502a6 0x249c68c4a138da6 0x29161c78a93114a)))) (q (q (q (w 0x284c52287ff1e15 0x1eea509c1270672 0x30fa529c53d12aa 0x42c3cd87a71532) (w 0x2a8c15f8a530a62 0x44006806502a6 0x152c29b84dd024e 0x3bf42984a539426)) (q (w 0x49c19c8a53148a 0x284c2a5853d0a6e 0x313c59d88d4948b 0x204c0a98c4f1a2e) (w 0x152c52280d109de 0x49c09a8a130a7a 0x13bc50e8e9a89df 0x2b1c0858e8691ab))) (q (q (w 0x13743be800d11aa 0x1376369812700ca 0x14f42a58b5f03e9 0x13bc00684dd11ab) (w 0x13bc50e8c1289bb 0x3bf40688efa89df 0x14f42a581f51026 0x137609384dd09de)) (q (w 0xf2c277c59d1659 0x56c409c75d0e8e 0x1f12509c15702b2 0xef41ce82531446) (w 0x28440c84a459d86 0x4d40328155148a 0x1d140e487ae9423 0x1ebe3fb87470e3e))))) (q (q (q (q (w 0x9ec48386851689 0xf7c18a82bf0456 0xef41cd83e1073a 0x3b0c2dc84a71c56) (w 0x28443d780b302a2 0x291650981350672 0x71415f8aff12bd 0x269c0c8877d1546)) (q (w 0x323c77d84bf0eca 0xffc2a58537026a 0x554032853d03ea 0x14dc29e81f5127a) (w 0xef41af8a428ecb 0x1fdc3a1835912bf 0x1d9477e81d703a6 0x152c0fa83ff127a))) (q (q (w 0x284c52285370a7a 0x137609386d309ba 0x1d964d18b9f1b49 0x1d1c49084c71899) (w 0x268c09a87ff100a 0x2b5444547ff8b92 0x1ffc29e85430a8e 0x172426e861f0eca)) (q (w 0x5644094765824e 0x49c4d1876502ae 0x249a3b2c4dd0b92 0x1d940b08a1d1e4a) (w 0x3446a87ff824e 0x9ec48348138eca 0x3bec0688f0a91ab 0x14f42a581f51dfa)))) (q (q (q (w 0x1ffe09388130ffe 0xc541b986f51d81 0xf841cd83df04f6 0x3b0c23c83bd073a) (w 0x187c51e85b50b72 0x268c09a87af02a2 0x7546d847af8b92 0x3bf41ff893d1df6)) (q (w 0x14dc29e854b03ea 0x1d943ff89a30f5e 0x13762e4812709ba 0x329a3b2c4bf13e9) (w 0x13a47858065140a 0x27a45078a7701a2 0x1da426e8127060a 0x13747448f2a8f5f))) (q (q (w 0x287479647ff8f5e 0x269e26e87af1027 0x3c0c502c58b1569 0x3cb43ff8127026a) (w 0x269c2a587af09ba 0x16d46258e14934f 0x281453288589427 0xafc509854b1e06)) (q (w 0x17c032877d0572 0x1ffc09381351e16 0x1ebe3d786d3134e 0x1ffe06780d10d01) (w 0x1da426e81270f5e 0x269e0aa8eb88f5f 0x2a1a502c15b1dc5 0x1fdc3a18a13877a)))))) (q (q (q (q (q (w 0x4d40fa853d1422 0x49c3b487ff140a 0x284636987af09ba 0x281450889a71e15) (w 0x49c3b487af0ffe 0x30ac59147af89ba 0x24ec4b983d303ca 0x3b8c033806502a6)) (q (w 0x14f440949a7860a 0x1ebc09389a703ea 0x2384356481389ba 0x19fc34180c91df6) (w 0x204c470c0cf01a2 0x269a409c4dd024e 0x19e44e84a059db6 0x152c4d186151e06))) (q (q (w 0xffc7668f2d143a 0x13743d78813140a 0x3445e143ff824e 0x49c40983ff0192) (w 0x17c0328b6687ff 0x984729461580ce 0x81c2058cdb0c92 0xd7433f8331121e)) (q (w 0x32406887ff06ae 0x35cc30a8ecd019e 0x1ebc369812707fe 0x1e8455643ff89ba) (w 0x161471585791432 0x1e860fa853d0b6a 0x101c409c5071289 0x1e8427085790b52)))) (q (q (q (w 0x1940aa86390c8e 0x6447358ecd00ce 0x1ebc3698127134e 0x49c47083ff09ba) (w 0x238476643ff89ba 0x1ebc1ff86151ae6 0x49e369812709ba 0x32141ffcb6f0fc9)) (q (w 0x14f46c144dd8fba 0x1f745d687e28f43 0x262c33547af835e 0x360c29e87ae91c3) (w 0x262c1de8dea8f5f 0x269e3ee87e90faa 0x39f23d7c7af024d 0x6bc4d34a059e4e))) (q (q (w 0x1ebc5028edb134f 0x54c78847af824e 0xb7c7704a05836e 0xdcc3574a119cfa) (w 0xe7405e8a61120e 0x38ac1298da70c82 0xb046da4a3d877a 0x368467b8aa503fa)) (q (w 0x1a3c23d8a3d0836 0xef46f586cf0d22 0x14f40258c850b66 0x1f543e687d70fba) (w 0x198c19c81f5035e 0x28f67868e7d022e 0x1bda522c58b15b9 0xef41298da70c82))))) (q (q (q (q (w 0x107c72b86348def 0x15b44f9845303fa 0x1f945e184bf1b42 0x1a44347863d0dee) (w 0x29146f586cf0292 0x12c3318c85077a 0x1f343eb87df0fba 0x28f408581af0faa)) (q (w 0x3c3473e83391e1e 0x7d251ec1270def 0x12fc2728a459872 0xc1c08180db01aa) (w 0x6dc7868a11147a 0x1ebc09381911cfa 0x49c50286f69423 0xd6410e81288def))) (q (q (w 0x33c06480c314d2 0x284473e81910dee 0x876093819d0f5e 0x155c46e84650e21) (w 0x98c67d46f78022 0xbdc37b8b111d46 0x2cb237bc10b13a2 0x31fc1da87af8b0a)) (q (w 0x1bdc3f484eb0316 0x1bc5d081af0fc2 0x67473e8c9b1e1e 0x42c4e846f7836e) (w 0xf6c33286ac9423 0x740fe82ab0bda 0x106c290851d19ee 0x1f343eb804b0a7a)))) (q (q (q (w 0x28440fa4665835e 0x36340d787e90cca 0x326c19c8f0f0dee 0x6447868e7d022e) (w 0x39f2332c127043a 0x9e465e42df85be 0x16542cc863d154a 0x320c59686cb0fca)) (q (w 0x262c35483bd0c06 0x1f540c887cd0fae 0x2f140fa46f78a7a 0x6bc3f486f71423) (w 0x1724332810305be 0x49c10e8f0d1cfa 0x11a43b48a5685bf 0x138452246658b06))) (q (q (w 0x1bc5d08665097e 0x6dc64d8e7d033a 0x40c51846659e1a 0x199478784e7060e) (w 0x8740db8e7d05be 0x54478742df824e 0x6dc16f866582aa 0x2e7210ec127043a)) (q (w 0x25745ce42df8b7a 0x1bde0d787dd0fca 0x374c518c9e30b45 0x2b43b484b30dee) (w 0x368c124825f04d2 0x6743be806f0126 0xb5478681b71cfa 0x2574470425f9936)))))))) (q (q (q (q (q (q (q (w 0x35425f81af0fd2 0x40c7868e9d0606 0x6dc73e8f0f01b6 0x97c4d386f78b92) (w 0x23863698127043a 0x1014244861b0cc1 0x1cc14c81850b46 0x81c1bc8d6b07a2)) (q (w 0x3541ae835709be 0x36c4708ea9060e 0xb5412f8f0f0206 0x67473e8c9b036e) (w 0x97e369821d024e 0x2982470ccb71e1d 0x1a3c2d98a0d08ea 0x162c35686af0d22))) (q (q (w 0x1f5c3e68c1f04f2 0xd7c1bc81af0fba 0x3bec1ae8357040e 0x238406780c901a2) (w 0x3c3450282d514de 0x97c09a8e7d1936 0x97e369821d024e 0x3502470c1af0fc1)) (q (w 0x25e45d080ad0082 0x443be806f0126 0x3aa437b495d85aa 0x326c0db88e112ba) (w 0x67410e825f1cfa 0x31e237bc6d3024e 0x130c59686cb04fe 0x19bc1de8c0d06de)))) (q (q (q (w 0x1f5c4c58e730d52 0x2f0c0fa49a78f9a 0x40c06a82e3134e 0x6bc3ea87e901b6) (w 0x23840ce895d1e1e 0x87473e8c9b036e 0x97c78686f70da6 0x28ac0fa46f7824e)) (q (w 0x3c3c37b84bf09c6 0x3c34470819d12ba 0x87473e8c9b036e 0x1bde093825f0da6) (w 0x1bdc29b893d0f41 0x6dc470895d1e1e 0x1b4c0ce8e7d1936 0x1bde093821d04be))) (q (q (w 0x1bdc273830701a9 0x2574787810301b6 0x39f410e819d0da6 0x97c47081b71936) (w 0x97c0db8665024e 0x132c7364127824e 0x115429c880084bf 0x1b546a88b131432)) (q (w 0x226460080f501f2 0x12c45c8887103a 0x2b1a265c8c3119e 0x6bc45384cb1d8e) (w 0x132e093875f0fd6 0x20e237bcdcf10cd 0x3542265c1270996 0x1e8644c8bf708a6))))) (q (q (q (q (w 0x19c42de8daf1191 0x2f0c4e884bf05c6 0x1d7c3d08c0101ce 0x1e864618839119e) (w 0xc7c17484c30cdd 0x29e41bb84750e56 0x3bc6a88df71432 0x24445c8887103a)) (q (w 0x244c60044c39802 0x20e43f581af0f42 0x36ea265c4cb024e 0x1e2c37b47a1877a) (w 0x20e43f581af114e 0x18ea3c5c4cb024e 0xa8420d84691cae 0x2cd444c82491336))) (q (q (w 0x39c11582c11a9a 0xe546008a4307c2 0x22ec45c8887103a 0x219c3318839035e) (w 0xce4265878b08a2 0x49c3af87eb1186 0x1df470f878488a3 0x132e45381af04d2)) (q (w 0x368c12482df1191 0x281c3c282d50efa 0x229c2658867028e 0x1d7c3f581af1186) (w 0x49c46786d308a2 0x3abc08589168997 0x33ec3be81b30eea 0x16f476988bb04d2)))) (q (q (q (w 0x1d320d9cf051192 0x1adc6c7841f0c42 0xafc1158a7d03e2 0xef45328a43150e) (w 0x23242de81b310ce 0x172446784cb1e0a 0x6bc4618887103a 0x1144093875f0fd6)) (q (w 0x1e8445341b38da6 0x132e09388670fd6 0x1b3c5bc828506ed 0x15fc44c8585151a) (w 0xafc11589bb18a6 0x6bc4448a651486 0x132c43383bd0fd6 0x1d7c22881b31d52))) (q (q (w 0x6ce09386d30672 0x6cc60080e7139d 0x49c41c87eb035e 0x6bc45386f708a3) (w 0x132e09388390fd6 0x8ac16084c31421 0x290c1f080e70286 0x2441ca8c01032e)) (q (w 0x207419c845110ce 0x1fac0d788b9110e 0x233c46188390366 0x22621cac4cb024e) (w 0x3532228c8c31aa2 0x114c22884c3821a 0xe5426584e70b06 0x49c3f588bb1072)))))) (q (q (q (q (q (w 0x2a6c29143958366 0x286420d8539101e 0x219a228c4c71626 0x290c1da8ef1077a) (w 0x4345e185eb06be 0x207446784511132 0x6bc46188891172 0x6cc059800d0fd6)) (q (w 0x219a0d9c127114e 0x229c0d98ea90f42 0x6ce1ca81270fd6 0x3b421caccd31a05) (w 0x114615d82bd0476 0x1ed2265c0390a65 0x1c5dc46f78796 0x1e2e13483b28eeb))) (q (q (w 0x2f1241cc2bd0321 0x11942bc4913821a 0x1416282812a922f 0x269e1f983ef0a59) (w 0x26ee232815b0afd 0x26a24e7ce9f16a5 0x245c4fa49d189c6 0x27d42348578922f)) (q (w 0x28665248a9e9423 0x64251ec4bf0dad 0xafc15b4a4584d6 0x294e65f8db89493) (w 0x2422534cb6b0321 0x136c4fa4a6f85ce 0x77c6604a898816 0x269c5ec4a8d83b2)))) (q (q (q (w 0x545de4a9391a2 0x38a54cc3f507e6 0xcbc0724a9b818e 0x11aa072c12b0262) (w 0x15bc451446b8906 0xcc0178532953f 0x2ab678987dc9557 0x3a4255ac1470add)) (q (w 0x6bc3ee44b98972 0x2b360d787e4958f 0x2b563ee81a10f79 0x1f9a56bc1a70f0d) (w 0x2bfe2da8add835e 0x2a12591c1af0b69 0x101c2d1492d925a 0x51c4964a85880a))) (q (q (w 0x2d1615f8a649677 0x2af62da8abd1485 0x2aea5a9c1fb0559 0x28c25afcda10c7e) (w 0x209e41385c5091e 0x12a42558b790d25 0x37ac50e85b709f2 0x1a3c5af86ce9463)) (q (w 0x2ab44968deb0292 0x2d7e3f287df0cc6 0x16141de85150fd6 0x2cee2c283bd1676) (w 0x1a8c4864b678da2 0x2a9420f82850bce 0x1a3c3678da113e6 0x24b46f589f10292))))) (q (q (q (q (w 0x1f5c3e687eb0fc6 0x27ce1de8ab50fbe 0x123c24186350b76 0x12fc28085a308e6) (w 0x2d9c30f8827128a 0x2ad63688a850b0a 0x229c5b3c3bd1579 0x2ad45b4c7dd158e)) (q (w 0x24b255ac5850da2 0x2ad43f34bab877a 0x2eb40a38baa975b 0x2ad655a88a30b0a) (w 0x2eb60f685d7194d 0x2ebe1b481f7068d 0x334240fc0cb103d 0x2aac51a4bb98702))) (q (q (w 0x2b5e0d08ad6946b 0x51c3f583bd16bd 0x1e843f54b5f9756 0x2da44138b3a8f43) (w 0x28dc3d24b3b8b0a 0x2cec3688afe96d3 0x2bfe55a85370b0a 0x2d7c59dcac70b69)) (q (w 0x27ca5afc5370a2a 0x17543478da11576 0x198c4968deb0292 0x18d42dd8515077a) (w 0x11cc2c287a10c3e 0x2d7c59d8483091e 0x141c2d185370b0a 0x2da20a4caff156a)))) (q (q (q (w 0x1e862ac85370b0a 0x52655a81490da2 0x1e8a496c42713c1 0x1e8e50a88c91436) (w 0x2be24f0cc410b69 0x27ce2eb81e70bb2 0x286e3cd8c41146d 0x28de06d81050255)) (q (w 0x20d255ac36f0db9 0x24c7874835821e 0x258c73a88ae95ff 0x100420185a292c7) (w 0x1fb20a4c1491677 0x1eaa3f6ca0f060a 0x6c656b87890362 0x2b5e5b98dcd07a5))) (q (q (w 0x2d7e3e381a10fcd 0x3b625b9ce67032d 0x2d4a265c9d90996 0x2dc43b74bab8122) (w 0xbfc12e8918978b 0x2f6e6bb8c5897b3 0x195632a882f1209 0x3c7c4da83af075a)) (q (w 0x20ba5efc19d038e 0x26d45ad4be798ca 0xb545f38d7b16b7 0x5242c28bdf0382) (w 0x16940b8817d033a 0x10ac4a5800897bf 0xeb45ad825d05fe 0x2f7c44e8859075e))))))) (q (q (q (q (q (q (w 0x1b440b8817d0292 0xafc1544bdf8b4a 0x2462609c19117ef 0x195413186531916) (w 0xbfc18289f31826 0x2f141d783ad0492 0x161425c81c70106 0x5c40be819d0292)) (q (w 0x1e8a0e3c1910b4a 0xeb41828bdb097e 0x16140e381c11af6 0x5c40be819d0292) (w 0x71e5ef85a50da2 0xd9c0e0838b0eed 0x229c58e884313c2 0x2f7c0c881c710b2))) (q (q (w 0x6740a485850da2 0x71e2d2817102fa 0x71c29b819d16c9 0xe2e29b85b4838f) (w 0x12a455d814116dd 0x16dc50a85430a8e 0x1b4443344b9943a 0x161428a87d50972)) (q (w 0x194e430885b0cc6 0x194c32ac1af0fa9 0x2dc43b346538292 0x1e143bc84b893c3) (w 0x14544f08e1f0efe 0xebc5ec83ac8973 0x198c2c284b8978b 0x31745e24bd98da2)))) (q (q (q (w 0x150c6ae4bdf96b6 0x1f7c55684dd1827 0x5e45b94c398fd6 0x2af45184179826a) (w 0x30e40bc8bdf076a 0x166c25384a90956 0x198c50e85b712c6 0x85c5c541798b0a)) (q (w 0x53c0ea8aa292c7 0x139433f4a3182a6 0x2e9c53e83a103aa 0x2af472e4b738416) (w 0x16143e78b73198a 0x2d6c1e783cd076a 0xb544b186d11462 0x16943298bd91717))) (q (q (w 0x2dcc4708c1497b3 0xf341e786d10f9e 0xb544b18a3116b6 0x16943298bd91936) (w 0x2e2c2c288408ca7 0x5243298859158e 0x241453846538b4a 0x12ac61c85b48f9f)) (q (w 0x14ba420c5b70952 0x116450a84a5097e 0x2dce2a18aba8a5f 0x204445688c91e2a) (w 0x39c0cb81410a5e 0x166c29b84390952 0x14542da85b71802 0x9ca297c0910cc6))))) (q (q (q (q (w 0x15b22cdc06f00e6 0x21025c5c531097e 0x64433185150a5e 0x2e2a420c5850ca6) (w 0x43c4ec4b8b8a6e 0x53c0ea4bd98432 0x2f7e4788b1d00ca 0x398a420c6d11081)) (q (w 0x150c2a384a916f2 0x16d42db82c30582 0x30e645388431ae2 0x2f7c1da8abd0fb9) (w 0x21644538c3917b2 0x161442086d11056 0x210632985a50292 0x12c252801f0295))) (q (q (w 0x4147878413068e 0x14c4510852d01ce 0x52e3e687d71cfa 0x237435684730b59) (w 0x368405f814b0a6e 0xd9c50a84bf16de 0x1fac3ef87d308b2 0x39f428a81af0fca)) (q (w 0x59c331858513e6 0x169432988410292 0x326c12089788297 0xecc69b8cd50476) (w 0x5ec1e683cf14e2 0xc145ec8bad17be 0x21040e386550296 0x2b1c0a485a50ca6)))) (q (q (q (w 0x21820a5c8410da2 0x5e20e3c585142a 0x12e43d181c105aa 0x16940e386630a2a) (w 0x278c52b84bf0292 0x5e62c2814b0ed2 0x5e40e3c1af1559 0x278c52b84bf0b0a)) (q (w 0x2ab20bcc14b0ed2 0x1da452b84bf0a5e 0x12fc0bc81c70322 0x1da44f1858514ae) (w 0x2b20bcc6d10296 0x70440282d5012a 0x12b41da8777136a 0x124456385b7157a))) (q (q (w 0x1f742d18a1b0912 0x267a0e3c8a70b0a 0x1b3417a8605050e 0x1a0c18986ab0d92) (w 0xb8c05c867d194e 0xd9c0fd8909068e 0x71c41587ed1086 0x161452b88a709ca)) (q (w 0x200c44d89e30cc6 0x37820e3c89f10b2 0x30040cb80f301ee 0x1f7456380911d32) (w 0x200c436816703f6 0x5e436881c68973 0x16940a4814b0ed2 0x5e650a88c48297)))))) (q (q (q (q (q (w 0x2d6c0e3c14f03b1 0x52c369452f936a 0x194e03d81988b5b 0x1e643c082d10576) (w 0x116446246c98fce 0x4ca364c6c90f47 0x39f4420c385007e 0x5f466d86c91936)) (q (w 0x14bc2fa817f079e 0x14c4510852d01ce 0xcdc66d46c9963e 0x5d412e86bb0c26) (w 0xeb41d5842b1206 0x5d633986790a5e 0x280c3098d0f03b1 0xf3c1d98d3704d2))) (q (q (w 0x19e40ba817b079a 0x1b240bac5d709ca 0x10ac48146c990c6 0x39f416884fa933f) (w 0xe840078ba70222 0x267c29781d9079e 0x1ac435c867f0612 0x2c7c2eb86c90ab2)) (q (w 0x2bba088c86302ea 0x4446ba82150d66 0x2782088c86302ea 0x82c6fc4175832e) (w 0x10ac10b85fe89f7 0x53c0ea83aa8a5f 0x26d45ad86b3920a 0xf3c3538e1c8d93)))) (q (q (q (w 0x103429786c902f6 0x4444f18ba50b46 0x16b40a5814910c6 0x54c48241118b4a) (w 0x31624f9c3ab075e 0x24ec33a86bf070a 0x2c7c66d8ccf04e6 0x365c0ea4a038a62)) (q (w 0x27cc5018263120a 0x14b42f78a2117be 0x52c2d2811110c6 0x16d22f7c5ad0292) (w 0x54c287c50f033a 0x2d524f9c53703b2 0x71a4f9c9f3029e 0x1e8c25241c782a6))) (q (q (w 0x2c7c2c289f28f47 0x175c58184910ab2 0x326c041817493e7 0x161409a81710152) (w 0x14d401481910a1e 0x27cc003842b1572 0x156458188d30922 0x175c58f85ef0a6e)) (q (w 0x16942d6811110c6 0x5c62c281490296 0xeb42c281350add 0x218c0b884bf0cf2) (w 0x29c20b8c1490296 0x5d662c8bdb001a 0x143e4dc80830551 0x17be12480611ade))))) (q (q (q (q (w 0x7642d183b30912 0x5d427285010cf2 0x5d60c8814910c6 0xfc4dc80831ddd) (w 0xe1435f81330cea 0x218c309819102ea 0x83c1aa41758292 0x218c0ba83051a5e)) (q (w 0x39f42da41758292 0x5ec0ba85370ab2 0x336c0be817f0302 0x218c0b883cf079a) (w 0x16140a4814b0b4a 0x17f20bac1110b5a 0x184c0ba842b0422 0x5c41e683cf19b6))) (q (q (w 0x16b40a5814910c6 0x54c35941718b4a 0x19dc72a86be82eb 0x2782108c61318b2) (w 0x279c4dc8c9b1ad2 0x17e40f88233046e 0x1841318d370c26 0x5d41d683af120a)) (q (w 0x218c5d2840d0b0a 0x2ec42ff41758322 0x5d60ba80050856 0x1ac10888410131) (w 0x3c2f7800d0766 0xf3c0c88ba50f9e 0x1f3c525800e80d7 0x1ae1e78ba500d6)))) (q (q (q (w 0x245d886130bf5 0x5f403580050856 0x5d40bd817f079e 0x2e942488489081a) (w 0x3b4600406b90c6 0x5d642687e70f4a 0x8462ac853716d1 0x278c2d187a100d5)) (q (w 0x5242d6811102e2 0x228c0a5846b0b4a 0x9a40ea406b8296 0x251425f81788223) (w 0x1ac2d68a850422 0x228a035c5850296 0x17a2035c06b0296 0x29ec1f185c30446))) (q (q (w 0x200439586a50df6 0xf242a18a61154e 0x2af42da8b770952 0x1f540d785b71b02) (w 0x198c2c2882710be 0x216c3fa806b0c3e 0x52e0a4886710a6 0x30620b8c5011025)) (q (w 0x5e61ef82bf076a 0x84624784831285 0x844235c1710b45 0x52c0358a85104e) (w 0x17be1b389d68b5b 0xf7c15f80ad1935 0x324423e45fb87ba 0x5f466d85fb06be))))))))) (q (q (q (q (q (q (q (q (w 0x2aac1d683b5079a 0x19e42b78ecd026a 0x16144a284bf09ca 0x35c40fd8f0c8bf7) (w 0x180433082bf054e 0x1faa33bc3670d5e 0x14dc18e86771646 0x92413785850bf6)) (q (w 0x120c32586390c6a 0x168c244848f0922 0x2a140a585a502e2 0x1ac41385ad0322) (w 0x393c66d431d8da6 0x132c4ec8565041a 0x18e41378da51d2a 0x1fb424784830c96))) (q (q (w 0x209c54281710b46 0x14346ba449180d6 0x124418e44cb8a02 0x218a0a5c14b0b5a) (w 0x52c0a4831d8da2 0x22fc0fd884c8b5b 0x21345d587e68bf7 0x9240c88677917e)) (q (w 0x16b410886d10c72 0x168c241848f0296 0x2a14035882702e2 0x34bc74a88ee8d67) (w 0x18e42d6864b04de 0x168c24784830c6a 0x209c542814b02e2 0x3a520a5c6b300d6)))) (q (q (q (w 0x1b4445145ad84da 0x84425c882a8d67 0x209c44f846b10b2 0x52403585a5150a) (w 0x1242235c14b1086 0x132c2d182110d66 0x1ac0a4885908d6 0x5e41f1406b8296)) (q (w 0x52e39387548293 0x23c20bcc1af0fd5 0x1aa108cb1d00ca 0x5c4640406b9676) (w 0x752235c06b128a 0x12461ae8c49021a 0x2f4425cc35f07bd 0x75c01782bc8997))) (q (q (w 0x30f22d2c30306a2 0xae40c846b3805e 0x6d452987d28e4f 0x1e860828b3e8eab) (w 0x87a3e7c41b0a45 0x33a431d47ed8062 0xbc3ba481384d6 0x209e55084a28eeb)) (q (w 0x1caa415c06f0309 0x172a2a4c5450a92 0x258c15b8c2504c2 0xbe468f4261859a) (w 0x23be08689669083 0x1c24a1c0910945 0x16242db40718c9a 0xcac67049678952))))) (q (q (q (q (w 0x65a195c3570a62 0x55c67d49d78276 0x13d405f898293cf 0x8c1128bca93e7) (w 0xaac15480b700a6 0xc6e18d8199032e 0x83c307837d0e5d 0x280e0038a6c8e5f)) (q (w 0xc6e1f1831b07c1 0x3a408c80b50329 0xcae19586be816b 0xcac222861906b5) (w 0x11162ac83810a66 0x16ca30cc1af0fd1 0x234c0994a1b8a7a 0x4ac46980b094a7))) (q (q (w 0x2a86245863894db 0x2c2591c3bd0739 0x1d459dc185024a 0x26b613589ac967f) (w 0x12230ec1e50c39 0x88c53d4049889e 0x34025adc3e307be 0xe9c5724bad8606)) (q (w 0x33461a4bcb8606 0x2f2c3594bdb82b2 0xc0c0e946b391d6 0x2f2e1ad83570426) (w 0x17fa61cc37f06ad 0x131c2b74c41842a 0x32061bc835698b3 0x2322641c4c70ae5)))) (q (q (q (w 0x246614c8b8b7a 0x32466518c8f801e 0x328e1c283831a6d 0x38ea65bc2ed10c5) (w 0x9fc1ce460b8c16 0x69c7034287850e 0x33064d3886a997f 0x293a661c00d08d9)) (q (w 0x5400b4a4f9c76 0x382c41d40178022 0x26a664cd6d10be 0x306a670c6350902) (w 0x9ac0a44ce9859e 0x66c28d84a499ef 0x15cc22f8e349a03 0x107420a85910b1e))) (q (q (w 0x105622c880f142a 0x10762ea85cf0cd5 0x117e0e681d10c59 0x203c20e83e70829) (w 0x105622c845f098e 0x15cc0cd849d0a45 0x67e09e819e883b 0x117e67f82ff19d9)) (q (w 0x164604a803b015d 0xf601e81071245 0x2c2407c4590f31 0x612259c0750966) (w 0x3440f0492381b6 0x7a416d4ced963e 0x2440cb42db83ca 0xae43f682b69a1f)))))) (q (q (q (q (q (w 0x345609c8cba8fdb 0x1b7a187c0d3061d 0xc5c36f4d178172 0x2aa61178aa89a33) (w 0x53268fc4590c55 0xf3460a414d817a 0x131c4b64d2f879e 0x3546421884b1a83)) (q (w 0x1f743f28d410fd1 0x190431f8a329a83 0x1b3c2db85b50d16 0x93c4c2463f8d9a) (w 0x65c1ce804f003a 0x14ec3954a33832a 0x16742db4d5d8a72 0x35b620d85209ad3))) (q (q (w 0x6c14083211309 0xf8c05a8119045a 0x200200dc1990236 0x15f205ac4af0962) (w 0x275208cc57918ee 0xcb41ab411b8342 0x81c4598cdd1cc2 0xd5c1af89f6845b)) (q (w 0x1f1c1d187e70342 0x18fa190c22d079e 0x19b425f868d1932 0xd7c1ab82e30ce2) (w 0x25542f483df045e 0x205443f88c50b7a 0xed445f81f11162 0x18dc5af88cb0f8e)))) (q (q (q (w 0xf3c19089dd0b92 0x85411682990516 0x84c4408420845b 0x2cbc44a4321845a) (w 0x1adc62c856f0826 0x204c3e388c50b26 0x1d640ad81531146 0x4d445f81f1019e)) (q (w 0x172446582130642 0x18fe11688f1042a 0x204e0a781530eb1 0x9741d5825d0c7d) (w 0x338c54a463f845a 0xcc41bd8c2d119a 0x228c2c98bcb0f8e 0x398449c875902b2))) (q (q (w 0x22cc440863f19ba 0x204c3e3822d040e 0xd6c116c2130642 0x30bc1488e608643) (w 0x8b431fc32d056e 0x1082409c32104d2 0x1444082bd00be 0x204e11682691026)) (q (w 0x6ac1af8aeb056d 0x114404a87810fce 0x22cc19082f7045a 0x24e640983030eb2) (w 0x172c5f789cb117d 0x22cc228893904d6 0xc0c3ac82f705c6 0x276446683211026))))) (q (q (q (q (w 0x97449c4813845a 0xc84409837f1cc2 0xdf4730432185ee 0xc841ae481386f2) (w 0x6c1ef422d845a 0x69c0cc8195009a 0x22c440a887f0fce 0x22cc32984508037)) (q (w 0x1e943f381a701ce 0xc86409822d069e 0x29f415e809305c1 0x6a49cc1e504d2) (w 0x30ac24888950a82 0x220446683211272 0xd341a7835f01ce 0x6e40987a5045a))) (q (q (w 0x6c1bd837f1cc1 0x97431f83aa8037 0x8b41a7834d0036 0xaf402f85a48037) (w 0x1da44f4432186a2 0x9ac577821516c6 0x2eb43ac434f84d2 0x6c1168d03069e)) (q (w 0x34bc51187c6869f 0x40c10382af1d62 0x1d6464b83550766 0x8b445988811776) (w 0x288c75542af8036 0x1e947588e0f0a3e 0x1341578019020e 0x6bc0ca8199026a)))) (q (q (q (w 0xe3c40a887f0a2a 0xd3c465822d01ce 0x4340878758855f 0xd3c1578894869f) (w 0xf82157c7e7045a 0x10840d78541876a 0xd5415b8321057e 0x1400d822d1102)) (q (w 0x6e3f382af04d2 0xabc134805f0765 0xc8600d822d06a2 0xc861908965055d) (w 0x33f43e381a107c1 0xc8415f82911cc2 0x1f9c1578269076a 0x9a41d5801b040e))) (q (q (w 0x6c1168351055e 0x8b60d089548037 0x1f2a157c36710cd 0x186459941a18342) (w 0x218a190c84f0fd2 0x1bd22d2c8a3028e 0x19b231fc6cb08fe 0xbb41cf48138d0a)) (q (w 0x25961698ba69273 0xd8c1dc8d91032d 0xf8c1f080f706c2 0xedc36e49cb8332) (w 0x27560c98cbb0736 0x6541a286211bdd 0x21c04689d313aa 0xf8c4e583b906c6))))))) (q (q (q (q (q (q (w 0x120457949cb87c2 0x5645398c3493ab 0x15dc5104a73801a 0x2bce0e08c70952b) (w 0x2e7a597c1071b85 0xb440498ba70b92 0x27025b1c9ad04d6 0x2706094812d089e)) (q (w 0x6425d6c14f0305 0x114c5574c718122 0xde417b8356955f 0x15fc4cb858298ef) (w 0xafc2a08420932f 0x17c008802f14fa 0x325e1a880931936 0xadc67ec2cf1231))) (q (q (w 0x1d626b7c2f71e32 0x360e1818d778da2 0x6540428eab0a3d 0x222c29f8a230332) (w 0x1d8a6c6c79b0fba 0x32b428f453f8a7e 0x30043f34cad8b6a 0x1b446cbce7d1b1f)) (q (w 0x368e6c1810701ce 0xc146d186b30321 0x43c1a68d1106a2 0x200c6c646b39b06) (w 0x3ac450e4d11914a 0x6446f18e7d1a22 0x39c1c786d10036 0x1acc08781070032)))) (q (q (q (w 0x2a82359cd83060a 0x9a46b74aa18902 0x35b44a9851e9a23 0x149c531495383ea) (w 0x62e002815b0316 0x18e2293ce1707c1 0x39c6c74d8388ce 0x54c4154d8d8da2)) (q (w 0x368e0ce81b71936 0xd441348c970579 0x36340c84c978d66 0x344c35f4da5992e) (w 0x36c61a680e1023e 0x38c28885510d7d 0xbdc1818db10226 0x36c63598005069a))) (q (q (w 0x2b3c0fa8bff1e19 0x2c425384b70816 0x184c122823f085e 0x176435c8cfb0c2e) (w 0xc142bf8da31b62 0x18c03d86d1000a 0x264359805700be 0x36940db819d192e)) (q (w 0x4cc23581128133 0x185c30982450e22 0x25342ec86b919f6 0x3ad44a94db1875e) (w 0x42c73e4db980be 0x14dc29485fd1b72 0x2645878db10d7e 0xebc6d2819d036e))))) (q (q (q (q (w 0xc0c182806300be 0x141a8834d01ce 0x365a04cc6b30022 0x254a6d2c0e70216) (w 0x23846c74db182b6 0x254c2be8a630eb6 0x156c2ae84eb1b62 0x14a42fe8da50226)) (q (w 0x64400280e70a6e 0x36342888da28a53 0x6443598dfd1a26 0x8fc0534511992e) (w 0x54c67d806f048a 0x17640ce81b71936 0x1d6c6c781908eb7 0x26464b86d101ce))) (q (q (w 0x14a435f40998d66 0xd3418183050132 0x325c36886b306a2 0x66460f40998a22) (w 0xb740418045048e 0x6da022c1911936 0x1146c7819d1ad6 0x42c2aa855101c6)) (q (w 0x17e429b818b12a6 0x64400280e70d7e 0x29c64d40458b96 0x313c2db418b833a) (w 0x102c56781130382 0x2ac2538b1b096e 0x1a402d806112f2 0x1f9a089c005085e)))) (q (q (q (w 0x62c08980830332 0x185c3098245047e 0x1142ec86b91232 0x98c137805b00d2) (w 0x26403083a1074e 0xc1464b81910a22 0xd3407382f70606 0x11636886b306a2)) (q (w 0x2660ad8153189d 0x18da089c9a317d5 0x162c70442dd84d6 0x14461bf8e38869b) (w 0x34da294c0810ed9 0x30da30bc2351302 0x854612800517de 0x1d6e30588808d67))) (q (q (w 0x12f24a9c0cf03a9 0x61225ecc15040e 0x23dc1cd4b1b826a 0x1141ad48f7832a) (w 0xe401b89d8808b 0x344e0188e8a992f 0xa2c30b8cdb0df9 0xcb411a830513ba)) (q (w 0x7641f989e88c2f 0x23c466786fd83aa 0xd7430b8b1c9b1b 0x349a30bc30506ae) (w 0xa7c5394da5874a 0x36c629e85b494e7 0xd4a022c04506a9 0x36e6083820d06fa)))))) (q (q (q (q (q (w 0x836106837f0089 0xa3a6c6c2111b19 0x2043c2428f8bb6 0x138474787689b7b) (w 0x345fc4dc3978e 0x37361328c0697f3 0x1cba489c0071225 0x269c5d8472f85b2)) (q (w 0x24b6202892c9763 0x25125edc00d17b5 0x6b45b84945934e 0x5c62038170835b) (w 0x323a5b8ce3b1b29 0x73412c41ef83de 0x2aa62e88aa884b3 0x10a629c01118a5))) (q (q (w 0x269c2354043880e 0x27ce1f589f288d7 0x97a59fc1c1167d 0x7044ae425f87d6) (w 0x2d6e0e58b5a92bb 0x24b2093c69f024d 0x1a7c10e492d8812 0x5c62018170843b)) (q (w 0x10a629c00d18a5 0x4345014043896a 0x25760aa895c896b 0x33c2222c10b0889) (w 0xa644bf4a038ab2 0x365612185fc991f 0x1f4a3c5c15b0f15 0xb045544dd386ce)))) (q (q (q (w 0x1f3e07d87ce9bc7 0x2b4a6fbcde71aa5 0x3cc17a4ad3857e 0xf061e08bbe9bf3) (w 0x1fa25dfc6830d59 0x4d46be4dfd965a 0xf7a6bec5730ada 0x26944d64e0986ca)) (q (w 0x3b44214e0f973e 0xd9c1a2479b8f36 0x58402c818c9c2f 0xa5c0c3405982ca) (w 0x1e4c1ba886682c3 0x2e6411f8ba6852f 0x25b60a3896c9733 0x387627283090d01))) (q (q (w 0x25a70fc05f02c9 0x3762712c007001a 0x13cc55d4e35862a 0x6740c481b69577) (w 0x39066e987ea9c73 0x2332157c2af1075 0x1a72729c84d06ce 0xd9c48d4e558a12)) (q (w 0x10ba733c8a71caf 0x41477b4e6b936e 0x39d646e8a369cdb 0x39ee0ce8e7d007e) (w 0x352743c0910fcd 0xef437b4e89820a 0x16602c81868def 0x33f2745ca611551))))) (q (q (q (q (w 0x1d40c44cfd85a6 0x18d4147863a9d1f 0x2ac0e089fc851f 0xb4c12349fd815a) (w 0x3ec3f14e918416 0x11a438e4e999092 0x3a6e03d84a48e3b 0x2eec06481d90d01)) (q (w 0x288423485310afa 0x3a6274fcec509c2 0x3a6628f851d0836 0x16d42dc84ab0e25) (w 0x2de414286dc9d47 0xf841ef822b0d9e 0x96613d82589d53 0x3aae1cd839900a6))) (q (q (w 0x3ad63c483750fd5 0x5b20b4c43902d1 0x1ba437280d90506 0x23c206cc3fd0e56) (w 0x2d720b6c21104e6 0x92e160824b0772 0x9ce16682d1183d 0x3141d08c2f0251)) (q (w 0x309460e42838196 0xacc31685bb094a 0x1ba612487db00f6 0x37f25aec4c71559) (w 0x26a465387eb190a 0x12344698b171612 0x1f8405780a70576 0x317c01f81e30fb2)))) (q (q (q (w 0x31ec3744b1784e6 0x4cc0668b1717b6 0x317401f8ef71cda 0x2dac3f283b301b6) (w 0x2c5e1398c5f029e 0x2843a08ba10fb9 0x25fc374866108b2 0x114436984b31cf6)) (q (w 0x2c5c1c282350486 0xa0c5b583b30fca 0x1f8462f8c5d029e 0x6dc01f81e30fb2) (w 0x2861da819d04e6 0x1f6c62b8b5d0fb9 0x161403a8e7b08de 0x1fa406d81870306))) (q (q (w 0x24c50286c90e86 0x6740db87e1012a 0x61a141c7d919d6 0x53c06d823514a6) (w 0x1f643f08c5f0576 0xa0c139803f015e 0x67413981b70142 0x310c31440a19cfa)) (q (w 0x2860f280a08507 0xeac3a1845f1a35 0x28a45d482d504e6 0x1f6414f88f519d6) (w 0x55c26e4451871e 0x34244e0445f826a 0x26040c3807505fa 0xb5422f8183075a)))))))) (q (q (q (q (q (q (w 0x1f840ce80df0fce 0x26d42288e7d0fb2 0x117e05081b71cba 0x34d46748d070c9d) (w 0x307c12e8073053a 0x6744da845f04e6 0x28472e84510fb2 0x36c5d640a1836e)) (q (w 0x114601d8b2084e7 0xe0429985f306b5 0xcbc095445f8216 0x34ec752432f8262) (w 0x3ec503876c89bb 0x18c24a46e9832a 0x33c062818491eb 0x3924421497f8622))) (q (q (w 0x1e040d5831a9453 0x2054458887f1372 0xb8c07d8e169373 0x22244f486810fe6) (w 0x4400a886b0fb2 0x294e1fa800b07e6 0x2bba58bcc970859 0x15ca5aec20f1b2a)) (q (w 0x2eb604884591a02 0x1aa60ec38114fd 0x1c6234c43937a 0x315e1ba8786988f) (w 0x317e1fa83f10c75 0x33a667b8c7b84d6 0xd8c5bd8db50db9 0x11ec3134ceb86c2)))) (q (q (q (w 0x3244994d0188ea 0x17143ff4d07860e 0x135c2a985309a13 0x321c5d8878e9a77) (w 0x35526cac5c5084a 0x135c2018a77170a 0x1ea44cc8ac89aab 0xa9c19d890c9593)) (q (w 0x36d61de82531b4e 0x37f643085bd10bd 0x1822628cc511095 0x1c2c12d4e178ea6) (w 0x39264828b6a8e17 0x2e74029841f1305 0x340421984cd098a 0x28542de8b6f094a))) (q (q (w 0x16ca4c1c45918e6 0x16dc0c784a3086a 0x6ac3f3418f8956 0x1ae44e74e7b8f02) (w 0x321c20849cf8bee 0x162c50d4b939726 0xb1403f831a990f 0x3a9635d804480ff)) (q (w 0x226c45a8cd71119 0x1472446c5d50b9e 0x90c66e4cd78a7a 0x90e2ec835b06ba) (w 0x39bc66e837906a5 0x92415f82a69d73 0x32a60038ca89d83 0x622726c3791c99))))) (q (q (q (q (w 0x1de03b829d091e 0x20a406880cd0c2d 0xada14ec30513d2 0x27a6109825d059e) (w 0x2e425a2cb4514f9 0x6425dacb6b176a 0x2445994ec398ca 0x16142bf8c4e9da3)) (q (w 0x313c2708c989daf 0x3b6e36887c69db3 0x272276fc6f707bd 0x250c3d549c983ca) (w 0x7d408585330826 0x1f2c29b853d187e 0x7c44844ee19db6 0xebc171805f057a))) (q (q (w 0x1f2c37b82691276 0x3b9e76d87b3076a 0x3bae1da82110ded 0x1ed43e289750321) (w 0x17c0ad8b6d12a2 0x49c09a806700ca 0x3bac0028edb0f96 0xf7c6c28eb69ddf)) (q (w 0x6443da843114ca 0x136c4a889dd0822 0x3264034806308ca 0x16146278eef0afe) (w 0x1eb43df87b90f82 0x3b6c3e581270f6e 0x3c6a75bceeb000a 0x28fc53283df0c82)))) (q (q (q (w 0x1f140c887b504a6 0x18c234895113ba 0x49c19c87bf00d2 0x198c0028edb0f96) (w 0x3bc67778eb71dd6 0x3bc44de8db10f75 0x3adc76d87cb1dde 0xf7c70685b49ddf)) (q (w 0x3bac76d87cb1c1b 0x3ade77787bd1d6e 0x8546888ad71275 0x39c60087aa95af) (w 0x3bc60c883d31966 0x337450b85bb0cd9 0x1f24778893b05c6 0x49c56b8eb71baa))) (q (q (w 0x1f1c0028edb0f96 0x192431c4ad78f82 0x12fc0738ef89de3 0x19bc0ca8c590a6e) (w 0x26477987bd0b6a 0xebc171813502b6 0x1f2c6ea87c91276 0x3adc56b82631db6)) (q (w 0x2cb404c8ed695af 0x3b6c3e58ad7076a 0x64256bceb70f92 0x17c3d589511a1e) (w 0x1f2c0938ed7026a 0x1f2c59680051db6 0x1bdc75b87c91db6 0x3b5c3664ef595ae)))))) (q (q (q (q (q (w 0x2b5c37b8ef500ca 0x3b6c3e58eb71baa 0x3b6c59687ca95af 0x3bbc70687bc9d6f) (w 0x3b6c3e58eb70f92 0xed41d786f69d6f 0xdbc6c08b289daf 0xf841ef82c30582)) (q (w 0x25440c88ed71d6e 0x2b5c033806900c6 0x1edc3d687bf024e 0x2b5e0028edb0f96) (w 0x2b5c594cdd707bd 0x25bc4cb4eb79db6 0xed437b89bb0132 0x25be2c28c4f1d6e))) (q (q (w 0x2e044c484570e51 0x150c2a38d71057e 0x9bc0c887c50b6a 0x1eb43df824904d2) (w 0x375c3d987cb0f6e 0xf1c4b78edb15ae 0x64222bc7c70dee 0x3b9c6b883450dd6)) (q (w 0x1f2c3db87ad0f7e 0x2b5c6eb87b30096 0x24ec17183c71db6 0xed422b83af1de6) (w 0x2b5c6eb83df0dee 0x7d222bc1b71db6 0x6dc1ef46eb9442 0x2b5e32f85f892df)))) (q (q (q (w 0x3ade10b8bef0576 0x3b6c1af85eb1bad 0x1ed40db891a9daf 0x1ffc41183ad1dcf) (w 0x34c33e8edb09be 0x1bdc59444df9dae 0x3b6c1848307036e 0x39ca26fc4df0d02)) (q (w 0x137c3ae83951bae 0x2ca676d87cb08ae 0x369c6068e230f89 0xbec0c88e5f0f8b) (w 0x2894541821305c6 0x315c6eb810706b6 0x1ed437b83df06be 0x137c3ae81b71652))) (q (q (w 0x2a0e76d87cb08ae 0x397c10987c50321 0x315c0838a2506b6 0x1bdc76d87cb06be) (w 0x246c6eb82fb0f6a 0x137c3ae81b70f6a 0x19f41718edb08ae 0x16d23e2ca830d06)) (q (w 0xe546eb83df0d8a 0x1f2c29e8a830f8a 0x137c3ae81b71db6 0x2d6c2f747c588ae) (w 0x1f0c2398a610e56 0x24b469d882f0822 0x30fc2a385430212 0x1efc3dc87c10a6e))))) (q (q (w 0x3b6c3e587b70f5a 0x2ca67468a209507 0x1ecc6eb8a830b69 0xf1c37b83c9072a) (w 0x2ca42708c4f036e 0x3b6c22b84df0eba 0x313c70687c503ea 0x2ca427087bd036e)) (w 0x7d422b84df0eba 0x137e76d87cb0f8a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(13,131953946189999),(30,6752269527285920596103),(33,596752388456989396940082192529),(34,1121499123901980838),(36,977373488317800582),(44,544759510679549847462585991314),(53,133605495619799),(54,44531004028663239178086170507574640650),(56,72845898136035275971076235),(59,507612242114560930430376452250),(63,30225580672271335360290833),(65,9664061455),(76,102814740209757),(77,1062978719844090060),(80,842269347316768798),(90,14315123807346273828881),(108,613067066593211500511471382748047497704131291957579415570),(110,64383048328715367900954771),(114,534854175943384603354314457224),(128,118477903405421912725274630),(136,7158178969948368552070),(137,8855495625550381531275),(140,8117553796211801292946),(141,32439351369757),(147,126456119214201),(151,127001244287006),(155,123615100178952994481725446),(164,7158178969948300705824),(165,2990435),(166,85232590958001442349342730),(176,66497783078335928956305556),(177,125903880405126),(180,1115162498626862554142646482961081441754259482),(181,12214255649),(182,73450877464594764998754476),(184,126458670014677),(186,1080963976327979040),(188,16643981345),(197,792711609139134497),(199,50582434078747),(200,1425454),(207,409857804741091353),(208,1116978477548183583),(214,6174269457),(216,10470228001),(217,9150621008333282427014),(218,963870386016215063),(219,1277985),(221,1094503917571096749),(227,1022419930287661190),(228,80273610948643),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,8412526041763293757582),(250,1753174),(256,1058466873409495179),(257,10847144907794660253702),(258,10847144912192706764806),(262,1121499123834757255),(264,1094478076094898315),(269,614090803558139169737283010694),(270,1035928531287195769),(271,1035927981128999046),(275,102158438020457321854566470),(278,3221479453),(280,2312449737668461176812097617018914),(289,8597025012095827361942),(293,828762940709920813),(299,10994520702001000833034),(300,262473513392673069347169959946),(301,10994736881380184383498),(303,2332724718724998253256490438705158),(304,73148535446313658018480273),(312,837765199746654346),(313,56826413324833400894414988),(314,1053944578930204810),(315,1053944579064422538),(321,299616854572264415588386160680),(323,59927343505434),(324,1053939631262097546),(326,2039838),(327,1058470170803470504),(331,1116994972370288697),(333,16108069005),(334,8966135553199758074039),(343,1116994974383554617),(344,100067437764751),(365,131953543487662),(366,1062978719843836079),(367,517972787932651562),(370,32439284441130),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(389,837769598330101906),(390,1089973376620331187),(391,1089987120515678387),(392,1089973376486105234),(397,247607956904198815313656274958),(398,16711630906),(400,1089971173032910862),(405,616567288136468207895427080342),(407,7969808679346279465096),(422,409875398806208543),(423,1080982120351064202),(437,1121524412602171542),(443,614054529363309102598229131288),(452,136351858475160),(453,14563377184),(458,9150679559526753427591),(479,6752183927553227538483),(480,63778855542829),(510,14794739153262386675778),(511,1053892896446726170),(522,517972787127312415),(526,3357699279664776953878),(528,58639839069354977142194310),(529,12027736550504451858438),(534,117661167575174),(535,126457260597382),(543,6241755206),(546,75264561576132710384459929),(548,1094495120404390089),(549,127007620407462),(550,1094502817254269082),(552,435807185773817442327222927495),(555,10470121500),(559,75264229494199290384801945),(560,12175328519691929477130),(565,8486497689285307326664),(566,119860459298954),(567,128656552321162),(568,128657491845258),(574,136351656902713),(584,532372856547274895651708911754),(585,102816485187731),(601,72845344589573134576918664),(602,1035946124077547667),(604,12415631392),(605,16107839632),(606,579424854020289055635369484460),(608,2028466291749516060052333485178886),(609,73450656243292862095245459),(613,8523220017002955898912),(615,12470404365078758055954),(616,12470512451469814947858),(617,12470512453668838203410),(622,981886983817388059),(623,1094507215770058780),(628,981902380739747986),(629,1089988771796639890),(630,1089990970819895442),(631,66528171491357),(637,1121523314097250473),(641,7859263338288086687922),(642,65289853522512868277403784),(645,9150562451642387767445),(647,131951059394602),(648,9187573050422951600297),(649,73752592532275843088703636),(659,131951864709152),(660,819734300642762767),(663,1040455773166362759),(671,684626314170916880),(672,12683968544),(676,15052993573043099418649),(679,2434136767347830231678982132613144),(688,136354006220952),(689,9150404814659709632569),(704,990912328638873675),(712,62870636662092568835793031),(715,15052993575241854238749),(717,8633859946850014077069),(722,1080983769818849307),(723,1094495120471548054),(726,71032767692543465094471831),(735,194620672491619),(736,194621209362531),(737,194621209395299),(739,68613440138143526198296711),(740,16242229475),(741,16242262243),(752,10847144907794660253719),(757,116010826260627),(759,8965662612559271223334),(765,1080990366620311591),(771,1621353597059530792),(772,1621361843598065704),(773,136905372786883),(778,1085496714557874315),(779,1094477526070411414),(780,16241279009),(781,1117020816129196200),(782,1117024664621220021),(784,117570471193471488694116358),(785,1085494518957334697),(792,39216688545572550453213186462837874828),(799,287234129079792653727600803874),(801,94015492808778),(802,1639370194860736556),(805,1058458625931436205),(807,8855504637145870639246),(808,131957302050988),(809,78617229123606),(810,12482723873),(818,986374640459890721),(827,1080990366620311594),(829,1099011915513651410),(841,297140974714950986839901093940),(842,1121529913046393045),(845,134706416484532),(846,136355885252788),(851,1121523315976298665),(857,69823804974938738677637293),(858,3691380761),(859,517972787932479526),(868,73449401725068867697614982),(874,14351864145614343323654),(875,66528171671602),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(884,6715263409007521685530),(885,118761349767254),(887,10470162465),(888,3350811),(889,247603725700719154157431570448),(890,32947139636544433371283490),(891,12483526717),(892,963869287847886934),(893,3187043),(894,73449143448125039587704966),(895,3186983),(897,1058466873409249419),(899,3186987),(900,32887555829238513279856572366180244096503817838664),(901,14905446625006609326090),(902,3350827),(904,8412701696994047139994),(905,1837523629790265410),(906,3186995),(909,3350835),(910,8966176086146227085451),(911,80273610948675),(912,74962256293718159898493070),(913,3187015),(914,13318999609771288756258),(915,96768432914478),(916,14942313105852063088706),(917,15052993570294320398402),(918,3318091),(919,8892371075658583056529),(922,3318099),(923,11878752312),(924,3187027),(926,80273610948709),(928,8892357580805304238225),(929,80273610948638),(930,1035908187906162790),(931,1089951383434608754),(935,2454458794962264474872132001169474),(938,117659959230487),(939,8670960626972128403595),(940,131951194357894),(941,16711999683),(942,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(946,1053963273782263891),(948,15705358563),(949,1085496717511073962),(954,1089990971020664967),(958,1085463728873414795),(965,986391134678147211),(966,684627416971264024),(967,127008761258150),(972,4966309905),(973,8043600154838469697559),(976,1094493471136489619),(977,1080992559536848910),(983,121504155983932),(999,463918595878346783),(1000,136353804386393),(1014,8486322025807343861928),(1015,98410049232918),(1017,819735405792378934),(1019,837749804301860922),(1021,1090000867430719627),(1022,2080587793),(1023,133605830647955),(1024,14315123807345938333762),(1026,981864992377716826),(1028,119861063278730),(1029,64080595611984007657504902),(1031,58829979246609),(1033,66528171802674),(1035,83571004612638),(1037,481941791085092944),(1039,102266997989527),(1041,136355885252797),(1043,972895722380910606),(1044,8966135553199758000274),(1045,66496823744058005491163275),(1046,118211594469399),(1047,1040450275608019079),(1048,1089975025887764626),(1049,8929066404872709161106),(1050,972895730502393991),(1052,93469629595694),(1056,968375087236817043),(1067,1117010367815032890),(1094,133055538446437),(1096,126457192980614),(1128,1094495120471548102),(1129,1026942225639678146),(1130,2312442299146564760276648040136722),(1131,1117024659184517152),(1132,409860003831472150),(1133,1094503917638443206),(1134,8412692696941886718105),(1135,5906235423),(1136,1876001),(1137,614091710584585833374241325254),(1138,1026940026280878283),(1139,1094475876802961555),(1140,73450766883216111613165715),(1141,1058448728514674830),(1142,463901001410535466),(1143,972895731307700371),(1144,1094478076094898346),(1145,131951864815675),(1146,71334740861516985543000203),(1147,55617339480852335115362330),(1148,1040450275608043655),(1149,409860003831472142),(1150,50031738740750),(1151,481917598943272974),(1152,6862670706971515273230),(1153,1044962120431952007),(1154,8965991420966902775942),(1155,282280554095039643588122443794),(1156,66524144877606),(1157,126455515504777),(1158,3959881776),(1159,136355885252793),(1160,118211527385238),(1161,1035948325248360595),(1162,1062978716488294539),(1163,1053963273782313099),(1164,1026919683100868776),(1165,3959881760),(1166,3959881759),(1167,1044962122311065775),(1168,963850593868234838),(1169,66496823744058005826723980),(1170,1378133375638200343),(1171,707150362641645626),(1172,2028448957264014187371642338213922),(1173,14765744323),(1174,118210990121095),(1175,96218878451851),(1176,122408203798448790661775392),(1177,1040432131183337622),(1178,1117010367546597430),(1179,16309330098),(1180,517946396431958042),(1181,103366643826827),(1182,986407080079843475),(1183,7932924192900087103622),(1184,14430003350),(1185,43985163116575),(1186,1035946675981140168),(1187,1094504467595583658),(1188,1094503917571162290),(1189,1085494517078286505),(1190,121508719665298),(1191,1044962120432017583),(1192,1040432130981970062),(1193,7158142938951252525190),(1194,3221487645),(1195,109413756493959),(1196,15503745190),(1197,1053905541636317214),(1198,596756015787733446905841197195),(1199,12415623199),(1200,66196252509633430609363084),(1201,1040428282691068039),(1202,1085494515534741673),(1203,6107537440),(1204,118211795427475),(1205,842274297670213779),(1206,481935193411117087),(1207,10469474360),(1208,72846304000435343800713352),(1209,129206173802669),(1210,481918149437284378),(1211,9150639005137793646639),(1212,6494024117452704669832),(1213,118761685803158),(1214,65289669010057027776749704),(1215,599229476797202399425694245004),(1216,102816753819802),(1217,2332742054721878788405403396096014),(1218,2028404384168011861222355525255174),(1219,2170465435547780508135207559380998),(1220,72844274430690835927859232),(1221,136347294523422),(1222,102816283836477),(1223,481917598876090382),(1224,455612715245090992391564951686),(1225,1117021357562339383),(1226,8633913992245169733770),(1227,986400482137440410),(1228,136349642858551),(1229,9150639005139001606187),(1230,102158511920029105136517204),(1231,1044962121572802695),(1232,463924642386993199),(1233,129207784136843),(1234,129207784038539),(1235,14497276099),(1236,990912328639144083),(1237,103915594293390),(1238,1058448728514699406),(1239,517946946456313882),(1240,788222854663643278),(1241,14698438810),(1242,846779546028187787),(1243,7416487435123968778406),(1244,1080943078560489486),(1245,990912328303599755),(1246,1094495120404332698),(1247,118211594215559),(1248,4624936620792319960538468557439124),(1249,8412710711340798976150),(1250,118211594494102),(1251,120410617782426),(1252,131953543487632),(1253,247607957310063221429000994847),(1254,136351858401432),(1255,1080990919330308294),(1256,990912328974688403),(1257,2028404386284037923462673126735878),(1258,7564079388915934544008),(1259,265729972281516046),(1260,1094477526070509718),(1261,100617260679225),(1262,1094477526070542490),(1263,119311374540934),(1264,79171011477534),(1265,133605831188693),(1266,1094498968963555482),(1267,68916852234211894783967389),(1268,8892172917275381571719),(1269,124807925784691),(1270,3959832602),(1271,66528171720760),(1272,6107578442),(1273,2028471242300489109506482273075206),(1274,1053963273782313164),(1275,3758358557),(1276,1040449725516931207),(1277,8670992143371883397274),(1278,515043206896254627164032450700),(1279,58829979246621),(1280,66528171753560),(1281,9187573043827760636039),(1282,102814740168737),(1283,17594266632209),(1284,265729972281516054),(1285,68916704768357243251392650),(1286,6107512858),(1287,1099011914909311159),(1288,990912328639283339),(1289,824191169549557786),(1290,58830046847058),(1291,1085494518957400233),(1292,8929264587446643253417),(1293,66526628208720),(1294,6107627552),(1295,1035925232752582790),(1296,118761685926023),(1297,5905842205),(1298,100616656593031),(1299,8486331036855090659496),(1300,8043618185727237677083),(1301,56630755123282),(1302,55616491349509745386070151),(1303,8966176093294126874824),(1304,58639802126322834567553158),(1305,1193225992035504769351963476334033625973735442),(1306,534855084408654759800486330503),(1307,65289927079803932852248712),(1308,11289920815357093109783),(1309,396364600662482975),(1310,116006597845042),(1311,7248511035),(1312,391843406298734618),(1313,4026990623),(1314,129205167022126),(1315,1121529911972389045),(1316,96218677297201),(1317,1121523315976364201),(1318,1121529913046130869),(1319,1044962122311319752),(1320,8966135536155247419546),(1321,1117026312613552315),(1322,1058466873409683661),(1323,1117026313418997970),(1324,8929070911221921120426),(1325,7785513019),(1326,73753441105024531137265723),(1327,6107562016),(1328,2454431560583041301546289728946210),(1329,986403780672577675),(1330,3959816224),(1331,128101225758808),(1332,1058448728715903022),(1333,391843957598208031),(1334,310374242490502703344517289643383903584392),(1335,544998780521848870),(1336,8633918497494601515146),(1337,1053962721878499375),(1338,11326598117525976858630),(1339,133605831123122),(1340,1012661248707141040763291418634),(1341,1842027227269890082),(1342,96768768655499),(1343,1040432681274515591),(1344,12507189738243388162054),(1346,14832845001),(1347,6751778579393078878234),(1348,1094503367077224661),(1349,120960976576539),(1350,8855495607955443761286),(1351,118761685434439),(1352,284756435575738605669514952710),(1353,601708682971479263127449272524),(1354,8080646800015419990151),(1355,7785373725),(1356,133603750527158),(1357,954879131560116373),(1358,1080993118353596618),(1359,1080983763511033882),(1360,129206643695786),(1361,7158129430352400441490),(1362,32947139672586426409041964),(1363,287234129338191203542279716930),(1364,31738066224962816346259490),(1365,118761685377159),(1366,1053962165746810910),(1367,120402764980251),(1368,120960976511003),(1369,1085496717980950733),(1370,117270269065076169429549090),(1371,103366642786331),(1372,118211594018951),(1373,282280555386464868729455443986),(1374,544986136473501727),(1375,127558852821031),(1376,13282200732404309229640),(1377,8855495604659660652719),(1378,74962366992199753001500882),(1379,14630469665),(1380,1116976278525149239),(1381,66528171884636),(1382,15704342561),(1383,8929206035155875692742),(1384,118761684885527),(1385,96218407903247),(1386,119857237147681),(1387,1085494518957351078),(1388,1094504467595583690),(1389,1085494518957662409),(1390,1966113),(1391,1121523315976626377),(1392,8966203116541158547657),(1393,972895730301067417),(1394,73148646149317537614151818),(1395,1044962121573015718),(1396,34458149440711615975153682),(1397,11878727712),(1398,73148646153823890047664332),(1399,1094477526137757862),(1400,1094495670428459155),(1401,65289410557456870878118033),(1402,2028471242602572963445848871862306),(1403,8412710713539151020189),(1404,8560329705972183711912),(1405,8929061901822569136274),(1406,1121523315238314134),(1407,6457018031068129837089),(1408,517961790601289747),(1409,9187505488733838868674),(1410,71032730754029767500349595),(1411,1040450275608289415),(1412,9187505488733100589209),(1413,1094495670428213395),(1414,842273746773524627),(1415,134706416558269),(1416,65288746528717261354746001),(1417,517970588104065111),(1418,1094498968963309715),(1419,8966081500107618345143),(1420,130306826453197),(1421,8117288054694178029595),(1422,1094478076094898330),(1423,1121529911972421813),(1424,53199119357155448965939336),(1425,3959767066),(1426,1094498968963342483),(1427,8670987639222433071242),(1428,9150679559528632696967),(1429,63228495716405),(1430,66528171753532),(1431,824242854582894678),(1432,544992186337779753),(1433,391843406298734606),(1434,2312442300960211771139970346336296),(1435,2434171435411844410366175868420162),(1436,8966176086144348250251),(1437,36558171682005433899783182154179158156),(1438,8966176086144348250259),(1439,4462667441652123926058495919726737),(1440,136354006221005),(1441,3357699267022003896351),(1442,788221203583557664),(1443,1117020815256895700),(1444,851282596369686674),(1445,1094477525197996179),(1446,1338782651207984607975840436797446),(1447,66526292607008),(1448,1089990971155439762),(1449,463901001343385614),(1450,1094478076094660755),(1451,517963990832963606),(1452,517963990832963654),(1454,8966158060200966676649),(1455,16107405345),(1456,1117024664621359281),(1457,73148683038287243408384145),(1458,14831779872),(1459,544986136406392863),(1460,131951596634200),(1461,1058448728716075162),(1462,1094503917571096746),(1463,58830046847002),(1464,1044962122311319761),(1465,2454453842597238586166346861051922),(1466,123615100291544634567647238),(1467,8120606752),(1468,6174449696),(1469,14315123789751940145186),(1470,122407096840658888262115334),(1471,32439150051353),(1472,14905419600110645796898),(1473,102816485294234),(1474,133605831155925),(1475,100065222467638),(1476,16711598134),(1477,7932775542222855282762),(1478,8117553796212875042963),(1479,1085463728873414798),(1480,1058449279075868826),(1481,73450914551760238665105602),(1482,1085463729074946190),(1483,1085463728604979342),(1484,1040455770481967273),(1485,66196437098682903925309578),(1486,58830449500202),(1487,8670987648018593210506),(1488,66196547657538609962229900),(1489,601707171482019217629267410998),(1490,1121529913046163637),(1491,1040428282691272873),(1492,103366643761299),(1493,463901001343385631),(1494,3948013107171844939802),(1495,544992183451983894),(1496,972895730300936330),(1497,69823878784448976383066262),(1498,8670811983992618975386),(1499,103915862761628),(1500,1121514516997619865),(1501,873796744135131270),(1502,8966135548799832473746),(1503,134698295296056),(1504,1035946125889290383),(1505,1035946125889290374),(1506,73450656103665879947215002),(1507,1094498968963571890),(1508,1094498968963571893),(1509,58639802162356030840946826),(1510,73450582456316567458594962),(1511,8929066404873044705419),(1512,1040432681274695830),(1513,7158124910807975280774),(1514,8523413684433464967302),(1515,131957301944492),(1516,8966158069546815512711),(1517,1053962721878532243),(1518,2089335797133173826439968242941962),(1519,73449401725068868234485894),(1520,129206173646957),(1521,517946396499173414),(1522,8892393620595223904326),(1523,8523368657782637453447),(1524,8855495625552529277082),(1525,8855495625550381531290),(1526,599232499111764944048062873743),(1527,127008760782983),(1528,66528171851832),(1529,1040450275608436886),(1530,1040455769877831815),(1531,97309933518862),(1532,134156727279763),(1533,1121528813870399654),(1534,129207784546474),(1535,56630687957006),(1536,25840670990358),(1537,396364601467789343),(1538,131953878859803),(1539,1085496717980573866),(1540,56630687907854),(1541,1080990360245190670),(1542,3959832618),(1543,163425616307353245215308726278),(1544,1089970077414260850),(1545,2454453842597238586166346861051931),(1546,8412526042313250930856),(1547,85221816000646),(1548,7158183480145401471146),(1549,7158183480145401471149),(1550,1121523313090437255),(1551,98967590600734),(1552,824256600088977543),(1553,1117026313418776754),(1554,1040455773099180166),(1555,1094503917571063974),(1556,1094503917638443174),(1557,102816753819818),(1558,1099011912359174291),(1559,101716571013289),(1560,127008760971335),(1561,995415378779332754),(1562,1053962723422060682),(1563,6862977020473640075402),(1564,1121496924475957398),(1565,842269349196808334),(1566,824254950485901447),(1567,1116978479696125980),(1568,1040455772025577647),(1569,1094496219915960474),(1570,58829979648070),(1571,1094501167717859475),(1572,968374537145409671),(1573,5905842193),(1574,6107578394),(1575,14631010397),(1576,8634112154473641828406),(1577,8966104026350548803723),(1578,1058470170803527855),(1579,702645112874147868),(1580,517964540790104090),(1581,1040455770549117063),(1582,792729753027223687),(1583,15772180650),(1584,788210208870621214),(1585,788223404620783751),(1586,96768768532615),(1587,1085466478122491934),(1588,1085496717980590253),(1589,990912328102027403),(1590,1053944579802652841),(1591,1085466478122246174),(1592,11677196303),(1593,58829979648014),(1594,96768768688143),(1595,842273747780182166),(1596,2454431560583373378968413519839266),(1597,129205704024239),(1598,1040432681274704047),(1599,990912328639144093),(1600,824258249557745814),(1601,517963990765748250),(1602,14630494238),(1603,66526561099856),(1604,117655865073694),(1605,9150638968851158327395),(1606,792729753094307879),(1607,130307833036989),(1608,596758131740044746872449204366),(1609,129208119345182),(1610,128104850071694),(1611,1094484123408851079),(1612,115459191160925),(1613,1179681),(1614,65288783476248604570755208),(1615,8892357563211104788625),(1616,616555801939071663091001532552),(1617,9187505471138766872729),(1618,720925),(1619,1117026313418735794),(1620,8929061901823173116039),(1621,102265051635847),(1622,8080367507011749019670),(1623,517972787999858726),(1624,85771571306524),(1625,103916131229846),(1626,1094475325906272403),(1627,1080966172868272179),(1628,9150666051479267508390),(1629,117570471175457090184601610),(1630,8707921672960638042284),(1631,47831910178841),(1632,14497112150),(1633,119860459298963),(1634,1116991675178483832),(1635,8634098664021563957402),(1636,70730646787499302584705038),(1637,981870491076845706),(1638,1058442681200779430),(1639,103366643605651),(1640,968375087236792473),(1641,9150679559526753444023),(1642,74962366987671961165291689),(1643,66526292623430),(1644,9150675030637351862389),(1645,124806650757288),(1646,8412557571359201657000),(1647,1026919682631073959),(1648,1062978719844090065),(1649,133057014079605),(1650,1117012564825276509),(1651,1116992770998689846),(1652,1058448728513773600),(1653,960671695807917995167299452962),(1654,616567588965839938867956891782),(1655,1099011914909573335),(1656,1094495120471548039),(1657,1012654900665982928595003260938),(1658,990912328102273181),(1659,8670843515787280842784),(1660,1058466323049701515),(1661,68915671624569631903293594),(1662,8892357563211104788655),(1663,8670811983992216232071),(1664,58830449418317),(1665,1094477526137757831),(1666,68915671629080378624761991),(1667,8966158051953823932563),(1668,1094503917570711699),(1669,8412710711340798935190),(1670,1044962121572728967),(1671,25840670990362),(1672,596756014607177867081553330315),(1673,1094477526070321287),(1674,963137299869344482792659181591),(1675,2312442300355490579888528234397719),(1676,2312442301262406305528384630046738),(1677,1080993118353236138),(1678,120410617364555),(1679,59380809293866),(1680,1040432681274720431),(1681,8080367522406791356466),(1682,968375087236694151),(1683,66195846802871445708161179),(1684,56631426211878),(1685,517946396499173398),(1686,8375664084311025746090),(1687,68915745429563624255717533),(1688,1094495120404078731),(1689,9003105611335123452051),(1690,846779546028318867),(1691,1026919682631098536),(1692,828762948898177171),(1693,1094492921246458006),(1694,8043483010116975058958),(1695,486447588594638895),(1696,8929278093840833822746),(1697,96768767647783),(1698,1035926881885814886),(1699,6862873409089941487648),(1700,8928908745346887942176),(1701,9150620988537844391975),(1702,8966144560948835467414),(1703,40686628233247),(1704,70730204047590304023756826),(1705,391843957598109727),(1706,8966135551550423122054),(1707,1094498966815842487),(1708,8966176069101918019757),(1709,1121529911972405426),(1710,15052993573043837698114),(1711,32438948716573),(1712,32989040074777),(1713,129207784300683),(1714,68915671629080378624622727),(1715,1121498024188764299),(1716,5368971293),(1717,539805937133561809179447034001),(1718,56630755123222),(1719,596756014607177867081553363110),(1720,66524144861216),(1721,16644989123),(1722,1099011913835569335),(1723,136898996682886),(1724,118761685672083),(1725,9150422813659686715424),(1726,56825417187133271686398026),(1727,792729753027199111),(1728,8120770592),(1729,1062978718434410635),(1730,1824012830908153922),(1731,828762948562706567),(1732,544965794837422121),(1733,6863017558368784269427),(1734,8965964399369407094918),(1735,131944549711894),(1736,16616688732437931716369072554770653190),(1737,63775701344301),(1738,8966176092743297212554),(1739,131951596265494),(1740,8120664089),(1741,88859811120687052400967720),(1742,16949685320931284596141119062757670946),(1743,116006262300770),(1744,8120926281),(1745,990894732291956769),(1746,66195846811884692344004763),(1747,481918149437308975),(1748,213862125977699),(1749,842269899086766219),(1750,67128468243458542767206983551720685602),(1751,1058472370967634059),(1752,66526628208672),(1753,122406174417886809864421391),(1754,481917599413043247),(1755,950361788171845811),(1756,824256599686324359),(1757,1094424741257109535),(1758,1116971880478400527),(1759,1062978718233125037),(1760,4243233078744281964594),(1761,73450877604221746274427030),(1762,66497856761726133561598091),(1763,62870046285209169762017416),(1764,15053083652733704405030),(1765,2434144198313054525625848377425954),(1766,1085496717980688557),(1767,409860004838113311),(1768,2028404384168196360188290884845583),(1769,100063678767134),(1770,1089956879851757596),(1771,1116992773615460380),(1772,282270278373146871828672757766),(1773,136354072559709),(1774,68915671624569631903293579),(1775,842272098311438490),(1776,1825580289944514897476308764278790),(1777,31738066224962816346284066),(1778,96768164479022),(1779,3288653839),(1780,66523205206033),(1781,7785373756),(1782,463924643527843887),(1783,117269494108169190139822114),(1784,1825580289944514910987658006249487),(1785,1116978479159238688),(1786,16107307089),(1787,3209985700644453081103),(1788,757653760568581784290281644055),(1789,11878760480),(1790,8634112156672665083962),(1791,17594266599441),(1792,842269349196734606),(1793,100059182391311),(1794,8892389092256384262289),(1795,391839008252223513),(1796,32989040082969),(1797,463901001410535438),(1798,544986138554105888),(1799,8670987648018593210537),(1800,15369650290),(1801,7158165463545855164550),(1802,119856431865872),(1803,1837534625711849512),(1804,1080983759416959003),(1805,1080983767805583387),(1806,1094498968694907027),(1807,981886983751221391),(1808,66528171753501),(1810,9866182799),(1811,2250768515762013560846),(1812,4966195214),(1813,8121000024),(1814,6752183897313234911246),(1815,66524480462880),(1816,1116992767172804638),(1817,8043744286519219970071),(1818,282270278373169389826809610246),(1819,94011398602766),(1820,990895282450432033),(1821,15571148995),(1822,846779545893945483),(1823,119857237680263),(1824,136351656124446),(1825,6493974569610130817105),(1826,30226576909058900492615714),(1827,1103507265045233832),(1828,601709890642776143012215996550),(1829,66498483964537087903039633),(1830,55315034689386229911437448),(1831,1094492919233421465),(1832,65288783476248604570755222),(1833,136355549462585),(1834,136355885293748),(1835,66524413354016),(1836,66527433515063),(1837,16616688715104353277841031299877453839),(1838,851283145185796126),(1840,131953476337832),(1841,539769061058762446553242501160),(1842,72538648572195291275821096),(1843,9150566894760687493152),(1844,66526561099808),(1845,69520577260741613749321862),(1846,64986551913254707258335368),(1847,1026919682966642856),(1848,4243233079294842822703),(1849,66528238821432),(1850,4624921765511848427887129443590280),(1851,1080992565912002603),(1852,102258474082319),(1853,16107307041),(1854,1245217),(1855,131956831084615),(1856,136349911810141),(1857,1116978479696576544),(1858,16107405405),(1859,16106512399),(1860,64987511238522682488291475),(1861,20106703297252134850209573165670432802),(1863,66498484090639526938230929),(1864,72846340961464289745772680),(1865,1117012018827821193),(1866,1022435325195247754),(1867,133050571571281),(1868,1035927975759634514),(1869,9597173830),(1870,581900129672843494267743715462),(1871,73450914502215694894686402),(1872,1058470170803527819),(1873,1837523629454671904),(1874,1121524412870746278),(1875,968375087236694169),(1876,14315123811742910791712),(1877,2150183024130998385228195511517224),(1878,1040455771018895529),(1879,85771571363872),(1880,131955757875289),(1881,1094495120403849351),(1882,136349642858526),(1883,1085494518957334663),(1884,37886791143605540932545076570524688534),(1885,8855504637700055998634),(1886,7158178974346951868550),(1887,74962256293718160435437736),(1888,97318255058982),(1889,96767157788718),(1890,1094495670428688586),(1891,83016282275871),(1892,9150548929847785488473),(1893,136355549724761),(1894,9150679541931815551110),(1895,968376736571383955),(1896,391843407305375775),(1897,1085468127255666827),(1898,7718191139),(1899,950345293147611164),(1900,1094492917421260893),(1901,16711385116),(1902,122105197400136856654594080),(1903,102265050824736),(1904,6752210941453202219036),(1905,74962366776000577105117318),(1906,1089973372055912480),(1907,102265050824732),(1908,8929174493463661822102),(1909,1094475325235093565),(1910,12415623200),(1912,1085496716369961130),(1915,55616380669045303061651592),(1917,115458788237401),(1919,6752314571529672384654),(1920,96218408640561),(1922,1058470171944280203),(1923,56825306493165181198278796),(1926,15435874337),(1927,80273610948641),(1931,66497856869826268782346380),(1932,1085468127255675049),(1934,11476099122),(1937,968323949811458074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c823e2c03517e9 0x1f1a541cbef042e 0x142474944df89be 0x14b429a810517f2) (w 0x14d4082804896b7 0x8dc093821e8093 0x1242964bf58056 0x13945ad40499122)) (q (w 0x90411e8e6b1123 0x115c3ae84e50092 0x12676d87cb17ea 0x14dc2708a1d0f79) (w 0xa40db85330a6a 0x126024823d805a 0x33c0db8ed90b69 0x375c35686830cfe))) (q (q (w 0x1f2c29888e90a6e 0x2efa5adc4e51db6 0x4145fc8dd7187e 0x1d744488b5b021a) (w 0x3b6c3e58049047a 0x1bdc4b7404988ae 0xd6c4ec835f047b 0xd7c1ad8dd69123)) (q (w 0x276476f496f9db6 0xac014889096b7 0x14f45cb8eae9c47 0x397e76d87cb0f76) (w 0x1ecc72f8ded0f61 0x6dc3dd80271c46 0x137c2dd80490f8e 0x18043574ded8056)))) (q (q (q (w 0x25bc6f687c30bfa 0xb401580290a7a 0x3b6c02487bb0f96 0x1a0c6998ee68053) (w 0x115c014875d0d5a 0x1f2c02487bb0a7a 0x37dc5994ded9db6 0x39cc3e54df787c6)) (q (w 0x2fe43418edb0f76 0x115c014875d0092 0x1eac0db8df69c47 0x32d43d980490f76) (w 0x115c014875d1c46 0x7c46a987aa996b 0x8543d980490f76 0x32d476d87cb17ea))) (q (q (w 0x32d45fa85c51bda 0x12676d84df0f96 0xd7c62b88e71bad 0x1f2c014875d0092) (w 0x1d72014c4571db6 0x315c6eb8a7f11ce 0x115c76d87cb06be 0x239e083875c8093)) (q (w 0x14f461f87a103e9 0x1e8676d87cb0a6e 0x23a627288e90a69 0x6dc024821916b5) (w 0xe6c09a8c9894ff 0x3bec3da86f70b6a 0x1f2c1718679060a 0x2d6e0db84df1db6))))) (q (q (q (q (w 0x1a842a18aa71dc1 0x36042f48ea30e26 0xf8c1ef82c314f6 0x1f2c3db87ad0f7e) (w 0x1da430f85bb1db6 0xd5c1af81f109be 0x224410987b116b6 0x22460db8a7f0f86)) (q (w 0x29fe07381b71801 0x29fc3d88aeb18c9 0x22440838c570f56 0x224676d87cb036e) (w 0x2fe43dd86831ce5 0xc1c26f89331d2a 0x49c02484570eba 0x29fe76d87cb1122))) (q (q (w 0x1ab43418d330479 0x1e842e2804914fe 0x1f2c448875d024e 0x12622b84df1db6) (w 0x1e840688bbf0cfd 0x3b6c0248dd70f96 0x375c35687ca847b 0x19fc3418edb0092)) (q (w 0x14dc29e86ea9123 0x3b6c3e588910dd7 0x1ef4627856e94ff 0x1eac6fb87ba95d7) (w 0x375c3d98aeb09c2 0x12fc09a8edb0092 0x8f43ae8a7f0f77 0x3b7a11ec1b708ae)))) (q (q (q (w 0x1246eb83df131a 0x8f611e81b71db6 0x3bec0db8c990b69 0x1f2c26f823d0cf2) (w 0x29043d5498d9db6 0x1243d9898d026a 0x327c057498d836e 0xbfc2538cb10386)) (q (w 0x118c76f85b911ba 0x1d7455c842b0ed2 0x313c64c8579019e 0xa43dc87c10b0a) (w 0x6dc0248dd708ae 0x3b6c3e587c71df6 0x26340fa85350a62 0x16d426f823d0cf2))) (q (q (w 0x6dc11e86791df6 0xa676d84df0f96 0x1246eb87ef0f65 0x70e01480e71db6) (w 0x1bdc1d687bb1121 0x375c1ef81c3076a 0x1d72024cedb0092 0x1e840fa81c38212)) (q (w 0x6dc024853d187e 0x115c76d87cb0052 0x12608281c28053 0x1b341da83ad0ded) (w 0x3b6c3e58dd5189e 0x35e401484e301a2 0x2b2a0e1c4570eba 0xafc4c486ab18f2)))))) (q (q (q (q (q (w 0xf7c1f183c9078e 0x1f0c3e38dd512de 0x14cc0e1882f0072 0x150c0fa80491df6) (w 0x1edc3d6853d187e 0x1f2c01487c908ae 0x1260db85371db6 0x1f2476d89ef0f95)) (q (w 0x2f2a0e1c0490052 0x115c3dc896b11ce 0x137e0838ca8847b 0x1d740818bd1024d) (w 0x315c6eb823d09be 0x3b6c3e581c306be 0x2cb20e1c02908ae 0x3b6c3e586f71932))) (q (q (w 0xd5c06780290f92 0x115c3ae8ed70206 0x375c3e58c5706be 0x1884687423d9db6) (w 0x8f400c824b0dba 0x1edc3d687bf0f6a 0xdbc1af87b10f56 0x3b6c6eb87cb06e6)) (q (w 0x1243db8ea2847b 0x41c6b282790dca 0x315c22b896b0eba 0xd7c0e1823d0f82) (w 0x1eb43df83731bae 0x27bc76d87cb06de 0x3b6c3e580290f92 0x18da014c1b70092)))) (q (q (q (w 0x1ac433d40499d76 0x337c66d8bfa8387 0x154426b8944847b 0x2d2478b424b880e) (w 0x2e7440844578616 0x18822a8c1cd03a2 0x1f60cc819500fa 0x2b0a2bccb7f1b21)) (q (w 0x1e8613580491a36 0x3a2a3d6c53d1445 0xa0427e843b0952 0x1ab435785b90646) (w 0x20641ef8d4907c6 0x152c1ba81bd1106 0x1b4446541bd8f4e 0x1ec60de88cf09fb))) (q (q (w 0x16e42c384ab0e55 0x1ee64b385490b6a 0xdc6161837107c5 0x5040ca80bb0ae5) (w 0x1f061da83de8f77 0xdf412380e1168d 0x39340398c11007a 0x70401d80310162)) (q (w 0x70459d403d8f62 0x1d1c01e80ae848f 0x1ec40e080db024a 0x1ca42788410807b) (w 0xdbc0948b810082 0x61c1da8a4306be 0xc84123806f007a 0x23745848897119e))))) (q (q (q (q (w 0x39c44288b7167e 0x220c18d82bf1802 0x65c09a88b51032 0x1ec40e088370122) (w 0x16e425584a9094e 0xf630c85b50b0a 0x4b40c3835f0f81 0x1cc0218c10848f)) (q (w 0x2bc05884110066 0x221445b803b0966 0x193424a40438382 0x10401f84111822) (w 0x1bc05680b100c6 0x38406f80430e8e 0x161401e824701b6 0x22dc2dc85b5094e))) (q (q (w 0x300407388cb110a 0x2064441831b057e 0x2440cb8135116a 0x1ec40e08619106e) (w 0x1dc0bf8070807b 0x10401f84111822 0x2b4058806100c6 0x1d04021874700de)) (q (w 0x22dc06d80e101be 0x1caa021c1c1110a 0x12a453d8d6b09e2 0xf7c2db818f076a) (w 0x91c1af858515ee 0x14dc0218af3025a 0x221445b81c1007a 0x300407388cb0f62)))) (q (q (q (w 0x220c18d82c3057e 0x65c09a88b51032 0xf630c88370122 0x1b9c06b83c500d9) (w 0x1b5439585971702 0x9425481370dc2 0x2446a784a10866 0x10e09c80b70582)) (q (w 0xf2c36684f901b1 0x16dc0c784a916f2 0x114c2bf85850b6a 0x1f2409e88a50086) (w 0xb0c09a80b7007a 0x244600831b032e 0x20dc45a88831032 0x2743d88619022e))) (q (q (w 0x10e55486aa807b 0x1b62c184530941 0x1b4038c135032d 0x220c40c807e80db) (w 0x1e0c30c8837116a 0x5a41ef403d807a 0x1de2ce8a231ad2 0x232a01ec03d0fd1)) (q (w 0x6643c1807b171e 0x1fa407386191bfe 0xea206bc03d04d2 0xafc01a8bbb0a82) (w 0x4d403d82b9057a 0xf444281950332 0x130455d40d981ce 0x10e40468967142a))))))) (q (q (q (q (q (q (w 0x229452f8a1d0b16 0x13446388b51032 0x2f6c30c81950332 0x39c06b87470166) (w 0xb5446541378fd2 0x186401e85b71d2e 0x12ac20b8c448273 0x1d2431688010b82)) (q (w 0x2df42c3856b0daa 0x206445281410b12 0x5a646388b51106 0x114c31586c707c1) (w 0x1342c281690afe 0x6540cc8139026a 0x4dc00c8c65057e 0x92446380e7007a))) (q (q (w 0x18643f480d701b2 0xd401788ea81b3 0x2eec0648b6a826f 0x35c06c81370e8e) (w 0x213a06bc03d110a 0xafc1af836718fa 0xef401e8a6507be 0x6643f440d990ca)) (q (w 0x21c53a413981ce 0x379c1a1831705ea 0x6540cb80f701e6 0x1d1a0b4c8831032) (w 0xcda0bfc15102aa 0xd5a0c7c0df0706 0x3d420e42478702 0xc9449943218992)))) (q (q (q (w 0x221467b8ee48753 0x49a1e2c619007a 0x213c63e841d9b0e 0xf41e2835f06ce) (w 0xf161b383c48993 0x232c36884c9119d 0x1d1c69789b48993 0x22dc2be84e301b2)) (q (w 0x188c0bf803d0c32 0x14f444b803d18b6 0x13c653d8e2e82ff 0x213c1af82071d4d) (w 0x88453d84f107be 0x186401e88b51032 0x306c66e44f9912e 0x42c6548c211a5e))) (q (q (w 0x37e41a1456b824e 0xd9c5d781f71236 0x22d440c8b7709e2 0x13e42b5884f0c32) (w 0x1c643f4817f1182 0x225c3d38d850e26 0x233c29e854b0a8e 0x162c3e488a509fa)) (q (w 0x232c26485cb1ad2 0x221445b88b51106 0x16dc2c285b9007a 0xe4093417f8c32) (w 0x13262998bd106b6 0xf8c427835f0216 0xafc29b803d1ae2 0x1e9c29e889702fe))))) (q (q (q (q (w 0x233c30c85b90a96 0x1324427417f89fa 0x233c29e8d71112e 0xd7c01e853709fa) (w 0x299443280d707c6 0x190c46340d78c32 0x55c2298b91075e 0x22942c286c719ea)) (q (w 0x219406b8a1d0b6a 0xf41e58a650f92 0x35e30c83e1076a 0x10e42a183231251) (w 0xf7c35786ab0502 0x246c22c8de08873 0xd9c07b88c713ee 0x18644418819078a))) (q (q (w 0x85458644c980aa 0x1324427812701b2 0x2cc0cb81990272 0x2543a387e9094a) (w 0x233c30c803d0126 0x76a09cc07b0da2 0xb1c25884af1262 0x49a257cb771bd2)) (q (w 0x5a2258c213042a 0x21941da87e9156e 0xd9c484891b07be 0xaec0f884b1109e) (w 0x1e0c01e82bf0272 0x35c36888cf095e 0x220c45a861902fe 0x13c60741399032)))) (q (q (q (w 0x1b0c55b862b032e 0x24241a380f701e6 0x8bc11187e90d56 0x21941da82810de6) (w 0xd9c463891b07be 0x22d44418819078a 0x18645bb803d053e 0x40c58680d8809f)) (q (w 0x2543a38127037a 0x213c2588a7d0576 0x1e0c09c8497009e 0x206436888cf095e) (w 0x186401e88b51106 0x232c06b82bf02fe 0x13e10b8cfe807b 0xd1206bc2911a59))) (q (q (w 0x3660ca83df0726 0xeaa09cc1351645 0x85415b8d2101ae 0x5a60d28dfe81af) (w 0x9d40ef81031399 0x31f417d8cfc82ff 0x51c0cd41a59a42 0x1a0c2708a5c837b)) (q (w 0x246c35689ef0c32 0xd7c63e4275877a 0x2044138dfe878b 0x26bc2b4866e895f) (w 0x132634282ed165a 0xbb45f18d430731 0x13f6613803c89f3 0x15a624f85af0ae1)))))) (q (q (q (q (q (w 0x15ae2c385891001 0xbb45f182a10731 0x162631e8a3e8b0f 0x16842cf8b031525) (w 0x190e5e3803c8c33 0xbb449c8a8b0cdd 0x1b1e5c98e9e8c9b 0x2132373cdbb0079)) (q (w 0x391a078c7a501e2 0x1a0401e47478bba 0x1e0e4e983988d03 0x23320dec0910379) (w 0x1e9e10a88bb1a22 0x1ec63c281ab07c1 0xaf415b8093057e 0x1f0e3f583af076a))) (q (q (w 0xf841ef82c71bdd 0x207445c88871976 0x37fc0d582210096 0x1fac1d783b50356) (w 0x8cc6d5878510a2 0x1f0c4ee8005043e 0x232463988a6858f 0x33145ca88cc8f87)) (q (w 0xf8452482090062 0x1f265c183af076a 0xf3c3c28c631989 0x2e0c3e481a10356) (w 0xb1c48287eb075e 0x1ec2163c8890766 0x29243f58c3d012a 0xb1c1da88310426)))) (q (q (q (w 0x1d7a3d8c3af000e 0x31d23e4c7b11752 0x1b04466898319fa 0x22ec40e88b9110e) (w 0x116431382e30cda 0x2f0c44c46c18b7a 0x34c4448bbb1b82 0xf446187b10ebe)) (q (w 0x229a3f4c2e3058e 0x34c46487e9186a 0x1b3a3f4c7b10ebe 0x106c44c89d10b0a) (w 0x33144d6807b094a 0xb74229863d0532 0x230c3f48c55173e 0x1d7c17e82c70b92))) (q (q (w 0x1b3e3e483b50f62 0x26947078c910f41 0x222445d86c11192 0xf45c185c9114e) (w 0x1b0636782c71186 0x9405d822f1309 0x1adc657827907c2 0x30543f581ab1bfe)) (q (w 0x33f4769878503e2 0x1a34466877d1a22 0x23242de86710cda 0x2f3c1da86c11e0a) (w 0x1b3c0258b83075e 0x207445c888705c6 0x172401e88c31176 0x1b32163c3b3058e))))) (q (q (q (q (w 0x33141da83cf19ca 0x1ca2360cb83075e 0x129425084730866 0xf4229846d0d16) (w 0xa444a38973122a 0x9421146cf8532 0x2854252851b0866 0x1b3c46487c308b2)) (q (w 0xd8c36e81db0e46 0xd241a186c1063e 0x177c40e88b9110e 0xecc17188a704f2) (w 0xf3c6728c3b00f6 0xadc10a885103e2 0x3312360c3af0522 0x9ac5c189ad1876))) (q (q (w 0x68459988988d9f 0x214418787eb1766 0x251c01882151776 0xf3c3608063056e) (w 0x33144b982910532 0xebc16388891176 0x1ec13583b31706 0x2f4441846c18d9e)) (q (w 0xecc04b8e25026e 0x30a461786cf075e 0x2e9c168820b047e 0x1b3e13586c1058e) (w 0x30a436787a7179d 0x1b045d3820b047e 0x8fe13582c70766 0x1ec3f581ab032d)))) (q (q (q (w 0x1b063c2823f026a 0x1d7c0a781a1032d 0x4d403d86c1012a 0x1b0611f87eb00be) (w 0x2142367c4ad0f85 0xf7c599835f06a6 0xecc1da82b302f2 0x138c0698899075a)) (q (w 0x340ac8c3517b6 0x1c8e36087eb00f6 0x1ca604a80930ebd 0x1e9e3c281ab0fd5) (w 0x16147148ab1140d 0x1e9c03d84ad0b6e 0x1c8c39487850fd6 0x16141e58ea88e47))) (q (q (w 0x1b0403d86ce8f4f 0x2d2c01e46cf8e46 0x1f26623803c8f63 0x226421185df1306) (w 0x22e44438a150a36 0x129401280e7103a 0x163c400442388b2 0x1b8c398842308f2)) (q (w 0x10cc01281450daa 0x1f0c0cc84a5032e 0x116440e88b9110e 0x5e405988c9114e) (w 0x1c8c36787850e52 0x108e3f586c100f6 0xf8228dcefb0b69 0x1b0643188f316be)))))))) (q (q (q (q (q (q (q (w 0x228a367c90d0fa9 0x1c8e3f388c5082a 0x1d8a394c2850de9 0x1e22398c767034e) (w 0x6ae39881b90356 0x6e626386850cd5 0x15ca398c14713d9 0xc823b1c14508b6)) (q (w 0xf3466d43218282 0x2b1434c867a8f87 0xbb41b08eaa8d33 0xb3c66647e98456) (w 0x20664a3803c8fdf 0x1faa413c0910fb1 0x138401e4817902e 0xc46331831089c3))) (q (q (w 0xf217dc2fb0079 0xc0401e42ff85fe 0x1a5e34b803c8603 0xf233ec67d0079) (w 0x171401e467f8cfe 0x1a6e331869a8b8b 0x172a418c9050079 0x19d401e45cb8cc6)) (q (w 0x19e633c803c8ceb 0x13b2339c6730079 0x135c01e44ed8cc6 0x136e26d803c89af) (w 0xf2275c66309d5 0x139401e44e789ce 0xc16182803c89cb 0xf2186c6630619)))) (q (q (q (w 0xc1c01e43098612 0x1fee33187fa860f 0x172241bc9bd0079 0x279401e45c98cc6) (w 0x219652b803c909f 0xf2441c9d90079 0x2b1401e4885948e 0x225e3318ace9123)) (q (w 0xf2452cae10079 0x278c01e48b591b6 0x230653b803c916f 0xf234ac6950079) (w 0x234401e48c795b2 0x233e3318aec9197 0xf2468c8e30079 0x2c2c01e48db970a))) (q (q (w 0x239e5e6803c91c7 0x2bea482cbc90079 0x2e9401e49158cc6 0x24c63318bce9253) (w 0xf249cc66317d9 0x198c58749479746 0x25ce5aa803c92df 0xf24c1cc2d0079)) (q (w 0x334c01e49859846 0x26d6653803c931b 0xf24deca2f0079 0x33bc01e49cd99e2) (w 0x274e3318ce293a3 0x33624eccd030079 0x283c01e49e38cc6 0x23c6478803c93cb))))) (q (q (q (q (w 0xf24f6caef0079 0x35cc01e4a0799aa 0x28be6ba803c941f 0xf2523cb1f0079) (w 0x34c401e4a49977a 0x2946528803c94af 0xf252ecd590079 0x113401e45a78b4e)) (q (w 0x1126224803c889b 0xf253acd4d0079 0x2cf401e4a779aae 0x2a2e592803c94ff) (w 0xf2558cbf90079 0x20a401e4a4d949a 0x2ade5b6803c9053 0xf255dcaf10079))) (q (q (w 0x6ec01e4ac39c9e 0x19ee33d803c8377 0x1dd2562cb150079 0x198c77447758cc6) (w 0x2b66766803c959f 0xf21cac3950079 0x314c01e4ae19dc6 0x130e261803c95d7)) (q (w 0xf250cc6631431 0x1ac01e47ff8ffe 0x2bb65ec803c80d7 0xf2364c6c90079) (w 0x3b1401e4a899512 0x846108803c95df 0xf2578cbdf0079 0x2a4c01e4afb978a)))) (q (q (q (w 0x17be2f7803c9527 0xf254cca990079 0x198c57249dd93ba 0xcae331832a95cb) (w 0x2962222c6630889 0x356c01e4a598cc6 0x98633182609617 0x2d8a587cced0079)) (q (w 0x252401e4b158cc6 0x2c7e614803c9293 0x350258ecb1d0079 0x144401e4b258cc6) (w 0x1bf637e803c8a23 0xf230bc6170079 0x198c4194b3b9b1a 0x2cf63318b509067))) (q (q (w 0xf25a3cdc30079 0x344c01e4a039406 0x24de49b803c9693 0xf25a5cc970079) (w 0x3a7c01e4b5196ba 0x2d6e621803c96ab 0xf20b6c16d0079 0x1c7401e4a5394a6)) (q (w 0x25fe331897e8e3b 0xf25aece1d0079 0x3bac01e4b17962e 0x2db66ca803c96c7) (w 0xf25bfcd090079 0x2e4c01e48e991d2 0x2236331888c970b 0x137a5c9c6631951)))))) (q (q (q (q (q (w 0x392401e44df8cc6 0x2e966aa803c9747 0xf259ccb390079 0x341c01e4ba99a76) (w 0xc3e331830e977b 0xf2331cb290079 0xa7401e424b8496 0x70e0e1803c853b)) (q (w 0xf2594ceb30079 0x186401e41a5834a 0x1b1e363803c8c33 0x218a01ec6990079) (w 0x7044b0469991e6 0x258625f86ea91e7 0x26fa5dfc65f16c1 0x4441d74bc5967a))) (q (q (w 0x164c5b7497392e6 0x2f262708c34978f 0x3a5e5c3670d5d 0x18a25e6c2d1059a) (w 0x14f44534bcf8b7a 0x39c4998e3297b3 0x2fb6567853097bf 0x1e9442683651a55)) (q (w 0x1ecc29b8ca497eb 0x214423e89ee97f3 0x38c19483ac97f7 0x2fe40ab8187018e) (w 0x14dc5fd40c789fe 0x7d40da8cac81c7 0x38c2438b02836b 0x31c1e68a9b030a)))) (q (q (q (w 0x211c67a8c7f09fe 0x2d945fc8157107e 0x14dc3c881a9036a 0x1982063cbf902ae) (w 0x1aa442682bf0c02 0xed467381af07c2 0x120424284870312 0x15642d0871110a2)) (q (w 0x20fc42388dd0aae 0x31c5fc81570a6e 0x4a41af89ee836b 0x13ac2af80db089e) (w 0x16140738c7f09fe 0x55c29b85b5195a 0x6bc42881f517f2 0x248a194c1b5018e))) (q (q (w 0x168438884eb090e 0x2c242ae855b138e 0x55c06381b50652 0x31e5fc883f108e) (w 0x5140cb80511905 0x16d4219856b0daa 0x2d5c07a80f90b72 0xca609280a8836b)) (q (w 0x1f4c29b81af1439 0x31e3e980c71086 0x1c4c36582850dc9 0xdcc35183bd14ca) (w 0x20f43f8884506de 0x14dc2da88511076 0x1a14354444f8876 0x214441d891b089e))))) (q (q (q (q (w 0x14dc0d788df0a6e 0x19fa063c0c70fa6 0xa441e8444f819e 0xe1e196838687a3) (w 0x372a275c5c50f41 0x9743f644ff8586 0xeec4d7455b83c6 0x157e1b386aa8abb)) (q (w 0x17861a285e10685 0x1a8e00580111e1d 0x2c23f6c0151ce9 0x1d7246fc2d700e6) (w 0x32c53a41a38346 0x239e47386430ffe 0x2c0c428847d0d59 0x1a0c41f853711ba))) (q (q (w 0x271c3b4884713a2 0x327c0554a9b89c2 0x211c256884d0eda 0x1740b585b716af) (w 0x232c3f9844700c6 0x16142248a9b139a 0x15f441b89c70822 0x2414270883f109e)) (q (w 0x1da447386430612 0x288c3d94a9b908e 0x14dc270816b18fe 0x2fee42388e71196) (w 0x2a4c3f98cf91535 0x20fc4e38b03139a 0x239c321830909c2 0xe2c4e64a9b908e)))) (q (q (q (w 0x219454d815b128e 0x211c47384e102d6 0x16e254dc8b70b0a 0x2394208848716ae) (w 0x109c016853711b6 0x56c4a38b29139a 0x2a6c577857d17f6 0x5ac321890511ce)) (q (w 0x236e2708847107e 0x14d40848b890ac9 0x102c23187690856 0x273457788db080a) (w 0x17144fa48e589c2 0x4dc6008820928f 0x5ac07389470ed2 0x239427087d311b6))) (q (q (w 0x208470184a4928f 0x14d420989f511d6 0x2bbc22988e5128e 0x239627089bf1652) (w 0x2374428847d04e9 0x10ac3b484631606 0x1384423883f0a6a 0x273429b8aef11b6)) (q (w 0x1f4a13ac8e51076 0x9d4073816b032a 0x9d6270857d026a 0x1ec70189951041) (w 0x10442318b47094a 0x19fc20984430a12 0x32406785350b4e 0x19c13a87f31576))))))) (q (q (q (q (q (q (w 0x20fc577857d08a6 0x16d213ac4e1108e 0x9d42c2853702d6 0x1f4c50487b28887) (w 0x1fcc67c871d1076 0x39c4e6816b0192 0x239627084430b4e 0x16dc2da8545154d)) (q (w 0x5ac41e88450a8b 0x10c430f82750b0a 0x1e4446585c5085e 0x1a0c46d81d9020a) (w 0x20dc2348bbb0cfe 0x27342d3883f11ca 0x1b32472c4e10886 0x2bdc3d983c30b0a))) (q (q (w 0x232c46d8769084a 0x20fc13a88470886 0xb8c6af87d28787 0x20ec1e186830cfe) (w 0x109457b87b309c2 0x110c46588db0ed2 0x239441f8275108e 0x300415e882084eb)) (q (w 0x1fcc5318a5700c6 0x17d413a8bdb0fa6 0x13840b588e50ed2 0x39c46589cd11b6) (w 0x89a13ac4430b4e 0x11e42ca88010e72 0x21146d88d810b72 0x7d42b3816b107a)))) (q (q (q (w 0x1b44428893504ea 0x2f521e1c84d04ea 0x29243a3800718d2 0x104426d88c10cf6) (w 0x8e44268ab30c1a 0x21242e284fd116a 0x20fc1e184130836 0xf0e13a81f5108e)) (q (w 0x16e423c85950e9d 0x1b444288ce70b6a 0x5ac41e88450bbe 0x1d3a221c84d0a6e) (w 0x20f4422859519ce 0x11e642884790a6e 0x211c41f88dd01c5 0x2e2406340e39712))) (q (q (w 0x31c0e08b86818f 0x16e45fc80e30ac2 0x31e5c4853702d6 0x1cec4ce85bd08f1) (w 0x2144354843b07fa 0x20f423988450b72 0x287467385b50b2a 0x2d0428a816b0a6e)) (q (w 0x2acc42640e3818e 0x26742dd80e31096 0x1aa421d83fd0e76 0x16d42dc88430b2a) (w 0x2d046738515143a 0x20f4422853710a2 0x38e063847302d6 0x16ec559844318a1))))) (q (q (q (q (w 0x14dc50e8843018e 0x212223cc84d02d6 0x1a7c42584430e12 0x36143a8847901c6) (w 0x287425583fd0e76 0x16d42ca88450b72 0x31c239816b0a6e 0x191c24a40e3907a)) (q (w 0x1db403a80e308c6 0x1614253884d095a 0x28742da85b91086 0x31c5fc816b0a6e) (w 0x38e64a81ee818f 0x13e21fec3270619 0x37d2221c3bd0e6e 0x39c71644738da2))) (q (q (w 0x13c0ec8b9e88f3 0x320c22c876089f3 0x16fc0a586448ac3 0x19162c98c588297) (w 0x64233dc6050d55 0xb8c33e470985ba 0x24455f82aa8e6f 0x23da3a3c5d90bae)) (q (w 0x1d3e1ef813506be 0x1f82410ca6b0fc1 0x7ec48447e18122 0x175c0c88af91a8a) (w 0x7ac0f681e70bb2 0x158c41048cb908e 0x1be449b82e30da2 0x79c0f681eb13a2)))) (q (q (q (w 0x175c2ee89e5108e 0x236e2c28a009043 0xe9c0ea857d0dd6 0x16f4457863704de) (w 0x175c36b866d097e 0x278c45d88750bb6 0xb8c0f381eb03da 0x3bec46d46eb8606)) (q (w 0x384c33784bf1422 0x17e410c83510696 0xb8c18186eb1156 0x21d42ec840d0bae) (w 0x208436888bb13c6 0xd2e0f681eb03ce 0x39c08585210df1 0xd7c1ba83570f3e))) (q (q (w 0x7ac0f681e713de 0x1f8471b83b28dd7 0x3b2449e880b02b6 0x10240f686eb0a6e) (w 0x103c20681eb03ce 0x7c401c88bb10ea 0x1e7c085835d0a66 0x1bac29b8ec90a96)) (q (w 0x22ec0f581e703da 0x14cc76444098322 0xe344f781070a6e 0x17dc513821d06be) (w 0x175c0f684090826 0x22ec2ec81eb03ce 0xd2e41086d10696 0xd561af84b106a9)))))) (q (q (q (q (q (w 0x152c2988b2f0f3d 0x27bc29b8ec90a7a 0x19b4171878b06aa 0x22bc2de866b097e) (w 0xd2c48f82dd1a8a 0x175c36888bb13c6 0x79c41085db0bb2 0x2f3a1a5c1ed03d6)) (q (w 0xf2415f8aa91312 0xf7c5bb83e30492 0x151c35588e10292 0x208443a880713de) (w 0x175c16e88af1176 0x158c41089e30bb6 0x7ac1a581e703da 0x3b042298be486ab))) (q (q (w 0x1adc4578637051e 0xd1c07385330826 0x27bc0fd85371d92 0xd540c88af91a8a) (w 0x17642eb88bb0ac6 0x20841a588470bb6 0x1b440f681eb03ce 0x1dec0df83e28697)) (q (w 0x297a1aac2bf05aa 0xd5433084a711c2 0x176c1a5889d0bb2 0xd54368856286ab) (w 0x7ac0f681e70672 0x49c692888e86ab 0x1b4445d81b90962 0x175c2ec891f06be)))) (q (q (q (w 0x49c4b0866a8813 0x1b4445d89e313de 0x10240f681e703d6 0x211c48f8d450b7a) (w 0x175c16e88af06aa 0x7ac0f385db0bb2 0xd561a5889d03da 0x1aac5548747183d)) (q (w 0x2cb42a383c9078e 0x7b40f3880713de 0x22ac45d858b03d6 0x11ec2db44098322) (w 0xf1c3558a6111c2 0x2cb456585430792 0x22ec4f1840913de 0x162c43888070da2))) (q (q (w 0x7ac0f3834b113a 0x146a204c35503da 0x874596810707ae 0x146a10ec58b0bbe) (w 0xed41eb893b06a2 0x17e410c8163165a 0x25ac276821d1156 0x22ec2b183750f3e)) (q (w 0x176420785d70da2 0x162c0f581ed03ce 0xd54204835f113a 0x285445741638696) (w 0x1b4445d88cb05ba 0x38444f282e3097e 0x22742c58163126e 0x176c2ee85d70696))))) (q (q (q (q (w 0xafc4708a6482c7 0x21746068249056e 0x34c18584b102c6 0x7b449b8e1105c6) (w 0x87636888bb02c6 0xb8c4238c21024d 0x16142ef8c0d0c9a 0x1e7c6f5889d165a)) (q (w 0x19aa16ec3bd1b32 0x18dc45785bd0eca 0x161444e82dd0492 0x8744f18b2d1bd6) (w 0xef42ed840d0bae 0x7ac0f3816310ba 0x87636888bb03da 0x18b444e84bf0b01))) (q (q (w 0x16f46f585850cd6 0x4d433e89e3165a 0x369c129897505c6 0x8740c88cbd115e) (w 0xef42ed85dd0bae 0x7ac0f3816310ba 0x87636888bb03da 0xba42a1854715e9)) (q (w 0xb0433e86eb165a 0x369c15382e30586 0x201c2e685dd0bae 0x22bc12983bd10e2) (w 0x176c0c88cbd15f2 0x7ac0f3816310ba 0x17e40f886d11176 0x87445585f70826)))) (q (q (q (w 0x384216ec5d70bb2 0x110c0f689371b6e 0xb7448f88470ac6 0x175c368821d1156) (w 0x79c0b1885d0bb2 0x2e4a0b1c1ed03d6 0x156419541e7821e 0x22ca0f5c10b0702)) (q (w 0x19c0c2416382c6 0x704415406780ba 0x67403381b683db 0x876276806a80cf) (w 0x104216ec40b0b42 0x58c46e434b82c6 0x10260b189c286ab 0x2242206c1631415))) (q (q (w 0x58c009440f82c6 0x3e0b1800e8027 0x2c0a004c1630011 0x58c469441182c6) (w 0x158e0b18af68887 0x23422c0c1631611 0x58c48c45cd82c6 0x17660b18bb28baf)) (q (w 0x33ea2edc16319b9 0x58c68245dd82c6 0x19360b18d0a8bef 0x34da375c16314e9) (w 0x58c38846f982c6 0x130e0b184c28e23 0x2bea3a3c16312b9 0x58c64f476582c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e2e0b18a928ef7 0x1d023cfc1631945 0x58c536474182c6 0x7be0b181ee8fc3) (w 0x34ba403c16313cd 0x58c737480b82c6 0x20ae0b189c09043 0x12f2423c1631bb9)) (q (w 0x58c66f44bd82c6 0x21c60b18d6e90bb 0x2e1243ac16319f9 0x58c11e488f82c6) (w 0x22460b18eb8847b 0x1862363c1630d8d 0x58c01e461982c6 0x6960b181a4807b))) (q (q (w 0x1fb244ec1631799 0x58c47347ed82c6 0x38e0b180e29157 0x134a0b1c4e71869) (w 0x148c27980bf1502 0x134046841b1ada 0x326a269c199032a 0x17dc02248af8142)) (q (w 0xf8a459c1e906f6 0x3a6c15c48bb867e 0xfa41f3862d0492 0x1b4444342b987da) (w 0x129424f809f1ae2 0xb543b883e907ce 0x1f5a04fc2b9057e 0xae61f483e71a9e)))) (q (q (q (w 0x61a04fc09f0322 0x214a465c56302a2 0xd9c1f28cf71236 0x27c43d86d1110e) (w 0xf9c6a7409f835e 0x27e04f882507d2 0x27441a5850d0d8d 0x1b1e2e288a51566)) (q (w 0x2af204fc09f0fad 0x1c7c38e8cf90dee 0x27345aa81050b0a 0x27c443684e10b4e) (w 0x152c3ca87d7035e 0xfac1f283e90a6e 0x1dc22a5c6d1110e 0x19842d9877b095a))) (q (q (w 0x18cc31783b31706 0x113441b844910ca 0x55c2c285630b3e 0x16ce27083e518fe) (w 0x214c1de8a430fad 0xfa44f8886d0b66 0x152c65287b707d6 0xf9c66b454b8da2)) (q (w 0x27c43f45b387d6 0x18be5c78824813f 0x6b43b884a50122 0x21fc1f483e700be) (w 0x300431746338fae 0x39c0318dff0ee2 0x6bc31986eb106e 0x18be52b887f0fae))))) (q (q (q (q (w 0x245c38187570231 0x1384006862f0b0a 0x1e541ba854a8233 0x118c2088355110e) (w 0x2bbc43f83e516aa 0x1dc43bd80aa87cb 0x1ff40168481090e 0x14d42378643120a)) (q (w 0x2ca44fc810f0ed2 0x1f5c08c809f107a 0x15f409a8aef10fe 0x244a016c3e509c2) (w 0x1c7c1f2c10d11d2 0x46404f883d005a 0x27c1f2883c805b 0x19342d0815c87cb))) (q (q (w 0x26fc08786eb1106 0x138404f883d0e3e 0xb61f2802d0232 0x36fa08cc6d110fd) (w 0x3c6466d415d8c92 0x21a20aec15d0c76 0x221a016c02d0b66 0xaea016c02d0232)) (q (w 0xfa44f8411985a6 0xb6016886d07d6 0xb41f583ed0ce1 0xd7c0228852805b) (w 0x6bc1f083e30726 0x17b40f8802d0fae 0xf9c1f6809f107a 0xaec41243e590ee)))) (q (q (q (w 0x221c1f282bf054a 0x17b408781f1024e 0x654291807b10d2 0xfac1f683e70332) (w 0x27c41e87d7035e 0xb21f2c0e710ee 0xf9c43b83e5077e 0xb604f883d07da)) (q (w 0xefe231840d0af9 0xf961f18ad30331 0x1ec43f8b970ee1 0xf9c24f84a5095a) (w 0x27c41e821507d2 0xb601682b9104a 0x31ec74e815903a5 0x2be204fc2131e0a))) (q (q (w 0xae62e281e505f6 0xae4147820f0615 0x65a15cc5c5163e 0x33ca1f3c087028a) (w 0x4621f4c02d01d2 0xf343b241198416 0x1d92071cc9501c6 0xafc1ee43eb8f86)) (q (w 0x1036106800887db 0x11be330809117ed 0xf7a240c3790df1 0x1e340e981a713b6) (w 0x1a044148bb907e6 0x53c0e3874315c2 0x121e182815302ae 0x90405381ab07bd)))))) (q (q (q (q (q (w 0x241af837d0476 0xf3c2438b4913b2 0xed40b78177079a 0x1a24554416f91e2) (w 0x1b920bbc6af0d5a 0x752120c2c10586 0x121e13782650bee 0x12d4271810d0bb1)) (q (w 0x13540b8857c8a97 0x16ce26a834a82e3 0x31c22f6c5750c99 0x17de03d874317a6) (w 0x26b461d8b8303dd 0x13940ea462f84d6 0x37626c80dc8c67 0x13662d185010c99))) (q (q (w 0xd246a9804d1c69 0x168e0168a411666 0x1a8a324c613163d 0x2ccc41f4689802a) (w 0x2fca3abc7d90e3f 0x1dc64a0834b111e 0x2504298882f0c65 0x229c5e588428c67)) (q (w 0x275464d477b943a 0x191c463877b033a 0x1ae445a86010b9a 0x14d410c802b09c2) (w 0x14dc44788b509fa 0x20bc2158bef16da 0x17362e28941000a 0x16362da858d1145)))) (q (q (q (w 0x342728ba5081d 0x395c431440f8b8a 0xae23bdc84d119a 0x86a185c30b0c3a) (w 0x9b418589b503ca 0x1dc42028bfd090a 0x2a342e28a4909ae 0x86e2e68941081e)) (q (w 0x223c3b884d70a61 0x3a8410d430b9282 0x25043238a8d090a 0x1734207830b0b8a) (w 0x2ae055850e8437 0x3c15c8ead048a 0x6442e289a5136a 0x7c404882ac848b))) (q (q (w 0x324c12281e51972 0x16c0c886470436 0x99c13788c70916 0x103c0ea806904da) (w 0x2ff412485cd1282 0x3a10dc5c50616 0x9162e28a4b149a 0x192411982370155)) (q (w 0x2ae2e289a5001e 0x3a1c69e856f10b1 0x324c62781b709ba 0x2ac34b867d08ae) (w 0x122c1228a49097e 0x2d6c31a81910c8e 0x119c136826704de 0x92400689a300b6))))) (q (q (q (q (w 0x86c2e2830b17fa 0x18cc27281c280b7 0x250410d805b03aa 0x17141858bfd0b9a) (w 0x1bac4a9864280b7 0x2ff402d894114ae 0x16e2e285cd0616 0xc6a055ce5307bd)) (q (w 0xaac0e588bb108a 0x70e0168c010122 0xb404780890da9 0x343c0298cba8437) (w 0xeac4314245805a 0x86c15682490722 0xb8c05c831716f6 0x394c1a383431ae2))) (q (q (w 0x205442685fb119a 0x2ae05583b51162 0xf8c04582a50b45 0x1aa2133c0fb0332) (w 0xae630185e7086a 0x127a185c8b30819 0x2032206c56d0b56 0x10d60e581d11a52)) (q (w 0x115e1f38cbb0ad5 0xb42dc85b50956 0x127e69c8d8a890b 0x290403d81350c5d) (w 0x10ac27e44dd9666 0x5d2287c5cd006a 0x5d63f387a5034e 0x38c09a81a70329)))) (q (q (q (w 0x17f40ba81911c02 0x5a40cf87810f8e 0x1e94576884d0856 0xbc08480350fce) (w 0x27c2017c8a301ce 0x2314451803588b2 0xbc29a84bf0a1e 0x99452c402f8856)) (q (w 0x2c5471240e3879e 0x9bc0894169935a 0x5640ad87588227 0x67e0cb87e682eb) (w 0x275a0d3c69907bd 0x1f9c360839d0546 0x2d7c34c87c710c6 0x6440a88159026a))) (q (q (w 0xd5c1af811a8b47 0x218c3f380cf0192 0x16ae0a887c702b2 0x9ec1158e5b13ad) (w 0xe740d386c105d2 0x22c440a81950736 0x1a643e388630fce 0x15722e6c02d16be)) (q (w 0x1f1c0ac8863026a 0x15762d5884d02a2 0x2252301c0c90f91 0x1f9c09a86031482) (w 0x6dc2ae85ab109a 0xcf41cd455d82a2 0x1a644318195034e 0x4d42d18933109a))))))) (q (q (q (q (q (q (w 0x1f9c0ac80cf0192 0x5460a88b5f0aba 0xf841ef822b1669 0x157600d8a70834f) (w 0x187c2a281a90fcd 0x14341a58431186a 0x32c3d2867f0d06 0x3400a86eb020a)) (q (w 0x15f42c289c71162 0x6a601684e702a2 0x5440788eb11959 0x2d2078c1a9112a) (w 0x398205ac02d00fa 0x3284099823b0526 0x70402080af0152 0x158c06d80b50f02))) (q (q (w 0x129c29c807b180a 0x16dc2da8199032a 0x218c2c288b1102a 0x3ec3f380150b02) (w 0x15f40d488950fce 0x3c42738151138e 0x395a057cadd109a 0x218c3f380b5835e)) (q (w 0x1a0c36640f1919a 0x139c183867f077a 0x213405780f08267 0x16140998862815f) (w 0x139c05781510afa 0x20c44fd8680815f 0x160c0578015000e 0x30d4006815109ce)))) (q (q (q (w 0x2be2738151001a 0x3c1a078c7530c0d 0x126c2dc413380ea 0x66475881a98a42) (w 0x6bc44a87a501de 0x1a64602839a8527 0xe04369454590c6 0x7040b085a11056)) (q (w 0x3400a8bbb018a 0x168e0a882f9000e 0x16ae45f8df517fd 0x342d58215186d) (w 0x81c78e82bc8b57 0x389404085ab1cc2 0xb8c2a285a30f02 0x1f9c17c889510c6))) (q (q (w 0x2cb41c088cc8a8b 0xef42c285a11056 0x357c3e381c102c2 0x15140c88e871372) (w 0x31417181510fce 0x1c00680151776 0x151617c80af10c6 0x6743f380fb1bfd)) (q (w 0x213400387811322 0x70450487c68b47 0x2d7c50445ab833a 0x4a402088cb0f8e) (w 0x545dd80c50b56 0x3ec3f38007001a 0x2eec06285a30fce 0x218c003800d002a))))) (q (q (q (q (w 0xc940f283fd109a 0x22542a280af061a 0x16147588b68861b 0xc3406981510afa) (w 0xff62ec8912861b 0x54418685d91785 0x1c00680151776 0x34543e3430d81a6)) (q (w 0x36cc0be81970332 0xd7c3d28b811056 0xf7c6b083e11d52 0x20540598015076a) (w 0xb42c28b791162 0x545dd864c8a8b 0x344e389a9000e 0x168e186815101a6))) (q (q (w 0x16a428384b90d7d 0xadc46685078be2 0x16143e38bb71c42 0x1f9a2d5c5c9076a) (w 0x34b441582938526 0x1e842d580e302fa 0x16ae56e89c71722 0x2bc52c85450fcd)) (q (w 0x2cca2a2c191109a 0x15122f8c7e71d0e 0x26a406280af0b56 0x30d418189c705fa) (w 0x34c18685a315ba 0x544003800d1776 0x17c40c84545802a 0x213456e854504d6)))) (q (q (q (w 0x34c0068c350606 0x168c44a830d02a2 0x34181855c8a8b 0x168e60285cc8abb) (w 0xb44c78dd1054d 0x1736602819e8b57 0x233476589d30d59 0x1876082864c8c07)) (q (w 0x2bc4d4850d0d35 0xeb417e854501a6 0x92433b450d82a2 0x5442ec854b0766) (w 0x36c6ef4633853e 0x18cc44a8e070f4a 0x300407380d50666 0x3560a8850d0fce))) (q (q (w 0xcce25382bf0161 0x64206acadd01a9 0x54400680d51736 0x18ce4b7857c81ab) (w 0x18d64268b5f1665 0x3bdc1af83850c05 0x78c0f280af07a6 0x26e40668385807e)) (q (w 0x14347438cbf0f4a 0x22545b581910fce 0x180e0a880d509c6 0x143465983cd0c69) (w 0x3542718895019a 0x18d60c88e870fce 0x18d473082650765 0x180e0a88b6b0c06)))))) (q (q (q (q (q (w 0x19260f483cf1bbd 0x1274320827b0c55 0x6646ff822b0de6 0x2d7c293829f13ee) (w 0xc4c1e686350f8e 0x22c440a86491cc2 0x3ec29188c50a1a 0x1f9c301855d109a)) (q (w 0x3542718895097e 0x82c4d8462b82a2 0x37fc0c8807b0f02 0x1f9c07d85f10332) (w 0xe146b087a48c6b 0x39fc31586351cf6 0x157442680fb0a46 0x14341da87e70c06))) (q (q (w 0x138c44a80cd097e 0x1512066c15101aa 0x143406680d30c66 0xc34066c0af02a2) (w 0xc362de88c481ab 0x12a420d843f0b6d 0x1b8c3828d5d0406 0x50c04681a90dc2)) (q (w 0xb460081950332 0xd141a48225035e 0xbb445888150166 0x3ec05780cd10c6) (w 0x1b4a101c7e7112a 0x80c4268103048e 0xff2101c0d50526 0x138c0a8800d069e)))) (q (q (q (w 0x3b45fa42258406 0xe1642687e70f4a 0xe1474480db0b45 0x218c0a880b3044a) (w 0x138c06a80af019a 0xb422b40af8406 0x3560828530819b 0x261a0a8c4e51d11)) (q (w 0xb436d4203805a 0xe0168002844b 0x1b8a1c2c02d0dc1 0xb453c43fd805a) (w 0x1436016880088af 0x1b522a2c02d0e55 0xb436c455d805a 0x180e0168b368b47))) (q (q (w 0x2df2315c02d0d25 0xb45ba4633805a 0x19260168c0e8c6b 0x2982326c02d17b9) (w 0xb45524677805a 0x1a660168d848d27 0x1c4a118c02d0461 0xb46d9469b805a)) (q (w 0x1b560168cba8d83 0x165a310c02d0c41 0xb46f04597805a 0x1b6e0168aa68db3) (w 0x37c2370c02d1bb1 0xb418d46e3805a 0x152601685488637 0x272a389c02d1465))))) (q (q (q (q (w 0xb42a7472b805a 0x1dc60168d5c8a9f 0x1fa3c6c02d1d45 0xb43dc407f805a) (w 0x15e601685788f2b 0x1da3dbc02d1699 0xb403e4077805a 0x10e6016843880fb)) (q (w 0x1e0a3dcc02d1c89 0xb42b54783805a 0x6d601681b48ad7 0x1bca016c02d09a5) (w 0xd1a269c6410456 0x5bc4ee47c39472 0x1f5e0ba86ea82df 0x14dc2708b650af9))) (q (q (w 0x1f1a3fec1af139a 0x14dc3fe8157194a 0x2baa3fec7e7139a 0x30040c88b83113a) (w 0x1f9c56e87990f02 0x160c0738a5708a6 0x1ff40ba87d70eb2 0xaea0bac0af09c2)) (q (w 0x23123c0c191057e 0x228c217805b006a 0x14c429984bf02ea 0x180c1378be0806b) (w 0x28542298455118a 0x1a7c25f88b113e2 0x10c43698a1d0b16 0x2b744518759006a)))) (q (q (q (w 0xd60ba853109ca 0x382c5bd86d51801 0x126447581910fce 0x162c52f88c516f2) (w 0x2874206845b08b2 0x2b7445188151162 0xe44268175117e 0xd40178aab1696)) (q (w 0x14cc2988413097e 0x12640cb402f82ea 0x103650e88a2806b 0xbc29b8add02ea) (w 0x39c56e83e4805f 0xd1c0f887e7005e 0x3aa2218c02f01ce 0x25cc2ae858b076a))) (q (q (w 0x66409a8141011a 0x220440a88b1032a 0x5d43f380e71146 0x41408487590096) (w 0xd943d24175805e 0x213456e843102ea 0x39c56e8d8e82eb 0x5d60ba8191005e)) (q (w 0x6c0858d970321 0xbe01780e702ea 0x30ca0bac10d11d1 0x7a4071421d843a) (w 0x7a61628a6481c7 0x65c1b2ce2707c1 0x116e25f85228863 0x212c4308e571191)))))))) (q (q (q (q (q (q (w 0x1e6617783488c07 0x12ac19182811551 0x1ab43578a4307c6 0x15f2191c1af169e) (w 0x2d7445547d789c2 0x200601d89d48ffb 0x2e74313827f0c91 0x19e44fc464988b2)) (q (w 0x4d468748258ed2 0x276459d83569057 0xdcc36e483d860a 0x2ddc1f083e30792) (w 0x21a604a8b9690a7 0xe661cc80530735 0x21b61cd833d0329 0x292243bc55d0db9))) (q (q (w 0x25457f487b8b8a 0x16440378f0e90ff 0x6dc73e819d015a 0x8c22c8cc9b10fe) (w 0x28ec3e68e4113de 0x8c620d853d190e 0x326c35187410b21 0x21fe1358bd48b23)) (q (w 0x1f62443ca9903a9 0x25040fa48a581f6 0xbb41a480e7114a 0xfbc2ff81f10fee) (w 0x9da452c1d903aa 0x229441f8c41164e 0x7541f883ef03b2 0x9dc0dd8270914b)))) (q (q (q (w 0x76445288871882 0x6ee0ea83f107de 0x209c4ac81f10559 0x7641f78c410322) (w 0x2172138c1d50492 0x38ec2ff825d0472 0x16a211cc3ef17aa 0x100c4d9892b02ae)) (q (w 0x9de0ea81bb0802 0xd22200c2ff0d01 0x2484334894101ce 0x100420a8a150c5a) (w 0x17fc3b081f108b2 0x764124887f0472 0x6ec0ea83ef07e6 0x20142c582710fe6))) (q (q (w 0x6ee0ea87d904ee 0x1fcc0c8882716a5 0x7540dd87450492 0x49c6bb88888473) (w 0x8e60ea81bb0472 0x1d5c07389411241 0x2c8a13bc7430332 0x21f413587f7028e)) (q (w 0x8e40ea824905be 0x9ae40281bb0e8a 0xe9c1d0811f030d 0x1ac34089a71786) (w 0x1dc46b6411f87e6 0x70408f892101f6 0x1d741fe87950f2e 0x1d8422c89ff0f76))))) (q (q (q (q (w 0x72437e8c7b0fe6 0x8e44b381d90e7a 0x20140dd874503aa 0x248429b897a823f) (w 0x1c5c1798b43090a 0x39c05c83170006 0x51c46c839f073a 0x724124811f0fee)) (q (w 0x9ac0ea88050e7a 0x20404680870ee6 0x47e0ea87d903aa 0x47e08f86a303a9) (w 0x1de1e5807707c1 0x1a8c39e81c90eba 0x249c4d941c983aa 0x47c1c785670392))) (q (q (w 0x4d44d941c983aa 0x7260ea811f0392 0x75408f81391365 0x47e0e487f70492) (w 0x26cc09a8f0f032d 0x4e60ea8743023e 0x16f437e8f0f04ed 0x1d1422c82490c5a)) (q (w 0x31ec3b0811f0376 0x4e4402823903aa 0x47c47e87d88377 0x4e440281bb0fee) (w 0x32dc426411f83aa 0x312400a811e8377 0x3a440c841c98922 0x8e61d48bd083ab)))) (q (q (q (w 0x12a425084770b6d 0x9de0a0855c84d7 0xe7e0cb808d1521 0x2e041d4cc7d0321) (w 0x1e8c4514401857e 0x654066839e8807 0x4062d18100819b 0xf9c47d88d9011a)) (q (w 0x12142a1850c873f 0x33223bc3e70daa 0x88c37940cd8956 0x35c448483b70772) (w 0x10ac2ff44859c5e 0xec19744918432 0xb542c8432f8212 0xc0434b867e8943))) (q (q (w 0xcc4192867e8603 0x2cb44a18c84864b 0x9fe13f86f48663 0x14c22c8c1091459) (w 0xd2a072c0e50a0a 0x11943884505884a 0x1d0e1aa85a68e7b 0x169c2708b1906a9)) (q (w 0x113e272844e8e8b 0x1d5e0ec81d71369 0x1d762998b3d0a69 0xd523b9c76910c9) (w 0x2bbc73e8c9b1002 0x2ca44e6800b033a 0x158c2ab8e7c8f2b 0x2c0db89cd0f2a)))))) (q (q (q (q (q (w 0x6dc49685628f2b 0x2c123cbc00b1cfa 0x17f42bb8cc90b92 0x1ec0038ab9122a) (w 0x4240c880330062 0xafc04a81570f2a 0xd5403a80b10152 0xec0ce81b70016)) (q (w 0x2d823cacc9b1cfa 0x15dc24a87950cb2 0x2c42ac87971572 0x2c1aa80750152) (w 0x39f401d819d036e 0xb6456e45779936 0x37c14880090cb3 0x2c42bb88f30312))) (q (q (w 0x2c0ce835500ea 0x326c01d81b70f2e 0xa4400445779cfa 0x1e5605881890476) (w 0xd2c004842712f9 0x109e005807500e6 0x3842138aab0151 0x15dc197812b0262)) (q (w 0x6dc64d81090076 0x28d22bbc19d1cfa 0x1e5e73e8c9b033a 0x4c409580e1084d) (w 0x42464d803b065e 0xcbe0ce87971cfa 0x1bbc084803b01c9 0x1c0ce832f0362)))) (q (q (q (w 0x1ec7058f0c81cb 0x326c04a8191057e 0x16441c3818c8363 0xb6400480df1c9a) (w 0x2c42ac810911be 0xd5403a819d0076 0x39464d81b70016 0xd6c0b28794865f)) (q (w 0x17f40d8816b1692 0x15640848005177e 0x15dc3ba80330062 0x2ae416e832f05b6) (w 0x2a404a80b1000e 0xd5403a819d0076 0x39464d81b70016 0xec73e40e59cfa))) (q (q (w 0x8ec41041659936 0x2b720d8c2bb057a 0x67409580e10e82 0x6dc0b280e50016) (w 0x4ae73e81091936 0x154c3a085590da5 0x39f40958c9b02cb 0x2e32072c0e50016)) (q (w 0x31ac787412b89c6 0x4ae0db80e50256 0x382c786860d15cd 0x64403d82bf0562) (w 0x1d0425080a90162 0x3c3c03786a3033a 0x39f402081b701ca 0xac656e83391936))))) (q (q (w 0x3c1c088df0da5 0x393458881311222 0x674158816b0216 0x1042d083550b3e) (w 0x326c73e86a30ac6 0x6dc0728f0f0256 0x158c1aa8af28563 0xac400a810501b6)) (w 0x6dc73e812b0b42 0x12b9936 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,107212048482320),(13,131953946189999),(20,1277980),(22,282281462117727544507394940950),(23,131955825270898),(26,364832803650789402),(30,9150643533480057020530),(33,2454458794961231313071221856632866),(34,1121499123901980838),(36,1080993118353334442),(39,8671010148973494280327),(44,544759510679549847462585991314),(45,1058472920454709362),(51,990903528384978977),(53,121510666362994),(54,8080619704189144260622),(56,85214298890254),(59,450378656582443034),(62,117570212826463366564462609),(63,3689560502618242146321),(65,9664061455),(76,102814740209757),(77,1062978719844090060),(79,71032730817071915745009831),(80,842269347316768798),(85,9150666050926557913120),(87,16107921555),(90,66524413354015),(99,119309226369078),(102,2332724719933850191298341745451034),(106,972895731106128019),(107,69823841746828046554751146),(108,2176968032515577339926),(110,64987621918987124745617555),(113,8670811987840976789619),(114,14429511713),(120,1837526379173314600),(128,212942008510136900825406062598),(136,7158178969948368552070),(137,1080993118353318027),(140,1085494515534733454),(141,32439351369757),(143,94018043199622),(147,126456119214201),(149,120410953302049),(151,127001244287006),(153,61964384938171274156474513),(155,1058448728514551943),(156,986382336437338246),(164,7158178969948300705824),(165,4021867645710920941612),(166,85232590958001442349342730),(168,64986330538815023928729714),(174,72846451511323793389117610),(176,66497783078335928956305556),(177,8634062599486725767282),(178,8006855316821815533713),(180,71032435525044950306807923),(181,12214255649),(182,70729097265501268822294642),(183,842273747042017394),(184,1035948325248606362),(186,1040449723704696946),(187,2454456319081743110180823825219618),(188,16643981345),(191,41210814433556603670356409465697288326),(197,792711609139134497),(199,75264635128894884081279129),(200,1425454),(207,131943543029774),(208,1116978477548183583),(209,5756041752418271371295),(210,8892371076209278574706),(211,282280554316432099319296114720),(212,396364598112075791),(213,10201727009),(214,6174269457),(216,833264898855452814),(217,9150621008333282427014),(218,2332724719934108589850902854369311),(219,1277985),(220,544998783407841367),(221,1080966177365057587),(222,409860004838105110),(225,819681523614875679),(227,1022419930287661190),(228,64986515114354248252702858),(233,873790146729820294),(234,72846340961464289342849070),(235,873796743799586950),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(243,7932937721842857205875),(244,32438747398161),(245,9187523502030688821363),(246,66496713050082214595928203),(247,810744151738220686),(250,1753174),(256,1058466873409495179),(257,264949393471234821048244518918),(258,10847144912192706764806),(262,1121499123834757255),(264,846779546564911218),(269,1751926095852224527),(270,995415378645115026),(271,1035927981128999046),(274,1787947744971800582),(275,102158438020457321854566470),(278,3221479453),(280,614073270074917066411139006519),(284,1040432131384664214),(286,9187564043223227007144),(287,9150643509288452178040),(288,15089887040847741313058),(289,8597025012095827361942),(290,963133975028233171429191049239),(291,1121496924475826326),(293,1121522765482598514),(299,10994520702001000833034),(300,262473513392673069347169959946),(301,10994736881380184383498),(303,2332724718724998253256490438705158),(304,69823362077433436214272115),(307,282276625233717865230715060255),(309,5167644686),(312,8523220014803664846982),(313,56826413324833400894414988),(314,986406528108871734),(315,117571393418083533951418374),(319,32947139636544433304174626),(321,299616854572264415588386160680),(323,59927343505434),(324,1053939631262097546),(326,2039838),(327,1058470170803470504),(329,16107880600),(331,1116994972370288697),(333,16108069005),(334,8338910223695779127410),(343,1116994974383554617),(348,544999333499256905),(355,74961887160650264221007992),(365,131953543487662),(367,517972787932651562),(370,32439284441130),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(381,100617462112370),(383,102816485367922),(384,1121511768084078706),(386,102816619585650),(387,100617327632498),(388,102816350888050),(389,1121499123834781831),(390,1080992561147732067),(391,950359589014364275),(392,837768498751094899),(397,30224916589484681816432654),(398,16711630906),(400,50033617788947),(401,36573769575498169006178335),(402,115461137539186),(404,537328847096122236276697055372),(405,616564265231618840321659682931),(408,65890921799021070043807791),(409,5903611202507966652465),(421,116561924391106),(422,409875398806208543),(423,1080982120351064202),(426,977399330331181209),(434,2176931999320511832078),(437,1121524412602171542),(440,25841274978329),(443,614054529363309102598229131288),(450,1823976541990764550),(451,1116996623853338792),(452,136351858475160),(453,14563377184),(458,9150602976892342558834),(460,32989308665867),(463,1845912217452707334802205072097298),(468,1040432681274703918),(479,581898317464849823625718743178),(480,63778855542829),(481,8670956105228679528502),(482,1040432131049119801),(488,103916332548273),(498,6457108054124959883286),(499,50029926801419),(500,15089589791725851959306),(501,562081301574764766021884788850),(502,11878760504),(510,1841990940500246534),(511,1053892896446726170),(512,1000325373997896039789326901282),(513,1080992568059674638),(516,995413729243439254),(518,131956025786400),(519,74962071826271373609713778),(520,1121515618656944322),(522,517972787127312415),(526,8486331036854956449913),(528,58639839069354977142194310),(529,1116995523670302840),(534,117661167575174),(535,126457260597382),(536,2176931999320511864846),(538,15435751459),(540,20106683054458123760474751245190709280),(543,6241755206),(545,121510599205058),(546,75264487744112170787610739),(548,986406529921523826),(549,127007620407462),(550,1049459124130234482),(551,1098996516981465202),(552,435807185773817442327222927495),(555,123615874942204640172818442),(557,116004315774998),(559,75264229494199290384801945),(560,12175328519691929477130),(565,8486497689285307326664),(566,119860459298954),(567,72846488539933664598114335),(568,128657491845258),(569,16711286865),(571,20106601902535277141803227785355059223),(572,6751724529600480600078),(574,136351656902713),(576,6826119560573819879577),(578,2454419167883394403721758025973776),(579,581890458266291085233161035922),(584,1040455773166428295),(585,102816485187731),(591,6863017558367844589683),(599,7969961757745023803409),(600,100617059360889),(601,72845344589573134576918664),(602,1035946124077547667),(604,12415631392),(605,16107839632),(606,70729023460508926341406892),(608,2028466291749516060052333485178886),(609,8080642278820318175346),(612,4464630029826665177143),(613,8523220017002955898912),(615,12470404365078758055954),(616,12470512451469814947858),(617,2211047596191687800993332804730896),(619,118211795902578),(620,995415378846384278),(621,120410819158130),(622,71031291772820798623186975),(623,6863013050369298194547),(624,120410953375858),(626,118211661160562),(627,120410684416114),(628,981902380739747986),(629,8855495628299160641650),(630,981901281160478835),(631,66528171491357),(632,123617129618051872816644128),(636,581901641973834159522176966794),(637,1121523314097250473),(638,1058472919313989746),(639,19940509272580542673949471754703650850),(641,7859263338288086687922),(642,8523364152535621886146),(643,41377170848745710396202961812895268896),(645,9150562451642387767445),(646,1747451636638908488),(647,1058472920454586482),(648,9187518983037898793074),(649,73752592532275843088703636),(653,945838393240813600),(659,131951864709152),(660,819734300642762767),(663,1040455773166362759),(671,684626314170916880),(672,12683968544),(674,1837523629186318408),(676,1837523629521862681),(677,8080642278821660410003),(679,297135835857889432578000748568),(680,15704219683),(685,8486344547104082747565),(686,1751918947952836614),(687,66528238960695),(688,579400069269878812539597021210),(689,995415927595483293),(692,409868252718833690),(693,1747451637243011144),(700,16616546718428877829684940868767916038),(704,1121515617918664857),(707,34758831188952601950822447),(708,15905554491),(710,1080983763242188829),(715,1837523629790265373),(717,8633859946850014077069),(721,1769933346462318598),(722,1080983769818849307),(723,986407080079573106),(725,17780452830676257372643791779796344850),(726,71032767692543465094471831),(729,8080642294216836841666),(735,194620672491619),(736,194621209362531),(737,194621209395299),(738,129208120270962),(739,68613440138143526198296711),(740,15436898419),(741,15705333875),(742,1080966175619547150),(747,98968060395688),(748,8523382168583801094294),(749,842273747646120104),(750,6899906535768945041562),(752,88859811129698100147765288),(757,116010826260627),(758,8154447287109207810198),(759,4464625533376749035558),(760,1080911743016099872),(763,873778601320824847),(765,1080990366620311591),(769,9150639005139538362400),(771,1621353597059530792),(772,1621361843598065704),(773,136905372786883),(778,1085496714557874315),(779,842273745968218226),(780,616563963184649408843139489906),(781,1117020816129196200),(782,8154429269961918849171),(784,14351832620417824284678),(785,1085494518957334697),(789,36272091640008665385730100),(791,1058448728514576526),(792,39216688545572550453213186462837874828),(793,14942272545964605792262),(794,15089702383366206349318),(799,287234129079792653727600803874),(801,1017933926738837618),(802,517963990765379610),(804,264948790447220592726694248454),(805,1058458625931436205),(806,255045873156951779398740230154),(807,8855504637145870639246),(808,131957302050988),(809,78617229123606),(810,12482723873),(812,97318121644065),(817,9150602992287317287026),(818,986374640459890721),(825,134705409843314),(826,134705409581170),(827,299613227610234533879222730786),(828,124808731189362),(829,544999333498912809),(830,134155586650226),(831,134154512908402),(832,124258908258418),(836,1597473),(841,4021867635813772754988),(842,1121520566459342962),(843,136905640812658),(844,222657816272968),(845,224307083714632),(846,136355885252788),(849,13087424545),(851,1121523315976298665),(857,69823804974938738677637293),(858,3691380761),(859,517972787932479526),(864,14942074387581001416719),(867,72846451641947976141127794),(868,58639839069350577887559794),(871,102258339872798),(874,14351814606019314769930),(875,66528171671602),(876,222846737750257574251306500102),(877,35062759928978418401157192),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,34456525915544701768908806),(881,222846737750271085600548470799),(882,15089887040847405711394),(883,513460389326315551),(884,6715263409007521685530),(885,986406526230118514),(887,10470162465),(888,3350811),(889,247603725700719154157431570448),(890,32947139636544433371283490),(891,12483526717),(892,98967590625448),(893,3187043),(894,56524034345510701504708722),(895,3186983),(897,1058466873409249419),(899,3186987),(900,1062978719843835950),(901,14905446625006609326090),(902,3350827),(904,986399382491603098),(905,145657469609199642671983077534381105168402),(906,3186995),(909,3350835),(910,8670956121169920614514),(911,7195049891709810106382),(912,74962256293718159898493070),(913,1080992568060043351),(914,13318999609771288756258),(915,96768432914478),(916,32947139636544433706827810),(917,30225322453890797161152543),(918,3318091),(919,8892371075658583056529),(920,50031738896415),(922,3318099),(923,134155586125875),(924,3187027),(926,8080597252170094690443),(928,1085484072456175761),(929,66196621642693629302718578),(930,71636935454451646166384754),(931,72845861093901949281116299),(935,6752206421909246836767),(938,117659959230487),(939,74960558963535814675447922),(940,131951194357894),(941,16711999683),(942,8043748798918967836787),(943,1116972981198831736),(944,1053922586415644778),(945,50033282244619),(946,6936818041063652671602),(948,15705358563),(949,1085496717511073962),(952,1837523629521952844),(953,9150639029330808291442),(954,981902925864427635),(957,1117024661466955808),(958,1085463728873414795),(960,91268994965550),(961,2028389531003566467373077434023942),(965,69823546729544850863652978),(966,224307083673632),(967,127008761258150),(972,517944196267687955),(973,8043600154838469697559),(975,1121498023584948377),(976,1080993118353318063),(979,14315668751694124285981),(982,66526292213789),(983,121504155983932),(984,842266599142613106),(987,143617366974359995321851920390),(988,3689767689093768347682),(989,409868250168680467),(992,12684034080),(993,757653760568586289539243728934),(994,127008760848519),(996,1035946121862733938),(999,463918595878346783),(1000,136353804386393),(1003,990912328974418034),(1008,36723858606824665919647665611294736520),(1012,2332739577933629964770504813715502),(1014,64987289796530653948436616),(1015,1085496714558021798),(1017,819735405792378934),(1019,837749804301860922),(1021,1062974317032202355),(1022,8338914727844826472562),(1023,124255217016946),(1027,8080516178031825715357),(1028,119861063278730),(1029,6973711529761297465501),(1031,58829979246609),(1033,66528171802674),(1035,136349643120670),(1036,1062978720179241074),(1037,481941791085092944),(1039,102266997989527),(1040,98967926169768),(1041,136355885252797),(1042,70730536237639808068935794),(1043,13086613519),(1044,8338910223695174844530),(1045,85215305531423),(1046,118211594469399),(1047,1040450275608019079),(1048,7158178972145177116786),(1049,6899902032168378056819),(1050,972895730502393991),(1051,986406529451376754),(1052,93469629595694),(1054,846779546632380530),(1056,968375087236817043),(1059,6899906535768945041547),(1063,1017933926604423282),(1065,14315218391732326776864),(1067,1117010367815032890),(1070,98967590600871),(1074,1117016966630621298),(1076,1085463728604979335),(1078,18136064266755552825303066),(1080,72844680538322124993282214),(1082,1085466478256726191),(1083,247603725516224686323537100806),(1085,71032915243979706371031154),(1089,842273746773524594),(1090,1121511768218574962),(1094,119861129666661),(1095,8671010165468115255410),(1096,3793263735438554786575352534868118),(1099,8043753311868605218931),(1102,810745251450986635),(1109,8338914727845095194738),(1111,102816081518622),(1113,1121499123834855559),(1114,1058473471284658290),(1115,124259646742642),(1117,247724370401951767),(1120,124259109585010),(1127,70730278001254219290083443),(1130,2312442299146564760276648040136722),(1131,1117024659184517152),(1135,72845455256526777952116872),(1137,990912325082046578),(1141,1058448728514674830),(1142,463901001410535466),(1143,972895731307700371),(1144,846779546565165170),(1146,71334740861516985543000203),(1148,1040450275608043655),(1149,409860003831472142),(1151,481917598943272974),(1152,6862670706971515273230),(1153,1044962120431952007),(1154,1017933926738862194),(1155,282280554095039643588122443794),(1156,66524144877606),(1157,126455515504777),(1158,3959881776),(1159,136355885252793),(1161,1035948325248360595),(1162,6863013045421294633075),(1163,1053963273782313099),(1165,3959881760),(1166,3959881759),(1167,1044962122311065775),(1169,66496823744058005826723980),(1170,1378133375638200343),(1171,707150362641645626),(1172,1121520564580032626),(1173,14765744323),(1174,118210990121095),(1175,96218878451851),(1176,6899902034917157068915),(1177,1040432131183337622),(1178,1117010367546597430),(1180,569508639874179046496250486899),(1182,986407080079843475),(1183,7932924192900087103622),(1186,1035946675981140168),(1188,1058472920119394418),(1189,1085494517078286505),(1190,121508719665298),(1191,1044962120432017583),(1192,1040432130981970062),(1194,3221487645),(1195,109413756493959),(1196,15503745190),(1197,1053905541636317214),(1199,12415623199),(1201,1040428282691068039),(1202,1085494515534741673),(1203,6107537440),(1204,118211795427475),(1206,481935193411117087),(1207,134705007009907),(1208,72846304000435343800713352),(1209,58639839069350577686233202),(1210,481918149437284378),(1211,9150639005137793646639),(1212,6494024117452704669832),(1215,544749838977813500052443857011),(1216,102816753819802),(1217,1098981675721973874),(1218,1117016964818419826),(1221,136347294523422),(1222,9150602976892477169778),(1223,481917598876090382),(1224,455612715245090992391564951686),(1225,1117021357562339383),(1226,8633913992245169733770),(1227,986400482137440410),(1228,136349642858551),(1229,9150639005139001606187),(1230,102158511920029105136517204),(1231,1044962121572802695),(1232,463924642386993199),(1233,129207784136843),(1234,129207784038539),(1236,990912328639144083),(1237,103915594293390),(1238,1058448728514699406),(1239,517946946456313882),(1242,1117016964482875506),(1243,7416487435123968778406),(1245,990912328303599755),(1246,8671014676764995158130),(1250,118211594494102),(1251,120410617782426),(1252,131953543487632),(1255,1080990919330308294),(1256,1099002568590942322),(1259,265729972281516046),(1260,842274297670066290),(1262,842273747041992818),(1263,119311374540934),(1264,79171011477534),(1266,1099002566443196530),(1268,8892172917275381571719),(1269,124807925784691),(1270,842274297670320242),(1271,66528171720760),(1272,6107578442),(1273,2028471242300489109506482273075206),(1275,3758358557),(1276,1040449725516931207),(1278,515043206896254627164032450700),(1279,58829979246621),(1281,9187464955233519591538),(1282,102814740168737),(1283,74962034734607802572284018),(1284,265729972281516054),(1286,6107512858),(1287,16644595826),(1289,824191169549557786),(1290,58830046847058),(1291,1085494518957400233),(1292,8523413677836462268531),(1293,66526628208720),(1294,6107627552),(1295,1035925232752582790),(1296,118761685926023),(1297,5905842205),(1298,100616656593031),(1299,8486331036855090659496),(1300,8043618185727237677083),(1301,56630755123282),(1303,1098993770350174322),(1304,58639802126322834567553158),(1307,65289927079803932852248712),(1309,396364600662482975),(1310,116006597845042),(1311,7248511035),(1312,391843406298734618),(1313,4026990623),(1314,129205167022126),(1315,1121511768487010418),(1317,1121523315976364201),(1318,1121520564311597170),(1319,1044962122311319752),(1320,8338770595064497520754),(1321,1117010368419815538),(1322,1058466873409683661),(1323,986406527370879090),(1324,6936818044912748806259),(1325,7785513019),(1326,8670816494190054449266),(1327,6107562016),(1329,986403780672577675),(1330,3959816224),(1331,128101225758808),(1332,1058448728715903022),(1333,391843957598208031),(1335,544998780521848870),(1337,1053962721878499375),(1339,1017916332539568242),(1341,1842027227269890082),(1342,96768768655499),(1343,8670956105778502721650),(1345,9150666051479267565703),(1346,14832845001),(1347,6751778579393078878234),(1348,1053963273782337650),(1349,1017933924859535474),(1350,8855495607955443761286),(1351,118761685434439),(1354,8080646800015419990151),(1355,7785373725),(1356,107214867447922),(1358,1080993118353596618),(1359,1080983763511033882),(1360,129206643695786),(1361,7158129430352400441490),(1364,31738066224962816346259490),(1365,118761685377159),(1366,1053962165746810910),(1367,120402764980251),(1368,134150553231474),(1369,1085496717980950733),(1370,117270269065076169429549090),(1371,1058472919582457970),(1372,118211594018951),(1374,544986136473501727),(1376,13282200732404309229640),(1377,968374537346556018),(1378,1017933924591100018),(1379,14630469665),(1380,1116976278525149239),(1381,66528171884636),(1382,15704342561),(1383,7785363769252576936051),(1384,118761684885527),(1386,119857237147681),(1387,1085494518957351078),(1388,9150458839161258426482),(1389,1085494518957662409),(1390,1966113),(1391,1121523315976626377),(1393,972895730301067417),(1394,70730241085215083955568755),(1396,34458149440711615975153682),(1397,8080642274973436698738),(1399,990912328974811250),(1400,58639839069354975934070898),(1401,65289410557456870878118033),(1406,1121523315238314134),(1408,517961790601289747),(1411,1040450275608289415),(1413,1121511768352768114),(1414,842273746773524627),(1415,616552779366268206736076750962),(1416,65288746528717261354746001),(1417,517970588104065111),(1419,7896107292887120011378),(1421,8117288054694178029595),(1422,846779546565034098),(1423,1058473471284396146),(1424,53199119357155448965939336),(1426,8634058074442594238490),(1427,8670987639222433071242),(1428,986406525491798130),(1429,63228495716405),(1430,66528171753532),(1431,824242854582894678),(1432,544992186337779753),(1433,391843406298734606),(1436,8670956105778502656114),(1437,6936818045460558168178),(1439,4462667441652123926058495919726737),(1440,136354006221005),(1442,788221203583557664),(1443,70730241089731879131857010),(1444,842273745229897842),(1445,896319142465953906),(1447,66526292607008),(1448,8523287577596651708530),(1449,463901001343385614),(1452,517963990832963654),(1453,995413728706117746),(1454,1017931725836279922),(1457,824244503044833341),(1459,544986136406392863),(1463,58830046847002),(1464,1044962122311319761),(1465,2454453842597238586166346861051922),(1467,8120606752),(1468,6174449696),(1469,14315123789751940145186),(1471,1058472916428152946),(1472,14905419600110645796898),(1473,102816485294234),(1476,16711598134),(1477,7932775542222855282762),(1479,1085463728873414798),(1480,1058449279075868826),(1482,1085463729074946190),(1483,1085463728604979342),(1484,1040455770481967273),(1486,58830449500202),(1487,8670987648018593210506),(1488,66196547657538609962229900),(1489,581890458266250536891381235826),(1491,1040428282691272873),(1492,968391028141899890),(1493,463901001343385631),(1494,3948013107171844939802),(1495,544992183451983894),(1496,972895730300936330),(1498,8670811983992618975386),(1499,103915862761628),(1501,873796744135131270),(1502,8523220017003292156018),(1504,1035946125889290383),(1505,1035946125889290374),(1506,65894464024291018871464051),(1507,58829979230234),(1508,8634062633022300176498),(1511,517973337956999210),(1512,1040432681274695830),(1513,7158124910807975280774),(1514,8523413684433464967302),(1515,131957301944492),(1516,1117012560395837527),(1519,571994192503022884788084400151),(1521,517946396499173414),(1523,8523368657782637453447),(1524,8855495625552529277082),(1525,8855495625550381531290),(1526,65289927196911817687482483),(1527,127008760782983),(1528,66528171851832),(1534,129207784546474),(1535,56630687957006),(1536,25840670990358),(1537,396364601467789343),(1538,131953878859803),(1539,1085496717980573866),(1540,56630687907854),(1541,1080990360245190670),(1542,3959832618),(1545,2454453842597238586166346861051931),(1547,85221816000646),(1548,7158183480145401471146),(1550,1121523313090437255),(1551,98967590600734),(1554,1040455773099180166),(1557,102816753819818),(1559,101716571013289),(1560,127008760971335),(1562,1053962723422060682),(1564,1121496924475957398),(1565,842269349196808334),(1568,1040455772025577647),(1570,58829979648070),(1572,968374537145409671),(1573,5905842193),(1574,6107578394),(1575,14631010397),(1576,8634112154473641828406),(1580,517964540790104090),(1582,792729753027223687),(1583,15772180650),(1584,788210208870621214),(1586,96768768532615),(1587,1085466478122491934),(1588,1085496717980590253),(1590,1053944579802652841),(1591,1085466478122246174),(1595,842273747780182166),(1598,1040432681274704047),(1599,990912328639144093),(1600,824258249557745814),(1602,14630494238),(1603,66526561099856),(1604,117655865073694),(1605,9150638968851158327395),(1606,792729753094307879),(1607,130307833036989),(1609,129208119345182),(1613,1179681),(1614,65288783476248604570755208),(1618,720925),(1621,102265051635847),(1622,8080367507011749019670),(1623,517972787999858726),(1630,8707921672960638042284),(1632,14497112150),(1633,119860459298963),(1634,1116991675178483832),(1635,8634098664021563957402),(1637,981870491076845706),(1639,103366643605651),(1640,968375087236792473),(1645,124806650757288),(1648,1062978719844090065),(1651,1116992770998689846),(1652,1058448728513773600),(1653,960671695807917995167299452962),(1658,990912328102273181),(1659,8670843515787280842784),(1660,1058466323049701515),(1664,58830449418317),(1670,1044962121572728967),(1671,25840670990362),(1675,2312442300355490579888528234397719),(1676,2312442301262406305528384630046738),(1678,120410617364555),(1679,59380809293866),(1680,1040432681274720431),(1681,8080367522406791356466),(1683,66195846802871445708161179),(1685,517946396499173398),(1686,8375664084311025746090),(1690,846779546028318867),(1695,486447588594638895),(1698,1035926881885814886),(1699,6862873409089941487648),(1701,9150620988537844391975),(1703,40686628233247),(1704,70730204047590304023756826),(1705,391843957598109727),(1713,129207784300683),(1715,1121498024188764299),(1716,5368971293),(1718,56630755123222),(1720,66524144861216),(1725,9150422813659686715424),(1726,56825417187133271686398026),(1727,792729753027199111),(1728,8120770592),(1729,1062978718434410635),(1732,544965794837422121),(1737,63775701344301),(1741,88859811120687052400967720),(1742,16949685320931284596141119062757670946),(1743,116006262300770),(1744,8120926281),(1745,990894732291956769),(1746,66195846811884692344004763),(1747,481918149437308975),(1748,213862125977699),(1750,67128468243458542767206983551720685602),(1751,1058472370967634059),(1752,66526628208672),(1754,481917599413043247),(1756,824256599686324359),(1758,1116971880478400527),(1762,66497856761726133561598091),(1763,62870046285209169762017416),(1764,15053083652733704405030),(1765,2434144198313054525625848377425954),(1766,1085496717980688557),(1767,409860004838113311),(1769,100063678767134),(1771,1116992773615460380),(1773,136354072559709),(1777,31738066224962816346284066),(1778,96768164479022),(1781,7785373756),(1785,1116978479159238688),(1786,16107307089),(1787,391843957598060575),(1789,11878760480),(1790,8634112156672665083962),(1791,17594266599441),(1793,100059182391311),(1794,8892389092256384262289),(1796,32989040082969),(1797,463901001410535438),(1798,544986138554105888),(1802,119856431865872),(1803,1837534625711849512),(1804,1080983759416959003),(1805,1080983767805583387),(1807,981886983751221391),(1810,9866182799),(1812,4966195214),(1813,8121000024),(1815,66524480462880),(1816,1116992767172804638),(1817,8043744286519219970071),(1820,990895282450432033),(1822,846779545893945483),(1823,119857237680263),(1824,136351656124446),(1825,6493974569610130817105),(1829,66498483964537087903039633),(1830,55315034689386229911437448),(1832,65288783476248604570755222),(1833,136355549462585),(1834,136355885293748),(1835,66524413354016),(1836,66527433515063),(1838,851283145185796126),(1841,539769061058762446553242501160),(1842,72538648572195291275821096),(1843,9150566894760687493152),(1844,66526561099808),(1846,64986551913254707258335368),(1848,4243233079294842822703),(1849,66528238821432),(1851,1080992565912002603),(1852,102258474082319),(1854,1245217),(1855,131956831084615),(1856,136349911810141),(1857,1116978479696576544),(1858,16107405405),(1859,16106512399),(1860,64987511238522682488291475),(1863,66498484090639526938230929),(1868,1035927975759634514),(1869,9597173830),(1872,1058470170803527819),(1874,1121524412870746278),(1877,2150183024130998385228195511517224),(1882,136349642858526),(1883,1085494518957334663),(1886,7158178974346951868550),(1887,74962256293718160435437736),(1889,96767157788718),(1891,83016282275871),(1895,968376736571383955),(1896,391843407305375775),(1898,7718191139),(1902,122105197400136856654594080),(1910,12415623200),(1912,1085496716369961130),(1917,115458788237401),(1919,6752314571529672384654),(1920,96218408640561),(1922,1058470171944280203),(1926,15435874337),(1927,80273610948641),(1932,1085468127255675049),(1937,968323949811458074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576438 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b40c480df07a1 0x15d429642b180de 0x2a405384410562 0x2e841aa834b0082) (w 0x674037806308ca 0xfc464d81b71cfa 0x158c02087ec85bb 0xc9c0b0432f8b42)) (q (w 0x138c744832f030e 0x67416e8f0f01b6 0x326c0db8e7d01ca 0x6dc095866507e2) (w 0xccc155412b81ca 0x2cb403541618946 0xef459642dd877a 0x26bc1eb8d2a864f))) (q (q (w 0x123449184ec865f 0x3c3a199c40b0912 0x136447780e103da 0x3940ce83330696) (w 0x39f40858c9b036e 0x1b441988178884f 0x102c4a884b70322 0x3c3c2768e1f00ca)) (q (w 0x2b3402d842701a2 0x195425383bd188a 0xfbc209812b158e 0x42c22080e5085e) (w 0x3112198c5251cfa 0x104c0958ac7094e 0x245417c897e884f 0x16c67085f506ba)))) (q (q (q (w 0x12342458427159a 0xcc4298840906aa 0x6dc73e819d0216 0x39421783ef0256) (w 0x59473e42f98882 0xcc61f781659936 0x16c25f82ed0dad 0xef426444098a62)) (q (w 0x1024082852b10f6 0x4ac56386551cfa 0x1b4425b440982d6 0x4740c544278916) (w 0x2a840f682b100c2 0x1fec36884b70912 0x1bc73e819d19c2 0x3c3c43d8c9b036e))) (q (q (w 0x5e421381050a56 0x4ac17c83310812 0x39f422080e5085e 0xccc06884ec884f) (w 0x16c36884b70816 0x10240bc84270a62 0x10bc0db8e7d033a 0xbe4198844101ca)) (q (w 0x311456642f98256 0x4ac56384a705f2 0x135c29642f98826 0x140458d832e8663) (w 0x674299852d01ce 0x1d04197c0e10662 0x39f4571816b0d12 0xcce64d81b700de))))) (q (q (q (q (w 0x22740528d671939 0x87c40c8acc814b 0x1942b982b508b2 0x12dc0c2848b026a) (w 0x29c01f8041023a 0x39f40ce8093014a 0x29664d81b700de 0x2940c881bd0fcd)) (q (w 0x39f45718ac70da6 0x19540728f0f0666 0x225c25f853301ce 0x1a240b2852d043a) (w 0x1bc197812b05f2 0x326c0db80e51e1e 0x594571816b0caa 0x29673e82f90d12))) (q (q (w 0x59405281050a65 0x2963448e7d05f2 0x296a053c8231561 0x10bc44b41658d0a) (w 0x39404d84050816 0x5e40b2863d0b92 0x37aa04dc6550256 0x16f416f866d0722)) (q (w 0x8760bc8685159a 0x198416a82d71979 0x14dc35486010da6 0x326c2e480a50136) (w 0x59410e863d0d0a 0x4ac5638f0d02f2 0x1b942a2409b8caa 0xad608287c8843b)))) (q (q (q (w 0x119c24a86470da5 0x2cfc72083ec85af 0x15cc1da8135024e 0x2b3422c896d1afa) (w 0x3940ce835505ae 0x326c03781790d12 0x2a470f82b085af 0x10bc22382f98162)) (q (w 0x2f0c25f82d70a66 0x195403580a5033a 0x3c3c037812b158e 0x6dc0728e7d056a) (w 0x64216bcc9b0136 0xafc44e807b1c16 0x37c08e80b10152 0x12fc626432f80de))) (q (q (w 0x48c4a24333958e 0x387c05480410666 0x5ac1978185026a 0x3c3c03782d70216) (w 0x3940ce8c9b1e1a 0x4ac03581b7014a 0x26e73e809b056a 0x14c41a580d11c95)) (q (w 0xb5e08280db12d2 0x7b41e88e1f0159 0x5aa0f6c06f00b2 0xcbe0ce810b065e) (w 0x14ca17cc06f05f1 0x387c2178185065e 0x10403785591e1a 0x6dc0728f0f05f2)))))) (q (q (q (q (q (w 0x26c64d8e7d0256 0x7b2197c19d014a 0x87c08e82bd05b6 0x1942178ae30a66) (w 0x10419780ad0562 0x156409582f9007e 0x3c3c03786d11cfa 0x26c64d81b701ca)) (q (w 0x11aa10fc19d014a 0x1564095821f150a 0x10ba10fc09b1cfa 0x41406d853315e6) (w 0x6dc64d8559043e 0x26e072809b1cfa 0xa2c50a86391599 0x3440c1832d0026))) (q (q (w 0x14c4096803f097e 0x36c082819d146e 0x5e210fc12b158e 0x87c2ac82bd864e) (w 0x1d4247848300d6 0x54095834b0caa 0x2bca10fc58512d2 0x13d457442db8aae)) (q (w 0x18f42b885730c4e 0x2b342388459092a 0x2cc00685df16fe 0x592059cac7026a) (w 0x114c2b443278c7a 0x104c0598327092a 0x195456381790a6a 0x6142ac813501a2)))) (q (q (q (w 0xd2c10f807505ae 0x4ac0ce851505b6 0x25a40828015014a 0x6dc64d80db0136) (w 0x87e3be81908167 0x5e416bc6d115b9 0x161432a83bd165a 0xcaa16dc12b00d6)) (q (w 0x7b2195c38108be 0x3840968059065a 0x674085853109da 0x326c0db80a50256) (w 0xb6c07280b31e1e 0x4d41da89ae83db 0xbe2197c18500b2 0x13b4298811d823a))) (q (q (w 0x3c3c052819d01c2 0x326c0db80e50166 0x5ac197812b05b6 0x1954095819d03da) (w 0x3940598f0f00de 0x7b616d8c9b036e 0x64217cc5130661 0xcce69f832f85aa)) (q (w 0xd2c24a863d0c9e 0xcd4196812d05f2 0xa44566800f08b2 0x2b455b803f0082) (w 0x16470f80650152 0x2940ce818500ce 0x2b1c32a85151982 0x3c3c037809b0256))))) (q (q (q (q (w 0x326c0db80e50166 0x47202cc1ed05b6 0x3c3c09580a5033a 0xb6c64d80e50166) (w 0x4c2032c1b700b2 0x47601f80b10476 0xf4414c88f50159 0x10941a5811d001e)) (q (w 0x2940ce80650a66 0x1bc04d85151982 0x326c07280b31e1e 0x16407080df05b6) (w 0xa543184065836e 0xfc020800f0696 0x38e470f80a9015a 0x16406f80e100ca))) (q (q (w 0x326c787806f05b6 0x67428a8cc1036e 0x2cc052812b01ca 0x63470f832880b3) (w 0x326c0db819d1c72 0x1942c282dc80cb 0x5e40958655014a 0x2cc787806f0ab2)) (q (w 0x16464d81b701ca 0x1ebc1588b3e80cb 0x47664d81b7033a 0x2cfc56682bf11fd) (w 0x64408e806b156e 0x18c03080931c3e 0x195404d80a500f6 0x154c2ab834b0256)))) (q (q (q (w 0x3c3c2ac81790d12 0x326c0db80e50166 0x18603283b500b2 0x116431e83330ca1) (w 0x16c0338acd092a 0x6dc0378ac700d6 0x19c24a412d9936 0x19e64d81b700de)) (q (w 0xc9c033817b0239 0x48c0928291025a 0xed403080a9015a 0xd2c0bc806f00ca) (w 0x326c32a86891e1e 0x154c2ab8559036e 0x3940ce80b300b2 0x39f404d80a50256))) (q (q (w 0x11240318dc680b3 0x18742b18f0f0082 0x13843eb8837138e 0x39f4072819d02ae) (w 0x1643448c9b036e 0x53c06d815080c3 0x1640728f0f1062 0x19634481b71cfa)) (q (w 0x2b743a082d90161 0xf34070800f007e 0x1ac71c8da3079e 0x1843448e7d033a) (w 0x194037805902a6 0x60a030cc9b036e 0x25e2032c0df079a 0x54c71e40678cb2))))))) (q (q (q (q (q (q (w 0x1cc1e782731e1e 0x39f402c80e5033a 0x12ca04dcc9b036e 0x6741aa8add05b2) (w 0x26c007803f0d12 0x2960db8c9b1cfa 0x54c006883300c1 0x2c42006c059036e)) (q (w 0x26c007800d0216 0x2940ce8e7d1936 0x39f40db815300ca 0xfc033819d00b2) (w 0x6740a98065001e 0x326c0db8e7d00b2 0x8ec3f0400d8136 0x614009803f1cda))) (q (q (w 0x53c08280db00ca 0x3940ce800d1e1e 0x326c0db8e7d00b2 0x372006c09b0d12) (w 0xfc1a5801305fa 0x53c08280db15e6 0x1d478783550fda 0x1a2404d800d00de)) (q (w 0x67473e81b71936 0x15ba006c05901ca 0x118201fc19515a2 0x16e202cc2250e66) (w 0x1a6c3b885210866 0xff43b840618b32 0x19e09a8cac80cb 0x1ada04dc08d0c69)))) (q (q (q (w 0x18b200fc01f0042 0xd22010c05300aa 0x32943de40a581f6 0x2b63198b808153) (w 0x642059c2cf0321 0x27a40c840dd84ba 0x39661d819081c3 0x64208ec9ad0321)) (q (w 0xb444f412389f6 0xef470441259006 0x4b60d481988257 0x6420a8ca830321) (w 0x5240c8417b89ba 0x61631781908293 0x6361f583cf0ec9 0x1faa0d4ccf70fa9))) (q (q (w 0x7b645388c9082a 0x2d62112c4eb0321 0x33a40c841b5836a 0x1f8c58987dc8477) (w 0x1ce4286425d8fb6 0x10fc2ca84ab044e 0x642139c5b50b72 0x1546044295972a)) (q (w 0x28ac12f8087032e 0x16e407c843f0956 0x97e20d8d6d0b6a 0x1fa2158c3850e09) (w 0xe0c72842d987aa 0xb76625876c85b7 0x1d6217cca191d7d 0x215c50e4327815e))))) (q (q (q (q (w 0x215c12f432990b2 0x7d43ea885b0fea 0xb3e167855a8667 0x246a1c1c3851701) (w 0x210a1c8ca6505b2 0xab21e8c84b082a 0x6a20e5c1cd0396 0x35420d4c7d91cae)) (q (w 0x6c45e843eb9482 0x10260e2899087db 0x5fe0bf83071265 0x4b216ec93505b9) (w 0x2ccc6de83078a7a 0x109e0fa82dd01f6 0x10fe3ea83bd1c61 0x1047214427884e))) (q (q (w 0x7042c285630b6e 0xf0e07d83c28083 0x14f440e802d1185 0xb040d34441825a) (w 0x170c1fe874a834f 0x11261ed8d52888f 0xfb222fce2b1171 0x15c21f6c2150472)) (q (w 0xfb2232c5b70932 0x6540cb80e700f6 0x14dc0858bec88cf 0xca42c58a1d1a8e) (w 0x119c10a814710ce 0x246c15f83c48653 0xca6194885914ca 0x219c41d8d8108ed)))) (q (q (q (w 0x10a1e2c96710b6 0xf8c6c080438792 0x219c717868516ee 0x28a4235c7f5055e) (w 0x162c2324483828e 0x177c2418465832e 0x14dc25744838652 0x5dc71984ad0913)) (q (w 0x38bc1408d2b090a 0x1cac1b38d8105da 0x226c42c88a71086 0x177c19484831006) (w 0xa1c0a54177853e 0x15cc22a81650372 0x5e4263814712da 0x340fa8ac70caa))) (q (q (w 0x15120a5c5df02ee 0x383453d81658a86 0xc6c161858b143a 0x216c43389671b02) (w 0x64404881cb11f6 0x16fc0dc41778296 0x1d8c07c83fd0e96 0x131c19081bd12da)) (q (w 0x340fa865502f2 0x2440e585df02ee 0x8120bbc14b0322 0x1c0430386870abe) (w 0xff42d187530a8a 0x353a0dec2c30046 0x1cb41c28461004a 0xca615683971b5a)))))) (q (q (q (q (q (w 0xb0c16081bd131e 0x30041b28143027e 0x229c6c0826b1a1e 0x5dc44d8ac710b2) (w 0x52c0c880910396 0x207c4c2414b8bbe 0x10b20bbc5c500b6 0x31043c781771d6e)) (q (w 0x5de2e28215034a 0x3adc42b840f0fed 0x17140a38a1d1ac6 0x28521cbc4650296) (w 0x21846d88da116e6 0x162c50e885b10ce 0x103e0a3814112ce 0xe5e0a5839708ca))) (q (q (w 0x39c50e805b10ad 0x343c6008dcf081e 0xe5e0a583970322 0x66c5068499190d) (w 0x5e40a3816b01f6 0xe7222ac00d03ea 0x85415b83bd0492 0x51c64d82d508aa)) (q (w 0x2adc5fe8cc288ab 0xe7417182491052 0x2b342e283bd0e62 0x51c22a8191175a) (w 0xe5c00681f50caa 0x1a64200414b8296 0x2ddc1af8843072f 0x290c7178abd1b02)))) (q (q (q (w 0x21644538a65077a 0x52c401889b158e 0xf242a68aa88297 0xf7c1f189ef0d56) (w 0x1a143fa8793052e 0x3c043af429790ce 0x132c087810d07c2 0xef44d74401842a)) (q (w 0x962230c85108ab 0x389448a4259908a 0x984240448387da 0x8543978c7d056e) (w 0x5fc08f448185aa 0x258c15b895902ee 0xb5410a81a514fa 0x219c15789ee82ff))) (q (q (w 0xfb42d68950890b 0x343c23381908917 0x11960a38464891b 0x228c0a5848f90c6) (w 0x395c421414b8296 0xfb61f681908943 0x52a251c3850e31 0x2abc714414b835e)) (q (w 0x1dbc2468081035a 0x120e10a8482895f 0x4e432f89571205 0x254415d849f04da) (w 0x6641f2807b06be 0x9b610a848301ce 0x50c09f81bd0651 0xb0416181cb0332))))) (q (q (q (q (w 0x1de46c0826b1a1e 0x20c21882c50f0a 0x177c257826d0322 0x9b60a5861f0ace) (w 0xaee25485990b6d 0x1b94194c5490f19 0x3b721f2c2bb06da 0x3ac1c2891b06da)) (q (w 0xf941bb436d877a 0x10c1ef449f85d2 0xd7c3428b7707c6 0x1fd42ef82d518fa) (w 0x1ed437b84ee8967 0x1bd434c8aca896f 0xb0c1608b771702 0x64473c831b04d6))) (q (q (w 0x1fd44338d810966 0x31f2259c61f10b6 0x2de216ac2d51dda 0xddc34682e91a46) (w 0xb0448d836d0993 0x300404884310586 0x50c09f82d50322 0x22e440e848d026a)) (q (w 0x18fc59644d98672 0xb041de868516ee 0x2440e583650586 0xb540c8848d06cb) (w 0x52c13684b309b2 0x24f442b426d8c3e 0xb243dc42d58a6e 0x35c452181ad0a8e)))) (q (q (q (w 0x219c3fa885b090a 0x9b43b782af1076 0x1f636a807c8593 0x22e442882d91239) (w 0x122624485b885b3 0x1fca213c4ad084e 0x109427185630e06 0x20fc299882f0a62)) (q (w 0x275c07387b305ba 0x52c063876d1bfe 0xb6405a82c904da 0x187c13682c914ca) (w 0x11540c98d2a85bb 0xb6416e852906ce 0x187c13682c914ca 0x207403f878485b3))) (q (q (w 0xd94687407f9172 0xb2416c807f05bb 0xf1c021407f8c3e 0x1fd424283df0a8e) (w 0x10e4338685055e 0x177c164c46b1075 0x187c1c842d984da 0x33aa1b2c8511172)) (q (w 0xf7c606833f048a 0xbb41de83651802 0xd9645c881d10a2 0x246c1158d930de5) (w 0xef43428b7714ca 0x1c4222ac8450fe2 0x11521dfc703077e 0xd9430f82dd016a)))))))) (q (q (q (q (q (q (q (w 0x9b403f809d05b2 0xdbc1cb407f8da6 0x16d4255831b06be 0x9b62ef8b4f0646) (w 0xb6610280530559 0x5dc0c88e7904d9 0xd9643387f510b6 0x215c1b282af0645)) (q (w 0x52c2ef86c703ea 0x219c3fa885500fe 0x1bc4fe436590c6 0x11a44d28785132e) (w 0xf8456c82bf058a 0x1e3c45a8b710432 0x2acc427834b0c1a 0x1b1c2e28a17158a))) (q (q (w 0x4d424643979112 0x5dc0c883bd072e 0xc8c3108ab4872f 0xb0c160845f0396) (w 0x4b4687843101f2 0x64422ac53d0122 0x177c1cb817708d7 0x283c36381f506ca)) (q (w 0x1dc20bbc07f0296 0x65404686350576 0x20741cbc199025a 0x5dc1e183071172) (w 0x52c50786c703ea 0x1fe369836500fe 0x2eec58f89a30899 0x16c287864306a2)))) (q (q (q (w 0x6bc03f41778b8a 0xc1e214897080ff 0x166434286db1435 0x219a1b2c3f707f2) (w 0x2cb44bb43c3896e 0xafc1af8c7d0322 0x1fc37b83e107be 0x2cb423043f78b0a)) (q (w 0x1bdc1ef8dd70276 0xfde1fb85850786 0x263a226cdb110cd 0x11346d888c90122) (w 0x7d448f81f10322 0x172c56d860d0f1e 0x21545b38888889b 0x12de42b84848967))) (q (q (w 0x207442880fb072d 0x13766d884d99172 0x2b6c22681f5096e 0x642226c07f0b96) (w 0x155c57144eb9882 0x2332276c42511ae 0x1dec27681f51b62 0xfdc2598563089a)) (q (w 0x19521fbc5850296 0xaf62c283f7057a 0x9ac0e587bf0379 0x4ec0a1813f131e) (w 0xb7424680911b02 0x6444bb8c010bbe 0xf7c15f835f18fa 0x1fc1e186f707c2))))) (q (q (q (q (w 0x101c56d88ce8787 0x2c1c6e287f687ef 0x14dc16a876f076a 0x4d42da81ad165a) (w 0x1b5a226c867091a 0x1fdc25f804b029a 0x14dc16a8efb160e 0x1a6437887511582)) (q (w 0x177c085844d0d36 0x1a1442d81670ace 0x293a0a6c867091a 0xa5c0a6885714ce) (w 0x219c3428b771b02 0x16ca0a6c5cb0bbe 0xa5e0aa857d0e7a 0x2b3a080c0230201))) (q (q (w 0xdb408042d58a56 0x6440488c01131e 0xef40a1813f0802 0x22e440e88c9091a) (w 0x2652080c5150672 0x812034c95100d2 0x72c11180230562 0x263c0a1813f11fe)) (q (w 0xb7424680911802 0x1a2158c3390bbe 0xb542bd84531d36 0x310410a81350826) (w 0x404158819108ce 0x1fc0a582bd0b96 0x115c3b8878c80d3 0xaec0a181930203)))) (q (q (q (w 0x207424682d5872e 0x255c21642dd9172 0x2fc40c8835f1882 0x293c30082dd0562) (w 0x5342e5806903ea 0x52c03f82bd0786 0x1a420283f680d3 0xaf403f85cb0296)) (q (w 0x1bcc04e842680d3 0x30341158361049e 0x1cac1de891b1b4e 0x2074433885105da) (w 0x1a403f86031172 0x20ec0218d70813b 0x53625684888087 0x21143f883730de5))) (q (q (w 0x395c48d8b770782 0xfec4ce42b18d0a 0x6f439d85d50b9e 0x8c0a1813f0006) (w 0x263c68781cb04d6 0x53415880911802 0x10c53285151b02 0x159c2ef8603013a)) (q (w 0x10e03f80690296 0x11545a784ad0561 0x180c04e84b714ca 0x177c034804303ea) (w 0x6f44c7404380fe 0x50c09f88b1118a 0x360421881cb04d6 0x177c048848d1802)))))) (q (q (q (q (q (w 0xbe40c888cd10c6 0x1a6021807f0b96 0x1bfc3108d0f0bc1 0xedc07b82230dba) (w 0x38bc06c8be30772 0x213472981bb1ae2 0x233443188151162 0x10e2ef804300d2)) (q (w 0xef426580e71411 0x1654142869280d3 0x10e0d78042813b 0x36042a285430f19) (w 0x12b403641bb8576 0xaa20dec7851b7a 0x6444cd8091034e 0x13841de81bd02fe))) (q (q (w 0xce443388b903ea 0xac416e88668563 0x52c03f804302f2 0x21b408d42b18da6) (w 0x10208dc13b0776 0x20dc3eb8bc900ba 0x246c4368ac9026a 0x222427081bd077a)) (q (w 0x22e440e872b057e 0x7d2020c11b0f96 0x10c0a5804109b2 0xac4428886702f2) (w 0x11ec315404180fe 0xef42db8a3f0d9a 0x18ac1e086e480bb 0x14e402e859900c2)))) (q (q (q (w 0xd8c1b08cad0a76 0x3ec0ca80d9026a 0x1bdc2ce8abc80bb 0x35ea030c0410f6a) (w 0x1bac3eb810b0b0a 0x159c27089f9124e 0x64c136819081b3 0x12bc246812d02fe)) (q (w 0x18406c81f510ae 0x216c020814b0086 0x1baa030c8630fea 0x5d4085875702aa) (w 0x31b4192838d12b2 0x13844fc81a5042a 0x245c0ec886481b3 0x27120aaca8911c6))) (q (q (w 0x283c0aa85631d8e 0x3640c884e113f2 0x1bac085878681b3 0xf7c09a813b06ea) (w 0x10c0a586f7091a 0x1fc06c80610082 0x64206cc0430296 0x257c0d2415582fe)) (q (w 0x18402185df08d6 0x18602080d903ea 0x36604889d70f8d 0x5d60eb81d90c85) (w 0x1860d780610da5 0x88c38d87c31211 0xf1c14086f30376 0x216c6b88a43029a))))) (q (q (q (q (w 0xc8a0bfc83b0fea 0xabc0bf81f510ae 0x18402085df0fea 0x9d20bfc29f0086) (w 0x3dc0cc40b5816a 0xdcc31a8712837b 0x246c5bb869b0fe2 0x3ec07a80f9077a)) (q (w 0x180c22f812d0956 0x14f403084dd169e 0x2d403f804103ea 0x10c0a5817f016b) (w 0x7d20bfc0610082 0x39c09a82238dd6 0xabc6008d0f04ce 0x5fc0c880b51076))) (q (q (w 0x18402080430296 0x19c0ca4041835e 0x66404d81948087 0x29941de81a680c3) (w 0x218c4588e7700cf 0x2d65a781f48137 0x49a0a5cc8d0321 0x150c36d417f83ce)) (q (w 0x162c52f8a1d1b02 0x219c42c8685034f 0x1194453426d90b6 0xe741b9827e8503) (w 0x246c5bb86cb0c6a 0x1a1415d81bb077a 0x6423288031136 0x9fe1368281024e)))) (q (q (q (w 0x9fc14084650941 0x28f2136c04104da 0x4d405b857d05e2 0x2c9c2f68c011a1e) (w 0x5fc002810f0322 0x5fe2e48339024e 0x20ec157867b09e1 0x6ec5bb871b02fe)) (q (w 0x219c42f83330d0a 0x5fe020885b0fea 0xe5c3af891303e9 0x207445c80e718ca) (w 0x19b43468eaa84ff 0x1b2a140c35705c6 0x3aac33382b18e52 0x30341248f18857b))) (q (q (w 0xaf418982e9198a 0x3c14634827f0502 0x22e430f85c9053e 0xd7c1de82bb103a) (w 0x299415f891b0456 0x4d41f284c884ff 0x9fc0c88d0f0582 0x207448d8a650456)) (q (w 0x1b2a13fc3391172 0xef453286cd013a 0x187c6c086850576 0x9145bd409d84fe) (w 0xe441b08c0d1802 0x214448d8a6505da 0x1ca2122c8b9103a 0x2ddc36587f106e6))))))) (q (q (q (q (q (q (w 0x395c15d83bd1236 0x2741228a650d0a 0x187c1368ab302fe 0x27636980410b92) (w 0x16da0bfc71b0375 0x1ee42a186771a02 0x2cc424286ab0792 0xbc419c83671c5e)) (q (w 0xae433680c102fe 0x37f4342866b16ee 0x1fd4433886110be 0x127c336417f90b6) (w 0x91640e88b90782 0x9b612786410c51 0x9141f2868d06ed 0x16aa122c81d1172))) (q (q (w 0x50c09f82e90c9a 0x6444cd89751b4e 0x9fe464881d1172 0xf7c11583390489) (w 0x1bca122ca65077a 0xd840a186dd00fa 0xa7c122885108c2 0xf7c115826d04fe)) (q (w 0x230c46485bd14ca 0x5fc1de88b9103a 0xac203ec041013a 0xf7c2cc836f06e6) (w 0x9161de8a65157a 0x73c43b427f9022 0x25d46d38143027e 0xa1413f841d0322)))) (q (q (q (w 0xdbc1b986cb0ba6 0x29941ef82bf06be 0xa061de81270032 0x21143f882b90439) (w 0xdcc1e08c511092 0x16642ca836706de 0xef455e83df04fe 0x1f434282810d0a)) (q (w 0x1f6020809d02fe 0x12fc1c987af0af9 0x4d4342866b0cda 0x214407d802c813b) (w 0x9fe258835a82ff 0xa0660481930059 0xa16375810f024d 0x88e07380fb0445))) (q (q (w 0x31241ad82fb0361 0x644158c10f0426 0x9fc25881b0857b 0xb7417d835c85bb) (w 0xbec64042dd8962 0x13441fe873e85d3 0xef437388a685f3 0xf7a191c07d10ce)) (q (w 0xff2192c85110da 0xcce09381bb0032 0x1fd442c81450282 0x226c199437590b6) (w 0x51c0a1813f1006 0x1ec16e437586ea 0x343c0738191032e 0x2540c842dd832a))))) (q (q (q (q (w 0xc8c1ba82dc812b 0x10e216ec04100fa 0x69c15d8baf0d42 0x35c41e28a1d14be) (w 0x21643fa885b06ce 0x217c30f8a291cae 0x21621baca291cae 0x9621c6c7f5078a)) (q (w 0x246c72b839d06e6 0x21c1c683bd14ca 0x6545bb861f1a1e 0xb741918375032e) (w 0xf241f042598082 0x5140ff86e08647 0xabc5208d5314d6 0x10442f88591076))) (q (q (w 0x103c42c41ff80fa 0x15cc2c782f886eb 0x21c22c8b6f0f76 0xdd40ca8197003a) (w 0x9643fa885910c2 0x399a00ec51500fa 0x210a0a3ca29028e 0x21b40e780b9073e)) (q (w 0x45c0a381950736 0x741de891b08fa 0x7fa00ec2dd0a2a 0x210a0ffc86716ee) (w 0x7fc0a38a41069a 0x7616e801d03ea 0x1b620a3c28510cd 0x3e42bf855d0f4e)))) (q (q (q (w 0xb42298055016e 0x7d409a85670502 0x1f400e8135028e 0x10442f87f510b6) (w 0x10bc73c82bc828f 0x1ec27089c50a6a 0x216c043833283ff 0x2e0442942598fea)) (q (w 0x2ddc04286c10aba 0x7d407a82588503 0x6540cb80e703fe 0x219c00e807d028e) (w 0x15402c41478082 0x1665ff84a508ea 0x1d7c2cf84690ee5 0x1f5c08782850f96))) (q (q (w 0x138426186eb106e 0x3e402c41ff826a 0x110420d819300b3 0x159c30f88c3103a) (w 0x115c3b84259827e 0x110415d8a2b0326 0x12fc461881d1172 0x9643b4884f10ca)) (q (w 0x7d40a181350ace 0x91212cc13b03fe 0x303413d81db0baa 0xc1c2871705e6) (w 0x8ac21a844101f2 0xef41ef836f14ca 0x9fc0c842458672 0xc38b82f31b4e)))))) (q (q (q (q (q (w 0x10d422080e701f2 0xf7c1b7835f0672 0x50c2b38245077a 0x7fc12c81f5027e) (w 0x174c365413b8276 0x10409d41ff8baa 0x4ee0a3801d00fa 0xac42298d4f0321)) (q (w 0x32ac2b1841315de 0x2f0c4e28bc10a6a 0x283c0ca80e70dd6 0x7fc483424589c2) (w 0x8ac07a831504f6 0xf7c0ca839b073a 0x4ec12281f514ca 0x10419c8147077a))) (q (q (w 0x1b8a09dc01d00fa 0x51e1a28199017a 0x20ec3fa85a902ce 0x1f5c4e3817101ce) (w 0x159c02084e10dd6 0x4ec157807d003a 0x2ebc68c4245826a 0xf7c1a283c9017a)) (q (w 0x1f412281f501f6 0x217c43387f510b6 0x4ec157883b0082 0x1ed212cc195048b) (w 0x118c6528aef0b42 0x169c3c9853706aa 0x1da412c80e701da 0x7403e80411156)))) (q (q (q (w 0x96609d883b10aa 0x91412c8a4103e9 0x1d7a122c13b1076 0x1c743758109020a) (w 0x21b43b48dd7026a 0x9d4455811b1cae 0x230a082c3bd07be 0x7d42b3881d02fe)) (q (w 0xef41ef847d020a 0x74020813b048a 0x10cc28e417f80fa 0x15f422b84bf0d36) (w 0x2d3c65685850326 0x395c3f889351b62 0x7fc09a814302fe 0xf7c23e810503ea))) (q (q (w 0x7409d8245077a 0x235200ec04100fa 0xe740ca836f0172 0x74192886d0736) (w 0x29941ef822b03fe 0x1f409d8245077a 0x10622c8c08803b 0x1b4400ec1af0039)) (q (w 0x4160e5831a80fb 0x247c07386530915 0x172c48f413b8906 0x123c451413b8276) (w 0x6f604681bc82ff 0x21020bfc07d02fd 0x4343e4424586f6 0x227449784bc84b3))))) (q (q (q (q (w 0xa1610c8d0c84ff 0x65a157c07d10c5 0x158c2e642b1980a 0x173403883be857b) (w 0x64215ec611057a 0xaf403d80910916 0x11a44d18be8857b 0x2bc15e8491151a)) (q (w 0x24c24542bd803a 0xb760f3891f0eb2 0xbce2b18ec715f9 0x1c0a09dc2dd0275) (w 0x64404885cd05e6 0xa1405787590276 0x1ec036413b803a 0x1f415e813a85bb))) (q (q (w 0x2a74495413b82fe 0x5fc09d83f507e2 0x2d143ac413b80fa 0x79c15ec215015e) (w 0xbe62b182b085e7 0xdb2192c491064d 0xa5c19240e981d2 0x18442e582f90562)) (q (w 0xbcc0c88091003a 0x5fc157807d0276 0x12c0748c0085e7 0x205445883250f4a) (w 0x247c0c881eb0b96 0x543ac40e98b96 0x3a4179800b0022 0xabc0bf801d0276)))) (q (q (q (w 0x22c416a40e980fa 0x7d4246813b902a 0x3a603e82af01d2 0x1714340835112b1) (w 0x5de270805b02ee 0x1f1c06c80690321 0x1e2a034c01d0c32 0x36620284070aaa)) (q (w 0x1b440348917064d 0x740bb84e113f2 0x54305875880d3 0x13844fc80690022) (w 0xdc1b54069803a 0x2a3410c8b1f09fa 0x293414784690da2 0x5de2e28a4b158a))) (q (q (w 0x254433c8df505b9 0x175c41086b3059a 0x1aec63e8d2105f6 0xcc4ca42d58c26) (w 0xb544a7842d000a 0xb563688177042a 0xb5404dc09b0321 0x7436881770672)) (q (w 0x5fc15780e900d2 0x253c21482bc80d3 0x1b44034809b0c22 0x3a419c801d02ee) (w 0x743ad817f055e 0x26e3b8825e80d3 0x231429b8a8f0d6d 0xc7c73240e98b6a))))))))) (q (q (q (q (q (q (q (q (w 0x9b43358417045e 0x32bc532891b0b2a 0x3a446285bd0d6e 0x245478284bf03e2) (w 0x664073893f1786 0x79c48985c904d6 0xb2c310870e81d3 0x246c1368a870456)) (q (w 0x23142de83bd14ca 0x2a320bbc14d102a 0x3a404681771e0a 0x244c2e4829f03ce) (w 0x1a403e8863117e 0x3ac2bc40e982fe 0xb0c16088b10f4a 0x343c60081cb0862))) (q (q (w 0x3a40c884450122 0x1a403e8863003a 0x18d4458809a81d3 0x9ac0cc819701f2) (w 0xaec0ff809a81d7 0x23404383fd077a 0x22fc20d8b0101d6 0x218c07481f5086a)) (q (w 0x2202046c06900fa 0x23600e808d0da2 0x1bac1a7871d04fd 0x1c427088850da2) (w 0x1b4403682b11bea 0x74046817f09c2 0x3a638e85f680db 0x2f243218a571dfd)))) (q (q (q (w 0x16a408780e90ed2 0x9642be86eb138e 0x1d3c03d84e10496 0x1a4431806d077a) (w 0x740bf808d0da2 0x3a609d819680db 0x22fc01681931425 0x7d443180e9086a)) (q (w 0x1b44034856700da 0x220400e817f011a 0x1baa016c01d0da2 0x1a604880711d8e) (w 0x1a40fa86d101d1 0xb40c88091063a 0xb60bf808d003a 0x1caa034c1470329))) (q (q (w 0x1f4426406d9162 0x21da046c02d00e3 0xd8c1b0827b027e 0x246c60689af0732) (w 0x2054458806d077a 0x1b615782ed037a 0x762046c07d011a 0x186414b87a51406)) (q (w 0x36405787c70256 0x22ac36888630236 0xb40bf8a9904ea 0x218a06cc01d011a) (w 0x213407d81950276 0xb406c81f500fa 0x14cc26a850480fb 0x14f402140d98a62))))) (q (q (q (q (w 0x3a61aa80d88087 0x133a075cb41111d 0x43e338866d09ee 0x300208dcf23113d) (w 0x4ae68781350446 0x26a09dc1d1088d 0xc54370409b88ae 0x7ec0458349068e)) (q (w 0xe14385413f809a 0x2d4c705805304f6 0x51e07980f70326 0x4fe0ca813f0331) (w 0x24d20bbc76b0e85 0x3520e8c5b50da2 0x170431640d589c6 0x1a6424b841b0e92))) (q (q (w 0x2d3c29e8db104e6 0x287413941e79b02 0x4408f8c5e8447 0x7d2125c0150016) (w 0x3474316425f9156 0x642139c671097e 0x84c0c84207840e 0x85e10b81908427)) (q (w 0x642104c2090321 0xadc0c8427b9206 0xa5e169819084ff 0x642134c2690321) (w 0xacc0c84215842a 0x24e0498190855f 0x642105c20b0321 0xb340c842b185a2)))) (q (q (q (w 0xade4d581908567 0x64215ec94b0321 0x2f4c0c842cb8b8e 0xb464988190859b) (w 0x24e2169c29f17a9 0x2e9c0c842d5853e 0xbce60c819085bb 0x64217ccc670321)) (q (w 0x30bc0c842fb9546 0xc765cf8190862b 0x64218fc8eb0321 0x29f40c843259892) (w 0xd365c781908667 0x6421a7c91f0321 0xa7c51343519afe 0xdb669a819086d7))) (q (q (w 0x6421bacd2d0321 0x349c0c8438d8c46 0xe4e14f8cbc8723 0x6421cbcf190321) (w 0x10840c8439995d6 0xe7e30a81908737 0x6421dfcd630321 0xa7c50f43c18e8e)) (q (w 0xf1614f890a8787 0x6421fbc6c90321 0x1d940c843fb9462 0x103e35381908803) (w 0x64220bc52f0321 0x2f9c0c8441d92c6 0x109e14f859a8843 0x642214c99f0321)))))) (q (q (q (q (q (w 0xa7c25a41c98392 0x7be0f78190885f 0x642218cb910321 0x202c0c8426184c2) (w 0x10d649981908867 0xa2200dc01b0321 0x25940c84289853e 0x111e6d281908883)) (q (w 0x642226cd210321 0x2840c8445590e2 0x5b614f816c8143 0x64222bcc610321) (w 0x31740c8445f90ea 0x11965cc819088c3 0x642233c4df0321 0x2e8c0c8446b972e))) (q (q (w 0x11ee5de819088eb 0x64223ec7a10321 0x3adc0c84485976a 0x4de09b81908913) (w 0x642027c04f0321 0x35c0c8423f847e 0xb1e163819081af 0x642211c4230321)) (q (w 0x1fbc0c841a5834a 0x123625881908917 0x642088c1110321 0x1c840c8448f97be) (w 0xb3e1678190892f 0x64224fc4f90321 0x22bc0c844a192e6 0x5760ae8190895f)))) (q (q (q (w 0x64204fc09f0321 0x6340c841198232 0xa7e14f854a831b 0x6420b4c1690321) (w 0x6c40c841a98352 0x12c643481908363 0x64211cc2390321 0x12040c844838906)) (q (w 0x120600681f48323 0x1982259cc5903e9 0x8c425385af0b12 0x28ac30086ad09ee) (w 0x120415f8e590a7a 0xef43f383df07ba 0x1f543f587e31c82 0xf72118c01d0672))) (q (q (w 0x10fa25ac3c90582 0x19b221fc339003a 0x1f9a25bc5d50b9e 0x161471c408d811a) (w 0x12431e829b147e 0x26bc12481350c6e 0x195417683bd181a 0x3722046c08d0b92)) (q (w 0x22fc0de80610276 0xcec0e7886d0286 0xd8475582eb067a 0x7fc48d8a650456) (w 0x1a7c30f87e7077a 0x186431808d0462 0x1843f3812b02fd 0xe46f24061811a))))) (q (q (q (q (w 0x1b4456e8060811b 0x14f44f740618462 0xef42c3890c8277 0x177c19c82c88287) (w 0x1fc3f58e5700c2 0xd9c09d417f80c2 0x1fc0bf87eb0902 0x8d442e417f80c2)) (q (w 0x1fc0bf8c928457 0x1f43f3407f80c2 0x1b440308add00fb 0x156406a406180fe) (w 0x35618688be80ff 0x1f9a0bfc01d1315 0x97a036cadd00da 0x205446285a500ba))) (q (q (w 0xef448d81ff10da 0x1a7c431806d0672 0x1f9c03087690da6 0x7e41a3405d80fa) (w 0x17656e805c80db 0x1822036c0fd00d9 0xb04476407d8e4a 0xf1c27f4235849a)) (q (w 0x372a12fc3df07c6 0xb0c68b429b86c6 0xf8c1a18347078e 0x1b4402e42c987be) (w 0x16ec39b42318462 0x1bcc127826d181a 0x27bc35686830d22 0x6fc72c853d045e)))) (q (q (q (w 0x1f343ef86cf0902 0x195472087eb0fca 0x10fc030801d0672 0x1abc11782a6837f) (w 0x89a127c36903e6 0x2e045548735086e 0x29ec07842278582 0x9b632a843e81e3)) (q (w 0x1704010806d0f05 0x7fc0e786e50e96 0xb9416082c312ea 0x50c6da83bd181a) (w 0x177c1b3826d04a6 0x2b340df84810462 0x743f5843f00c2 0xc0202ec05d0da2))) (q (q (w 0x7c4153406189ca 0x50e01687e680db 0x50c02e80710fa5 0x50e75a891a80e3) (w 0x6fe083821306b5 0x62e1e283c30315 0xf140c5807b02c1 0x3c3420d819d03e2)) (q (w 0x393418841618902 0x864083803b06b2 0x1740b5819d000e 0x1c656e80708317) (w 0x2c82118c48d0961 0x31bc6dc800905aa 0x3934003831100e2 0x1743e9803b020e))))))) (q (q (q (q (q (q (w 0xb5634c8b8084db 0x29945bb83bd165a 0x49c136823085cb 0x1fac038805d0fa6) (w 0x2ea40fa426d803a 0x1c42538741169e 0x237c5128c1e85d7 0x41c726826d05d6)) (q (w 0x1fac03881270076 0x9b602e801d0fa6 0x1cc06780c50305 0x1be414581c908ae) (w 0x6446f2833306f2 0x123419783a904fe 0x743e9872f0fd6 0xb92039c07100ba))) (q (q (w 0x1f543f580731b02 0x7413687df0f9a 0x1f5402e806680e7 0x554129801d0fbe) (w 0x9b43ea8073025e 0x1c402e801d0fa6 0x19e00e87d50286 0x1f5403381c10285)) (q (w 0x2aac0d84067803a 0x7d40df84671586 0x49c2dc8b4f0a6e 0x1fac02e87d3091a) (w 0x1ce3b384ad003a 0x1f540a1801d00ce 0x150c10e40c5803a 0xdbc1b983b90a8e)))) (q (q (q (w 0x1f540f48766819f 0x31603380c5003a 0xccc0eb8825082d 0x120c17c8e251926) (w 0x42c11c83ed086a 0x1743e9821500e2 0x1fac05ac4ad016a 0x31400e80670ece)) (q (w 0x3ad448d87d4818b 0xf82062c01d018a 0x16e41f1826b019e 0x12b43ef87cd0fd6) (w 0x31416280830faa 0x19e00e80670ece 0x1cc041c231024d 0x1c43f5805d0fa6))) (q (q (w 0xeec1ef8eb5003a 0xea2039c01d0faa 0x316038832f0972 0x1fac06280b50ecd) (w 0x1f541dd805d0fa6 0x7403387ab00e6 0x1cc40b8ca480e7 0x1ce00e80670f56)) (q (w 0x16dc2da84a902c9 0xb043728d810b2e 0xf7c1f0836f06e6 0xeec3ef87cd0fd6) (w 0x19c3d5801d0faa 0x326a033c01d00e6 0x1f4c3f580710106 0x1ce033805d003a))))) (q (q (q (q (w 0x326c038819102a9 0x743e98e7d00e6 0x1ce033800d00ba 0x30241ec80550739) (w 0xc12880890552 0x28ac05d80ff0dda 0x64240805d1ada 0x1f4c3f581270a7a)) (q (w 0x12043e687d500ba 0x743f1807300ce 0x2d60338e7d022e 0x1fac29e817f0d59) (w 0x1b461240c5803a 0x3456685cb04a6 0xe4c2dd809c80db 0x1bd431e8279050e))) (q (q (w 0x2cb41b286cb190a 0x62c036861f02fe 0xd7c1ed836f06e6 0x1f343ea87eb018a) (w 0x326c0db84810fbe 0xf5c09d406d803a 0x743f5848100da 0xb04161890680db)) (q (w 0x25d41ee8319017a 0x8a4153409d9b4e 0xee41db83d91b3a 0x94c35686af013a) (w 0x1c1405e8384813b 0x369c4ba8089011e 0xf5c1b989011b36 0x4bc129809d07b6)))) (q (q (q (w 0x1fac02e853d00da 0x12043ef87cd0faa 0x1cc033801d0bbe 0x760338e7d016a) (w 0x72033c2bb0651 0x2d3a00ec0710da2 0x23243bf806d895a 0x1a2401687d880e3)) (q (w 0x7600e805d107e 0x172423e402d871e 0x37ec13f405d803a 0x10c423a8031076a) (w 0x746d78a45030a 0xafc4aa80288063 0x2914018839102ae 0x11d2018c01d00ba))) (q (q (w 0x326c0ab8185012a 0x1746d78031036e 0xc3c61a4031803a 0x745c183b305a2) (w 0x1ce17b801c80bb 0x7204ec2fd0039 0xf3400e40b585fe 0x33e132801c818b)) (q (w 0x7207fc26f0039 0x20c400e4117948a 0x50e0ad801c825f 0x720aac1590039) (w 0xe9c00e415782ae 0x56e1d1801c82b3 0x720a9c1530039 0xeac00e414f829e)))))) (q (q (q (q (q (w 0x5fe1d7801c82cb 0x720c1c3b10039 0xecc00e418b875a 0x6fe016825a8323) (w 0xbc20ebc02d05e9 0xb412b41e9805a 0x8a6182801c843b 0x7206ec0dd0039)) (q (w 0xc2400e423184d2 0x946181801c8473 0x72129c3a10039 0xf3c00e425784c6) (w 0x98e1d2801c84b7 0x72132c02d124d 0x80400e42699106 0x9b6165801c8403))) (q (q (w 0x72137c9a90039 0x2fac00e42798f62 0xa2e531801c850f 0x72153c9290039) (w 0x2c3400e42cb85a2 0xb96179801c85a3 0x72175c31d0039 0xb449242ed9306)) (q (w 0xbce18f801c85e3 0x72072c0e50039 0x260400e42f598fe 0xbe6615801c85ef) (w 0x7217ec98d0039 0x177400e42ff8bb6 0xc0e67c801c8603 0x72182c9e50039)))) (q (q (q (w 0x27b400e430991e2 0xc46503801c861b 0x7218cca2f0039 0x36bc00e431d948e) (w 0xcce528801c863f 0x7219dca5d0039 0x29dc00e433d86da 0xd6e1ba801c86b3)) (q (w 0x721b2c4930039 0x2a2c00e436d94fe 0xdd61c8801c86df 0x1b621c7c64b0039) (w 0x381400e4391805a 0xe7672e801c8727 0x721d0cecf0039 0xe6c00e4395872a))) (q (q (w 0xe8e4dd801c8737 0x721d2ca050039 0x71c00e43a787ee 0xea61fd801c838f) (w 0x72108c2110039 0x52400e43ab95e2 0xeb6200801c8293 0x721d7ccf50039)) (q (w 0x277400e43b19d42 0xede52c801c8767 0x721dcc4310039 0x201c00e43bb94d2) (w 0xf0e587801c877b 0x721e2c4330039 0x1c2400e401b8036 0xf3e58e801c879b))))) (q (q (q (q (w 0x7208ec11d0039 0x333c00e43d994e6 0xfde423801c87db 0x721fdc5110039) (w 0x111c00e420d841a 0x116022801c8803 0x72218c4550039 0x185c00e44338dfa)) (q (w 0x10fe59d801c886b 0x1b7a223c8330039 0x26400e4455805a 0x115e6e6801c8133) (w 0x72233cc770039 0x2d2c00e44839692 0x286050801c8927 0x72254cb510039))) (q (q (w 0x5b400e423b8476 0x12f6529801c82db 0x72261cb5d0039 0x90c00e44c9962e) (w 0x11d623a801c8487 0x1eda265cb390039 0x11f400e44d1805a 0x1356448801c88fb)) (q (w 0x72242c4850039 0xa7400e44d99d4a 0x386070801c853b 0x7209bc1370039) (w 0x8fc00e404f809e 0x35e06b801c847f 0x72163c2c70039 0x108c00e44dd9706)))) (q (q (q (w 0x137e4ec801c8847 0x72088c1110039 0x127c00e42cf859e 0x1286250801c893f) (w 0x72257c4af0039 0x89400e44ed9166 0x27e04f801c844b 0x7227bcebd0039)) (q (w 0xc2c00e418d831a 0x5be0b7801c8617 0x72243c4870039 0xb41334185830a) (w 0x5ee0bd801c84cf 0x72071c0e30039 0x44c00e416982d2 0xbe017801c8227))) (q (q (w 0x7227cc02d0c91 0xb4034401d907a 0x51e016814680d3 0x4fa27dc02d1a31) (w 0xb4164413f805a 0xb2601888c4805b 0xbbc2db83910069 0x55c1d782730b0a)) (q (w 0x114c0de856702ce 0x1bca01ac62d08ba 0x27dc5bc81ad06c6 0xd43e38e850a4e) (w 0x22fc06a8bcf0c82 0x1f9c42688151162 0x2b7412480310592 0x2ec6288670806b)))))))) (q (q (q (q (q (q (w 0x1f1a0b3c0f30172 0x55c40a88b100ee 0xc401a805d026a 0x5645e4403595ba) (w 0xac423041ad8c86 0x12fc73f852284e7 0x3ec5208135186a 0x6b40fa884d0fce)) (q (w 0xd401887690462 0x241433187568063 0x52a164c4e10ffa 0x22dc48b414b80f6) (w 0x274427082c90d3a 0xd401742c9920a 0xebe52087e6806b 0x3ec599814b0691))) (q (q (w 0x11861da8dfa8297 0x11843f3814b1099 0x52e0bf819105c6 0x1fc442280770f65) (w 0x4d40ab83af08c3 0xc401a81f50296 0x30d407d845a8063 0xc201ac0a10836)) (q (w 0x1ec0cf403195ba 0xc600d80308297 0x67e1bf82070089 0x14f43f587cf1185) (w 0x81e0fa8e99126a 0x108c5558e2f018d 0x31437c829706a2 0x30d42718139076a)))) (q (q (q (w 0xb3c0c58231022e 0x3144673866a818f 0x5342698a42875f 0x230c464822d179e) (w 0xa471788b90fd6 0xed412480090626 0x7941e9414d822e 0x4e406383af029a)) (q (w 0x12fc76a820709c6 0xc4167818b186a 0x65a063c1170462 0xf8c6b88e411b7a) (w 0x14ca0a6c2bf065e 0x288c29b8aab011a 0x1f7c03b408d9d86 0x2340fa8a410f9a))) (q (q (w 0xc4230814d0052 0x55c11881550272 0x81a046c0c7026a 0x190c34080c7897e) (w 0x23608b8769011a 0x1a1409ccc8b1185 0x30d425f866f0ce2 0x5641718231022e)) (q (w 0x6b40634207811a 0x2340ac8207186a 0x23608b82310ed2 0x5940c8865b0801) (w 0x2c20d6c5c9079a 0x2c61e9818102fa 0x2c43a0859f0909 0x4c137827f046e))))) (q (q (q (q (w 0x137471280d308be 0x2c60c283b9088e 0x6b4058865b06e9 0xc416785c9079a) (w 0x37ec20040d3811a 0x5f60b28191076a 0xbec104831f08e9 0x8e422f85d704fe)) (q (w 0xb3c069817d016a 0x1182069c08d0062 0x4d40ab8375029a 0x34c046803100ba) (w 0x18c063828a81a7 0x1c9c10481dd0732 0x8e422f85d704fe 0x234069817d016a))) (q (q (w 0x11d2046c031059e 0xd3404a83bb0162 0x6dc64d81570782 0xc416781171cfa) (w 0x1a146cf8c348163 0xf0401a40c78b7a 0x6dc64d8f0d02ae 0x12040b580b11cfa)) (q (w 0xc201ac031011a 0x1eaa01ac0350da2 0x29043e687df00ee 0x172404f408d88c2) (w 0x45c1dd83b30862 0x4dc1098352813f 0x5941e982f903c2 0x5541ba80b305fe)))) (q (q (q (w 0xe5c1de809f0286 0x1b5c211409f822e 0x84c1928de505c6 0x12fc36889130222) (w 0x2c604f8231186a 0xe6c1da84b90bd5 0x30d40588ae5000e 0x9fa058c09f0462)) (q (w 0x1b4405882c7091a 0x8a419989b48163 0x15040c540d38da2 0xafc059829705fe) (w 0x27c3b480d30162 0x3c341e080c68163 0x2b3473e81b71936 0x1b4406980b102f2))) (q (q (w 0xd4018809f0ed2 0x84c761835c813f 0x55417d81590222 0x1d7a058c035013e) (w 0x2cbc26a40c7824e 0x592069ce831be6 0xbfc6fd80d3076a 0x2c4059832f052e)) (q (w 0x31c1098157036e 0x1b4404f814302aa 0x2ec2018c0350062 0x1dd46f28039178a) (w 0xb7c4214035800e 0x268c17540399092 0x2c66b887d2813f 0x2132069c4c71145)))))) (q (q (q (q (q (w 0xbaa0a6c19901f6 0x71a0bec09f0596 0x13e209bcccb026e 0x51406a88c5037a) (w 0x172423e8f230282 0x2ccc24c856c8283 0x162c0a081f5098e 0x1f9c42688a314be)) (q (w 0x606018802f0283 0x6040c2c17b03e9 0x130450a4181909a 0x23140de89670b16) (w 0x14ec09288151162 0x3ec599812d009a 0x213401781f51482 0xc40a087e70302))) (q (q (w 0x13425781af009b 0x4962e4817c809b 0x229c096c3670475 0x5f61df82ea8283) (w 0x4b411f81351e45 0x522096c1850282 0x210c50e81a70d4a 0x187c096884510a2)) (q (w 0x39040d4412d822e 0xc409687d30fd6 0x11d2096c04d0da2 0xd341758095038e) (w 0x4b40db8c9b043e 0x1340188117024a 0xc3c2c5851a824b 0xafc1d483650316)))) (q (q (q (w 0x38bc1da83ed1ae2 0x5061e58028825b 0x16f40dd8b3114f5 0x226c44f88a11c5e) (w 0x60642188a71006 0x50401a812d0221 0x37dc0a481f50462 0xd9c6b88e2f057e)) (q (w 0xf9c26684f8825b 0x232409c8a15037a 0x4b60c0812d1bb6 0x37ac13e870d0439) (w 0x339c01c83e70376 0x4b4422884b10a2 0x2cc427840398302 0x1f8c3f5895b0376))) (q (q (w 0xe43e987cd0fbe 0x242201cc1250062 0x1c6c07981f703ae 0x2ddc4fb806914f6) (w 0x227c1b38e2f0376 0x1a645388031136 0x4d455583510759 0x7d42618f2315b2)) (q (w 0x8c450e85370a7a 0x38bc0a482bf076a 0x4b63b483671ae2 0x13cc25582770a19) (w 0xf9c4b38b6f142a 0x232450e8a5f037a 0x4b445c881d1bb6 0x14f45b9406980d2))))) (q (q (q (w 0x360450e87bb13e2 0x2144421845912ce 0x1a603488451096 0x36c46d089671825) (w 0x321455683ff0b6a 0x1a43ef87eb0fba 0x1b4409280310072 0x16c451d4039809a)) (q (w 0x326c40d80a10836 0x5ac5668f0d158e 0xc409280390902 0xc42e4817c8073) (w 0x243c404815c809b 0x3441ab8319065a 0x1b4c1cf8ad91996 0xecc184816f1c7e))) (q (q (w 0xc408b804d0452 0x1c4449404d8072 0x1ddc036888a80d3 0x1c629e81b480db) (w 0x15142b584c51429 0x36043dd83fd0aba 0x11642a8896707ce 0x1a6446806900da)) (w 0xc9401a829705fd 0x97201ac0e1000a 0x6401a80691912 0x1ac1270106)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,1761313),(7,98967590600843),(9,98967590600851),(11,107212048482320),(13,16107626542),(14,103366442541170),(15,517972787932028935),(16,58830448975883),(20,1277980),(22,2312442299751138332531257260654624),(23,16107888754),(24,126458535624750),(26,41210956509472331776380641383931035680),(28,126456857804846),(30,9150643533480057020530),(31,65289926773522866186215450),(32,481941791085092878),(33,8080218887670598983702),(34,136901547188390),(36,1080993118353334442),(38,1117021915640774702),(39,1058472915756965934),(44,144296839210555926353276825869512100429838),(45,1058472920454709362),(46,70730240941108692509417518),(48,1121514516863148146),(50,247614909666638241569009909766),(51,224307083214873),(53,121510666362994),(56,299616249814134637253399674911),(57,12282405043),(59,450378656582443034),(62,297137347420929252496962289698),(63,1121516718168154259),(65,8892366572057344811054),(70,819740899927130138),(73,79724190720046),(74,79724190687278),(76,10403012701),(77,19109741775211646592756805408236093450),(78,12148170899),(79,1058470171877007406),(80,79717680291870),(82,391843407506751519),(83,9150539927594923614322),(84,119857237147736),(85,9150666050926557913120),(86,2028466281170160629202035841130502),(87,16107921555),(88,819721655856398366),(89,132503030833198),(90,12148170866),(98,12685058205),(99,9150620989089345781894),(102,2332724719933850191298341745451034),(103,15772000427),(105,1080983765054578771),(106,1080992568865349731),(107,8523418179786486661166),(108,69823546729544850326700182),(110,11611234350),(113,1058445979601313907),(114,95118091730990),(116,69823546725035202713952406),(117,74962071826272477618126962),(120,31738066351074601834184738),(127,15771984011),(128,247614304797710912349823680522),(130,3689565013364695097358),(135,102158474949975365736874002),(136,873792345753042990),(137,131957167767691),(139,15771983918),(140,1085494515131858990),(141,69521278376587312035520538),(142,129203958825006),(143,94018043199622),(145,1121523314097201198),(149,8080187344882027986975),(151,873796743262683250),(153,61964384938171274156474513),(155,71032767706038869202911278),(156,9150639029324633497699),(157,66528171712568),(159,34458186136019935823126550),(161,14698111115),(163,262474420197709230964178378775),(165,131950992162842),(166,8855256858343669751822),(167,10537361555),(168,9150666051479267237934),(169,10537361547),(170,14698111123),(171,14698127515),(172,12013887643),(173,12685041819),(176,69519396493460717311483937),(177,8634062599486725767282),(178,12617924778),(179,70730646769448069294645267),(180,8670951592280854519854),(181,12214255649),(182,8633923003842873409583),(183,100616723734642),(184,1035948325248606362),(186,66196621597631243743182962),(187,4888642612495138298544929037795442),(188,16643981345),(189,8670361558050727526431),(191,12617859226),(193,103366039781530),(197,12617924762),(198,8375578500523533156398),(199,75264635128894884081279129),(200,11946770586),(207,136901479964718),(208,1116978477548183583),(209,5756041752418271371295),(210,8892371076209278074926),(211,4464634541675314372640),(213,10201727009),(216,833264898251276334),(217,9150621008333282427014),(219,1277985),(220,544998783407841367),(221,224308493058080),(222,30238717501447),(223,1342130966025822218),(225,819681523614875679),(227,124805107114118),(228,64986515114352048893673518),(229,3154403342),(232,8892294513909993750560),(233,873790146729820294),(234,72846340961464289342849070),(235,1378164161628233746),(236,124804368777350),(237,14905419600110310195234),(239,873793445264703622),(240,873797843311214726),(243,299615947840974684677510348832),(244,1378131176279400466),(245,9187523502030688821363),(246,9150639022727563731031),(247,810742502202130478),(250,1753174),(255,827452),(256,129207382007947),(257,264949393471234821048244518918),(258,10847144912192706764806),(261,127004935774254),(262,136901479964807),(264,103366375071858),(265,100616522227758),(266,127005875298350),(267,127004801294382),(269,1751926095852224527),(271,1085460978416574510),(273,4206308057152865484832),(274,1080993118688264238),(275,1271285411860037723296039754953783800630730786),(276,12282388594),(277,101716906573991),(280,11476754478),(282,481941788668846125),(284,12013690994),(286,9187564043223227007144),(287,1117021910539894830),(288,15089887040847741313058),(289,1049439330035351702),(290,1121514516997644435),(291,1121496924475826326),(293,1925315),(295,4464508412844644319273),(296,12282388627),(297,12685041835),(299,11611234443),(300,1035946124077326450),(301,12684992669),(302,8486484176280622923806),(303,19940509272580542821514415495455195168),(304,69823362068422387259301934),(305,12684976283),(306,86322065752154),(307,34457595844717575797997599),(308,100616455241842),(309,5167644686),(310,8375614537016328380462),(312,8523220014803664846982),(313,92918464438318),(314,986406528108871734),(316,93468824330354),(317,1044962120431624238),(319,96768433111086),(320,2454419164255842100553733996929030),(321,299616854572264415588386160680),(322,1044962121572868231),(323,1080993118353178778),(324,1053939631060500527),(325,120410617757835),(326,2039838),(327,1058470170803470504),(329,16107880600),(330,1085462629361762350),(331,132503030800430),(333,19940509272580542858443936838342459426),(334,1017933376915955826),(335,8080642278820318175279),(339,136904365744242),(343,94019452526638),(344,97318121644078),(345,97318390079534),(346,1035946122064060530),(347,103915459821614),(348,544999333499256905),(349,630816),(350,1085494517078237230),(355,9150620981943056924718),(356,614088989984910800002317992050),(357,819739803905843246),(358,7157994304219489812526),(360,100616455241875),(361,8523413684433464639535),(362,30226576909051203105972258),(363,2039841),(364,5963280979563838061115823297224710),(365,75263602079690012673384598),(366,1040428282355720238),(367,517972787932651562),(370,873801693615439918),(372,824258247879999602),(374,134153036259442),(376,168229104672791),(377,129203757498414),(378,120960977617053),(379,12416622746),(381,7158129427602614665262),(382,1117016964818460786),(383,100617327837352),(384,824252201572737178),(385,129207314825355),(386,134155586691186),(387,72846304000435343800205447),(389,136901479989383),(390,101167352037490),(391,950359589014364275),(392,9150639004040094359666),(394,101716235460654),(397,30224916589484681816432654),(398,136903292002418),(399,129208053096587),(400,50033617788947),(401,3221594144),(402,968374537145081902),(403,131956093304966),(404,1837523628649087001),(405,616563963000163936112596926579),(407,132503030603822),(408,972895731307823218),(413,1058449278807416946),(414,103365704048686),(421,116561924391106),(422,1085460978416599086),(423,1044962122311065646),(426,977399330331181209),(428,124257230577778),(429,1022418831782789166),(434,12147990675),(437,8486331036855090610223),(438,1058466321237434482),(439,124259511984242),(440,25841274978329),(442,8080547699380926505006),(443,614054529363309102598229131288),(449,247603725700723652258024210438),(450,1823976541990764550),(451,1116996623853338792),(452,136351858475160),(453,14563377184),(454,1085494518957285422),(455,129206375235757),(456,27202085446041802861789190),(457,1085496714423672977),(458,1117016964683849842),(459,1085468126920122414),(460,8080642274971020574766),(462,103915124400158),(463,1085496713215565870),(464,118209849516179),(465,120960977576075),(466,10402971681),(467,7158183463649907982382),(468,7158129420455788986414),(469,7158183477945102811250),(470,846769099258085422),(471,74962034928261482473472054),(472,129207784521867),(473,100616723710066),(475,846776797584769139),(476,129205233991726),(477,129204562903086),(478,986388935117963421),(481,75262790422948019398819954),(482,851277097871843374),(487,103366375194738),(488,70730204047590304023756831),(492,128657558495279),(498,30225248617370508375359513),(499,50029926801419),(500,15089589791725851959306),(501,579421831557859770561139564570),(507,824252201572737163),(509,1121523313090568306),(510,1841990940500246534),(511,1053892896446726170),(513,1080992568059674638),(516,455612715097517039801888538758),(518,131956025786400),(519,1121523315976249390),(520,1121515618656944322),(522,517972787127312415),(523,1040455773166034990),(526,1040428280677720110),(528,8523368657782637125678),(529,136349039394862),(531,8633846428353745231919),(532,1044962121572474926),(534,117661167575174),(535,1035946124077326383),(536,8892154900677513232430),(537,6752278526787587194994),(538,100615649935474),(540,20106683054458123760474751245190709280),(543,846777345394131058),(544,1085494515199189038),(545,121510599205058),(546,75264487744112170787610739),(547,819748601005752435),(548,3209981193745552646175),(549,127007620407462),(550,1040432681274720302),(551,1098996516981465202),(552,435807185773817442327222927495),(554,282280554021248159845097685010),(555,132506923581613),(559,1085466478256726062),(562,1040455770146414638),(563,100617461899414),(565,1085458779393343534),(566,119860459298954),(567,72846488539933664598114335),(568,128657491845258),(569,16711286865),(571,20106601902535277141803227785355059223),(572,6751724529600480600078),(573,8523220006007638736942),(574,131957167767598),(576,704545),(577,100614911615090),(579,71031550067823011547111570),(580,1085494518957006894),(581,1085496714423746606),(583,571994192503022838055887429655),(584,1040455773166428295),(585,109413688991858),(587,74962256293718159294316590),(591,71032915279986510674346030),(592,7158183462000640540718),(593,1382623778508455942),(596,1040440377856041074),(599,3087278110),(600,1085458779393286190),(601,963833548350644250),(602,3758481453),(603,7718346802),(605,16107839632),(606,136353804738674),(609,124259243548786),(612,963880284776226930),(613,1058466321237368946),(615,12470404365078758055954),(616,16322417255883433553510406),(619,118211795902578),(620,136904835522726),(621,120410819158130),(622,12148097178),(623,101167351783538),(624,120410953375858),(626,118211661160562),(627,120410684416114),(628,981902380739747986),(629,1040455772025577518),(630,136901480063111),(631,66528171491357),(635,873798945037435014),(637,282280554353289553171869614098),(641,7859263338288086687922),(643,41377170848745710396202961812895268896),(645,9150562451642387767445),(647,1058472920454586482),(659,131951864709152),(671,684626314170916880),(672,12683968544),(676,1837523629521862681),(679,297135835857889432578000748568),(680,15704219683),(688,579400069269878812539597021210),(689,995415927595483293),(704,1121515617918664857),(710,1080983763242188829),(735,194620672491619),(738,129208120270962),(740,15436898419),(741,15705333875),(747,98968060395688),(748,8523382168583801094294),(757,116010826260627),(759,4464625533376749035558),(760,1080911743016099872),(763,873778601320824847),(765,1080990366620311591),(771,1621353597059530792),(773,136905372786883),(781,1117020816129196200),(793,14942272545964605792262),(801,1017933926738837618),(802,517963990765379610),(806,255045873156951779398740230154),(808,131957302050988),(825,134705409843314),(826,134705409581170),(828,124808731189362),(830,134155586650226),(831,134154512908402),(832,124258908258418),(842,1121520566459342962),(843,136905640812658),(844,222657816272968),(846,136355885252788),(849,13087424545),(858,3691380761),(859,517972787932479526),(864,14942074387581001416719),(874,14351814606019314769930),(875,66528171671602),(878,14315123789751604543522),(882,15089887040847405711394),(884,6715263409007521685530),(885,986406526230118514),(887,10470162465),(890,32947139636544433371283490),(892,98967590625448),(893,3187043),(895,3186983),(899,3186987),(906,3186995),(911,7195049891709810106382),(913,1080992568060043351),(915,96768432914478),(919,8892371075658583056529),(922,3318099),(924,3187027),(930,71636935454451646166384754),(938,117659959230487),(940,131951194357894),(942,8043748798918967836787),(943,1116972981198831736),(944,1053922586415644778),(948,15705358563),(949,1085496717511073962),(960,91268994965550),(966,224307083673632),(972,517944196267687955),(973,8043600154838469697559),(975,1121498023584948377),(982,66526292213789),(983,121504155983932),(992,12684034080),(994,127008760848519),(1000,136353804386393),(1017,819735405792378934),(1023,124255217016946),(1031,58829979246609),(1033,66528171802674),(1036,1062978720179241074),(1041,136355885252797),(1043,13086613519),(1044,8338910223695174844530),(1045,85215305531423),(1046,118211594469399),(1050,972895730502393991),(1052,93469629595694),(1070,98967590600871),(1074,1117016966630621298),(1083,247603725516224686323537100806),(1094,119861129666661),(1117,247724370401951767),(1120,124259109585010),(1142,463901001410535466),(1148,1040450275608043655),(1156,66524144877606),(1159,136355885252793),(1174,118210990121095),(1178,1117010367546597430),(1183,7932924192900087103622),(1188,1058472920119394418),(1190,121508719665298),(1197,1053905541636317214),(1204,118211795427475),(1207,134705007009907),(1212,6494024117452704669832),(1221,136347294523422),(1225,1117021357562339383),(1227,986400482137440410),(1228,136349642858551),(1232,463924642386993199),(1233,129207784136843),(1242,1117016964482875506),(1243,7416487435123968778406),(1246,8671014676764995158130),(1250,118211594494102),(1251,120410617782426),(1252,131953543487632),(1255,1080990919330308294),(1263,119311374540934),(1264,79171011477534),(1269,124807925784691),(1271,66528171720760),(1273,2028471242300489109506482273075206),(1275,3758358557),(1279,58829979246621),(1281,9187464955233519591538),(1290,58830046847058),(1291,1085494518957400233),(1293,66526628208720),(1294,6107627552),(1296,118761685926023),(1297,5905842205),(1298,100616656593031),(1301,56630755123282),(1312,391843406298734618),(1319,1044962122311319752),(1322,1058466873409683661),(1327,6107562016),(1335,544998780521848870),(1341,1842027227269890082),(1350,8855495607955443761286),(1354,8080646800015419990151),(1355,7785373725),(1359,1080983763511033882),(1365,118761685377159),(1369,1085496717980950733),(1372,118211594018951),(1374,544986136473501727),(1377,968374537346556018),(1379,14630469665),(1381,66528171884636),(1382,15704342561),(1386,119857237147681),(1387,1085494518957351078),(1388,9150458839161258426482),(1389,1085494518957662409),(1390,1966113),(1391,1121523315976626377),(1394,70730241085215083955568755),(1413,1121511768352768114),(1423,1058473471284396146),(1426,8634058074442594238490),(1428,986406525491798130),(1429,63228495716405),(1430,66528171753532),(1432,544992186337779753),(1433,391843406298734606),(1443,70730241089731879131857010),(1447,66526292607008),(1449,463901001343385614),(1453,995413728706117746),(1457,824244503044833341),(1467,8120606752),(1468,6174449696),(1469,14315123789751940145186),(1472,14905419600110645796898),(1476,16711598134),(1477,7932775542222855282762),(1486,58830449500202),(1492,968391028141899890),(1493,463901001343385631),(1499,103915862761628),(1501,873796744135131270),(1507,58829979230234),(1508,8634062633022300176498),(1511,517973337956999210),(1515,131957301944492),(1516,1117012560395837527),(1527,127008760782983),(1534,129207784546474),(1536,25840670990358),(1537,396364601467789343),(1539,1085496717980573866),(1540,56630687907854),(1541,1080990360245190670),(1547,85221816000646),(1550,1121523313090437255),(1551,98967590600734),(1554,1040455773099180166),(1560,127008760971335),(1562,1053962723422060682),(1564,1121496924475957398),(1570,58829979648070),(1575,14631010397),(1576,8634112154473641828406),(1580,517964540790104090),(1602,14630494238),(1603,66526561099856),(1607,130307833036989),(1609,129208119345182),(1613,1179681),(1623,517972787999858726),(1634,1116991675178483832),(1635,8634098664021563957402),(1637,981870491076845706),(1640,968375087236792473),(1645,124806650757288),(1651,1116992770998689846),(1671,25840670990362),(1679,59380809293866),(1698,1035926881885814886),(1701,9150620988537844391975),(1703,40686628233247),(1705,391843957598109727),(1716,5368971293),(1720,66524144861216),(1728,8120770592),(1729,1062978718434410635),(1732,544965794837422121),(1748,213862125977699),(1764,15053083652733704405030),(1769,100063678767134),(1773,136354072559709),(1777,31738066224962816346284066),(1781,7785373756),(1786,16107307089),(1787,391843957598060575),(1789,11878760480),(1791,17594266599441),(1793,100059182391311),(1797,463901001410535438),(1802,119856431865872),(1803,1837534625711849512),(1804,1080983759416959003),(1805,1080983767805583387),(1813,8121000024),(1815,66524480462880),(1816,1116992767172804638),(1817,8043744286519219970071),(1823,119857237680263),(1824,136351656124446),(1833,136355549462585),(1834,136355885293748),(1841,539769061058762446553242501160),(1844,66526561099808),(1848,4243233079294842822703),(1849,66528238821432),(1854,1245217),(1856,136349911810141),(1859,16106512399),(1863,66498484090639526938230929),(1889,96767157788718),(1896,391843407305375775),(1912,1085496716369961130),(1926,15435874337),(1937,968323949811458074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576438 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a60a9814f03c1 0xb1c14a8cc50426 0x9243e583971072 0x229c46482df13fe) (w 0x1b63f584231186 0x1b40418c9b0069 0x13401c80310da6 0x31c4118210806b)) (q (w 0xc14460832504b2 0x1da401a8229053a 0xc601c8031009a 0xabc37c837b0089) (w 0xe201ac19f01ba 0xc601886d10036 0xef4062825b0df1 0x20e411981ee8073))) (q (q (w 0x13626e80e50e4e 0x7d2036c8230cf9 0x2c43f54083829a 0x1b6129806c818f) (w 0x9e013802b05e5 0x1fac6e989f70f55 0x3860ab81b68057 0x336c09482b10355)) (q (w 0x3140b9825b06b6 0x9cc37c40e5833a 0xb82092c0dd0222 0x1e02093c3c504b6) (w 0x442096c3e100f6 0xff40dd414182a2 0x96c062885c8293 0x5ce15882dc82bb)))) (q (q (q (w 0x5f642884ef0f65 0x2b92054cbd90151 0x8c40188111082e 0x148a0c0c1170b96) (w 0x3ec6b481990936 0xa471781858fd6 0x1be406283b502fa 0x37408b85cb071a)) (q (w 0x12fc0c084e303ea 0x8c43698031186a 0x4f403b41a9822e 0x1de45c881d114e) (w 0x6ae0148c4f165a 0xed471881a9018a 0x172c1c686f90316 0x37401886d3022e))) (q (q (w 0x210c4ff87b28353 0x4420d6c7d31096 0x1be404e81b58912 0xc436985cb071a) (w 0x6a608b81a901ba 0x1be20eec415158d 0x10741c6811106ca 0x6a40db8c9b065e)) (q (w 0xc408b80dd0b96 0x38bc0be41a98da6 0xed42eb80e3036e 0x8fc1dd83b909ba) (w 0x6a401886d30882 0xed46fd83c482fb 0x1eac2c986cc83ef 0x642103c7dd1316))))) (q (q (q (q (w 0x6ac10342098352 0x13741da85d704b6 0x6a402e844102fe 0x1b4c0be82090062) (w 0x28402e81dc8357 0x6ac2408acd1936 0x288a0bec1a902fa 0x6340148e2f126a)) (q (w 0xaf20d4c18b076a 0x21420d5c1190066 0x6340d48029030a 0x7d4088806d0356) (w 0x2f240b184bf09b6 0x8c43698031186a 0x1b60be818b022e 0x197403c84950695))) (q (q (w 0x10a4258860d0cae 0x139426b8111042e 0xc406283350cfe 0x75203cc23101ba) (w 0x323c1c486610146 0x19fc411840b12d2 0x6ac04b811109ca 0x1be408c860f052e)) (q (w 0x1b4c018806b00f2 0x11c40be818b01ba 0x1da03cc1170462 0x38c401481ad1c5e) (w 0x112c647866080ef 0xaf40d5842d080a 0x1be4105860f052e 0x1b403c8077018a)))) (q (q (q (w 0x1b4c018818b076a 0xeb2036c0dd022e 0xc4129812f0356 0x2e7456340778462) (w 0x4944da81630b76 0x6dc5668c9b018a 0x8c403b818b00da 0x1b4c0be8249022e)) (q (w 0x1d543e8851e80db 0x45425f894d0812 0xe642c1857f03ea 0x27fc4214077870e) (w 0x1dc7188e2f1096 0x85c097821f00c6 0x9fc40c81b70052 0x117c211829904b6))) (q (q (w 0x64402683b50bae 0x110413c817f09ba 0xc4369817d00da 0x1de32287dc80db) (w 0x172c01881550281 0x28e08b806d00f3 0xa429885370b19 0x444064814f01a2)) (q (w 0x172c0368031082e 0x2c9208cc0a3022e 0x28c08c81f507d6 0x28e08b806d026a) (w 0x125a03cc11700f1 0x1ec1b38d5303e2 0x2c940f680fb0336 0x28c240816b00f2)))))) (q (q (q (q (q (w 0x172c03681350062 0x5540da4079822e 0x1e408b85cb00da 0x19143d940a38062) (w 0x7d40ca80fb091e 0x313c1c585308233 0x444064814f01a2 0x172c0368031082e)) (q (w 0x39ca092c0a3022e 0x7b434283eb1c82 0x4d4051812503ea 0x442051c11700da) (w 0x326c0a7832f083a 0xc403c80a3036e 0x2a5c421407980da 0x10a432f826c8147))) (q (q (w 0x7d2092c4891652 0x4440928141811a 0x1b409a815702aa 0x49601880790da6) (w 0x19cc19b835f0d5d 0x14dc28584231572 0x183432f842104da 0x6ac21486f90c02)) (q (w 0x98c06e83a70912 0x1e4369806d02b2 0xd9c35641638062 0x10242358423035a) (w 0x17d4487856503ca 0x1a0c28485371caa 0xbb44e285310a6a 0x332c3ff80d10186)))) (q (q (q (w 0x8c40b18e3f02be 0x1b4c08b806d04c6 0x30e092803100f2 0x12c43748c8513c1) (w 0x98c09a83a7042e 0xc403c86d300da 0x23406181f5024a 0x1b409a80c303ea)) (q (w 0xf741e381d68187 0xc4c98717068a 0x228c1908551173a 0x9b42dd82bf010e) (w 0x53c1d388290032 0x1ec00682630492 0x56424080fb0336 0x5ac3f38135022e))) (q (q (w 0x30c0db806d01c2 0x12c464d400380f2 0x6dc1d382170006 0xc413180790186) (w 0x54c546400380da 0x305c08e4079829e 0x14d2043c2dd0562 0xb32061c0c901a2)) (q (w 0x197c13d40e1812e 0x49641c8033023b 0xdd419780e1042e 0x1b4c03681550286) (w 0x25a0b1c0310006 0x27ac41c827f065e 0x71c1cf815f0186 0x313c62c417d813e))))) (q (q (q (q (w 0x71c0be81f50152 0x1b40b1809f026a 0x204a054c0030da6 0x336c062816505c6) (w 0x38fc41c848b0846 0x27c2dd80a9042e 0x1b4c220806d02c6 0xb92054c0310006)) (q (w 0x53c0d68e2f076a 0x1b439382fb0846 0x5f60b180a90006 0x23244538bc70f95) (w 0x65a0c2c1ad1ae2 0x38410b883900f6 0x31c0c2814f02a6 0x58c0be82bf065e))) (q (q (w 0x4d401886d30152 0xeda054c00300da 0x4dc01389c901ca 0x1e404f82fb093e) (w 0xc40ab814f02a6 0x5540a181d2804f 0x6e403d8ad505e6 0x3ec0d085bb0336)) (q (w 0x1bbc02780a108fa 0x1b409a8031004e 0x2a40b584810006 0x54c2b08264804f) (w 0x17da027c135029e 0x2b540cd81550286 0xa4050864501f6 0x120409a804f0dde)))) (q (q (q (w 0xc401385cb02a2 0x9e054816b00da 0x6dc197814f05f5 0x1b405480271936) (w 0x52c41c40278006 0x38bc051409f842e 0xa41da867f0d06 0xb94211823901a2)) (q (w 0xdd439382fb0752 0x2860368003004e 0x7bc05a854102c9 0xafc19780b3182e) (w 0xc436984410142 0x9e0368003004e 0x1c10b812505f5 0xe9401340a18062))) (q (q (w 0x1b400186d30142 0x9c420380a68007 0x6c425484830992 0x9a41e782f70df2) (w 0x8a40e480dd061a 0xa013c231042a 0x724612401b8036 0x13ac17f8243006e)) (q (w 0x8c42e58a170bf2 0x6c10a811701ba 0x2b5a01bc0310006 0x10c4059844d06b6) (w 0x6c10a803704fe 0x3b0a01bc0310006 0x11ec1388493023a 0xbf406b8231004e))))))) (q (q (q (q (q (q (w 0xdc11481a504d2 0xc400182150036 0x6e05781108007 0x228c29b813d007d) (w 0x462013c7e70b1a 0x313c3f380271c32 0x2741b280290036 0x172c20786f90222)) (q (w 0x3740188003022e 0x64c1b183448037 0x18cc50a866903b6 0x6f420180cd0b16) (w 0x18b468f8c450c82 0x22c446288a308b2 0x9243f3884d102a 0x34c2914037822e))) (q (q (w 0x104c3f383d101f6 0x105c2ff818103ea 0x172c0188007042e 0xd940db4007822e) (w 0x45c2e5840f0df2 0x6c00180dd0062 0x502003c0070222 0x55c0aa8111082e)) (q (w 0x1c09a81170b96 0x104c01b401b8062 0x1be418982170bfe 0x37408b85cb081e) (w 0x7d408c8076806f 0x1a40148c4f004e 0x103c37c801b006e 0x4d406e81170b96)))) (q (q (q (w 0xc018800702b2 0x37c3e281288037 0x326c034879f0076 0x6c0ce81b71cfa) (w 0x172c20786f9000e 0xc018811701ba 0x7dc2838260800f 0x25c23e81730bae)) (q (w 0x271c2ec896f186a 0x32c18783b50afa 0x644165817f009a 0xc400184dd088e) (w 0x4f42b7401b800e 0x9e0bd8843098e 0x38c22381690bad 0x7dc0bf40378776))) (q (q (w 0x1b605283d0807f 0xdc2e58465007d 0xde00d80070062 0x14d40fa80270fcd) (w 0x2edc627827f13d6 0xb2c1878bbb0052 0x1c23e83bb0772 0x16da013c0370036)) (q (w 0x77c15b809308e6 0xfe0018c4f07a6 0x1ec03bce1b032d 0x1f9c01f8013056e) (w 0x119401b817f007f 0x9c00380310b96 0x6e00384dd0036 0x50c1db81df07a5))))) (q (q (q (q (w 0x782013c15702aa 0x9c01bc1550286 0x30c08c87e6804f 0xa4413f82fb13d6) (w 0xedc0438cdb02b6 0x4d4018847d00f2 0x21e003801b004e 0x17dc22c8c310949)) (q (w 0x54c13281d30ec2 0x149a04bc031029e 0x65c03d8727057e 0x1eac2c983fe813b) (w 0x25c04e80a18fba 0x9c09a80870b96 0x1d72043c0070036 0x1ec17989eb0186))) (q (q (w 0x4d40ca80e7032e 0x2742598e32813b 0x11f409a87e7032a 0x3c8c451409d989e) (w 0x28452081f5026a 0x1a404e8135035a 0x1c00d8027010e 0x272414883b68037)) (q (w 0x254019812305c2 0x9e10b883904fe 0x326c07181730bad 0x5fa043c3bb036e) (w 0x119461281b702ba 0x6c00680870b96 0xc40018007004e 0x6c03c81b6810f)))) (q (q (q (w 0xc40018007004e 0x1e402781b680f3 0x9c00d8481010e 0x13e0188003000e) (w 0x13c003807909b9 0xb8c03684ae80f3 0x17424080c50306 0x172c0068c2503e2)) (q (w 0x6c02781b70062 0xc0188007004e 0x1a40db405d80f2 0x9c00d804f00ba) (w 0x1e0188003000e 0x1f9c1da812d0299 0x128401781f50037 0x37437c820b000e))) (q (q (w 0x6c0c540278062 0x385200dc1f50cf2 0x21342db80fb1bfe 0x30d2027cdf50fce) (w 0x10ac0fa804f0036 0x48c105802704e6 0x37411886f9081e 0xc400382250006)) (q (w 0x10445ad84948037 0xc5433a86bf13be 0x194420781230c26 0x18c0bf825b024e) (w 0x4bc04984bb00ae 0x9e018804d0322 0x14b41a5867915bd 0x17620880310662)))))) (q (q (q (q (q (w 0x17d421286950695 0xc45ad849500ba 0x1d546ff853e80bb 0x1aec09887e71806) (w 0x10b45278047139e 0x265c25f8405109a 0xfc0fa8cc70516 0xa6413f805d022a)) (q (w 0x7141e98bb703c6 0x18c02b84bb004e 0x894001812f0126 0x1340bf819104f2) (w 0x9e00380310036 0x9fc091829119b5 0x9c10b803317de 0xc00d817f009a))) (q (q (w 0xac44db401b8062 0x14c40fa842d009e 0xbb40aa8b0b0d62 0x98c08880c901a2) (w 0x82c001812302b2 0x232013c0070062 0x10ac0fa804f02ae 0x1be4091802704e6)) (q (w 0x4d4018800301ba 0x71c04b40278036 0x17c1058838808f 0xf4c0b2812f0bae) (w 0x2642db404d8062 0x305c6fa833d059a 0xb92027c2b30522 0x78c0278375007e)))) (q (q (q (w 0xc41128047009a 0x27c00380270036 0xc400d8135004e 0x3864046401b95ba) (w 0x18427381f50fce 0x1374118831d03b2 0xa9c0f2818d0052 0x9e00380030036)) (q (w 0x20a014c5410759 0x1f9c13d86b91556 0xafc136807b0066 0x79426e80270052) (w 0xc00d82a70062 0x26454f4027800e 0x4d425f83c3006e 0xd7c6fb4029863a))) (q (q (w 0x13a428187e7109a 0x3140ab802f03ea 0xc7401380d1016a 0xce00380030036) (w 0xcc0af84e10281 0x4d40688029000a 0xc00d831d004e 0x3140c74005800e)) (q (w 0x1a5c00281b71cfa 0xc003801b016a 0x2eda002c0030da2 0x1e1dd83b90602) (w 0x1c2e584d9069d 0xd41d9819f04fe 0x854022837b0362 0x1e00280310006))))) (q (q (q (q (w 0x4d41c08e7d0295 0x1141bd81b1000e 0xc400282150006 0x1c059823c800f) (w 0xdec0d8803504fe 0x1410a819f008a 0x2ac001c0310006 0x17ec7298d52800b)) (q (w 0x51c0cb40078fce 0x244705401b8332 0xa61718182804f 0x14240800702d5) (w 0x3a1c00d40058006 0xb9c1b08342800f 0x205430f80068063 0xa6c12f40078fce))) (q (q (w 0x1c06a88c5046a 0x213445f85fb0062 0x1a7c00188151162 0x9240c84005800a) (w 0xce56e8004800f 0xa014c2490051 0x24400d40359756 0x187c0018035039a)) (q (w 0x6e0e5801a806b 0x10f407840378122 0x8844f786ab007f 0x351434283671c5e) (w 0xd440688a91186 0xd62e4803308ae 0x38bc355803f0d59 0x86c5a9403f86ce)))) (q (q (q (w 0xb8c17781830492 0xf1c36e8909008f 0xf7c11082c1076a 0x374c60f81fb0162) (w 0x1f343ef87e30fd6 0xcc22b8003006a 0x1546a740358b92 0x136422864d0bca)) (q (w 0x1341568053037d 0x1c1c38a81e90cda 0x41405b82c116f6 0x1fc430f8199032e) (w 0x2ddc026ce03108a 0x21243e9885119ce 0x76a01ac003006a 0x39c41c28b310ba2))) (q (q (w 0x3dc12a824d0b7a 0x72c5a9801b02ce 0x2440fd8a6f0332 0xff46e4401b8006) (w 0x59c07b822f04aa 0x17a40cc8e0b16a6 0x4e4464809103f6 0x6e001801b103a)) (q (w 0x1d4439c8633099d 0x13cc21e86070e9a 0xd044f786ab0cde 0x3dc34281f3067e) (w 0xda411786aa809f 0x29bc15582ad0406 0x65c0b380f7009e 0x22a440681991666)))))))) (q (q (q (q (q (q (q (w 0x230c0488685117a 0x1aaa00dc0030036 0x14443b404f8ba2 0x2f3c316801f0c82) (w 0x107c101401f96a6 0x19b453782ef003e 0x256c0fd8b311342 0x1f8c4c587eb0fca)) (q (w 0xc00d87cd0fbe 0x1b2c23f89f28037 0x3042688317165a 0x7f401286b6803f) (w 0x6640cb8021003e 0x380c00fc2b90cda 0x31444288ce71096 0x211442487d3075e))) (q (q (w 0xc01a801b0fe2 0xde30f8036806b 0xd601986d10069 0x2d4c117824d00f9) (w 0xff470b40519c16 0xaac0128437045e 0x2d4a02bc6b7195e 0xd241718091000e)) (q (w 0x5ac07d800303f6 0xd478680350902 0x1fac6e9813a800f 0xd400386d10902) (w 0x92426e40078066 0xd60e180028067 0x18cc087405d8fc6 0x2ccc0cb80f30682)))) (q (q (q (w 0x1cd40fc82a50332 0x1b0436a879880bf 0x16fc02f82ad010a 0x1745c08b7b0df6) (w 0x187c00383130006 0xcc3f188a9101a 0xc01b805d800e 0xce01988ec806f)) (q (w 0x2dea02fc6d10009 0x31c48480c5008e 0x1f7c02f87eb0056 0x1c18980370f9a) (w 0xde001805d03f6 0xc3e983130099 0x2124003805f19ce 0x1b4400d4037806e))) (q (q (w 0x7a00dc037000a 0x1b4442883af19ce 0x212442287f11c06 0x6c4258c510fa6) (w 0x6e0018005006e 0x9e00180271e19 0xc01380330fc5 0x9e003801b02d6)) (q (w 0xc78681fb0891 0xce00d816b0902 0x1fac099858105b5 0x6dc09d80c501be) (w 0x1d9c1a380e70eaa 0x1f8c0fd82c507b6 0x67400380030066 0x6c0b58481001a))))) (q (q (q (q (w 0x343c3e94007804e 0xc41580068037 0xce342803e804f 0x11b40ab86d10055) (w 0x2d4c1248bfd0c76 0x1f8c2e480071346 0xe12015c0270006 0x39045c0834305de)) (q (w 0x22404786d1018e 0x1f8c0fd80310056 0xc01387cd0fbe 0x1c09a80030036) (w 0xbbc1014005800a 0x1443428b310cda 0x1adc21b8b2b16a6 0xd1a015ce7103f6))) (q (q (w 0x1440158dd3004a 0x10dc59587df0f9a 0xae73881fb0d6e 0x18b415186d1018d) (w 0x1adc4ad802b093a 0x1f9c3f181fb0fca 0x6c0018005004e 0x160018007026a)) (q (w 0xaaa003c2a5068d 0x3fc31c401b9176 0x3fc6c1402788d2 0x2ccc0fa402b97ae) (w 0xe3c01582008063 0x23e4074875908c6 0x3b405787a50ab2 0x2caa015c19901ce)))) (q (q (q (w 0x18cc3a48b810b7e 0x65c45888a3006f 0x66407b88150036 0x177c59981f50056) (w 0x2332015c0030c3e 0xb0c40a88b10066 0xc01580478386 0xae3f380050bbe)) (q (w 0x12fc15683410ce1 0x1dac4e385bb0492 0x27bc3d4404d9566 0x36407485371332) (w 0x1360738003009a 0xde45c8037114d 0xd9c342804f0065 0x1341618037009f))) (q (q (w 0x65c00d81cb026a 0xc0cc80ed01ee 0x1b44018861f0bbe 0xce16180328063) (w 0xc601580310009 0x31a015c6d10055 0x1fac3ef87cd0066 0xc018802b0067)) (q (w 0x244015c0050bbe 0x3a1c00140318006 0xc4019802b0da2 0xae00285df0006) (w 0xe445bd836113ed 0x353c22e84590daa 0x1e942ac85330826 0x72c00d88b1118a)))))) (q (q (q (q (q (w 0x3dc07680f301ce 0x66459981f5032e 0xc04880030056 0xc2ef80468063) (w 0x3a3a018c0050062 0xed43e581c10ac6 0xab201bc3df13ee 0xd8419f80478406)) (q (w 0x229c01b80e8809b 0xf7c1e38b810c66 0x22e43d48785009a 0x3cc07381cb1192) (w 0x65c09a80f701da 0x66400d82c3058a 0x6c161804f0006 0xc0e581990bbe))) (q (q (w 0x11645c585b48037 0x6a026c8a71bb6 0x2ccc0fa8adb0da2 0x1401880910b96) (w 0x1f9c00dc02b0006 0xac36880328057 0x6c00180050bbe 0x76c07b8632800b)) (q (w 0x70c5bb82408037 0x21143f8802b8376 0x1b443e9803190a2 0x160028003109a) (w 0x9c0bf829917ad 0x9e100814301fe 0xce10c84d90509 0xcc5468155053d)))) (q (q (q (w 0x3074149404f8006 0x1b4c013804f064e 0x3441434027800a 0x14cc29880cf0bea) (w 0x91461c86bd0026 0x13dc08682d10742 0x112009c033151a 0x1da019c37f041e)) (q (w 0x4c07f83f71d0e 0x1b4c01980270006 0x3e40324013800a 0x9ac190840d07ce) (w 0x223474388a30332 0x9c00981f5102a 0x11e460040138006 0x33c42e40278122))) (q (q (w 0xd740c882f7041e 0x2ddc056403386ae 0x4e00987e6809f 0x2ff42088a9508d9) (w 0xc2c14780cf050e 0x44c546820d09da 0x17653d832880a3 0x4c21785c900a1)) (q (w 0x6ea028c0050006 0xc6c5bb805f8482 0x22c47438061919a 0x1460018051102a) (w 0x9ac0cb80550135 0x3a1c44a88bf1816 0x4c00188151162 0x1e92009c7e700a2))))) (q (q (q (q (w 0x1e342a485370656 0x42c3d240519162 0x22c43c6854900a2 0x22c41ef8a7b0576) (w 0x14600182c3102a 0x7ac08585f30a65 0xf943d240558ab2 0x1441af804500aa)) (q (w 0x22c400182c10586 0x22c40018105102a 0x2b94025810080a3 0x9ac68783d9026a) (w 0x205445888950e46 0xfa419440559d0e 0x66468787a50042 0x14406a844504d6))) (q (q (w 0x231440a88b10006 0x2054743805500c2 0x4c00180051162 0x7e00f866a8027) (w 0x1b44009c0130fcd 0xf9402e83de80a3 0x29ec1ef40558576 0x19c16082c307ca)) (q (w 0x1bfc102804680bb 0x153a023c2c316f6 0x16dc2da868b0956 0xe4c2dd8e810cda) (w 0x1ea43978cc508ae 0xb143c2826b00ba 0x19b2030c1cb096e 0x2ddc3428b7b1b52)))) (q (q (q (w 0xb8c03984b700c2 0x39c09a81cb0066 0x14546008d0f004e 0xce30f80910bbe) (w 0x114c2da85191a9d 0x33c1c98ef11d02 0x1ea43978467198a 0x300407780e70f0a)) (q (w 0x9c162803303ea 0xe1437f82d880c3 0x72c1618b8116f6 0x18c29e8e2a80c7) (w 0x3d407c806116ee 0x7d46008d0f004e 0x2442ef83390066 0x1a3436640338006))) (q (q (w 0xe8c1ea83770b0a 0x1ea449f80e9006e 0x1e14026805d07b2 0x72c19c88c91172) (w 0xc16182c50582 0x2cb40ff82d4806f 0x36046f186ab07aa 0x19b2030c68516ee)) (q (w 0x7a46a782ad0c4a 0x11c38a80250046 0x18401b402596f6 0x172c2ef8adb0922) (w 0x3004687813501ce 0xcc01380910396 0x16741c840378006 0x11c5728b790096))))))) (q (q (q (q (q (q (w 0x7b407c841507b2 0x4d446488b91132 0x18404881cb016e 0x343c0e58027006e) (w 0x14419c80331802 0x24400280130bbe 0x6fc15640338006 0x1c1c0008023006f)) (q (w 0xb0405b8b7b00c6 0x2440e580248003 0x2fc05e86d68047 0x6540cc808b0502) (w 0x2e405d866e804b 0x18604582808097 0x230c18d8b770001 0x1d7a000c1cb1152))) (q (q (w 0xd5418f834b106a 0x18e001842f02e2 0x16605b841b00b1 0x2264031805d0f51) (w 0x187c2b38ab300b2 0x22e409a80030122 0x2de400c838280c7 0xf9c45c8ddb0366)) (q (w 0x22e418d8063114e 0x405b81350396 0x187c0488c011a1e 0x2b2a00cc0030672) (w 0x133c1fc84f50dea 0x1cd438a81e90dae 0xb041618b8116f6 0x18e5bb81cb0636)))) (q (q (q (w 0x7fc35583d5004d 0xce402c80630ba2 0x343c05b80910396 0xda013c6851802) (w 0xb045bd864d0e0e 0x134201bc1cb0636 0x173c25b85e7083e 0x9c1f380370ba2)) (q (w 0x2dc000801916ee 0x2446008d0f0396 0x187c00185c90672 0x145c2f186a88003) (w 0xab40f486d70cda 0x514029871500c6 0x65c18d803716f6 0x66012804b16ee))) (q (q (w 0x1c6433682f107bd 0x19341c2868d078e 0x84160805703fa 0x232446181390636) (w 0x2dc04881cb1172 0xc6a012cc011a1e 0x72c45488bd0046 0x300468780b70122)) (q (w 0x642de801e8047 0x134200cc6850396 0x12dc657802103fa 0x642e885cf115a) (w 0x943428b770046 0x300468781cb016e 0x14401980010122 0x4c00283390006))))) (q (q (q (q (w 0x1637281ba8003 0x4e3ef87cd00bd 0xf8c1e483730009 0x1f345bb801307c2) (w 0x1443f580030fbe 0x1656e80018002 0x11200cc1af0001 0x95c572401f8702)) (q (w 0x62c12882ff019e 0x55c3978039077a 0x8600681b71cfa 0x843ee898b1bd5) (w 0x14f44f78dd307ae 0x6424086d10fd6 0x8600280011936 0xf5c25f87af05e9))) (q (q (w 0x14f44f7825d1456 0x6dc00686d10fd6 0x6401087e3000a 0x10d2000c0010902) (w 0x30040cb80e7026a 0xc04880010006 0x2430789bc800b 0x115c432803d080e)) (q (w 0x300400140098b8a 0x66000802e801b 0x86422805d0f21 0xf8c011c2c10059) (w 0x124603823c804b 0x121c10783351046 0x23042f5830d003a 0x17144a4830506b2)))) (q (q (q (w 0x5ba00ec0010452 0x1d5400640278492 0x1e740a487a8805b 0x1e6c07680f7028a) (w 0x39c0e586eb0042 0x343c6008135016e 0xc01786d10122 0xb473e80350002)) (q (w 0x17435a40219cfa 0x1e243e987df0f9a 0x860018e7d0042 0xdc402e832300a9) (w 0x143e687df0f12 0x8673e80210006 0x3c8a016c0f107b9 0x8c0584033828e))) (q (q (w 0x400187df0f9a 0x352c01240238fa6 0x400188b9103a 0x409f8002804b) (w 0x143c181812e806b 0x42e284e10c86 0xe62f88002806f 0x138403f830302e9)) (q (w 0x11600080211406 0xe6426803903e9 0xa022c6d3008a 0x464980499da2) (w 0xec2025c03703ea 0xc1c1a5405188d2 0x2b64004803b09b6 0x129c256876d00a2)))))) (q (q (q (q (q (w 0x7d40258851169e 0xdc075836f1566 0x1b4401080010b8a 0x186c2374009808a) (w 0x19fc221869d03ca 0xd54124815914aa 0x1bac5d4874502ee 0x2b640848a21125a)) (q (w 0x8400084e1056a 0xde001831f0da2 0x88a01dc04903e9 0x211442489350836) (w 0x401b81f50076 0xde02286d10012 0x1f8c3f581fb0045 0xdc3e98e410093))) (q (q (w 0x11436880030012 0x91c0838a8c8013 0x1b4c00082290042 0x336c3e0833a806f) (w 0x28941ca835f06f2 0xdc3688ad909be 0x4004836d0996 0x6401c40098042)) (q (w 0xe613381f4806f 0x207445380330069 0xf4a019c0031186 0x121c0f281e302de) (w 0x40c083843f06d6 0xc1238381003e 0x7400082290042 0x1b4400ec0370da6)))) (q (q (q (w 0x2c7c0f88348803f 0x1a0400782e30c1e 0xb4c56c852b007a 0x16c28784c301ce) (w 0x42e284570006 0xde76881f4801f 0x7c00e8003001e 0x1a841618438801f)) (q (w 0x28740e1826b0d4a 0x21447018a5f034e 0x3c3f888451086 0x7c004861f0006) (w 0x22a4406802a801f 0x17440e784fa8057 0xf60fd85ef1212 0x3cc16082c30056))) (q (q (w 0xd9c0068d7107be 0x4001861f0066 0x2400180310076 0x227a006c01f001e) (w 0x3ec01a88c31cd2 0x39046498048801f 0xc00f800d0fa6 0xf8a006c0050002)) (q (w 0x16d434886a50026 0x32143f587dd034e 0x74368800d0fbe 0x2630f80030012) (w 0x4e146800d835e 0xd1c05c84b508a9 0x1ab430286911212 0x5e4720853d0d5e))))) (q (q (q (q (w 0x324c3f181fb0026 0x5ac00687cd0fbe 0x2424080010006 0x40c0838432801b) (w 0x8aa009c0210002 0x4c134835705d2 0x8a40b780ff019e 0x6dc00680210002)) (q (w 0x6401b40098012 0x1f9c5c486d10006 0xbc01c400d8da2 0x3400080031ca6) (w 0x40954019909a 0x11c082401d8006 0x3e407a8b7700c2 0x214413a81f50086))) (q (q (w 0x743f888451096 0x3400480010006 0x134464401d8bbe 0x175423b8e62803f) (w 0x378c35786ab0a86 0xd9c1358d8116ee 0x72c6b882c30582 0x3004073801f0122)) (q (w 0x742ef800d0006 0x7e00180370012 0x36c3f9835511f1 0x6240c3806f00ea) (w 0x65c3b681350382 0x840018e03101e 0x744421800100d6 0x2af41da83cb0f66)))) (q (q (q (w 0x212c42888430b16 0x2400c801d003e 0xd9c4614019801a 0x407d803504ce) (w 0x106434c401d8006 0x41425f8b810a3a 0x1ecc5bb806105ea 0x16d451180f50b0a)) (q (w 0x214442489350086 0x7d400e87f1108a 0xc3b480010592 0x7600680190012) (w 0x3c8c5bc83630035 0x376c0128035046a 0x230c40e88c9114e 0x3c0fa80031172))) (q (q (w 0x1e00381988037 0x203444f804f0235 0xf4001401f9152 0x3cc07b801f0002) (w 0x38bc16082c3000e 0x7d400d83671ae2 0x24001801d001e 0xc018800d0032)) (q (w 0x1b0c1414007801a 0x7ec15082c1007e 0x8c0588e3103e6 0x1f4c00187df0f9a) (w 0x243f287eb1c82 0x9a2003c00d000e 0x8a4010810b168e 0x2d8c49f400d8002))))))))) (q (q (q (q (q (w 0x8640e3844f07be 0x2ea41af890f0ed2 0x33444da8269086a 0x8a40108ac30216) (w 0x14003400f8002 0x79c01387aa800b 0x159c00687db0f5a 0x1fac3f287df0002)) (q (w 0x14f400787da801b 0x343ee87eb143a 0x240038005051a 0x12003c2d7000b) (w 0xa4127400d835e 0x286c21d80f11b12 0x89c1ee83b50d8a 0x4001856702ae))) (q (q (w 0x1ab4348868f0d5e 0x3f4251400f8a7a 0xd1c05c81d704aa 0xc0f98d89049e) (w 0x378c01640198002 0x3c5638c870876 0x6435787df036e 0x390429e86ad0d22)) (q (w 0x1c0bc800d0f9a 0x24566800302d6 0x1152007c0050902 0x8d448483470172) (w 0x1a4400c800f03f6 0x1f7c720853d0d5a 0x1c0bc800d0f9a 0x2b34240800102d6)))) (q (q (q (w 0x1e0048003000a 0xc3409089790025 0xaa40f882bf04d2 0x840008003055a) (w 0xdf4188400d8492 0x3e010800107f6 0x5b41d5828908a1 0x5bc01080030422)) (q (w 0x58418640138002 0x84512837d001e 0xc003816f084e 0x326c00081b70012) (w 0xe74009400f800a 0x3c006807b0122 0x6dc64d800702de 0x40018005033a))) (q (q (w 0xe1fa80018012 0x2002c00b0001 0xfbc000400787e6 0x2e00880008013) (w 0x2006c0150001 0x1fe4000400f87e2 0x4e43980008023 0x2c002800d023d)) (q (w 0x2c0028758802b 0x92c0004019801a 0x5e1a680168037 0x1204435882d1801) (w 0x760008009000e 0x4d40ab81a31a1d 0x2c00680050b06 0x12f200fc007001e))))) (q (q (q (w 0x182c44486a300e2 0x21bc00e85150032 0x4c00087d9003e 0x21e2008c00d0022) (w 0x7c008886f0082 0x6c43e8827003a 0x662008c0010fb2 0x21ac24087d9105a)) (q (w 0x4e0008009000e 0x6403d8081002d 0x5600a80050002 0x4d40ab81a3032d) (w 0x2c00680050b06 0x1c7a002c007001e 0x302443c86a309d6 0x4c002886f08b2))) (q (w 0x6c43e8011002a 0xc00480010fb2 0x1a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h39 h48 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576438 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3996,(R u1 Z8 1),(R u1 Z8 1)⟩,Z938,(R u98 Z1731 98),Z2647⟩,⟨⟨(R u39 Z309 39),(R Z4096 u56 56),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z536,Z1271,(R u98 Z2148 98),Z3500⟩,⟨Z717,Z1430,(R Z2327 u125 125),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4017,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1766,Z2706⟩,⟨⟨Z383,Z4128,Z383,Z383⟩,Z1130,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3085⟩,⟨Z599,(R u18 Z1305 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3632⟩,⟨(R u32 Z780 32),Z1478,Z2364,Z3934⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,(R u82 Z1010 82),(R u98 Z1826 98),(R u62 Z2762 62)⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1184 32),Z2065,(R u62 Z3194 62)⟩,⟨Z631,Z1355,Z2233,Z3726⟩,⟨Z814,(R u62 Z1509 62),Z2512,Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1053,Z1877,(R Z2908 u119 119)⟩,⟨Z498,(R Z1234 u96 96),Z2102,Z3325⟩,⟨(R Z667 u79 79),(R u32 Z1395 32),(R Z2272 u112 112),Z3868⟩,⟨(R u82 Z903 82),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2597,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,(R u98 Z1737 98),(R Z2673 u56 56)⟩,⟨⟨(R u39 Z316 39),Z4100,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1103 82),(R u98 Z1942 98),Z2969⟩,⟨Z547,Z1280,(R u98 Z2157 98),Z3521⟩,⟨Z721,(R Z1443 u96 96),(R u48 Z2331 48),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),Z1782,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u48 (R u39 Z2013 39) 48),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z612,(R u82 Z1322 82),Z2205,Z3639⟩,⟨(R u48 Z784 48),(R Z1494 u95 95),(R (R Z2381 u112 112) u126 126),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4044,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,(R u98 Z1836 98),Z2783⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1199 32),Z2077,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z637,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2241 48),Z3773⟩,⟨Z830,(R u62 (R u32 Z1515 32) 62),Z2538,Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z1898,Z2932⟩,⟨Z513,Z1242,Z2112,Z3417⟩,⟨(R Z694 u142 142),Z1403,Z2283,Z3899⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4007,(R u65 Z30 65),(R u65 Z30 65)⟩,Z953,(R u98 (R Z1745 u66 66) 98),Z2681⟩,⟨⟨(R u39 Z320 39),Z4118,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1113 82),(R u98 Z1949 98),(R u62 Z2978 62)⟩,⟨(R Z559 u79 79),Z1286,(R u98 Z2163 98),Z3546⟩,⟨Z729,Z1452,(R u62 Z2337 62),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),Z1799,Z2736⟩,⟨⟨Z405,(R Z4145 u56 56),Z405,Z405⟩,Z1161,(R u48 Z2029 48),(R u128 Z3109 128)⟩,⟨Z616,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3651⟩,⟨(R u32 Z789 32),(R Z1498 u125 125),(R u48 Z2453 48),Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1037,Z1850,(R Z2801 u126 126)⟩,⟨(R u65 Z450 65),Z1214,Z2088,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z651,Z1381,Z2252,Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z283,Z4088,Z283,Z283⟩,Z1070,(R Z1904 u103 103),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z522,Z1256,Z2117,Z3449⟩,⟨Z701,(R u32 Z1411 32),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3904⟩,⟨Z917,(R u98 (R u65 Z1692 65) 98),Z2624,Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z963,Z1754,Z2696⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4122,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u82 Z1120 82),(R u39 Z1962 39),Z3001⟩,⟨(R Z588 u140 140),(R u18 Z1297 18),Z2179,Z3560⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u62 (R u48 Z2343 48) 62),Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4149,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2059 u103 103) u112 112),(R u128 Z3114 128)⟩,⟨Z620,Z1341,(R u48 Z2224 48),Z3697⟩,⟨(R u32 Z794 32),(R u32 Z1502 32),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3948⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4055,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1046,(R u39 Z1866 39),Z2898⟩,⟨(R Z483 u2 2),Z1227,Z2094,Z3319⟩,⟨Z663,(R Z1391 u123 123),Z2259,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u32 Z1620 32),(R u98 (R u82 Z2583 82) 98),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4092,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1076,(R u34 Z1916 34),Z2958⟩,⟨Z530,Z1264,(R u34 Z2131 34),Z3493⟩,⟨Z706,Z1423,(R (R Z2323 u111 111) u125 125),Z3910⟩,⟨Z934,(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,(R u98 Z1732 98),Z2655⟩,⟨⟨(R u39 Z310 39),Z4097,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1088 18),(R u98 Z1936 98),Z2965⟩,⟨Z541,Z1273,(R u98 Z2151 98),Z3503⟩,⟨Z718,Z1436,(R (R Z2328 u111 111) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1770,Z2707⟩,⟨⟨Z386,(R Z4129 u56 56),Z386,Z386⟩,Z1132,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3086⟩,⟨Z600,(R u18 Z1306 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3633⟩,⟨(R u48 Z781 48),Z1479,(R (R Z2376 u112 112) u126 126),Z3935⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,(R u82 Z1011 82),(R u98 Z1827 98),(R u62 Z2773 62)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1187 32),Z2067,(R u62 Z3195 62)⟩,⟨Z632,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2235 48),Z3756⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u62 Z1510 62),Z2513,Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4061 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z1886,Z2912⟩,⟨(R Z509 u66 66),Z1235,Z2103,Z3327⟩,⟨(R Z668 u79 79),(R u32 Z1399 32),(R Z2274 u112 112),Z3895⟩,⟨(R u82 Z906 82),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2598,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z950,(R u98 Z1739 98),Z2678⟩,⟨⟨Z317,Z4114,Z317,Z317⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R u62 Z2971 62)⟩,⟨Z548,Z1282,(R u98 Z2158 98),Z3524⟩,⟨Z722,(R Z1445 u96 96),(R u62 (R u48 Z2332 48) 62),Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z1792,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 (R u39 Z2016 39) 48),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z613,(R u82 Z1323 82),Z2211,Z3641⟩,⟨(R u32 Z785 32),(R (R Z1495 u95 95) u125 125),(R u48 Z2446 48),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z194,Z4045,Z194,Z194⟩,Z1025,(R u98 Z1837 98),Z2789⟩,⟨⟨(R u65 Z446 65),(R Z4162 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1205 u56 56),Z2080,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z639,Z1369,(R u48 Z2242 48),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R u62 (R u32 Z1516 32) 62),Z2539,Z3959⟩⟩,⟨⟨⟨Z244,Z4082,Z244,Z244⟩,Z1064,(R Z1899 u103 103),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z517,Z1247,Z2114,Z3424⟩,⟨(R Z695 u142 142),Z1404,Z2285,Z3900⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z1746,Z2682⟩,⟨⟨Z329,Z4119,Z329,Z329⟩,(R u82 Z1114 82),(R u98 Z1950 98),Z2989⟩,⟨(R Z560 u79 79),Z1288,Z2166,Z3547⟩,⟨Z735,Z1453,(R u62 Z2339 62),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R u34 Z1800 34),Z2745⟩,⟨⟨Z406,(R Z4146 u56 56),Z406,Z406⟩,Z1167,Z2053,(R u128 Z3110 128)⟩,⟨Z617,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨(R u48 Z790 48),(R (R Z1499 u95 95) u125 125),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1038,Z1852,(R Z2804 u126 126)⟩,⟨(R u65 Z452 65),Z1215,Z2089,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨Z652,(R Z1388 u95 95),Z2253,Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,Z1072,Z1905,Z2946⟩,⟨Z524,Z1259,(R u34 Z2119 34),Z3488⟩,⟨Z703,(R u32 Z1412 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3905⟩,⟨Z922,(R u98 (R u65 Z1694 65) 98),Z2630,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,(R u39 Z1763 39),Z2697⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4125,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u82 Z1121 82),(R u39 Z1965 39),(R Z3016 u126 126)⟩,⟨(R Z590 u140 140),(R u18 Z1299 18),Z2185,Z3561⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2344 48),Z3930⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,(R u82 Z1007 82),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4150,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2061 u103 103) u112 112),(R u128 Z3115 128)⟩,⟨Z621,Z1343,(R u48 Z2228 48),Z3703⟩,⟨(R u48 Z795 48),(R u32 Z1503 32),Z2488,Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,(R u39 Z1867 39),(R u128 Z2900 128)⟩,⟨Z486,(R Z1230 u96 96),Z2096,Z3321⟩,⟨Z664,(R (R Z1392 u95 95) u123 123),Z2265,Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R u32 Z1623 32),(R u98 (R u82 Z2586 82) 98),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,(R u18 Z1077 18),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z531,Z1265,(R u34 Z2132 34),Z3495⟩,⟨Z707,Z1424,(R Z2324 u111 111),Z3911⟩,⟨Z935,(R u34 Z1726 34),(R Z2644 u123 123),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,(R u98 Z1735 98),Z2656⟩,⟨⟨Z314,Z4098,Z314,Z314⟩,(R u18 Z1089 18),(R u98 Z1937 98),(R u62 Z2966 62)⟩,⟨Z542,Z1274,(R u98 Z2152 98),Z3505⟩,⟨Z719,Z1440,Z2329,Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1780,Z2719⟩,⟨⟨Z398,Z4130,Z398,Z398⟩,Z1135,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3087⟩,⟨Z606,(R u82 Z1316 82),Z2198,Z3635⟩,⟨Z782,Z1481,(R (R Z2378 u112 112) u126 126),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4042,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1828 98),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z440 65),(R Z4158 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1190 32),Z2070,(R u62 Z3196 62)⟩,⟨Z633,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3765⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u32 Z1512 32),Z2525,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z1887,Z2920⟩,⟨(R Z510 u66 66),Z1236,Z2106,Z3328⟩,⟨(R Z670 u79 79),(R u32 Z1400 32),(R Z2275 u112 112),Z3896⟩,⟨(R u82 Z907 82),Z1659,Z2610,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4005,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u98 Z1740 98),Z2679⟩,⟨⟨(R u39 Z318 39),Z4116,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R u62 Z2972 62)⟩,⟨Z554,Z1283,(R u98 Z2160 98),Z3525⟩,⟨Z723,(R Z1446 u96 96),(R u48 Z2333 48),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z982 18),(R Z1794 u103 103),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 (R u39 Z2020 39) 48),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z614,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3642⟩,⟨(R u48 Z786 48),(R (R Z1496 u95 95) u125 125),(R u48 Z2448 48),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4046 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,(R u98 Z1839 98),Z2795⟩,⟨⟨(R u65 Z447 65),(R Z4163 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,Z2083,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z643,Z1370,Z2243,Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),Z1532,Z2541,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4083,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1065,(R Z1900 u103 103),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z518,Z1248,Z2115,Z3427⟩,⟨(R Z697 u142 142),(R u32 Z1406 32),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3901⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4009 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u39 Z1751 39),Z2692⟩,⟨⟨Z332,(R Z4120 u56 56),Z332,Z332⟩,(R u82 Z1115 82),Z1955,Z2994⟩,⟨(R Z564 u79 79),(R u18 Z1290 18),Z2170,Z3553⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1455,(R u62 (R u48 Z2341 48) 62),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4147,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1176 u95 95),Z2056,Z3111⟩,⟨Z618,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3668⟩,⟨(R u48 Z792 48),Z1500,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1039,(R u39 Z1854 39),(R Z2805 u126 126)⟩,⟨Z455,Z1218,Z2091,Z3317⟩,⟨Z653,(R (R Z1389 u95 95) u123 123),Z2257,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1617 32),(R u34 (R u18 Z2561 18) 34),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,Z1074,(R u34 Z1906 34),Z2947⟩,⟨Z525,Z1260,(R u34 Z2122 34),Z3489⟩,⟨Z704,(R u32 Z1413 32),Z2307,Z3907⟩,⟨Z924,(R u98 (R u65 Z1695 65) 98),Z2636,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4013,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R u39 Z1764 39),Z2699⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1126,(R u39 Z1971 39),(R Z3017 u126 126)⟩,⟨Z593,(R u18 Z1302 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3582⟩,⟨Z777,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u62 (R u48 Z2345 48) 62),Z3932⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,(R u82 Z1008 82),(R u34 Z1813 34),Z2753⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2062 u103 103) u112 112),(R u128 Z3116 128)⟩,⟨Z622,Z1344,(R u48 Z2229 48),Z3704⟩,⟨(R u48 (R u32 Z796 32) 48),(R u62 (R u32 Z1504 32) 62),Z2499,Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R u39 Z1868 39),(R u128 Z2902 128)⟩,⟨Z489,(R Z1232 u96 96),Z2097,Z3323⟩,⟨(R Z665 u79 79),(R (R Z1393 u95 95) u123 123),Z2269,Z3854⟩,⟨(R u82 Z901 82),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z305,Z4094,Z305,Z305⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z532,Z1267,(R u34 Z2134 34),Z3496⟩,⟨Z713,Z1428,(R (R Z2325 u111 111) u125 125),Z3912⟩,⟨Z936,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u98 Z1736 98),(R Z2670 u56 56)⟩,⟨⟨(R u39 Z315 39),Z4099,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z2968⟩,⟨Z546,Z1277,(R u98 Z2154 98),Z3517⟩,⟨Z720,(R Z1442 u96 96),(R u48 Z2330 48),Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4021,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z973 18),Z1781,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2011,Z3091⟩,⟨Z607,(R u82 Z1319 82),Z2200,Z3637⟩,⟨(R u32 Z783 32),Z1490,(R (R Z2379 u112 112) u126 126),Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1021,(R u98 Z1829 98),Z2782⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1196 32),Z2076,(R u62 Z3197 62)⟩,⟨Z634,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2240 48),Z3769⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u62 (R u32 Z1513 32) 62),Z2537,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1059,Z1888,Z2921⟩,⟨Z512,Z1239,Z2109,Z3372⟩,⟨Z671,(R u32 Z1401 32),Z2276,(R Z3897 u79 79)⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3977 u56 56) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,(R u98 Z1742 98),Z2680⟩,⟨⟨(R u39 Z319 39),Z4117,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1109 82),(R u98 Z1948 98),(R u62 Z2977 62)⟩,⟨Z558,Z1285,(R u98 Z2161 98),Z3545⟩,⟨Z726,Z1447,(R u62 Z2335 62),Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R Z1795 u103 103),Z2732⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1156,(R u48 Z2026 48),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z615,(R u82 Z1328 82),(R Z2218 u111 111),Z3644⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1497 u95 95) u125 125),(R u48 Z2450 48),Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,(R u98 Z1840 98),(R Z2800 u126 126)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,Z2086,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z650,Z1375,Z2247,Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),Z1534,(R u34 (R u18 Z2551 18) 34),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z275,Z4084,Z275,Z275⟩,Z1069,(R Z1901 u103 103),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z519,Z1251,Z2116,Z3445⟩,⟨Z700,(R u32 Z1407 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3902⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1689 65) 98),Z2623,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4010 u56 56),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z962,(R u39 Z1752 39),Z2693⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4121,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u82 Z1119 82),(R u39 Z1959 39),Z2995⟩,⟨Z565,(R u18 Z1293 18),Z2174,Z3559⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1464,(R u48 Z2342 48),Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2058 u103 103) u112 112),Z3112⟩,⟨Z619,Z1337,Z2223,Z3670⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1501 32),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1044,(R u39 Z1855 39),(R u128 Z2896 128)⟩,⟨Z478,Z1224,Z2093,Z3318⟩,⟨Z654,(R (R Z1390 u95 95) u123 123),Z2258,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1618 32),(R u98 (R u82 Z2577 82) 98),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,Z1075,(R u34 Z1910 34),Z2948⟩,⟨Z529,Z1262,(R u34 Z2125 34),Z3491⟩,⟨Z705,Z1418,Z2320,Z3908⟩,⟨Z926,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u39 Z1765 39),Z2700⟩,⟨⟨Z362,Z4127,Z362,Z362⟩,Z1129,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3071⟩,⟨Z595,(R u18 Z1303 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3613⟩,⟨Z778,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2362,Z3933⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,(R u82 Z1009 82),(R Z1824 u164 164),(R u62 Z2761 62)⟩,⟨⟨(R u1 Z424 1),(R Z4154 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,Z2064,(R Z3121 u123 123)⟩,⟨Z630,Z1349,(R u48 Z2230 48),Z3706⟩,⟨(R u48 (R u32 Z797 32) 48),(R u62 Z1507 62),Z2511,Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,Z1872,(R u128 Z2903 128)⟩,⟨Z497,(R Z1233 u96 96),Z2100,Z3324⟩,⟨(R Z666 u79 79),Z1394,(R Z2270 u112 112),Z3866⟩,⟨(R u82 Z902 82),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2594,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z308,(R Z4095 u56 56),Z308,Z308⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z533,Z1268,(R u98 Z2145 98),Z3498⟩,⟨Z716,Z1429,(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z937,(R u98 Z1730 98),(R (R Z2646 u119 119) u123 123),Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
