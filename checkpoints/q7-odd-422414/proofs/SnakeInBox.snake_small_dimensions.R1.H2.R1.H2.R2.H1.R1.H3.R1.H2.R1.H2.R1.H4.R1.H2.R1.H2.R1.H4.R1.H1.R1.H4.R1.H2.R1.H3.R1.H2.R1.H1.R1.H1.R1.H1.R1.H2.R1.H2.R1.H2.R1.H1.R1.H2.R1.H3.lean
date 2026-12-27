import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2545963 : Store4 := (node (node (node (node (node (lf 90119) (lf 1663051) (lf 139104597409980) (lf 90119)) (node (lf 50029725442059) (lf 1744981) (lf 3440993) (lf 50029725442059)) (node (lf 129205167038635) (lf 9298167940976408625308) (lf 15435874328) (lf 129205167038635)) (node (lf 1531963) (lf 68726792233005) (lf 113262583201856) (lf 1531963))) (node (node (lf 13356032135) (lf 7315529805) (lf 3293463) (lf 13356032135)) (node (lf 14832345243) (lf 14564384919) (lf 3408241) (lf 14832345243)) (node (lf 12685025453) (lf 1053968771944571042) (lf 138548935098396) (lf 12685025453)) (node (lf 106115557187765) (lf 62129454063665) (lf 138552290541646) (lf 106115557187765))) (node (node (lf 13892722831) (lf 114363102478534) (lf 3522875) (lf 13892722831)) (node (lf 1400995) (lf 123159866687700) (lf 3359103) (lf 1400995)) (node (lf 62125695688721) (lf 15638257891) (lf 11677384750) (lf 62125695688721)) (node (lf 630857) (lf 16443662547) (lf 15369764960) (lf 630857))) (node (node (lf 12013723795) (lf 132505178595473) (lf 3359055) (lf 12013723795)) (node (lf 96218610196615) (lf 53332555817045) (lf 126453501706256) (lf 96218610196615)) (node (lf 133603213598867) (lf 1630362445917470794) (lf 1876022) (lf 133603213598867)) (node (lf 127007486189767) (lf 1135041812513980596) (lf 138554572243056) (lf 127007486189767)))) (node (node (node (lf 1204359) (lf 99739700883462732043010058) (lf 3129438) (lf 1204359)) (node (lf 12550643867) (lf 14564368595) (lf 3359079) (lf 12550643867)) (node (lf 129205167022219) (lf 6376087639) (lf 16912449560) (lf 129205167022219)) (node (lf 1414162721943142426) (lf 139104396091627) (lf 12885729344) (lf 1414162721943142426))) (node (node (lf 5033385995) (lf 14832738507) (lf 3162411) (lf 5033385995)) (node (lf 1237135) (lf 972895731106496662) (lf 3359091) (lf 1237135)) (node (lf 1360113478899417126) (lf 860261) (lf 12483584058) (lf 1360113478899417126)) (node (lf 139100906021045) (lf 1657386792259289136) (lf 15369683030) (lf 139100906021045))) (node (node (lf 11745222791) (lf 1712209) (lf 3506497) (lf 11745222791)) (node (lf 1384611) (lf 12765570287955625001034) (lf 3473791) (lf 1384611)) (node (lf 106114751783057) (lf 15504007335) (lf 119858445107246) (lf 106114751783057)) (node (lf 1745101) (lf 16309313715) (lf 133055940280416) (lf 1745101))) (node (node (lf 14161436819) (lf 50033618231379) (lf 3424597) (lf 14161436819)) (node (lf 1035920284480454790) (lf 68725718605853) (lf 10469212184) (lf 1035920284480454790)) (node (lf 16443154611) (lf 130307900334283) (lf 16241279030) (lf 16443154611)) (node (lf 1035945575462789254) (lf 1990871) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 1335443) (lf 129207314784459) (lf 3350935) (lf 1335443)) (node (lf 12550627467) (lf 16443449557) (lf 3359083) (lf 12550627467)) (node (lf 8633913990596238000266) (lf 1585320401457348696) (lf 102265050841116) (lf 8633913990596238000266)) (node (lf 103366643826842) (lf 139104396091597) (lf 138551351017536) (lf 103366643826842))) (node (node (lf 11476885643) (lf 15906611405) (lf 3457327) (lf 11476885643)) (node (lf 1843357) (lf 6510288983) (lf 3252619) (lf 1843357)) (node (lf 97318524510375) (lf 1908965) (lf 14362632278) (lf 97318524510375)) (node (lf 139101174472877) (lf 132506990543024) (lf 138552827412566) (lf 139101174472877))) (node (node (lf 7600842263877932630150) (lf 62127843434513) (lf 3260741) (lf 7600842263877932630150)) (node (lf 1482921) (lf 121510733439131) (lf 85771570872336) (lf 1482921)) (node (lf 132504104607917) (lf 7584161895) (lf 12482723894) (lf 132504104607917)) (node (lf 1630279) (lf 8389566579) (lf 16242221170) (lf 1630279))) (node (node (lf 47830433718291) (lf 120410953392339) (lf 3490135) (lf 47830433718291)) (node (lf 15637815465) (lf 139103322218715) (lf 12482723864) (lf 15637815465)) (node (lf 1396146124410372118) (lf 129758144512202) (lf 119859250413626) (lf 1396146124410372118)) (node (lf 14564270279) (lf 206715971502168) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208351879) (lf 1053955576194228362) (lf 3514795) (lf 11208351879)) (node (lf 120409073868939) (lf 12617996333166656897094) (lf 3309933) (lf 120409073868939)) (node (lf 7315365933) (lf 15101305049) (lf 123155772080156) (lf 7315365933)) (node (lf 35738222026781) (lf 9298226494919463764140) (lf 15369617486) (lf 35738222026781))) (node (node (lf 1171471) (lf 12322848423588720623630) (lf 3391803) (lf 1171471)) (node (lf 123158188490896) (lf 6510288981) (lf 3187075) (lf 123158188490896)) (node (lf 96768768688270) (lf 57731273482311) (lf 15436374118) (lf 96768768688270)) (node (lf 12953551024) (lf 1666395641519816754) (lf 126458467762266) (lf 12953551024))) (node (node (lf 1204243) (lf 62128917192721) (lf 3342663) (lf 1204243)) (node (lf 1026919682631073954) (lf 120960977617050) (lf 113259361976336) (lf 1026919682631073954)) (node (lf 1466419) (lf 132506789404841) (lf 14362001462) (lf 1466419)) (node (lf 47834057990151) (lf 8389566517) (lf 138553901154406) (lf 47834057990151))) (node (node (lf 14429642887) (lf 133605361344659) (lf 3490139) (lf 14429642887)) (node (lf 58827831861259) (lf 139103322218701) (lf 14362001432) (lf 58827831861259)) (node (lf 450585) (lf 1941613) (lf 128655343566906) (lf 450585)) (node (lf 14027399305) (lf 1711436585662906428) (lf 14027399305) (lf 14027399305))))) (node (node (node (node (lf 155659) (lf 50033081294923) (lf 139104597278908) (lf 155659)) (node (lf 50031738724379) (lf 6241853525) (lf 3473761) (lf 50031738724379)) (node (lf 102816082649227) (lf 6510338139) (lf 15704342552) (lf 102816082649227)) (node (lf 1414163272303001642) (lf 110016382146554406048989228) (lf 117660629778496) (lf 1414163272303001642))) (node (node (lf 7305658333200028598407) (lf 7315628109) (lf 3178789) (lf 7305658333200028598407)) (node (lf 14832607389) (lf 14430134471) (lf 3441009) (lf 14832607389)) (node (lf 15906250925) (lf 1089997568963535010) (lf 11678277678) (lf 15906250925)) (node (lf 106115557187757) (lf 1657386792527921232) (lf 119861129461846) (lf 106115557187757))) (node (node (lf 11745222795) (lf 114363102478478) (lf 3350935) (lf 11745222795)) (node (lf 1466531) (lf 123159866687688) (lf 3383707) (lf 1466531)) (node (lf 62126769446929) (lf 15638257863) (lf 102266258800686) (lf 62126769446929)) (node (lf 11953940565911115726914) (lf 16443662515) (lf 126458870415456) (lf 11953940565911115726914))) (node (node (lf 14161207443) (lf 8265082710607389065360) (lf 3440975) (lf 14161207443)) (node (lf 127005338443943) (lf 53332555817037) (lf 131951059927056) (lf 127005338443943)) (node (lf 1089970077883973778) (lf 1630362445917470762) (lf 15435874358) (lf 1089970077883973778)) (node (lf 118210990497927) (lf 1103514964915290292) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 1335431) (lf 99740291179273090748661770) (lf 3162371) (lf 1335431)) (node (lf 14698127515) (lf 14832804051) (lf 3408231) (lf 14698127515)) (node (lf 6862972516324592599178) (lf 6376087631) (lf 10469269532) (lf 6862972516324592599178)) (node (lf 103916399583387) (lf 132507057873101) (lf 126456722931776) (lf 103916399583387))) (node (node (lf 10403045515) (lf 15906480331) (lf 3359023) (lf 10403045515)) (node (lf 10335993998) (lf 1777753) (lf 3391859) (lf 10335993998)) (node (lf 1360113478899417102) (lf 893029) (lf 12885426211) (lf 1360113478899417102)) (node (lf 139100906021037) (lf 132507057660081) (lf 126458199326806) (lf 139100906021037))) (node (node (lf 13892706439) (lf 53331750412361) (lf 3547567) (lf 13892706439)) (node (lf 1417379) (lf 12765570287955625000986) (lf 3506559) (lf 1417379)) (node (lf 132504104607919) (lf 15503777959) (lf 123156980039726) (lf 132504104607919)) (node (lf 1876173) (lf 16309182643) (lf 138553498501216) (lf 1876173))) (node (node (lf 46731190542357) (lf 63228026216531) (lf 3359063) (lf 46731190542357)) (node (lf 11879653543) (lf 53332555767837) (lf 1335320) (lf 11879653543)) (node (lf 16443220149) (lf 130307900334251) (lf 16912449590) (lf 16443220149)) (node (lf 1646665) (lf 1892567) (lf 1646665) (lf 1646665)))) (node (node (node (lf 89070240874630) (lf 129207314800843) (lf 3416479) (lf 89070240874630)) (node (lf 14698111115) (lf 16443482325) (lf 3391851) (lf 14698111115)) (node (lf 3288703019) (lf 1585320401457348688) (lf 113260167282716) (lf 3288703019)) (node (lf 103366643761306) (lf 139104396091565) (lf 117661569302606) (lf 103366643761306))) (node (node (lf 13624369291) (lf 1695823) (lf 3522863) (lf 13624369291)) (node (lf 1581201) (lf 53332287348761) (lf 3375481) (lf 1581201)) (node (lf 97318524510351) (lf 1941733) (lf 14631067738) (lf 97318524510351)) (node (lf 9298010295745849426076) (lf 132506722107568) (lf 123159932829786) (lf 9298010295745849426076))) (node (node (lf 44533509398543) (lf 53331750395921) (lf 3293509) (lf 44533509398543)) (node (lf 1482925) (lf 121510733373595) (lf 9664118800) (lf 1482925)) (node (lf 132504104607913) (lf 7047274569) (lf 12885426230) (lf 132504104607913)) (node (lf 47834058006599) (lf 7852679253) (lf 16913309820) (lf 47834058006599))) (node (node (lf 47832447000599) (lf 133605361361107) (lf 3359067) (lf 47832447000599)) (node (lf 1400875) (lf 139103053766869) (lf 12885426200) (lf 1400875)) (node (lf 450613) (lf 129758144512170) (lf 123157785346106) (lf 450613)) (node (lf 15638012103) (lf 2072701) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 13355835527) (lf 1053962173263995018) (lf 3547567) (lf 13355835527)) (node (lf 8043618171440365453450) (lf 12617996333166656897046) (lf 3342701) (lf 8043618171440365453450)) (node (lf 11879686315) (lf 15101305041) (lf 15369207836) (lf 11879686315)) (node (lf 68723839311931) (lf 9298240007367613317292) (lf 126457662455886) (lf 68723839311931))) (node (node (lf 43433863553039) (lf 12322848423588720590862) (lf 3440955) (lf 43433863553039)) (node (lf 352291) (lf 6510288969) (lf 3375485) (lf 352291)) (node (lf 96768768655502) (lf 1612345848116297798) (lf 15704809578) (lf 96768768655502)) (node (lf 581699) (lf 1666395641519685682) (lf 131956025983066) (lf 581699))) (node (node (lf 1812127763) (lf 132505178595533) (lf 3162443) (lf 1812127763)) (node (lf 1368103) (lf 120960977551514) (lf 117657408552976) (lf 1368103)) (node (lf 63225878470707) (lf 1049465172316979368) (lf 14630469686) (lf 63225878470707)) (node (lf 56630687883271) (lf 112434676543674628493180980) (lf 131957099724906) (lf 56630687883271))) (node (node (lf 117657878806662) (lf 981902380739747986) (lf 3318163) (lf 117657878806662)) (node (lf 90068884532266470469812234) (lf 139103053717661) (lf 14630469656) (lf 90068884532266470469812234)) (node (lf 434201) (lf 68727060930667) (lf 131953878499386) (lf 434201)) (node (lf 15638143177) (lf 1711436585126035516) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 9518817198302440800262) (lf 58829979639883) (lf 139104060407996) (lf 9518817198302440800262)) (node (lf 10537361555) (lf 7852499029) (lf 3490145) (lf 10537361555)) (node (lf 129205167055019) (lf 6510338135) (lf 16107044888) (lf 129205167055019)) (node (lf 1414163272303001626) (lf 110016824868412175078228012) (lf 119859653066816) (lf 1414163272303001626))) (node (node (lf 92368641532038) (lf 100344827939109294114947084) (lf 3309861) (lf 92368641532038)) (node (lf 1269911) (lf 14430134423) (lf 3457393) (lf 1269911)) (node (lf 15906349229) (lf 1089999767986790562) (lf 442403) (lf 15906349229)) (node (lf 106115557187741) (lf 1657386792527921200) (lf 123159664394326) (lf 106115557187741))) (node (node (lf 13892706443) (lf 114363102445710) (lf 3375425) (lf 13892706443)) (node (lf 1859747) (lf 123159866671304) (lf 3408255) (lf 1859747)) (node (lf 106114751783085) (lf 128108608413863) (lf 113261375242286) (lf 106114751783085)) (node (lf 1679561) (lf 134706483716275) (lf 128657893703776) (lf 1679561))) (node (node (lf 12013756563) (lf 8855446076609772716176) (lf 3457359) (lf 12013756563)) (node (lf 127005338427527) (lf 68725987057755) (lf 133050571571216) (lf 127005338427527)) (node (lf 958517) (lf 1630362445917274154) (lf 15704342582) (lf 958517)) (node (lf 118211393151111) (lf 1135041811574325428) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1204363) (lf 120410416455883) (lf 3293443) (lf 1204363)) (node (lf 12550627475) (lf 16443416787) (lf 3424615) (lf 12550627475)) (node (lf 8633913991695816810658) (lf 6376054863) (lf 10940022812) (lf 8633913991695816810658)) (node (lf 102816351084699) (lf 139104127639757) (lf 128655746220096) (lf 102816351084699))) (node (node (lf 11476787339) (lf 14832771277) (lf 3408175) (lf 11476787339)) (node (lf 1286289) (lf 53332287348821) (lf 3424627) (lf 1286289)) (node (lf 1360113478899384334) (lf 958565) (lf 12886237248) (lf 1360113478899384334)) (node (lf 139100906021021) (lf 132506990739664) (lf 131955757547606) (lf 139100906021021))) (node (node (lf 113811198697607) (lf 62128917192783) (lf 3178821) (lf 113811198697607)) (node (lf 1482915) (lf 12765570287955624935450) (lf 3539327) (lf 1482915)) (node (lf 132503030849681) (lf 1044962122311188646) (lf 126455514972206) (lf 132503030849681)) (node (lf 1876181) (lf 1099011914909499570) (lf 15436914790) (lf 1876181))) (node (node (lf 116558702747794) (lf 50033618214931) (lf 3408215) (lf 116558702747794)) (node (lf 15637749927) (lf 53332555702301) (lf 11677319192) (lf 15637749927)) (node (lf 1098981675319574676) (lf 130307900137643) (lf 113262180548666) (lf 1098981675319574676)) (node (lf 5436416071) (lf 16242229462) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 4764917767) (lf 120410416439435) (lf 3449251) (lf 4764917767)) (node (lf 14698373275) (lf 1761367) (lf 3457387) (lf 14698373275)) (node (lf 7315234859) (lf 1585320401457315920) (lf 117658213859356) (lf 7315234859)) (node (lf 102816283967642) (lf 139104127393965) (lf 119860592590926) (lf 102816283967642))) (node (node (lf 13624500363) (lf 44535523139655) (lf 3522871) (lf 13624500363)) (node (lf 1843345) (lf 48934106505241) (lf 3424633) (lf 1843345)) (node (lf 96218744414351) (lf 2007269) (lf 15033720928) (lf 96218744414351)) (node (lf 175926223011888) (lf 1990771) (lf 14630559834) (lf 175926223011888))) (node (node (lf 10035389073414974177288) (lf 62128917192777) (lf 3342661) (lf 10035389073414974177288)) (node (lf 1876141) (lf 120410684874907) (lf 102264245534736) (lf 1876141)) (node (lf 8855234388183685070992) (lf 7047274537) (lf 548918) (lf 8855234388183685070992)) (node (lf 56630687899719) (lf 7852679221) (lf 131956831289446) (lf 56630687899719))) (node (node (lf 10256777027746147745798) (lf 120410819158163) (lf 3391835) (lf 10256777027746147745798)) (node (lf 58827831877675) (lf 139103053766861) (lf 548888) (lf 58827831877675)) (node (lf 532535) (lf 129758144315562) (lf 15369453626) (lf 532535)) (node (lf 14564335817) (lf 1711436585663037532) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 11208417415) (lf 5436448843) (lf 3383707) (lf 11208417415)) (node (lf 51131384569883) (lf 12617996333166656798742) (lf 3285391) (lf 51131384569883)) (node (lf 12684992683) (lf 1859683) (lf 126454307012636) (lf 12684992683)) (node (lf 68723570860061) (lf 1974385) (lf 131955220676686) (lf 68723570860061))) (node (node (lf 9731956871) (lf 114912858300559) (lf 3473723) (lf 9731956871)) (node (lf 811043) (lf 6510288921) (lf 3391869) (lf 811043)) (node (lf 96218677297294) (lf 1612345848116297766) (lf 16241680498) (lf 96218677297294)) (node (lf 614467) (lf 1666395090623021106) (lf 133055537627226) (lf 614467))) (node (node (lf 5570453523) (lf 132505178595529) (lf 3342667) (lf 5570453523)) (node (lf 56628540153895) (lf 120410617757850) (lf 119856431841296) (lf 56628540153895)) (node (lf 102816485367955) (lf 1080992018976014504) (lf 15033172022) (lf 102816485367955)) (node (lf 98531217785703672605851654) (lf 139104664576181) (lf 133056611369066) (lf 98531217785703672605851654))) (node (node (lf 5972893705) (lf 1089988771796639890) (lf 3375457) (lf 5972893705)) (node (lf 102816082665643) (lf 139103053652125) (lf 15033171992) (lf 102816082665643)) (node (lf 532505) (lf 68726792478797) (lf 133053390143546) (lf 532505)) (node (lf 14564270217) (lf 139104664395965) (lf 14564270217) (lf 14564270217))))) (node (node (node (node (lf 1138823) (lf 50033081278475) (lf 1139544861982818492) (lf 1138823)) (node (lf 10537361547) (lf 102762974726248130400632852) (lf 3514795) (lf 10537361547)) (node (lf 129204361715851) (lf 6510338127) (lf 16241279000) (lf 129204361715851)) (node (lf 1414163272302936090) (lf 110016824881924623227781164) (lf 123158187999296) (lf 1414163272302936090))) (node (node (lf 109962438246537) (lf 14027432139) (lf 3326245) (lf 109962438246537)) (node (lf 1269903) (lf 14430036119) (lf 3482023) (lf 1269903)) (node (lf 1433647) (lf 827491) (lf 1335350) (lf 1433647)) (node (lf 139101174472891) (lf 1657386792527724592) (lf 14362124374) (lf 139101174472891))) (node (node (lf 113811198697611) (lf 113813011087502) (lf 3473729) (lf 113811198697611)) (node (lf 10773348927599370633250) (lf 1794139) (lf 3441023) (lf 10773348927599370633250)) (node (lf 106114751783081) (lf 15504007367) (lf 117659421818926) (lf 106114751783081)) (node (lf 1745097) (lf 16309313747) (lf 131956428636256) (lf 1745097))) (node (node (lf 14161240211) (lf 1728595) (lf 3277139) (lf 14161240211)) (node (lf 1035923583082487970) (lf 53332555816989) (lf 138548129792016) (lf 1035923583082487970)) (node (lf 12685058227) (lf 1630361895557480490) (lf 16107044918) (lf 12685058227)) (node (lf 127007486173319) (lf 1990887) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 1335435) (lf 129206509478091) (lf 3326211) (lf 1335435)) (node (lf 14698111123) (lf 14832836821) (lf 3457383) (lf 14698111123)) (node (lf 8633859947400709554314) (lf 1843297) (lf 10469425180) (lf 8633859947400709554314)) (node (lf 103366643826858) (lf 139104127639725) (lf 133053792796736) (lf 103366643826858))) (node (node (lf 13624270987) (lf 15906513101) (lf 3440943) (lf 13624270987)) (node (lf 1581213) (lf 48934106603545) (lf 3309941) (lf 1581213)) (node (lf 1360112928808026126) (lf 1876195) (lf 13825761358) (lf 1360112928808026126)) (node (lf 139101174472885) (lf 132506990739632) (lf 133055269191766) (lf 139101174472885))) (node (node (lf 13892968591) (lf 53331750412305) (lf 3227973) (lf 13892968591)) (node (lf 1417385) (lf 12765570287405265141786) (lf 9663873040) (lf 1417385)) (node (lf 106114751766673) (lf 1908841) (lf 133052584837166) (lf 106114751766673)) (node (lf 125358554317000) (lf 2007157) (lf 16241279077) (lf 125358554317000))) (node (node (lf 1237015) (lf 102157552558725185994768402) (lf 3424599) (lf 1237015)) (node (lf 11879653513) (lf 68725987057693) (lf 442392) (lf 11879653513)) (node (lf 3691405335) (lf 129207851638955) (lf 117660227125306) (lf 3691405335)) (node (lf 14027399367) (lf 7852597337) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 10134610055) (lf 981897982156300426) (lf 3482023) (lf 10134610055)) (node (lf 120409073868947) (lf 47834326425623) (lf 3244397) (lf 120409073868947)) (node (lf 7315267629) (lf 1585320401323098192) (lf 119857237147676) (lf 7315267629)) (node (lf 1548349) (lf 8855504637150434525356) (lf 123159127523406) (lf 1548349))) (node (node (lf 42333143965709) (lf 12322848423588720623686) (lf 3359035) (lf 42333143965709)) (node (lf 1843393) (lf 5973401625) (lf 3449251) (lf 1843393)) (node (lf 96768768688294) (lf 1892455) (lf 1876131) (lf 96768768688294)) (node (lf 12953559217) (lf 1666395641519816786) (lf 15369715802) (lf 12953559217))) (node (node (lf 14027202705) (lf 53331750363153) (lf 3162439) (lf 14027202705)) (node (lf 1876149) (lf 120960977617098) (lf 105562780467216) (lf 1876149)) (node (lf 8855301943827363070096) (lf 132506789404873) (lf 13825065014) (lf 8855301943827363070096)) (node (lf 56630687948871) (lf 8389566549) (lf 133056342933606) (lf 56630687948871))) (node (node (lf 14429642899) (lf 120410953375891) (lf 3473755) (lf 14429642899)) (node (lf 58827831894059) (lf 139103322218709) (lf 13825064984) (lf 58827831894059)) (node (lf 450601) (lf 129207784521898) (lf 126456320278586) (lf 450601)) (node (lf 15638077641) (lf 1711436585663037500) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 13355901063) (lf 6241787981) (lf 3490065) (lf 13355901063)) (node (lf 12684861595) (lf 14564384967) (lf 3375473) (lf 12684861595)) (node (lf 15906218155) (lf 63229100089443) (lf 131951865233436) (lf 15906218155)) (node (lf 68723839311901) (lf 62129722695729) (lf 133054732320846) (lf 68723839311901))) (node (node (lf 11745239183) (lf 113813078204559) (lf 3506491) (lf 11745239183)) (node (lf 1368227) (lf 123709622509769) (lf 3416479) (lf 1368227)) (node (lf 1450033) (lf 1612345298024710182) (lf 16912769148) (lf 1450033)) (node (lf 680003) (lf 16443662563) (lf 138553095848026) (lf 680003))) (node (node (lf 10403111059) (lf 132506252353743) (lf 3457357) (lf 10403111059)) (node (lf 56628540203047) (lf 1810525) (lf 123154966773776) (lf 56628540203047)) (node (lf 133603213615283) (lf 1925227) (lf 827446) (lf 133603213615283)) (node (lf 118211393167559) (lf 139104664330421) (lf 133057014022256) (lf 118211393167559))) (node (node (lf 1269787) (lf 1089990970819895442) (lf 3408225) (lf 1269787)) (node (lf 102815948431499) (lf 8265136760400524181660) (lf 1875992) (lf 102815948431499)) (node (lf 335897) (lf 68726792478765) (lf 138550948364346) (lf 335897)) (node (lf 8560262142083443769480) (lf 139104597410012) (lf 8560262142083443769480) (lf 8560262142083443769480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x178e26f81410a95 0x90a2f2c1f5039d 0x14022f3c24703de 0xaf428245e9857a) (w 0x17a42e145eb8b8e 0x17b625b84b48bd3 0x128e25a84b70945 0xfc225ac4b70901)) (q (w 0x130420445ef86a2 0x130c26045f1883a 0x17ce204847d0983 0x130c21b45f5862a) (w 0x175412c84e08bef 0x123e20b848e8bf3 0x130425945fb867e 0x13e2260c5ef0812))) (q (q (w 0x84c16b45fd857a 0x179611385e48bff 0xe1422784b1092d 0x121c20f43858386) (w 0x113e082813c883f 0x13f224bc0df0251 0xb9c28f44b1856e 0x132c20446018b76)) (q (w 0x180e12c83148997 0x168e18183050b45 0x168c2d283090b65 0xc5415885fc8c0b) (w 0x30c0b080128c0f 0x7cc1a2835a8c13 0x47408f8400868b 0x11162fb84448c17)))) (q (q (q (w 0x16142c382f10b21 0x17de1c483ac85e3 0x183625e84bf08fd 0x155a307c5310025) (w 0x12ea308c541009e 0x121c2424613883a 0x11ca224c449090b 0x185623e84738986)) (q (w 0x10e220cc419087d 0x106423c443f897e 0x185e29980128833 0x4a30cc53f0025) (w 0x14d4009461b8a5a 0x70c20884548c3b 0x9dc0094455884e 0x131e26384088c3f))) (q (q (w 0xbde17c82f7039d 0xbe62a4804f0b29 0x152630b80450b29 0x165a310c4170861) (w 0x4a311c61d008a 0xc142988593008a 0xc342d246258c46 0x1896312830d860e)) (q (w 0x189e2cb804f0a95 0x160a30fc61f05b9 0x151a2c1c587060a 0x189c1828593009e) (w 0x18ae15382468c53 0x4a29bc5370025 0x16da316c08f0126 0x16fa2dbc5c10606))))) (q (q (q (q (w 0xffa317c5cb0606 0x11ba318c333066a 0x130c2354633896e 0x18d6293801288d7) (w 0x102421884a70991 0x10ca31bc12d0863 0xbd40e744338836 0x18ee15885588c73)) (q (w 0x11ac23e463d8aba 0x190625f84bc8c7f 0x161e2ae81750b0d 0x4e2321c04f0155) (w 0x11340e14645809e 0xccc19a84008c8f 0x174c29f80d88c93 0x31c20884268c97))) (q (q (w 0x109e03182d88823 0x6d2326c1a70321 0x25405544498892 0x15cc182856e8c9f) (w 0x11402185448ca3 0x24404686168ca7 0x10c0554655812a 0x23400946578122)) (q (w 0x52c0dc46598122 0x118626184608cb7 0x12fc23a465d88fa 0x118e25b846288eb) (w 0x4a32fc5230025 0xc7c2e246618a5e 0xebc0fb835a8cc7 0x7ec1d946658762)))) (q (q (q (w 0x89c132466783ea 0x19a6122824703ea 0x14642e582e90b65 0x9741ab81fe8cd7) (w 0x71c0e4826483ff 0x1246261849086af 0x61a336c1e70489 0x12dc256466f81ee)) (q (w 0x91c113821a8ce3 0x12a233ac2450ce7 0xde41d744c38986 0xb7411482188cef) (w 0x19ee027867985b2 0x8a33ec12705f2 0x12c009467f83ca 0x156c06f85b88d03))) (q (q (w 0xfe430984a88d07 0x184e0ad819d0772 0x4c342c1e5048d 0x184e17786128d0f) (w 0x8fc180828f0551 0x9dc16e82d9041a 0x13da344c077011e 0x1dc009468b857a)) (q (w 0x2ac10a868d80f2 0xfa426d468f85ba 0xccc1cc44db89ca 0xfac1f485d68733) (w 0x16ac1f385ae89cb 0x2bc34444e589ca 0x175e022804b0026 0x1a3e05582a50d1d)))))) (q (q (q (q (q (w 0x1a4633482d50551 0x654349c11d021d 0xb434946958322 0x16ca349c191032a) (w 0x102a34bc5970616 0x10426a440b8972 0x175c2c746998ada 0x12fc255469b8b7a)) (q (w 0x23c13b86788957 0x10c02485b30c3a 0x152c119830b061a 0x9dc33e430d8c4e) (w 0x15140248661011e 0x16c2313c65305f2 0xee2329c4e507a2 0xfb233ec41d0952))) (q (q (w 0x5e427e469d876a 0x13ea350c55d0d3f 0x13cc05784f70d12 0x186c27585d68d13) (w 0x11427b46a38cc2 0x1a2634485490d46 0xc0c344804b09ed 0x5e40ba86a1060e)) (q (w 0x1a8e1da833707da 0x14fc2d885d70b21 0x162a29fc62f0b42 0x14e42dc859b0bae) (w 0x5e435184f907d6 0xc14183830302ea 0x5d42c646a38d42 0xf440ba853e8d4b)))) (q (q (q (w 0x14f434d859e8a7f 0x5d40bc84f907d2 0xc1418383030d46 0xfa42b4469b8d42) (w 0x5f427746a38ab2 0x175c353c55302fb 0x1564293855b0aae 0xc0c18383050d36)) (q (w 0x7bc0f445d78d42 0x1c006807a8d37 0x10fe21f848a8d53 0x156427cc17909f1) (w 0x128632084a08d57 0x912356c6a90155 0x109c05546af803e 0xc143504427811e))) (q (q (w 0x90a359c6ab0d63 0x44234dc2470d36 0x12fc21646b58236 0x4f435a813a8d6f) (w 0x1aee14583008d73 0x1af605f80c10279 0x5e427946b98d72 0x1116222818689e7)) (q (w 0x1a9c279c17509e5 0x1ad408e81b90d7f 0x52c33446b58222 0x1ad409c80570172) (w 0x91c12282d50552 0x23c045801303ca 0x1a3c0528093012a 0x29635985d70d7a))))) (q (q (q (q (w 0x184a073c0bf01cd 0x1434294831f07a2 0x14ec29385390a7a 0x184e30c861d0026) (w 0x39c33f81f9004d 0x54c0d981b881cf 0x39a0d9c0cf01a2 0x9140d9807904c2)) (q (w 0x254047861303ca 0x1acc1f483eb0126 0x2962eb80af014a 0x30406181950c25) (w 0x1a3c03c8077001e 0xfa41f585d70156 0x2cc34841f98d66 0x184c03c81e5048e))) (q (q (w 0x24c04a808f014a 0xfac2eb80af03f2 0x1592052c6b307d2 0x29435f41f98d4a) (w 0x9860ba8580814b 0xc1c2ab45d7860e 0xc1c2e546138aba 0x25416c46698b42)) (q (w 0x1a460bc84f68cff 0xd416e46b5860e 0x1b0e35a869e8d83 0x1652052c0a50c26) (w 0x1a5e34b8303060e 0x156c362c17909f5 0x1612364c3030d8f 0x1b2435046cb82ea)))) (q (q (q (w 0x19d2052c0a50d9b 0x9740e7467583ca 0x8c4120839b0d9f 0xb7416d82a304e2) (w 0x1b4e0ad81888da3 0x110236ac0df025d 0xde41fd441b8836 0xbbc0ce83710883)) (q (w 0x16a42d885150646 0xc1412381e503ce 0x1b661e883f88daf 0x144c36dc2ef033a) (w 0x4c36b86dd8cd2 0xc1c052808f0116 0x67428b46d7876a 0xde430b83f7010a))) (q (q (w 0x91c1b881e507a2 0x18bc34b83eb0646 0x29436b86050b6e 0xfe236bc3b50606) (w 0x1b1236fc2ef033a 0x22c36e46e18606 0xc436b86e10426 0x12ec0608307014a)) (q (w 0x145236bc437083a 0x160a36ec5130d1e 0x1a3c13046e182ea 0x16c2370c0af0dc2) (w 0x1b7436d85a10d1e 0x1b1418283070dc2 0x12ec06083030dae 0x16e236bc437083a))))))) (q (q (q (q (q (q (w 0xbe601c82f90daa 0x5d40bc80490d11 0x99c16e82130a8a 0xc0c052853f0776) (w 0x187a29fc305060e 0x14fa30fc2130096 0x10ec20a84ad02b6 0x10b436b83eb05f2)) (q (w 0xc1c07984390826 0x12c2a2453f8606 0x14fc04780130092 0xfac17c802d0182) (w 0x10e4209842d0dae 0x14fe181830701e6 0x47c191821306e1 0x37c08585cd0b36))) (q (q (w 0xbe429f8127025e 0xc1c18180a507d6 0x6041da80f30182 0xe421c8413085a) (w 0xdc217cc6d7005a 0x47c1dc853f863a 0x37c109810b0ca6 0x18a42c98127025e)) (q (w 0xc1418380a50c0a 0x56c0c080f30182 0x12b421c8413085a 0xb401c843b082a) (w 0x187c348443b8dae 0xbe617c843a895b 0x66c28980af0b01 0xb430f8669033a)))) (q (q (q (w 0x10ee0608307014a 0x151615286c10025 0x10ec055807900ee 0x2bc2c2443b8182) (w 0x18bc0ce819b0a2e 0x160a21dc3030876 0x6740cd8515015e 0x60c03f843b0b62)) (q (w 0xc140ad82f90da6 0xd1c19142f981e6 0x8c411683710482 0x1a40c880a30602) (w 0xb7416d828b04fa 0x164c2b78213012a 0xc1c05286050b52 0x2cc2eb40a3860a))) (q (q (w 0x187c2b6810500a2 0x2400680770156 0xbe40518307014a 0x12b221dc0c1076a) (w 0xc1c05280ab005a 0x3041da82f90146 0x12b403c8544895b 0xed417c80a30876)) (q (w 0x12c342443b8182 0x23c2b680130426 0x29421d80950062 0xed417c80a3060e) (w 0xbe618186c50182 0x42c009804f0d09 0x1b4404a8031011e 0xc8c1098371023e))))) (q (q (q (q (w 0xfac2b085570877 0xbe42ad85590182 0xc1c18180a5076a 0x12c31242f9860a) (w 0xe6c0e7825d0486 0xf1c1b8811f0462 0xb7416d827904e6 0xcea139c0a50426)) (q (w 0xfec1f783790a7e 0x12ec24583170dbe 0x10e420e841308fa 0x61c0e88249086e) (w 0xbbc0ce82470486 0x194430785150096 0x254018808f0116 0x16bc109827300fe))) (q (q (w 0x2942d485b10b26 0xbe427280f3060e 0x174421d4273860a 0x29413983e90b3e) (w 0x139419b80c1060e 0x16f2139c30505f2 0x9cc1f7c60507d2 0xdda139c30305f2)) (q (w 0x174429e82130646 0x37c19f42f98b3e 0x4f424485470877 0x12ec0e88021083a) (w 0x67402583fb048e 0xb7c32885150c1e 0x254047808b0126 0xf1c1bc82dd05ae)))) (q (q (q (w 0x84c1bb8375063a 0xbe41f485b10b26 0x1394351833707de 0xc141838303014a) (w 0xb7c1fa42f984e6 0x23c20e82db0976 0x12c1dc86250952 0x194c2ac824702b6)) (q (w 0xc8c1bc8337068e 0x84c1bb8375063a 0x14c42d885930146 0xc1418380a50b52) (w 0x28e17c83b504e6 0xf1e062832f0645 0xddc10986b50c25 0xed405183eb078e))) (q (q (w 0x1b1c17c80a504e6 0xdda051c6a10606 0x91a052c0310066 0xf442e442738426) (w 0x47c36842f987d2 0xf1c109837706e2 0x98a244c3eb07d2 0x122e1d783b103ee)) (q (w 0x12a6016802f06ed 0x12b612c81410751 0x111a272c38906e5 0xa4c17f4447882e) (w 0x41409c4531880a 0x111e22384a48a7f 0x184a252c5310801 0x3bc01345318d22)))))) (q (q (q (q (q (w 0x3be14f802303fa 0x14c20fec38907fd 0xc0c18386c70426 0x1b4c278429f8d42) (w 0x187a298c07f012a 0x14c42a2c68f008a 0xe8c24f841d086e 0xe24282835104b2)) (q (w 0xddc1b880f306f2 0x13ac27b84cf078e 0xfac0bc85070a02 0x1a1a21bc30707d2) (w 0x1a7a298c08f014e 0x10de14f80a3086e 0x10dc34f830509f1 0x24c29844378166))) (q (q (w 0xc1c2c084f98a8a 0x5d434f85830a5a 0x155a21bc437053e 0xc142ac852709f2) (w 0x10dc14f855d060e 0xbcc31c429f8d9a 0xb7227cc2d7086f 0x78e15181e30c5a)) (q (w 0x14b604b827705b9 0x14c606983e30c15 0x58a2a2c29107c5 0x151e34981930352) (w 0x10da2acc09705b1 0x15be12382d703be 0x10f42c1c4a70929 0x3dc36983670b3f)))) (q (q (q (w 0x16be2e485730b53 0x16f6202816b07fd 0x175e08f81230271 0x48608e81210271) (w 0x4e2302c5d7080a 0x74074460f81d6 0x3ae09c813d01d6 0x24c04785370add)) (q (w 0x79415380ab0546 0x14d418185328a6f 0x1ae4018813c8a67 0x14dc366454b8a96) (w 0x78c0e7456f8146 0x14d629a85c103c7 0xc1c297859903c5 0xb5c17982f50a6a))) (q (q (w 0xa8c051856f0d2e 0xffc0b583e283c7 0x724151c22b080a 0x1a5c10c859905a6) (w 0xcc1f4829f0146 0x72411482a28a5f 0xa7c05185b70436 0x10fc36942a387d2)) (q (w 0xc7c06f80f7067e 0x14f435e85230a52 0x4c29d85270a72 0xc1c29781e50caa) (w 0xfa41f5829f0606 0xa8c047807f03a2 0xa9c05581e30066 0x842d7854a867f))))) (q (q (q (q (w 0x170c2e4861d063e 0xcfc04a85c50aba 0x80401982a3011e 0xa9c055807f03c6) (w 0x78e1f483eb053e 0x150c21e815b0309 0xeac24a8139082e 0x4941cb83610222)) (q (w 0x100c1ff819706f2 0x1e415485e50522 0x25403f829f0016 0x91410680a30c62) (w 0xb5435083070a5e 0x80401982a305a6 0x1af432f433f83c6 0xa8c047833f0026))) (q (q (w 0x5e4278433f8066 0x1fc19f85a9087f 0x80401982a3012a 0x140e0bc8502867f) (w 0xd9219fc29f067e 0x105c2a6849501ee 0x4441d5843d0272 0xde40928397030a)) (q (w 0xa4420183ff032e 0x1a340ad82a90bca 0xa7c18f85390aee 0x18c404a807f07d6) (w 0x14bc122820d0146 0xb4c16a86a1060e 0x78c10080330546 0xcfe14f8503067e)))) (q (q (q (w 0x3dc1b2859f030d 0x4441d581390a9e 0x65c1bc8125072e 0x1794148840307fe) (w 0x14f42be868d0552 0x1fc1f4829f0bba 0x8340518631012a 0x1a84183852f048a)) (q (w 0xcc15182d305aa 0x19ba291c1e30402 0x4e420b8541087a 0xd8408883ab092a) (w 0x65c1bc8125072e 0x1794148840307fe 0x1544346831f0552 0xcfc2b285270ac6))) (q (q (w 0x14bc10682450a46 0xb5431886a1060e 0xcc151809505a6 0xfac14f80a300fe) (w 0x156a151c20103c6 0x157434782d58606 0x1a4219fc5270c26 0xcfc18386c90d1e)) (q (w 0xa8c19f869f0546 0x10f625f8492882f 0x105c24ac17909d5 0xb72151c2a3067e) (w 0x1ad219fc0ab054a 0xa8c1238613048e 0x91c309869f03c6 0xe5a0f1c1e30546)))))))) (q (q (q (q (q (q (q (w 0x78c35942a38756 0x105e20d818283c7 0xd9c09586b70925 0x6b40d380b88a47) (w 0x127c256452f8326 0x4ac215841d06a2 0x10405c45358282 0x6b42cd81a70a87)) (q (w 0xc0c18386550326 0x78c05185c30aee 0x78a2a5c00907d6 0x19e434b454d8a86) (w 0x6b403481a70a9a 0xa7c05186950326 0x1536008800d024e 0x10dc2bd86670551))) (q (q (w 0xb7416c8141047e 0x15b42ba869904ee 0x78c051854d0ae2 0xc0c09f86ab00ee) (w 0x19542b8454d860e 0x24181854d011e 0xe406f812d0d3e 0x1536355854b03c6)) (q (w 0x154402086590a5d 0x24008854d0c26 0x1a02297c1e30146 0x149e2938613008a) (w 0x15ca2a3c3e90a8d 0x1142a3856d060e 0xa7c05180130056 0x2540ca454d83c6)))) (q (q (q (w 0x30c29985290a9f 0x188c18185488a53 0x14ce34b82330096 0x1534183804b0ad9) (w 0x152629481e30ae6 0x14cc2a480950a8d 0x14a40f1829f0146 0x8a42a182188a67)) (q (w 0x78c14f82dd05b2 0x69c0d686cd001a 0x28c349819300d2 0x14cc29481e3053e) (w 0xd820d6c6ab024e 0x15ec10083ad06f2 0xd4413b82dd047a 0xcf42b8856d069e))) (q (q (w 0x37c1818307063e 0x6b42a885730afa 0x124c2a583e903c6 0x1054246842d0826) (w 0x49c299852f085e 0xc0c2b944158d56 0x10be047808d0ae2 0x1aac07b8533082a)) (q (w 0x1592294c0f3024e 0xa7c29485038a06 0x14be14f85028a53 0x136c1d685350bbd) (w 0xd9c1b2831f06f2 0xb1420981fb0926 0xfa401c86d5085a 0x28c17982010a52))))) (q (q (q (q (w 0x8fc154823d0082 0xa7c16c82290432 0x1dc16e81e3001a 0xeb226dc6ab04ee) (w 0xc5c1b285f906f2 0x1074209847d0926 0x175218bc42b085a 0x4ac09f81410766)) (q (w 0x138421b81fb062e 0x78c01c80a30b9a 0xeca18bc2ab05be 0x7ec2918567027e) (w 0x134c162831f0a6a 0xe418b84db0d46 0xbcc100852907d6 0xaa411e80410146))) (q (q (w 0xb641148219047e 0xb740f1800d053e 0x1a84355827700ee 0xc0c2dc40418a5e) (w 0xb542ae423d8b86 0x10602086cc85ab 0x1b4c2e4830307dd 0x1b5421684130872)) (q (w 0x1fc047823d05aa 0xfac0f180390082 0x10629486ab07d2 0xa7c20a81ad0af1) (w 0x1012020c041085e 0x47c29881ad8526 0x43c06a811d0c16 0x28c00680110082)))) (q (q (q (w 0x49c35583e9053e 0x4c02586c28083 0x1b0a051c1e30a4e 0x28a06ac1e3008a) (w 0x10429380d5092a 0x5e4276404183c6 0x189c308804f0147 0x1041868303060e)) (q (w 0x1060f1829f0d56 0x10206ac4b908b5 0x84c16e40418d62 0x654060869483c7) (w 0xa7e0d38402847b 0x2aa16ac37b07f5 0xe9a186c04b003a 0x12dc246431786f6))) (q (q (w 0x104e027824287df 0xb620efc1df0481 0x23c05544158452 0xec4078835a883b) (w 0x160c1b2442b875a 0x10be2758012885b 0x70c002840b0899 0xff40b583e48817)) (q (w 0x326064801287cb 0xffa1fec455018d 0xcbc190444d8522 0x112622483108643) (w 0xb7222ac2130481 0x17cc1884415882a 0x124e23a84c488b7 0xc0c17284090592)))))) (q (q (q (q (q (w 0xfa41f58322892b 0x80c103840a8647 0xb5c01982188407 0x2540c8420785b2) (w 0x13ae0a983ae89b7 0xc52276c37b06c1 0x102a291c29d0c7e 0x63a134c26d04d2)) (q (w 0xb32205c16902d6 0x183c09e452785ca 0xb2c30a83108a53 0x103c221845c8a5f) (w 0xdc222ec0050416 0x12d41884531871a 0x9341d1446f88de 0x92e1258314896b))) (q (q (w 0x116a299c4c50811 0xb9422d453585de 0x12f425f84c48a87 0x151e1fa84c58812) (w 0x12f425f847f0621 0x152602280aa897b 0x11c2051c0a30a81 0x106c2664471890e)) (q (w 0x10d20c4c4090312 0x6c12044358896 0x6740c2401b8486 0x112e2648408830b) (w 0x12fc29944c9894e 0x90400d81e8897f 0x15361a8833a8a97 0x15be24086330535)))) (q (q (q (w 0x10e60c384bf0871 0xe12229c4530385 0x121c23c4117822e 0x11e604c82dc870b) (w 0xdcc1b88035042d 0x118e231848c890f 0x1192246c5f30625 0x124c16544658992)) (q (w 0x31419044938812 0xf8e19a83e28643 0x58a192c0c50649 0x30408541638186) (w 0x436060810c8217 0x43a088c0c10221 0x2fc074410f8182 0xd16198834481d3))) (q (q (w 0xe5a1f0c33507c1 0xcc41ae43978666 0xe6e199839a86bb 0x15121adc33106b5) (w 0xa4c1f244bf866a 0xc8e062832287cb 0x82a1edc32d07b5 0x6f4104420b837a)) (q (w 0x3ee05d80fa8413 0xe0a1c3c32b070d 0x6fc13743838656 0x6ee0dd81dc84df) (w 0xa8a0eec1e103fd 0xc0c29341e18666 0x3ae35e80ea83ff 0x181a151c1bd08b9))))) (q (q (q (q (w 0xa84077445d8b46 0xa86182852281df 0x150a101c1bd0405 0x6fc13444c98606) (w 0x9a6181852e837f 0x12206c40d0009 0x108c0634005881e 0x31e21280c6881f)) (q (w 0x8920e1c4510385 0x11a4143422588be 0x10262668408850f 0x892143c4b7050d) (w 0x12e422b4225894e 0x109625c84288847 0x10820e1c49d0385 0x11ec206442188f6))) (q (q (w 0x10a623d8452881b 0x4a002c4430009 0x33400940bf817e 0x3160628012819b) (w 0x4a060c0c10025 0x32c00940c38186 0x110e29c80128197 0x4a228c53d0025)) (q (w 0x14ec00944538a1a 0x2e00580d88027 0x362007c00f01b1 0xcbc19240118022) (w 0xc96076834481b3 0x78219ac33507c9 0x8405f41e1845e 0x33c1ad83b2868b)))) (q (q (q (w 0x6121f2c3990246 0x2c06141858106 0x11d42994457801e 0xd4c1aa83fc88bf) (w 0x11a6018810e86a7 0x11ee00680670479 0x914120802f0435 0xecc0918398893b)) (q (w 0x4941cb44a7875a 0x119411c44b78806 0x12e6016810e88cb 0xb62266c1a70809) (w 0x58a286c07f04ce 0x148e0c9818f011a 0xbc00381e90489 0xa34201402f8436))) (q (q (w 0x14be08f839a8a4f 0xa6a29cc37106ee 0x6405f453b80e6 0x150e1c484868a7b) (w 0x4641c184290931 0xe0e04a82da8233 0x12661be837f07f9 0x14e225bc4b707fd)) (q (w 0x5ac20245398426 0x10140b583e28a8b 0x8a41b8416b87fe 0xbec17e81ce8aeb) (w 0xb160e482c485f7 0x113217ec4110935 0x11360b58411851e 0x126e0f981ef0759))))))) (q (q (q (q (q (q (w 0x15de1d881f7075d 0x5961f8816507b5 0xf6e1c48391040d 0x9ba2bcc24d0be9) (w 0x1761dc83b700ba 0x9be1c5821106e1 0xe8c1d48223022d 0x12f41fc411786a2)) (q (w 0xe8e0b483e28447 0xc421d4c1a70325 0x59c0b144bd8ade 0x6542bec1930adf) (w 0xb160e282c48b33 0x7d60fa81fb0bed 0x7ee16d806704f9 0x64a23dc06908f5))) (q (q (w 0x5aa080c1a30202 0x86416d416b8722 0xddc118852e8433 0xe2c1b8439186e2) (w 0x7ee0fd82d68a5f 0x14c22cfc19b0369 0x6ac20245318422 0x66c22445a3871e)) (q (w 0x112609284028337 0x16a6118822b05ad 0x10022d7c22d039d 0x68c0dc45b78726) (w 0x177614485fe8b9b 0x6ea106c20d03f5 0x1415184590382 0xb2c00a802900b6)))) (q (q (q (w 0x1614d82990592 0x82a02dc11f0215 0x17fa0e0c64701aa 0x14ea146c293051a) (w 0x72410642a38566 0xa6400a81ba841b 0x9ac00241bb8536 0x11660168242800b)) (q (w 0x14ba29dc28f0bb9 0x71c17f452f841e 0xd5406e833c8bbb 0x9e404b82dc81bb) (w 0x179611583ac86ab 0x77a303c25b0d9d 0x10440e741df84ba 0xf920fac38903ea))) (q (q (w 0x179425343e58456 0xf961f2842a8823 0x6522f2c35909d5 0x182c087416182c2) (w 0x183e0c881930786 0x11f423584730009 0x10a425740058622 0x9d613a82d88c23)) (q (w 0xe5a0b5c1c902d5 0x9ac14d46138392 0x188e13582988c3f 0x100a0c3c419030d) (w 0x48c200441987ba 0x88e17782228c4b 0x13ba0cdc2e50335 0x21431a4627857a))))) (q (q (q (q (w 0x18b615b84ee8c53 0xfea317c1050329 0x21c3144631833a 0x18a60848194810f) (w 0xc5a31cc0770c75 0x25416e4447888e 0x64c0b381948c77 0x4400786348ca3)) (q (w 0x52c09b46538ac2 0x197e17382688cb3 0x4e2329c00b0ca5 0x4140c94667829a) (w 0x14a4074813c8cd3 0x1a060b384028cdf 0x1a1e16d806705ad 0xb620a6c14d0275))) (q (q (w 0x912144c28f0512 0xc642ae428f809e 0x19ce339828e8633 0x18d2344c15f031d) (w 0x85a346c091011a 0x1a3e1bb83730456 0xb0616081c70585 0x194a161c61102c9)) (q (w 0xfac31e46118ac2 0x1a4e1a580e88ca7 0xa9e00f82a700f5 0x4da34ac0ed01d1) (w 0x684308469781c6 0x1940c746998346 0x10dc16c46b18326 0x1ad60b481628d67)))) (q (q (q (w 0x172a35bc4330255 0x1dc20e44ed89da 0x1af603080c2883b 0xb7416d828b0b5d) (w 0x2e60a580b88b5f 0x16620f7c1ef0b5d 0x111c2cf46c18206 0x2fc09e44478286)) (q (w 0x6640da459f8182 0x6540d08162836b 0x37c09646c38326 0xddc02d83708d8f) (w 0x91c0f7824280b7 0x100411882fe83df 0x8b413246c98806 0xeee25583ba8d9b))) (q (q (w 0xe6a094c4330251 0x18c05544ab824a 0xa2c16d46cf811e 0x9f223cc47904fa) (w 0x37c2e146d18516 0x129c0f982448da7 0x149c35944a784ba 0x19b2179c1c705e6)) (q (w 0x7cc0f445278096 0x1ace18f83b883e7 0x1b561b9822b06ed 0x18da218c431025d) (w 0x1b4c2ae463781be 0x1b5e17783108da7 0x64a36dc0950325 0x12ae36a83730956)))))) (q (q (q (q (q (w 0x114220bc4170811 0x11462e8800f0016 0x1b761bc82df0999 0x1b7e0a381450015) (w 0x2c06080bf026d 0xac29e46e1801e 0x9a2015c139026e 0x10142b5426984d6)) (q (w 0xaa29ec2df05d2 0x4437046e38d62 0x1b8e37181928dc3 0x1014200829307c5) (w 0x1b9e024861a8dcb 0xebc1d9822f0731 0x1b9e02186e68dd3 0x186e04680910c35))) (q (q (w 0x148a375c06905b9 0xa2c13d46ed8356 0x6b60d683e284f7 0x64a224c44907fd) (w 0xf82377c0fd0242 0x9642ce41ad835a 0xb9c29043e1849e 0x23430e452185ca)) (q (w 0x13a22cec5730122 0xaf427d46f1857a 0x15cc17385108de7 0x1bde23082388deb) (w 0x8da37cc389075d 0x1240554237840a 0x19ec20e46fb80f2 0x25437d80c104ee)))) (q (q (q (w 0x64a20ec1050206 0x1af4055467b814e 0x145c17785be8dfb 0x11bc30f45218a42) (w 0x1bfe18f856288df 0x414118c231072d 0x1a3a380c4030802 0x4141bb4703820a)) (q (w 0xf9c06c834c8e0b 0xd36290866a81b3 0x8c620082310805 0xf341f482d104f5) (w 0xb46072813a84f7 0x19ae00b801d0275 0x8b417b843705fd 0x98a116c29305f6))) (q (q (w 0x93418942938392 0x4ec016811085f7 0xe961a883a4805b 0x7f2383c1a70371) (w 0x10122a2c3890a8a 0x1192116c401045a 0x1002232c30b040a 0x81416647098712)) (q (w 0xc3c020819a8e17 0x1c3607b83628337 0x112a387c2130485 0x15722fdc31f0bf6) (w 0x7dc1ae4711816e 0xd7615884b083ef 0xd761ae85fd0b49 0x12c627b82b30b25))))) (q (q (q (q (w 0x3b607880ed0275 0x129a2c9c0770b3d 0x1dc05544a7838a 0x71410d85e68bfb) (w 0x2fc04680aa8e27 0x1c5404880aa8e2b 0xb7c16c834c8e2b 0x54c0a886108e2f)) (q (w 0xf7e1ef81ce8e33 0x782191c32f0645 0x8434941e18246 0x115e00884568d27) (w 0x70230fc3090c3d 0x73417941bd837a 0x73619483528383 0xa8a002c3030009))) (q (q (w 0xc2431142a3860a 0xbee18382fa85e7 0x19ca182c00d0d81 0x47c1cb4353809e) (w 0xd241e483c6872f 0xe8e1e183a28c47 0x1b0601982d30435 0xcf238dc2df05b1)) (q (w 0x84c0f7433d863e 0x134c12c855c8e3b 0x139a38fc0b3016e 0x144a390c5a1049e) (w 0xe62391c4d1049e 0xccc1d74399838a 0xe641ad47258662 0x7a638981e88733)))) (q (q (q (w 0x42a393c0350d35 0x42e1b98371006a 0x165a0dfc1d5037d 0xe6a394c4df04a2) (w 0x167a1cdc3730daa 0x1b7c007872b8022 0x1692396c145028e 0x16962e485b30c3e)) (q (w 0x912397c1050dc5 0x1b82192c13b064a 0x642370c1a30342 0x11a40c8405f80be) (w 0x1cc61c484cc88d3 0x16da1dbc26b076d 0x174a0d6c393035a 0x11421c9c5d107a2))) (q (q (w 0x3c008861907a2 0x3121c9c3930016 0xcbc005800f0022 0x17841e885de88a3) (w 0x17461e885688b6f 0x174e04b86eb0321 0xb5616a84a1062d 0xf8a18bc3d907f9)) (q (w 0xf8e11886e50c26 0xff61cd812306e5 0xb721ccc3990dd1 0x99c38d44a18402) (w 0x131626286d88c27 0x1836188860d0db1 0x1a5e08281470d2d 0x302192c04f0649))))))))) (q (q (q (q (q (q (q (q (w 0x155a375c0110016 0x91a2cdc59b01be 0x8142d9471b854e 0x69c0c747338b2e) (w 0x1cde0d384008e6b 0x1ce62a880f70ac9 0x114c30e82e70c2d 0x44005861c8c2f)) (q (w 0x44409c473b801e 0x1cea39ec0070032 0x4a420445c18b82 0x1cee024813c8253) (w 0x199a39fc4710b49 0x61c1664667807e 0x1d06070813a830f 0xc4a125c2bb0495))) (q (q (w 0x84c343474385ca 0x6e109801a8e8b 0xd4a33bc34f0ced 0x4f433780070042) (w 0x8d611a833a8e8f 0x196a19dc2590e85 0x6434a416782ce 0x179c36682428033)) (q (w 0x1d0e173848c8d9b 0x16c04984a903dd 0x3dc20b405b8426 0x105e1c483b083df) (w 0x19e1e6806704f5 0x9ee08d812306e9 0xd9a17ec2fd070d 0xdd618f8533087a)))) (q (q (q (w 0x4ea1c3c4c90ab5 0x13416844a9809a 0x1d26026813c85a3 0xf8426c824d09c5) (w 0x1366127859487c3 0x138e188831505ca 0x15aa0bec17502f9 0x3c3754387870e)) (q (w 0x11a6234818e8b2b 0x1bae27382e509b9 0x1d2e196832907e1 0xfd41fc82210231) (w 0x82e014820a8233 0x114a1fac15f0321 0x46007800b0022 0xebe1d781250dd1))) (q (q (w 0x6fe14d81bf0539 0x3c6078811b0b29 0x6b23a6c0df0679 0x6bc22841ad8362) (w 0x6bc118474f8362 0x34c0aa475181a6 0x5440dc475381a2 0x17961c485e48eab)) (q (w 0x1a2c12782bd099d 0x1cd23abc3110626 0xaf428447598b2a 0x13c615e84f08eb7) (w 0x1d7628982ef0b41 0xc5418882e50e41 0x1784177851e8ebf 0x1d5c172875a8ec3))))) (q (q (q (q (w 0x142415985b08ec7 0x1d7e3b1875e8b63 0xc4c345824d0bd5 0x17ce2f9830f0622) (w 0xb0a3b1c2b30a01 0x95410f85ed050a 0x116c26383510982 0x34c0d6421f8bea)) (q (w 0x42e1c4810a835b 0x1bac2df86f309c5 0x1bda12ac7570ebe 0x1d52142c47d049e) (w 0x189411841b18362 0x130637a85708587 0x33c0a983590dd1 0x556091815489c7))) (q (q (w 0x1aca1a8c3510959 0x12b62ef85db0b6e 0x422b8c0c106ed 0x1aec16e40118a36) (w 0xe440fd451b85b6 0x1c8a0fdc1c90422 0x1bc2108c72105de 0x14521c8c75b05de)) (q (w 0x1b0228ac4e90566 0xc2c11b45b78452 0x17e030805e846f 0xcea125c3070495) (w 0x1c9433243078606 0xbf619582fc8677 0x6fa181c30308dd 0xc2c38541bf8612)))) (q (q (q (w 0x7ee13781fa8613 0xa4a185c24f0471 0x12b42ea4293838e 0xa2c0e4821888df) (w 0x134210cc67904fa 0x1d62145c4dd05ce 0x20c32f44ad88ae 0x100c0b583de8bb7)) (q (w 0x16ea06bc0d7086e 0xf7e2dc84dd06a2 0x13122ddc37b0b89 0x17262e485cb069a) (w 0x16e628e80830b71 0xe961d284a30bdd 0x172a1ccc3990675 0x178c2e344a38b62))) (q (q (w 0x17540a084e08bbf 0x17be37885188bc7 0x4da312c1330485 0xac42e3402d805a) (w 0x185418445ad8b5a 0x197e04182e705f6 0xc0a332c0c10735 0x22422946bb85ce)) (q (w 0xb7c25e4453811a 0x12f616e82db04ce 0x1b0606180c10329 0x10aa22cc03508b1) (w 0x9040e281cb0456 0x474085449d893a 0xde419d411d89ca 0x1a060b486808677)))))) (q (q (q (q (q (w 0x15c2374c6070481 0x136426e46eb8426 0x84c2d7845489b3 0x16be22281b489bb) (w 0x167a37ac0930a91 0x26423c46f7809e 0x23c13a4099801a 0xf94198841084eb)) (q (w 0xcc419983ac87cb 0x104613b85588663 0x165223cc17909fd 0x2dc35f415182a2) (w 0x1582020c04109ff 0x32c332447988f2 0xb560a182d48ab3 0x1a4a2acc0c50ab1))) (q (q (w 0x199635c8111019e 0xb52349c1030cdd 0x5e4282419f833e 0x2aa385c56705ab) (w 0x1d6603c87558096 0x1d7e08283fd0a7d 0xc222f8c0410be1 0x10422f476588be)) (q (w 0x20c0ce818688bf 0x1e435e419d8082 0xec14283128ecf 0x10c2142c041049e) (w 0x1712218c04101be 0x1d9602085970eca 0x12323b4c6f308b5 0x16ec2e3448d8082)))) (q (q (q (w 0x1043b485b28b77 0x15de1c485768ed3 0xbda2eec1c50bb9 0x10422d42bf857e) (w 0x138406f84d285ef 0x1386304823c88b7 0x1bea2ddc5bb0b95 0x40c060476b8112)) (q (w 0x175406f85668edb 0x131e02084c68bab 0x17322f9c0410be5 0x17360d382310586) (w 0x124a3b7c5f108f9 0x54c0a844938082 0xa66020829882a3 0xc4218ac0410629))) (q (q (w 0x10430143118082 0xb3602082cc8c07 0xb22165c0410595 0x10418942c98082) (w 0xa76020829c8627 0xb3a14dc0410535 0x10411c42cf8082 0x8ee020823a8473)) (q (w 0x14ca204c0410811 0x10426545338082 0x112e020844a8997 0x6ea0c4c0410311) (w 0x10411141bb8082 0x17d602085f48447 0x151a2fdc0410bf5 0x10426245478082))))) (q (q (q (q (w 0x61e0208186898b 0x1d0a0f7c04103dd 0x1041ba47438082 0x4a6020812886eb) (w 0x10e231bc0410c6d 0x1043ab44398082 0x87e020821e8eaf 0xc2a2e4c0410b91)) (q (w 0x10436b430b8082 0x95602082548daf 0x183229ac0410a69 0x1042bc460d8082) (w 0x10602084bc8af3 0x61a0cec2e90339 0x6409c41878106 0x2443144019826e))) (q (q (w 0x12f60828528826f 0xb32314c0f70311 0x18c33c46158c2a 0x14a40074771812e) (w 0xc2a3b9c1030dde 0x197612783130cba 0x1c523bac0a7089d 0x118c11b471581ca)) (q (w 0x124a11bc2510a9a 0x1b3c13e446384d6 0x85e114821684fb 0x2e007800b0e55) (w 0x116410d8625021d 0x11c393400f8236 0x11660868111000e 0x262249c0610add)))) (q (q (q (w 0xbf204cc10f006a 0xb7c1844115822a 0x26604c810c85fb 0x9d2086c26b0595) (w 0x152213ac1cf086e 0xe2411642cb8d52 0xdc411384868a9b 0xee433884c6890f)) (q (w 0x1c9e2f8849e8c4b 0x112a1ddc3bb0a65 0xb94188442d885a 0xd661ac83b28e57) (w 0x12e608784b90d59 0x3f40d181450dc5 0x1b8e2c1844a8d5b 0x48e09281230e5d))) (q (q (w 0x1d2092c48f0895 0x58a000c0030002 0x964189400380d2 0x1dde17382cc8e5f) (w 0xe9a3bcc0e50e91 0x1b7612c872f0dba 0xf8a3bdc265051d 0x3f43bec23102d2)) (q (w 0x6a420584008eff 0x1e0e12485f48f03 0x10b23c2c1530371 0xb94246442d840a) (w 0x1a9e05b86a68f0f 0xbe2a58229005d 0x152a104c21d0411 0xcbc190842b06d2))))))) (q (q (q (q (q (q (w 0xbdc2ae42298646 0xda6353865305be 0x113c317801d0d79 0x122e1b6848a803b) (w 0xdb430781e10cd5 0x75c2ab8245048e 0xc4423e846b053a 0x158c200829f05be)) (q (w 0xea403783e70786 0x2dc2ae82b3003e 0x1d9c35586bd002e 0x152e27781a70322) (w 0x34c25c81670585 0x741c487528587 0x1ad438384010586 0xea42a5876702c6))) (q (q (w 0xb0e0d3819100c2 0x156c2a5c2e705ed 0xb0c01a86a9067e 0x143c05980a90752) (w 0x2dc2ae82bd015e 0x1acc2b242c389de 0x64c0c8810902b2 0x158c2e886d9032e)) (q (w 0xa541f583e90d46 0x59c3bd433f8d52 0x105406984b90cf2 0x1504142855682cf) (w 0x71c0b3801d0426 0x105433f82010602 0xa6c2ad826705ba 0x1d9c15386ab0606)))) (q (q (q (w 0x2a4037806102c6 0xcfc23580b309a6 0x11f4261847f0c82 0xbbc27782bd0dae) (w 0x2bc28780b70aba 0x762b482c30ad6 0x740c881970c19 0x157427782bd05de)) (q (w 0x15a4057850f016e 0x64a00ec2c30ad6 0x7600e81950926 0xde41b984990ac9) (w 0xfe41fd83d707b2 0x6540c983c9032e 0x18629285550abe 0xdf41f88281062d))) (q (q (w 0xd9419c830106fe 0x159410d83670cfe 0x15ac29285550abe 0x5ec06341678402) (w 0x6fc01b82250702 0x7fc1368081081a 0x3cc0b382130ab6 0x924113820100c2)) (q (w 0x7442ab8245048e 0x75c0ea817f04ce 0x158c14d829d03b6 0x741da83e70d46) (w 0x130c32085ed067e 0x120423584730922 0x1b5c23e848308fe 0x157c161856b05de))))) (q (q (q (q (w 0x2a403785250aaa 0x2bc28780b309a6 0x13bc05b855d057a 0x18615e8310803b) (w 0x13bc040c2bd05ed 0x3aa054c0b70aba 0x3ae081830507ce 0x76321801d0d7d)) (q (w 0x18fc30f41678d1a 0x143a0bdc2b3062a 0x2bc0db80a90a7a 0x9cc1b6855b0d7e) (w 0x1d24123801d0d72 0x190c186801f0cd6 0x104a00ec007009e 0xdb41c485e704ca))) (q (q (w 0x66c2b58405071a 0x15742a984ef057a 0x28405780ad013e 0x1c2ad809b0162) (w 0x4fc3a4801d0012 0x13c22785510276 0x2a60cc85ae813f 0xf2c0b6417f8aa6)) (q (w 0xb5c13e806d0782 0x2dc36f86cd06ae 0x15c0bf814b036e 0x9cc387850f03ca) (w 0x154404f82130116 0x4ec22780f3027e 0x1fc00485610e92 0xff2036c04f003a)))) (q (q (q (w 0x102c31182ff053e 0x52c36f818f06ae 0x26c082853f0d32 0x158405780b70166) (w 0x27e0708009000e 0x157417386150625 0x156c124820100fe 0x2242878273048e)) (q (w 0x1b4010828f003a 0xf240c7416d809e 0x168c09085230ebe 0xc6c12f815701a6) (w 0x41429f805702da 0x91c107809f01c2 0x1b4010828f04e6 0x17d204fc04f003a))) (q (q (w 0x1574090c4ef057a 0x92404f809b0162 0x1b4010828f04e6 0x13c00e8009000e) (w 0x26e177848c80db 0x184439e81e10b79 0x1c35c80e10c0a 0x159c2238552813f)) (q (w 0x2d412f80b709a6 0x27c2b5809b0aba 0xb4c124808b0a1e 0x84123828f0ce6) (w 0x7400385510d72 0x22e0368565009e 0x2dc2b3819f0aa5 0x157204fc24904be)))))) (q (q (q (q (q (w 0x14f42b5809f0136 0x15c0f084d3045a 0x143c38985610492 0x13c09d855b0112) (w 0x843a4818b0aca 0x1b4003809506a6 0x159a04fc01d0116 0x160c1b2837b07ca)) (q (w 0x14f4166856b08ee 0xbc1158201080a 0x62c04f800f0486 0x843a4813b01e6) (w 0x1c4c28781e503ce 0x254044855b06a6 0x1fc03685650116 0x3e0278007003a))) (q (q (w 0x13c337834b0279 0x7401a8664803b 0x1b602782450486 0x3401882a70a91) (w 0x59c027801d0cca 0xda40744031801e 0x1ae410d80cf084e 0x89c01a81110c6a)) (q (w 0x1b40278031048e 0x109a045c00f02ce 0x27e31a821b06d2 0xfac04f80330595) (w 0x91c113808b0cde 0x59c027806d0062 0x5ec3884031801e 0x1bc02b84ef02ae)))) (q (q (q (w 0xf9c2b485290c86 0x156c12483eb0d56 0xdcc1d585d704e6 0xa3c09e866f0692) (w 0xc4027801d0c8a 0x11743884033801e 0x11cc02b847d02ae 0x9ac019807f059e)) (q (w 0x9242ad85d70756 0x15a435583730402 0xd24123828f04e6 0x14a400e83e707d6) (w 0x13c322866f027a 0x156a00ec031001e 0x21c287808f0e86 0xc400e81070c6a))) (q (q (w 0x50c0544033801e 0x2dc26985670aa6 0xcc2ae80b504be 0x154403f80870a1e) (w 0x3c00e80f302ce 0x20c22240338492 0x156c0a18199036a 0x143c2ff85670aa6)) (q (w 0xc6c12f80b709a6 0x15e2a880b50162 0x15c2ae86390be9 0x924019864300c6) (w 0x41c31a80f302ce 0xce0078031003a 0x7ca02bc0830eed 0x159c2b585f70686))))) (q (q (q (q (w 0x2b426982590e56 0x11d423e80570a1e 0xa742fa846d08d6 0x1bc03b86390d56) (w 0x156c0e886350aa2 0x15ac0cb84a480c7 0x143c173819d030e 0x190a036c55d0ab6)) (q (w 0x1574036808500c6 0x18d407981670aa2 0x1c3c122800f020e 0x90c1b6820f0402) (w 0xc400e804f0066 0x20c0cc843880c7 0x2dc2a980b10a1e 0xcc387855b00c6))) (q (q (w 0x1544018801d01e6 0x3e027800f02ce 0x19e200ec20506e9 0x93c090403184f2) (w 0x155c27f855d0067 0x2cc35f400f801e 0x3e00784d300c7 0x17d2036c45f0611)) (q (w 0x95c3234085849e 0x1b8c1b3408784a6 0x4dc084857c8117 0x64419a82d8813f) (w 0x622054c3c30782 0x5e426740ad82b6 0x1cdc1b587348163 0xf9c1df83c90642)))) (q (q (q (w 0x10dc14681fc816b 0x19e2084c25d0c0e 0x25e006809708f6 0x170a090c31f0c49) (w 0x184c14d41378cc6 0x50e263863305ee 0x55e1f087290b8d 0x12c20b3c10506e5)) (q (w 0xa720b6c5ad049a 0xd1c114417f80e6 0x14bc107825b0dd2 0x8b20c3c1c50392) (w 0x6262f3824303c2 0x16dc266822b072d 0x1cb40b481910312 0x1ab408282310276))) (q (q (w 0x89c1224189834e 0x4842c74199848e 0x832090c58d0b16 0x34c376419b85ea) (w 0x67e1588310833b 0x2aa0dac2b10629 0x244229405f80be 0x5ae17a816a837f)) (q (w 0xc20e4c00d0ee1 0x48c0b34031801a 0x756198842a8247 0x7ea0edc6490459) (w 0x72c0c341f38a62 0x72e0488772830f 0x1dfa04fc00d013d 0x10c0e541fb820a)))))))) (q (q (q (q (q (q (q (w 0x2a605483cc8397 0x86a0fec04d0e81 0x2d4033420d8456 0x19e0d38191053e) (w 0x2d60d581a908a1 0x12b20d4c1af0831 0x14520d5c1a70c92 0x83e2fa85b10136)) (q (w 0x8462fa821105ed 0x4e210dc68108ad 0x3c41d6413987fa 0x1b541c584870762) (w 0x17142dd842c81e3 0x150a112c5b30b2e 0x75c14c422781e2 0xb6c36882dc8453))) (q (q (w 0x113c04683448457 0x158c0398500845b 0xd62114c2290536 0x5e4287415382a6) (w 0x1c8c17384d884b7 0x13a212ec2f70bea 0x9bc078425b84b6 0x97e37f856481e3)) (q (w 0x1d1a136c2b10be9 0x3dc24b427d809e 0xa1613e85808503 0x10c2146c32306ed) (w 0x1b9c2cc80a301e6 0x163214cc0390aa6 0x190c3818581003a 0xb1c2c584310146)))) (q (q (q (w 0x8841288114803b 0x10f41f7836101ba 0xc7c23283d507a2 0x48429984c7040a) (w 0x1c0c14284d70b1a 0xed42958643007e 0x74079858b058e 0x17ea06ec5530072)) (q (w 0x1d400080fb002a 0x31c2078421084a 0x5dc0b8817302f2 0x18dc2048113086a) (w 0x56406e80a301be 0x16400e80f3032a 0xc8c2c58299001a 0xa54295858907d6))) (q (q (w 0x2ac01c8181076a 0x182431740018aa6 0xe242ba8542802b 0x1660d083f4803b) (w 0x17da03ac1a10d11 0x4dc27640c78a9a 0x169a06ec5c70b8a 0xc9c2da85cf076e)) (q (w 0x17d439f40fb865a 0x5c35741138996 0x1c0238692802f 0x4561c282cc808f) (w 0x170a090c1230735 0x1d41e341238ec6 0x14fc0a5872d0272 0x2f41b14139820a))))) (q (q (q (q (w 0x41409040bb8176 0x486072873a817b 0x5c628381790ad1 0x7fa0bbc2b10dad) (w 0x53405c41ff8402 0xaf436b40b98276 0x26a0a6c5f108fa 0xadc0bf4205849a)) (q (w 0x8862bb854c82ff 0xbda0cec0fd0339 0xc941d9425185be 0x8861108416850b) (w 0x5c214cc3e702e1 0xebc0dc42a787d2 0xa32161c14b056f 0x191a163c0f30402))) (q (q (w 0xeea167c2e105c6 0xb5e0ad80ad0a1a 0x17c424f847d0db9 0x13fc27e8505027e) (w 0xb6e0a58149099e 0xb8618f86e306c5 0xb6e0d382db0371 0x6ac03a83dd0e01)) (q (w 0x1c1c0a58147028a 0x8b41224075834e 0x85c05386c906ae 0x29405b870505a6) (w 0xa7c0d386690142 0x69c04886688143 0x30c072877485a7 0x1ac405083c705a6)))) (q (q (q (w 0x8c43348105031e 0x52c0a48075034e 0x3c03981128463 0x1d404a82db06ba) (w 0x6440a481570d56 0x8c40a581a702d2 0x44e05b81470356 0x44c0d386490311)) (q (w 0x8c420581330262 0x6e40a581470356 0x1d603a819d034e 0x69c26681550371) (w 0xbdc35040cf819e 0x53c06782df06ba 0x2dc03a87070362 0x148c3a98706819f))) (q (q (w 0x57c0334113834e 0xf0c1f6406787ba 0xdb42ee84cc829f 0x914123819904ca) (w 0x644234818f014e 0x55605981a7015e 0x554128814f053d 0x1d4350835d019e)) (q (w 0x964058414f816e 0x626059871f02ab 0x11f40c486010621 0x744150829d08d6) (w 0x2dc350835d029e 0x43a0a7c0af0d56 0x1b6c0208213042a 0x33c0d3814f012a)))))) (q (q (q (q (q (w 0x2dc03a86a106ba 0x1a40f1414f8d56 0x1bd43aa810f0186 0x62604a84db0db6) (w 0x66628280730acd 0x67626783510a01 0x1cc2b1835109a5 0x53c0cc8727033a)) (q (w 0x2dc03a80a30d42 0x17d20a7c0b30d56 0x1a84059814f02ae 0x6aa0a7c0b706ba) (w 0xfb403381998f0a 0x53e0a780cf034e 0x1b6c02082130131 0x5c435d855b012a))) (q (q (w 0x69c057850f07ce 0x1aac31680cf00ea 0x1df42344041829e 0x1c440208556833b) (w 0x2dc2a5855c8083 0x624057855b0a1e 0x69c2ab804100de 0x1d4355862d019e)) (q (w 0x2542e9822a8083 0x1ac1e9828683c7 0x74c03882970406 0x156c173817b03b2) (w 0x1494355817103c6 0x80418a84810abe 0x11f4230823b07ce 0x11f4230830b062a)))) (q (q (q (w 0x143c2ae824f062a 0x53c0d380af016e 0xec27786ab0c5a 0x134c02080750a82) (w 0x94410d40418166 0x13a435d84fa80d7 0x1aac34f80af02f2 0x19c0b8835d0082)) (q (w 0x2641b6873680e3 0x136c36d81e302d2 0x1d40d3806700e2 0x33c0d38199019e) (w 0x5ee3c1815280e3 0x1ae324806b08d1 0x136c03f826909f5 0x1c2416f81690322))) (q (q (w 0x19c0b8806b0e62 0x1cc27e817b0356 0x69c355835d00e2 0x1040a780cf00ea) (w 0xa2c1884067816e 0x1cc2d2406b8c06 0x1ac300407189fa 0x1214038806b8622)) (q (w 0x1aac05784cb08e2 0x2dc1ae80b30082 0xe8c200404180ce 0x136c0f181c106da) (w 0x6740898041012a 0x2cc0678075034e 0x1060a783e700ce 0x19e03283c30d69))))) (q (q (q (q (w 0x11a2039c1a708d1 0xed43724075835a 0x44e13582c8819f 0x5c20a7c3eb0081) (w 0x1a42a7417b877e 0x5840b840698cf2 0x116c01d859a82c3 0xec05884d28333)) (q (w 0x6743488556833b 0x57c0b8419d8166 0x6ae304817082bf 0x58a0e0c3c502e1) (w 0xed413f4163876a 0x76613c817083a7 0xf1a0f1c3cb02e1 0xed425f4203876a))) (q (q (w 0x8c61aa81708437 0x1b0a11dc3b50899 0xed41824259876a 0x9a61da839284cb) (w 0x148a13cc3b507c5 0xed42e4427f876a 0x35e1da80d6850f 0x11ba0d6c3b50359)) (q (w 0xed40f94297876a 0x5ae1da816a83e7 0x5c214ec3b50add 0xed404c42a189c2) (w 0x8661da82188133 0x5c2169c3b50d69 0xed40fd40318062 0x27e1da809e83f7)))) (q (q (q (w 0x16620cdc3b50335 0x2a40b842db876a 0x8ae1da822a8153 0x5c20d4c1a902e1) (w 0xed407d405980b2 0x5600a817081f7 0x1c2001c3b50005 0xed403a4071876a)) (q (w 0x5c61d2856680eb 0xb8e3b4848d0ec9 0xbd600381e506a5 0x3940a587070731) (w 0x38635f86ad01c2 0x6e217fc34d05c5 0x1bec004802b0316 0x173417f43038d7e))) (q (q (w 0x6dc098818f00ce 0x1fc07081570606 0x1bec04a82f50166 0x3863b586bf016e) (w 0xaa401381c703a5 0xbfa011c0090046 0x4dc11b402782ae 0x55c171413189be)) (q (w 0x17140988596826f 0x4c62d985c30b8e 0x4c43008727074d 0x4dc16f840506f2) (w 0x3bc01181d1004e 0x51c0ab83eb054e 0x4ec05c818b027e 0x1dac17a80e1027a))))))) (q (q (q (q (q (q (w 0x2dc37d809500fe 0x12403c86bf0166 0x1d7c03380a08047 0x6dc0a5818f0646) (w 0x2cc01181050a7e 0x8e37d80490d7e 0x3140a587350179 0x234048802b0186)) (q (w 0x80c00a4067820a 0xcbc22881cb0d2e 0x41403386510d5a 0x104414983008143) (w 0x2fc34a87030766 0x72c32283eb016e 0xccc0a586670cb2 0x2840b386d5017a))) (q (q (w 0x2bc03383a90ca2 0x952033c023020a 0x107415382870ede 0x138c0768019009e) (w 0x1c940cb86e1075e 0x2cc05b80af0296 0x13c131401980ce 0x1c1c00c865a8143)) (q (w 0x7ec0d540198296 0xea40d3864d0206 0x37205cc0190046 0x160c2f985c50e66) (w 0x11c2c940bd8896 0x2fe011804f0c86 0x107412c826500d1 0xd3405e406980ce)))) (q (q (q (w 0x6403380bf00d2 0xfac15380af0172 0xba40364019816e 0x69c060827e80d3) (w 0x1fc0348619019a 0x19c0098655037e 0x8c04886f70cc2 0x661538019011a)) (q (w 0x6430d81750d19 0x8c36080678046 0x59c22082f08047 0xb7c10182010cba) (w 0x161420883eb0c76 0x12ec0ba800109ae 0xfc01c80190be2 0x1ac40cb80770156))) (q (q (w 0x19440ca80030046 0x190c00c826100ce 0x1a94011807700ce 0x640fc40038032) (w 0xe1538003020a 0x60ba80010b09 0x1dc32182a70cf2 0xc1af80670046)) (q (w 0x9dc00040038032 0x1dc00c82a70006 0x600780670046 0x432b804301d5) (w 0x93c246400180ce 0x10c083866e8007 0xac42d94023800e 0x15cc26082f68087))))) (q (q (q (q (w 0x15cc2bc856c80cf 0x15e42ab40698af6 0x56c314406d8ace 0x157415582508173) (w 0xc6205ec561057e 0xaac05e856b0a6a 0xde41fb40bd8a1e 0xaac29a40bf832e)) (q (w 0xe5403940e18a1e 0x7d40b840eb871a 0x34c3838469027e 0x86c0b4837901d6) (w 0x69c14f84cd079e 0xaac2b080e10ad6 0x158c27f855d0d7e 0x2f605e800107d6))) (q (q (w 0xf5410481cd0469 0x1741b080f901ea 0x14942b1825f05c2 0x160c263867107de) (w 0x3540e184670896 0xd7c2aa855f0c8e 0x3862bc856680bb 0x17d414a83eb00b9)) (q (w 0x1b202ec1eb0556 0x1742b281f508aa 0x17d4124856103e2 0x1b202ec55b0556) (w 0xaac2b0853b03ea 0xd840a9825e80db 0x18440368565096e 0x112427c81af0402)))) (q (q (q (w 0x73c14882710806 0x8ec1bc82c500ba 0xbb417582490ab6 0x160c2b582df05ce) (w 0x112c29a82f70bea 0x2f42a882ab0ac2 0x1a9c2ae817d0aa6 0x17618782c10a1e)) (q (w 0x17602e86a70ab9 0x187c036c633098d 0x3ae23e8314817b 0x13ca077c00f0a81) (w 0x52c11040f98362 0x6600c8040820f 0x2a098c26b0375 0x1c42ae40ed81da))) (q (q (w 0x1aac263825d0c66 0x4f613585da826f 0x59e246816d05ed 0x3862ab80e10ab9) (w 0x2f41e8816f0775 0x13bc27d850904d6 0x5b62588596817b 0x8920b7c2b109bd)) (q (w 0x1c20b3c34d02ce 0x1c623884850622 0x234358813500bd 0x5c602086be826b) (w 0x3620bec6a90cad 0x51c0a5810503ee 0x149c3bc81e701ca 0x88c2e040d985a2)))))) (q (q (q (q (q (w 0x38c134864b0022 0x65c0d081b70276 0x2bc05b805f06ba 0x36437b808d009e) (w 0x156206cc6bf02fa 0x41422781350242 0x1fc04a802681c7 0x9c10c8166804f)) (q (w 0x3cc004817d01c6 0x17c03d41218242 0x38c09080270156 0x52c0db80b7015e) (w 0x5f40b880d90292 0x1ec0e48136804f 0x2dc05780b306ba 0x4ec29f80e50e2a))) (q (q (w 0x9e0b880d9004e 0x196c370869709c5 0x1a7a03dc14b0e4a 0x3c05b8157041e) (w 0x1ec06c81a5007e 0x6e201fc171004e 0x9c01f867b0266 0x9c279800e804f)) (q (w 0x4051400f8146 0xd74036829a8003 0x1aac27f826700de 0x143c173872e804f) (w 0x15742b384d30ab6 0x9e1528026807f 0x110c00980df0bf5 0x11e407840138c6a)))) (q (q (q (w 0x66435b406d8a5e 0x157203dc1290812 0x2f605e8179070e 0x122206cc479039d) (w 0x11e421b40e388f2 0x3c623c84f881cb 0x1652090c4790e59 0x11e426e412988f2)) (q (w 0x4d623c81508267 0x9d2005c4790015 0x11e4084413788f2 0x4ee23c871c8213) (w 0x31a0a4c479044d 0x11e409c40c788f2 0x16e23c805a8273 0x41a0a8c4790441))) (q (q (w 0x11e4076410788f2 0x15540bc84f481db 0x1e401e80aa82cf 0x8e423080ea807b) (w 0x84c29b824681d7 0x36413880f082e3 0x3c6340816281b3 0x12f437786510015)) (q (w 0x742a2417d820a 0x48e09185aa803b 0x83c108824f02dd 0x68615983148333) (w 0x28a00ec01d0291 0x59c08b41498c86 0x6960b38428822f 0x732002c1670009))))) (q (q (q (q (w 0x59c08c41b182ce 0x6ee0b3821e8233 0xb3a043c167010d 0x1cf4016416782ce) (w 0x70e116817c837f 0x1c203ac1a700e9 0x9c16e4071852a 0x24e10a80930dea)) (q (w 0x31404987450ae1 0x3aa0e3c6870126 0x49419e40eb8076 0x6c10981c6824b) (w 0x71e06f85e28037 0x28a0e4c07f0159 0x1bbc05140fd81fa 0x73625e80a28397))) (q (q (w 0x59a0bec17d0145 0xbcc0f681310846 0x132c17b85f508e2 0x59e1a682f68263) (w 0x3820e7c2b10991 0x39400d40e18c7a 0xcac25a40e58212 0x1d942d941d38652)) (q (w 0x3660ef80d883d7 0xbec12582b9022d 0x45e0e9824d0af2 0x132415c82bb0231) (w 0x17c425d82e50f0e 0x74e10684048233 0xb7c00dc2490035 0x5420cfc19f036a)))) (q (q (q (w 0x474272810b0236 0x12dc2d483fe8217 0xee41de83cf04ce 0xa0402984308237) (w 0xf4408c405381ee 0x175418385d88233 0x178208ec0df08b6 0x6d627384a30c06)) (q (w 0x3941c4849b08a9 0x80406c40e58212 0x97c0b5869d06ce 0x1a6278806881b3) (w 0x13f2084c0f30391 0x4fc03d417f82fe 0x81c0e281d480f7 0x13c403341c987b6))) (q (q (w 0x16c027817080cf 0x1aaa0b8c2030d3a 0x11f40b883eb033e 0x42414641718be2) (w 0x6d2071c21301c6 0x132c242835d0a6a 0x14e411784128213 0x67e109805b06e2)) (q (w 0x80c1f5810904b5 0x2bc0598171033e 0x15c16380ac82e3 0xd7437886f30106) (w 0x1ac03384cb070a 0x2bc05984cb090a 0x1d6c0c28768815b 0x67e1f585e8830b)))))))))) (q (q (q (w 0x1628b850b0009 0x2b634f81710159 0x180a0b8c2ef0c61 0x6d62bd84d509e2) (w 0x19120eac60b0221 0xa02090c04f0242 0x28c386874d073e 0xf3c3a881d50242)) (q (w 0x1024219831f0772 0x10f4263867107de 0x4860ad80930a66 0x7560cf85f90be9) (w 0xfac0ea812105a9 0x132c24281b50a06 0x167a090c0b3015a 0x28c04780a70cda))) (q (w 0xc7c07b82d90bf2 0xeec1dc82d704ce 0x92416f84b7079e 0x66c1ae85f505ee) (w 0x140c0da815b0242 0x19c426584850166 0x48604980ad098e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429937710),(1,53332488609809),(2,296752146233715724539042364193283536175132),(5,810744151738220686),(7,8523359635189950996526),(8,810742502202245148),(9,579425457007256649777099096111),(10,71031291772857637833588850),(11,114363102060679),(12,139101174456495),(13,1058466873409658961),(14,9335137998015014060238),(17,129208052736139),(19,1728663),(21,792729753094414482),(22,8633913992795529773222),(23,579425459774628592790428836040),(24,8634062628074497925234),(25,53331615989777),(30,118207835938951),(31,106394327572168921727500342),(32,139102583791803),(33,1008926169338945623),(35,1035941726299480203),(41,747748126294438480562763456529),(43,12765583798203610259485),(44,869297544567668850),(45,8670987648569691291822),(46,119307481538614),(47,846779544618819726),(48,193520556802073),(49,145),(51,8265123232005697052730),(52,8855446074959296471098),(53,106394327545113238297124952),(54,1085496717980836020),(56,1062220261596053075775185412151),(57,76473192036149335736828076),(58,626470506292979724547169566835),(61,8486430112746075185194),(64,6510313497),(66,53332220174353),(67,14315123814493300858897),(69,58830449360938),(73,14698537099),(75,8634062628076712738963),(76,70730241085226080816947315),(77,68725986951197),(79,1058448727105167475),(80,67707557556286331267711119),(81,1425454),(82,129207784136843),(84,68312389427989571186147442),(86,594282251513958587675693703223),(88,9664126992),(90,1139535512979595432),(92,4243233054552609906714),(93,199018853261347),(94,9298167939320630673495),(95,1711498163213279348),(96,94018043199622),(97,98416089710726),(98,124804368777350),(99,9335137998015416565948),(100,92918531571846),(101,95117554827398),(102,99515601338502),(103,1139540460714754163),(106,3187019),(107,76473450407667105478910067),(108,492770909025525732999200378653236380745770),(110,7342856270845887814182767992504394),(112,1080987070234214454),(113,623992812272376310025012338743),(114,1139543212648259791),(115,38219666114402621207803238471070498951),(116,126455112851590),(117,29319698112943136233086993),(118,1049437680969285774),(119,442414),(120,1139531664017473651),(124,139104395567159),(125,1666451723256750181),(126,102815948431406),(128,1058452027854921882),(131,9335137998012799221935),(132,76171182081800992530898973),(133,9335137998015013798062),(134,12765664863547799822362),(135,1053937981860438154),(136,1053944578930204810),(137,12765664863547799822410),(138,1932094823784333338),(139,911230258961467465012020518991),(140,37783175118555553999888475),(141,7505118023555179703296150748282930),(142,58491143576037156033423910912460709927),(144,42041703699666174807780253229933928503),(145,1035951073959657561),(146,517972787999858726),(148,98967590625448),(152,284757040333823350210204196942),(153,8670956116774760267930),(154,1085473625149415595),(155,1139531115939823763),(156,76170997641370311213834382),(157,1058466322848104590),(158,34760196392146838867107869),(161,8080367511959618904086),(164,113809789468718),(166,68725986533401),(167,139103724642491),(168,1139543212648005808),(169,1085494517749522601),(170,648580475258544183),(171,1080987069696835665),(175,102816485367922),(176,842266599142613106),(177,98968060182643),(178,113652751979875015265550420),(179,9298167939323382210648),(181,1139543211574403187),(182,1008923978100318286),(183,1008885487341592592),(184,14020088505352818483229),(187,1585335794821423133),(189,16443531378),(190,1058448727105191982),(191,12618581805516261474359),(194,52177310556441095868523352665755107357),(195,132506923425997),(196,66196326422727009030733974),(204,5111721881942952907779604531044431),(205,9335038907277064642675),(206,113262650056719),(207,123159731552345),(208,1585320400987488281),(210,1824012830304206920),(212,1139531664957284466),(213,842271545871089778),(214,1139543209829310579),(216,31738103172507353634668578),(217,9298244486775166017692),(221,37480906774665699647037528),(222,262473514573395310948597170186),(223,8633913992795529773191),(224,134705409581170),(225,8670866033785418399882),(227,72544035327700243075948583),(228,5132046387553455111193197706608846),(229,842268248410013742),(230,1058448728111824942),(231,68725987041367),(233,76473192157763569783898250),(236,120410684416114),(237,1139540462124204220),(238,8892371093803075444872),(240,130307833077937),(241,14161436786),(244,4746653365566915461945481910894726),(245,70730425570698803507068954),(247,481918149437308975),(249,8670987648570161209459),(254,932341891634372743),(255,12766061198457352970266),(257,15436898419),(258,563012082338488349),(259,8634067138824709456076),(261,12175328513094859710491),(264,9298086840444423774296),(267,995415378242396298),(276,12618608822715979284559),(277,8080637785666051260531),(280,986399381619105906),(286,8633918497494601515146),(298,12987642854858214735969),(300,7121285479051029528691),(301,1277980),(302,8043708243432174264408),(308,9297969755651815940211),(310,6510272592),(311,1085496717980950733),(313,1058466322848465038),(316,76473413581726354863652979),(317,129206173704365),(318,8634112174271025766570),(319,846779546363838579),(320,91277847448039477437923375),(322,1085481873298555055),(324,120411087610010),(325,8043483056850581823504),(327,114363102445743),(331,916151800253308249208303517746),(332,1892466),(334,103915862507635),(336,70729060313450380912541810),(337,12618009843415447429145),(339,1761394),(347,9298244509318241591472),(352,15034163414),(353,9298244509318241591471),(356,1558296054712647754),(357,117661636968587),(358,1558296054712582170),(361,134702188085363),(362,16107044919),(365,842266599142604915),(368,517973337956999210),(379,6510313560),(380,1008924522420543584),(382,12766142253354638237722),(392,193520556802136),(394,193520556769360),(400,15705358563),(401,1859799),(413,1085493965846020205),(422,1135030266030686301),(425,8634058125027579388042),(429,128108541313192),(430,15034138713),(449,120960977551547),(450,3514715),(456,1134992874514653273),(468,1139516821147566234),(495,911196412949700897872745807919),(503,3449191),(516,432),(520,990912328974688403),(521,114363102478511),(522,120410617782426),(523,1139543212648169648),(525,3547451),(527,3514641),(535,80273610948632),(536,463901001343385614),(537,3547439),(541,13208332681418425950255),(542,3416427),(543,12482723895),(549,424),(552,124806650757288),(556,70730646913613845308473515),(558,1585386929963933776),(561,517964540790104090),(568,3514711),(573,1053958323832209555),(578,3514721),(581,4888642614005963576724028493488272),(582,6510313552),(583,3481959),(586,563003285842837578),(590,72846414743955678869184710),(592,120410617364555),(593,1135030265761988697),(595,9298244509316563935374),(596,932341891634348167),(597,76171182131347188388020378),(610,68727195009084),(611,420),(613,428),(629,1085497268139204777),(632,102261091672122),(639,225),(641,1917034),(653,76170591763467142023053466),(656,1135026963334570077),(659,127007553347719),(660,96218677321870),(662,986406529451647123),(665,416),(666,68725987016733),(674,1139543212648267957),(675,68727262249052),(676,113809789468811),(679,120409074057386),(699,1139543212648112304),(707,15033958496),(717,1035941169227751463),(718,1008891537675518010),(719,788210208669253766),(728,1135024762163830873),(731,128657693171867),(732,8486484144393913065499),(733,9298240005718076661856),(750,1008927827197239452),(751,8855446057364291846193),(753,8855473062466562695215),(754,9335137998015349399721),(756,126458870415449),(757,131956428636249),(759,123155772022812),(760,413),(762,6510280784),(764,8855473062466563088465),(766,118207835955342),(769,1585329197751664657),(779,67707889381477186628796509),(782,1008886590141939808),(784,3481903),(787,6510288950),(789,968387732895359118),(792,14020088505352482938909),(793,3449175),(794,80273610948662),(795,463901001410535438),(797,120410617757883),(802,113811266068650),(805,1135006073687965820),(806,1139516821147631770),(807,120409073827982),(808,102816485294234),(810,102814740168794),(811,102816082477195),(813,132504104698031),(815,34156102444244244965580829),(824,3449203),(825,70730204160225930346872970),(826,70730204196259672953536647),(827,132502963200105),(830,1860050425496748082),(831,120960977617083),(833,1035947767102824487),(834,968387732895285383),(837,113256207949902),(839,8670987648019868237962),(842,128108541042822),(845,8486466158039661658246),(846,15436791923),(847,15033172023),(848,1835104),(853,1753174),(856,103366643761299),(862,98416425255046),(863,192),(866,14630469687),(867,11142297321521979711502),(869,119859653066807),(871,120410684416142),(873,1035951066040360999),(875,1585335794821431325),(885,71032730817082908377956486),(888,85768417255452),(889,119853277724761),(892,1139543212648366256),(894,806229005225246854),(897,71032730812578761746538634),(900,1139544862318485692),(901,1966192),(905,8634058125027780444298),(907,9298167934925336166493),(908,1085473625149415478),(909,932356183674732686),(911,106110456045622),(912,9298086833846011830353),(919,1585329197751697425),(922,1139516821147631786),(923,1139544861982597307),(924,1053944571010342955),(929,53332421509149),(933,25233760344),(934,108203104088588605979025455),(935,1139535513248047272),(936,9335151511563211907253),(937,1080963428250927248),(938,113809789468807),(939,1585380328196546652),(940,118211392782471),(941,138546787393625),(942,9298086840441269624910),(944,9298239962829606887517),(948,123159932797018),(950,842269349062525062),(951,353),(960,1139540460647653546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2545963,get4 s2545963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2545963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8040dac4130145 0x20c02b82490172 0x19c37986f10e86 0x1ac02bc4cb070a) (w 0x140c26584850242 0x19e05780b3015a 0x1422035c37b02e1 0xfac14b806b02f2)) (q (w 0x96c21f810902b6 0x131c33885f10976 0x2cc056850300ce 0x17a2033c6a1015e) (w 0xd742f583eb022e 0x12141f9835f0d16 0x17d42f8849f0996 0x504363406b82ae))) (q (q (w 0x147c268851d0076 0x2cc03540838a26 0x8143ad406b80ce 0x2b63ae876104b6) (w 0x2bc0358211091a 0x1a7c03380b302ae 0x46c18f819e80d7 0x17ac0ad865f0de6)) (q (w 0x1a4378835d0d16 0x131c3388503015e 0x1ac24682df0bea 0x2b403380b302ae) (w 0x55c057848d0bea 0x19e35080670166 0x1d6a034c2a706b9 0x96c0aa85f50136)))) (q (q (q (w 0x17842f5853480d7 0x17e2035c06b0a3e 0x1a42fa874b0376 0xfcc05985f10966) (w 0x2bc03582d500ce 0x19c14c406b8166 0x282033c6a100d6 0x15dc37c80ed00da)) (q (w 0x41c0a581af082e 0x924136406b8216 0x1c2435581b7082e 0x1ac101817b0646) (w 0x1b6059806701f2 0x1bc417780e30309 0x102420d815b0eb6 0xb7c00d834c8143))) (q (q (w 0x132c24283110bea 0x6c050835c8037 0x8441c887568143 0x10fc26584850142) (w 0xd7400d82108143 0x2bc05980a1054e 0x6640b6406d80da 0x177406340ad8422)) (q (w 0x1d3c1a080e5080a 0x3e41c485e500d6 0xd1c2cf805a818f 0x23c053827303ce) (w 0x84c04981870a36 0x1409e86c4811f 0x10fc1f586ab06ba 0x8cc14c833706be))))) (q (q (q (q (w 0x1b4063808f0a42 0x1603380b3015e 0x10fc23e815b0cf9 0x1c2416f83cf0eae) (w 0x11443a7831d0a8a 0x2cc07c85e500d6 0x14033806d0532 0x2bc05980a0800b)) (q (w 0x160368299000a 0x22a035c14b0c89 0x19c41de82670942 0x5e4280406d898e) (w 0x1fc036831f0117 0x1ac05180f70172 0x56c07c80930222 0x2860a58284811f))) (q (q (w 0x28c05c80530b71 0xc5414582490142 0x10fc04780570622 0x132c20484850866) (w 0x19c05780b30a06 0x14c0584057800a 0x14e20484330bea 0x1ac051843f0116)) (q (w 0x15c153845906ba 0x19c002850301f2 0x129c1ad40578166 0x1ae02782c30366) (w 0x1d34170813f0ced 0x14d2045c0f70502 0x23e2bf851109e2 0x6cc177833b0c61)))) (q (q (q (w 0x14c09f875b0de2 0x12ec20484330502 0x1762029c08f0be2 0x14c28e85e90a6a) (w 0x19c281806b0146 0x1402b80af0166 0x15b4278808480a7 0x5cc0d8405789aa)) (q (w 0xa0c07a812505da 0x17d40c185e90de2 0xde412481970176 0x1a5427583b30cb6) (w 0xb40df80db01d2 0x3e405785030296 0x14cc21e84090836 0x56c26584850eae))) (q (q (w 0x14059806700ae 0x27428e402d80a6 0x28c05c81ef0116 0x10cc0578503005a) (w 0x1d5c26383ef0812 0x15c0ad84cb090a 0x14c00280b300ce 0x17bc0428512805b)) (q (w 0x8a427b405789a2 0x99c0e4406b8546 0x92415386ab00d6 0xb403485f504ba) (w 0x11c4242875705be 0x2cc00280530996 0x1d5a016c067015e 0x84402b875b05de)))))) (q (q (q (q (q (w 0x132c034c48500af 0x2cc057802d00d7 0x67c1ae402d80a6 0x4406b851680a7) (w 0x65c04e813103ba 0x2e40f786ab0582 0x28401280a307d6 0x17d4124852702a6)) (q (w 0x8cc029874b05ee 0x2cc07c83370a06 0x56c2f884b3000a 0xb414c80af087e) (w 0xfac1ae401180ce 0x13dc12784ce810b 0xfac13386ab0546 0x9742fa816b040e))) (q (q (w 0x443ab82df010a 0x142658471090a 0xb414c80af0166 0x5e4274401180ce) (w 0x28c05c81ef013a 0x92414c80a102b6 0x14c04782f70bea 0xb400883370a06)) (q (w 0x1ac0578067000a 0x1a7c05780b30022 0x4608280a2800b 0x28a016c04d0145) (w 0x49c02840498092 0x146093810e809b 0x28a033c1030145 0x13c051406b828e)))) (q (q (q (w 0x2160a280a2809f 0x28a045c12701cd 0x49c23d408f8a52 0x2861a980a2813b) (w 0x28a015c02b0145 0xa3c05140a78e06 0x2e609387528163 0x28a02dc12700b5)) (q (w 0x49c11e40bb8cae 0x35e09382a0818f 0x28a04cc1270131 0x19cc051400b8016) (w 0x25e093809681b7 0x28a071c1fd0145 0x9f405140e78386 0x5600a80a281d3))) (q (q (w 0x28a023c0470145 0x12a405140ed8272 0x1d6093807481eb 0x1ca07bc1270311) (w 0x1db40514073824e 0x8e01180a281f3 0x177a00cc0190145 0x9b435540a3824e)) (q (w 0x16c2b383230e3e 0x14077855d01ca 0xce019855680b7 0x157405984d300b6) (w 0x16e0028565000a 0x3962ae82bd0035 0xbbc07280030aad 0x143c2ae805b0ad6))))) (q (q (q (q (w 0x13bc05984d3015e 0x202001c0050aca 0x2062ad805b85ce 0x143c2ae84ef0006) (w 0xeca001c005015e 0x5940d4834f0e32 0x159c0d284af01b2 0xbb4175824904ae)) (q (w 0x1ce418a860305be 0x157c07782bd00c2 0x134c057850f0aba 0x11f41f984ef0166) (w 0x14cc21e85f10966 0x204002800306be 0x13bc057850f0aba 0x77409b4003800a))) (q (q (w 0x149c0a98635004a 0x66c30182490ace 0x156c15981a10126 0xfac02d847d0d56) (w 0xc14c805d0be2 0x134c057850f0aba 0xe00284ef0166 0x143c001814d0ad5)) (q (w 0x142ae84ef015e 0x157405984d30066 0xe35f80b7000a 0x36a002c2130455) (w 0x604001402583d2 0x170c2dd82e08067 0x574001405b8b8a 0x1860af800280bb)))) (q (q (q (w 0xa008c0110005 0x25400140818356 0x2460488002812b 0xa06cc18d0005) (w 0x23400140898112 0x3960c78002811b 0xa081c1930005 0x65400141058322)) (q (w 0x3f607e8002820f 0xa033c0670005 0x68c0014109834e 0x3fe07f80028217) (w 0xa087c18b0005 0x27400141118caa 0x45e1188002813b 0xa080c1010005))) (q (q (w 0x584001411b8c9e 0x49635880028243 0xa093c4ab0005 0xea4001413184b2) (w 0xce019859c826f 0xa053c0a70005 0x1cdc00141398396 0x50639a8002827b)) (q (w 0xa05dc0bb0005 0x35c00140c7818e 0x51613f800281af 0xa0a3c67f0005) (w 0x1e04001414b8706 0x54e0e68002829b 0xa04bc0970005 0x1044001409f813e))))))) (q (q (q (q (q (q (w 0x56e31d800282ab 0xa05ac0b50005 0xb6c001405f80be 0x2a6054800282bb) (w 0xa073c0e70005 0x1934001405980b2 0x5600a800282bf 0xa023c0470005)) (q (w 0x10400140ed81da 0x1d603a80028083 0xa0b0c6510005 0x3dc00141658a9e) (w 0x1ce039800281ef 0xa07cc0f90005 0x3c00140018002 0x6600c8002801f))) (q (q (w 0xa0a7c14f0005 0x5f4001416b8a5a 0x4e4047800a8007 0x2040ec80a88017) (w 0x4a403580e301f2 0x16603380fd00b2 0x19e2b581770a1d 0xb407a802101b5)) (q (w 0x30c016800a8043 0x2e0908161020e 0x1642016c0a5014d 0x151a035c56b02ea) (w 0x952040c32d0656 0x434e408f8166 0x540248002814b 0x16435f40038046)))) (q (q (q (w 0xc19080930016 0xd72005c0a5012a 0x3040b240158002 0x46c05d81e30092) (w 0x50c16f806f05b2 0x254018801505ee 0xc00086ab0016 0x5fa00ac0a5012a)) (q (w 0x435584c70c66 0x170c2cb81d70aba 0x1aac00580150063 0x1dbc22e400b8002) (w 0x2c4124800b0002 0x1a7c011804f01ce 0x85c203401581de 0x704228838f04f6))) (q (q (w 0x16605a80e500c2 0x18636581cf00d5 0x54c02c80ed0b0e 0x5401680c50092) (w 0x8c001808d0056 0x435580ef0022 0x74a001c00b014a 0x1c4c00081b5005e)) (q (w 0x7840ed4011809e 0x9401087130022 0x6d2008c001009e 0xe1402184a303fe) (w 0x9b426582f70492 0x1fc355834d0002 0x52408780110112 0x40278025003e))))) (q (q (q (q (w 0xc02380e90142 0x1afa001c6a10016 0x23c03040118032 0x442f8847d0d56) (w 0x3bc00580030002 0x435580030062 0x2e14e81b88007 0x1572001c4ff0005)) (q (w 0x42c0dc401180ce 0xc00786bf010a 0x600182990002 0xe341811d0da5) (w 0x3e067811f04f1 0x58c0a8800d00a1 0x57c08481ad026a 0x2fc0814015826e))) (q (q (w 0x1d4200cc0f306e6 0x86069807302d2 0x8e22586210255 0x2c0a040258072) (w 0x4b4097813f01e6 0xac07981248057 0xb608480df0862 0xd3c31b813f056d)) (q (w 0xbe225848f0e9a 0x16dc0f082430339 0x58c078800b029a 0xe403a806501b2) (w 0x10e07f80988063 0x1bf2023c0c102b9 0x92024c001009a 0x96081805f01e6)))) (q (q (q (w 0x5740b180d300a1 0x146004804f818e 0x402685fd008d 0x27c0234059813e) (w 0x139c39080ea80c3 0x2f2032c4a30b42 0x18aa033c6ab06ba 0x1af4063406b806a)) (q (w 0x162037c0010126 0x1942e540598166 0x56c10084c500cb 0x41436781970e2e) (w 0x27c0598049009a 0x1640a78067015e 0x1a7435f800100c2 0x57a024c6bf00b2))) (q (q (w 0x16a02cc02102c6 0x4c405780f300ae 0x1afc02c84cb090a 0xfac02480630002) (w 0x3cc059807a80b3 0x403a81370016 0x2bc02b86a08017 0x2cc35f84cb090a)) (q (w 0x1241f580590016 0x2cc026400b8d7e 0x2c00680770156 0x11a005c6bf0002) (w 0x3600081310086 0x34021c04100cd 0x136024800b0d7e 0x104026809700cd)))))) (q (q (q (q (q (w 0x1afc00080490016 0x6e405c81628017 0x28a024c10902be 0x12401184cb00d2) (w 0x57407980af007a 0x2403c80ab0072 0x12635f800b0002 0xe240af82d30279)) (q (w 0x9bc245851a809b 0x15c369812e80b3 0x132c20484850866 0xe41f58049009a) (w 0x57402780ab01e6 0x403c803d015e 0x2c00480070d7e 0x26c34f80e0807b))) (q (q (w 0x19c115820100ca 0x126020815704b6 0x16409f819d0045 0x104033822b06de) (w 0x4ba024c04901e6 0x1240ae404d8076 0x2cc01e8009015e 0x13c35f80010016)) (q (w 0x400580070012 0x127c3a183de800f 0xec015400b8be2 0x2c2cb84df0da6) (w 0x740ab803f0106 0x1214101808d0112 0x420484330996 0x2cc00383eb012a)))) (q (q (q (w 0x1b4c026400b8d7e 0x3cc3ab859709be 0x244005834d0d1e 0x132c24282030112) (w 0x25400084090866 0x1afc059800707d6 0x8400781448017 0xbf42cd400f8212)) (q (w 0x1d401580f10d06 0xe1403f800f0062 0x3e20484330996 0x3c1a6875703d5) (w 0x1214059800b0a06 0x1afc00083eb0996 0x254046808900fe 0x1c04a8043000e))) (q (q (w 0xb401f40078d7e 0x8c24284330bc6 0x17400a84cb0812 0x4dc0af80f701e6) (w 0xe4059814f0212 0x84c0b5400b8156 0xfc21885e2801f 0x132c07984850046)) (q (w 0x20408c401d824e 0x1da41af801b0eb6 0x642184021869a 0x15742e585c305f2) (w 0x80c2f884bb0042 0x80c007801d073a 0x2cc01c800b07d6 0x40405780770156))))) (q (q (q (q (w 0x1d6435f800100c2 0xc7c2f1400b800e 0x3dc0368025035a 0x4049806f0182) (w 0x57c0ac813701e6 0x1c6a007c1090166 0x3042a48045006a 0x71c01f4019826e)) (q (w 0x17401c8015025e 0x3c00c805f004a 0x4dc0af80f30166 0x121400380af0212) (w 0x140c20484330996 0xaa2007c6bf0002 0x1054180823f0512 0x2ac04e815502d6))) (q (q (w 0x1bc05780c70186 0x563ac80010126 0x5742a4804500d5 0x660038759008e) (w 0x178c24683a10e99 0xfc001812d0146 0x10cc26584850e16 0xd3426383ef0812)) (q (w 0x74421d86268007 0x9240cf849d063e 0x131c1f782f7091a 0xbc2e1401d8a06) (w 0xe4001801d0aba 0x2bc03b834d0156 0x3c00a80b30032 0x1d64005850307d6)))) (q (q (q (w 0xe00386bf0002 0x9a432583790a8d 0x185c062814106e6 0x30406480cd0196) (w 0x23404480910186 0x33a005c6bf012a 0x3e084814106da 0xd3426581150ed1)) (q (w 0x22c0688163001e 0x2cc34282450402 0x12c1f5807903ca 0x1c35f80010016) (w 0x254046808900fe 0x924120400b8006 0xb3424681d10402 0x44401986170026))) (q (q (w 0x234044809100fe 0xfac04a84cb070a 0x3c0258674801f 0xc04880950016) (w 0x80a001c0070002 0x7140f98133068e 0x2e02082130a36 0x132c00d80710ab9)) (q (w 0xcdc029800f869a 0x2bc003800b0d56 0x4e35f80030082 0x43406a820b0929) (w 0x94c27d808704d6 0x12342d882b3055a 0x19c407d84cb070a 0xe402a4015898e)))))))) (q (q (q (q (w 0x1f434d8037043a 0xb240148201037a 0x9ac08682b5055e 0x5428c85b309fa) (w 0xe14338816f01f6 0x132c263800f083e 0xd341af86ab0466 0xc020800b0026)) (q (w 0x1afc05780070166 0xe1408985b28017 0x92410084cb091a 0x7c00b834d048e) (w 0x240258755000a 0x10400380af0016 0x1635f80030d56 0x187417b82b3085d))) (q (q (w 0x10400680af069a 0xc16586ab000a 0x1a7a004c6bf000e 0xcdc029801105ee) (w 0x1c2a005c6ab0082 0x48c277872f005e 0x10417b82b302de 0x1aac28185f108fa)) (q (w 0x170c01780dc801b 0x804005800d0aba 0x2ac0ad87170072 0x10403780af013a) (w 0x10f42f8847d0166 0x1400085030a66 0x1afc00480070006 0x1afc00180428013)))) (q (q (q (w 0x1416580510012 0x1600180070002 0x145c27d82b30dad 0x118c23e85b30b7e) (w 0x254044834d0be2 0x104355800500fe 0x1afc05b86bf0006 0x1baa002c2a70007)) (q (w 0x4ec08b804b018a 0xb2c00180950426 0x2bc05980ac800f 0x2635f86ab0082) (w 0x1a7c0b38095000e 0x2bc002804106ba 0x1d5406b40078d7e 0x2540048027042a))) (q (q (w 0xb7c1a681470296 0x1041ae869f05ee 0x2bc0008007000a 0x1afc05b86bf0006) (w 0x15ac15985348003 0x157400280410d56 0x2bc000850f09de 0x35f80b70d7e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h31 h55 h59 h60 h61 h64 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545963 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1852,(R (R Z3225 u125 125) u128 128),(R u1 Z8 1)⟩,⟨Z627,Z2117,Z3760,Z627⟩,⟨Z1058,Z2381,(R Z3934 u76 76),Z1058⟩,⟨Z1447,Z2773,Z4067,Z1447⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1917 34),Z3428,(R u65 Z130 65)⟩,⟨(R u80 Z701 80),(R u123 Z2206 123),Z3827,(R u80 Z701 80)⟩,⟨(R u82 Z1113 82),(R Z2537 u97 97),Z3960,(R u82 Z1113 82)⟩,⟨Z1527,Z2878,Z4113,Z1527⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2005 u111 111) u119 119),Z3596,(R u79 Z335 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2272 u76 76) u124 124),Z3880,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,(R u123 Z2622 123),(R Z4017 u91 91),Z1192⟩,⟨(R u34 Z1719 34),(R u123 Z2941 123),Z4134,(R u34 Z1719 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2047,Z3680,(R u65 Z446 65)⟩,⟨Z949,Z2330,Z3912,Z949⟩,⟨Z1280,(R (R Z2721 u55 55) u61 61),(R Z4043 u91 91),Z1280⟩,⟨Z1778,(R Z3013 u124 124),Z4164,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1874,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z25 65)⟩,⟨(R u79 Z647 79),(R u98 Z2145 98),Z3784,(R u79 Z647 79)⟩,⟨Z1069,(R u63 Z2394 63),(R Z3939 u76 76),Z1069⟩,⟨(R (R Z1473 u31 31) u61 61),Z2781,Z4071,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1936 98),Z3517,(R u1 Z212 1)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2218 u111 111),Z3833,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3986,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1533,(R (R Z2884 u55 55) u64 64),Z4117,Z1533⟩⟩,⟨⟨(R u79 Z343 79),Z2011,Z3618,(R u79 Z343 79)⟩,⟨(R u82 Z901 82),(R Z2297 u61 61),Z3884,(R u82 Z901 82)⟩,⟨Z1216,(R u123 Z2635 123),Z4024,Z1216⟩,⟨(R u98 Z1739 98),(R u123 Z2953 123),Z4138,(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2065,Z3710,(R u65 Z452 65)⟩,⟨(R Z967 u91 91),Z2339,(R Z3918 u76 76),(R Z967 u91 91)⟩,⟨(R u82 Z1323 82),Z2732,(R Z4047 u91 91),(R u82 Z1323 82)⟩,⟨(R Z1796 u97 97),(R u127 (R u123 Z3056 123) 127),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1886,Z3328,(R u65 Z31 65)⟩,⟨(R u79 Z658 79),(R u98 Z2157 98),Z3801,(R u79 Z658 79)⟩,⟨Z1074,(R (R Z2458 u16 16) u64 64),Z3945,Z1074⟩,⟨(R (R Z1496 u95 95) u125 125),Z2793,Z4078,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),Z3540,(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u60 Z2229 60),Z3854,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1156,(R u98 (R u82 Z2583 82) 98),Z3996,Z1156⟩,⟨Z1541,(R (R Z2909 u119 119) u128 128),Z4123,Z1541⟩⟩,⟨⟨Z349,Z2021,Z3637,Z349⟩,⟨(R u82 Z907 82),Z2309,Z3896,(R u82 Z907 82)⟩,⟨Z1223,(R u60 Z2652 60),(R Z4034 u91 91),Z1223⟩,⟨Z1746,(R u60 Z2966 60),Z4148,Z1746⟩⟩,⟨⟨Z516,Z2091,Z3722,Z516⟩,⟨(R u82 Z1009 82),Z2358,(R Z3924 u76 76),(R u82 Z1009 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z4055,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1901 u97 97),Z3337,(R u65 Z126 65)⟩,⟨Z664,(R Z2191 u59 59),Z3816,Z664⟩,⟨(R u18 Z1094 18),(R u80 Z2474 80),Z3952,(R u18 Z1094 18)⟩,⟨Z1503,Z2804,Z4107,Z1503⟩⟩,⟨⟨Z300,(R Z1982 u55 55),Z3591,Z300⟩,⟨(R u80 (R Z829 u76 76) 80),(R u60 Z2235 60),Z3866,(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2597,Z4006,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z4127,(R (R (R Z1654 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z406,Z2031,Z3651,Z406⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2325 u111 111) u125 125),Z3906,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,Z2680,(R Z4039 u91 91),Z1235⟩,⟨Z1764,(R u60 Z2978 60),Z4157,Z1764⟩⟩,⟨⟨(R u79 Z556 79),Z2109,Z3739,(R u79 Z556 79)⟩,⟨Z1043,Z2369,(R Z3929 u76 76),Z1043⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2753,Z4060,(R u60 (R u28 Z1404 28) 60)⟩,⟨(R u98 Z1838 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1854,(R (R Z3226 u125 125) u128 128),(R u1 Z12 1)⟩,⟨Z628,(R u34 Z2128 34),Z3761,Z628⟩,⟨Z1063,(R u63 Z2385 63),(R Z3935 u76 76),Z1063⟩,⟨(R (R Z1469 u31 31) u61 61),Z2776,Z4068,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z139,(R u34 Z1922 34),Z3488,Z139⟩,⟨(R u80 Z713 80),(R u123 Z2210 123),Z3828,(R u80 Z713 80)⟩,⟨(R u82 Z1115 82),(R Z2538 u97 97),Z3982,(R u82 Z1115 82)⟩,⟨Z1528,(R (R Z2880 u55 55) u64 64),Z4114,Z1528⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2008 u111 111) u119 119),Z3613,(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2274 u76 76) u124 124),Z3881,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,(R u123 Z2628 123),Z4018,Z1202⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u123 Z2942 123),Z4135,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2059,Z3683,(R u65 Z447 65)⟩,⟨Z950,Z2331,Z3914,Z950⟩,⟨(R Z1285 u91 91),(R (R Z2722 u55 55) u61 61),(R Z4044 u91 91),(R Z1285 u91 91)⟩,⟨Z1781,(R Z3015 u124 124),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1875,Z3317,(R u65 Z26 65)⟩,⟨(R u79 Z648 79),(R u98 Z2148 98),Z3786,(R u79 Z648 79)⟩,⟨Z1070,(R u63 Z2396 63),Z3941,Z1070⟩,⟨Z1481,Z2782,Z4073,Z1481⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1937 98),Z3536,(R u65 Z231 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2223,Z3835,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3987,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1535,Z2901,Z4118,Z1535⟩⟩,⟨⟨(R u79 Z344 79),Z2016,Z3620,(R u79 Z344 79)⟩,⟨(R u82 Z902 82),(R Z2299 u61 61),Z3885,(R u82 Z902 82)⟩,⟨Z1217,(R u123 Z2640 123),Z4025,Z1217⟩,⟨(R u98 Z1740 98),(R u123 Z2954 123),Z4140,(R u98 Z1740 98)⟩⟩,⟨⟨Z472,Z2076,Z3716,Z472⟩,⟨(R u82 Z997 82),Z2342,(R Z3921 u76 76),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2733,(R Z4049 u91 91),(R u82 Z1332 82)⟩,⟨Z1799,(R u127 (R u123 Z3061 123) 127),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1892,Z3331,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z659 79),(R u98 Z2160 98),Z3803,(R u79 Z659 79)⟩,⟨(R u18 Z1077 18),(R (R Z2459 u16 16) u64 64),Z3949,(R u18 Z1077 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2794,Z4103,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),Z1958,Z3543,(R u65 Z238 65)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2230,Z3858,(R u80 (R u79 Z811 79) 80)⟩,⟨Z1158,(R u98 (R u82 Z2586 82) 98),Z3998,Z1158⟩,⟨Z1551,(R (R Z2910 u119 119) u128 128),Z4124,Z1551⟩⟩,⟨⟨Z363,Z2026,Z3639,Z363⟩,⟨(R u82 Z910 82),Z2311,(R Z3901 u91 91),(R u82 Z910 82)⟩,⟨Z1226,(R u60 Z2655 60),(R Z4035 u91 91),Z1226⟩,⟨Z1751,(R u60 Z2968 60),Z4152,Z1751⟩⟩,⟨⟨Z522,Z2096,Z3733,Z522⟩,⟨Z1023,Z2361,(R Z3925 u76 76),Z1023⟩,⟨(R u60 (R u28 Z1398 28) 60),(R (R Z2748 u119 119) u125 125),Z4056,(R u60 (R u28 Z1398 28) 60)⟩,⟨(R u98 Z1828 98),Z3177,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1903 u97 97),Z3339,(R u65 Z127 65)⟩,⟨Z669,(R Z2193 u59 59),Z3817,Z669⟩,⟨(R u82 Z1103 82),(R u80 Z2476 80),Z3954,(R u82 Z1103 82)⟩,⟨Z1504,Z2805,Z4108,Z1504⟩⟩,⟨⟨Z310,(R Z1983 u55 55),Z3593,Z310⟩,⟨(R u18 (R u1 Z836 1) 18),(R u60 Z2240 60),Z3873,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z4008,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z2935 u59 59) u61 61),Z4129,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z417 1),Z2040,Z3661,(R u1 Z417 1)⟩,⟨Z917,(R (R Z2326 u111 111) u125 125),Z3907,Z917⟩,⟨Z1248,(R Z2697 u124 124),(R Z4040 u91 91),Z1248⟩,⟨Z1766,Z2990,Z4158,Z1766⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z2112 u97 97),Z3756,(R (R Z562 u76 76) u91 91)⟩,⟨Z1048,Z2374,(R Z3930 u76 76),Z1048⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2755,Z4061,(R u60 (R u28 Z1410 28) 60)⟩,⟨(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1866,(R (R Z3227 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z645 79),(R u34 Z2134 34),Z3762,(R u79 Z645 79)⟩,⟨Z1064,(R u63 Z2388 63),(R Z3936 u76 76),Z1064⟩,⟨(R (R Z1470 u31 31) u61 61),Z2778,Z4069,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1929,Z3495,(R (R Z188 u66 66) u76 76)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u123 Z2212 123),Z3829,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2539 u97 97),(R Z3983 u91 91),(R u82 Z1120 82)⟩,⟨Z1529,(R (R Z2881 u55 55) u64 64),Z4115,Z1529⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2009 u111 111) u119 119),Z3614,(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2275 u76 76) u124 124),Z3882,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1210,Z2630,Z4022,Z1210⟩,⟨(R u98 Z1735 98),Z2947,Z4136,(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2063,Z3684,(R u65 Z449 65)⟩,⟨Z962,Z2332,Z3915,Z962⟩,⟨(R u28 (R u18 Z1303 18) 28),(R (R Z2724 u55 55) u61 61),(R Z4045 u91 91),(R u28 (R u18 Z1303 18) 28)⟩,⟨Z1790,(R Z3017 u124 124),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1880,Z3325,(R u65 Z28 65)⟩,⟨(R u79 Z656 79),(R u98 Z2151 98),Z3787,(R u79 Z656 79)⟩,⟨Z1071,(R u63 Z2399 63),Z3942,Z1071⟩,⟨Z1490,Z2787,Z4074,Z1490⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1942 98),Z3538,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2224,Z3837,(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),Z3988,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1536,(R (R Z2906 u119 119) u128 128),Z4120,Z1536⟩⟩,⟨⟨Z345,Z2019,Z3632,Z345⟩,⟨(R u82 Z903 82),(R Z2300 u61 61),Z3886,(R u82 Z903 82)⟩,⟨Z1218,(R Z2643 u119 119),Z4028,Z1218⟩,⟨(R u98 Z1742 98),(R Z2963 u125 125),Z4142,(R u98 Z1742 98)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z2077,Z3718,(R (R Z507 u66 66) u76 76)⟩,⟨(R u82 Z1000 82),Z2344,(R Z3922 u76 76),(R u82 Z1000 82)⟩,⟨(R Z1337 u92 92),Z2736,Z4053,(R Z1337 u92 92)⟩,⟨(R u34 Z1800 34),(R (R u123 (R Z3068 u91 91) 123) u124 124),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1893,Z3333,(R u1 Z103 1)⟩,⟨(R u79 Z660 79),Z2170,Z3806,(R u79 Z660 79)⟩,⟨(R u18 Z1083 18),(R (R Z2460 u16 16) u64 64),Z3950,(R u18 Z1083 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2799,Z4104,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z1959,Z3579,(R u65 Z239 65)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2232,Z3860,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1167,(R u98 (R u82 Z2587 82) 98),Z4000,Z1167⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z2912,Z4125,(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z2028,Z3641,(R Z375 u16 16)⟩,⟨(R u82 Z912 82),Z2320,Z3902,(R u82 Z912 82)⟩,⟨Z1231,(R u60 Z2656 60),(R Z4036 u91 91),Z1231⟩,⟨Z1754,(R u60 Z2969 60),Z4154,Z1754⟩⟩,⟨⟨(R Z534 u15 15),Z2097,Z3735,(R Z534 u15 15)⟩,⟨Z1032,Z2363,(R Z3926 u76 76),Z1032⟩,⟨(R u60 (R u28 Z1401 28) 60),(R (R Z2750 u119 119) u125 125),Z4058,(R u60 (R u28 Z1401 28) 60)⟩,⟨(R u98 Z1836 98),(R (R Z3198 u61 61) u64 64),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1906 34),Z3341,(R u65 Z128 65)⟩,⟨Z681,(R Z2195 u59 59),Z3823,Z681⟩,⟨(R u82 Z1107 82),Z2488,Z3955,(R u82 Z1107 82)⟩,⟨Z1510,Z2859,Z4110,Z1510⟩⟩,⟨⟨(R u79 Z331 79),Z1988,Z3594,(R u79 Z331 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u60 Z2242 60),Z3874,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z4012,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2938 u59 59) u61 61),Z4130,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z426 1),Z2043,Z3670,(R u1 Z426 1)⟩,⟨Z926,(R (R Z2328 u111 111) u125 125),Z3908,Z926⟩,⟨Z1267,(R Z2699 u124 124),(R Z4041 u91 91),Z1267⟩,⟨Z1769,Z2998,Z4159,Z1769⟩⟩,⟨⟨(R u28 Z585 28),(R Z2114 u97 97),Z3758,(R u28 Z585 28)⟩,⟨Z1051,Z2375,(R Z3931 u76 76),Z1051⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2761,Z4062,(R u60 (R u28 Z1413 28) 60)⟩,⟨(R u98 Z1840 98),Z3222,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1867,(R Z3228 u125 125),(R u65 Z24 65)⟩,⟨(R u79 Z646 79),Z2140,Z3763,(R u79 Z646 79)⟩,⟨Z1065,(R u63 Z2390 63),(R Z3937 u76 76),Z1065⟩,⟨(R (R Z1471 u31 31) u61 61),Z2779,Z4070,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u98 Z1932 98),Z3496,(R (R Z193 u66 66) u76 76)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u123 Z2216 123),Z3830,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1129,(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91),Z1129⟩,⟨Z1530,(R (R Z2883 u55 55) u64 64),Z4116,Z1530⟩⟩,⟨⟨Z342,(R (R Z2010 u111 111) u119 119),Z3617,Z342⟩,⟨(R u18 (R Z900 u2 2) 18),Z2276,Z3883,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1213,(R u123 Z2634 123),Z4023,Z1213⟩,⟨(R u98 Z1736 98),(R u123 Z2952 123),Z4137,(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2064,Z3703,(R u65 Z450 65)⟩,⟨(R Z965 u91 91),Z2333,Z3917,(R Z965 u91 91)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R Z4046 u91 91),(R u82 Z1319 82)⟩,⟨Z1791,(R u127 (R u123 Z3055 123) 127),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1881,Z3327,(R u65 Z29 65)⟩,⟨(R u79 Z657 79),(R u98 Z2154 98),Z3789,(R u79 Z657 79)⟩,⟨Z1072,Z2435,(R Z3944 u91 91),Z1072⟩,⟨(R (R Z1495 u95 95) u125 125),Z2788,Z4076,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1943 98),Z3539,(R u65 Z233 65)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2227,Z3848,(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),Z3994,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1539,(R (R Z2907 u119 119) u128 128),Z4121,Z1539⟩⟩,⟨⟨(R u79 Z346 79),Z2020,Z3635,(R u79 Z346 79)⟩,⟨(R u82 Z906 82),(R Z2302 u61 61),(R Z3895 u76 76),(R u82 Z906 82)⟩,⟨Z1222,Z2647,Z4031,Z1222⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,Z4147,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z512,Z2086,Z3719,Z512⟩,⟨(R u82 Z1008 82),Z2345,(R (R Z3923 u76 76) u91 91),(R u82 Z1008 82)⟩,⟨(R u28 Z1344 28),Z2745,Z4054,(R u28 Z1344 28)⟩,⟨(R u98 Z1826 98),(R u60 Z3085 60),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1900 u97 97),Z3335,(R u65 Z125 65)⟩,⟨Z663,Z2185,Z3813,Z663⟩,⟨(R u18 Z1089 18),(R (R Z2461 u16 16) u64 64),Z3951,(R u18 Z1089 18)⟩,⟨Z1500,Z2802,Z4105,Z1500⟩⟩,⟨⟨Z262,(R Z1979 u55 55),Z3589,Z262⟩,⟨(R u80 (R u79 Z813 79) 80),(R u60 Z2233 60),Z3861,(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,Z4004,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u80 Z1646 80),(R (R Z2933 u59 59) u61 61),Z4126,(R u80 Z1646 80)⟩⟩,⟨⟨(R u80 Z399 80),Z2029,Z3642,(R u80 Z399 80)⟩,⟨(R u82 Z914 82),(R (R Z2323 u111 111) u125 125),Z3903,(R u82 Z914 82)⟩,⟨Z1234,Z2679,(R Z4038 u91 91),Z1234⟩,⟨Z1763,(R u60 Z2977 60),Z4155,Z1763⟩⟩,⟨⟨(R u79 Z551 79),Z2103,Z3738,(R u79 Z551 79)⟩,⟨Z1038,Z2367,(R Z3928 u76 76),Z1038⟩,⟨(R u60 (R u28 Z1403 28) 60),(R (R Z2752 u119 119) u125 125),Z4059,(R u60 (R u28 Z1403 28) 60)⟩,⟨(R u98 Z1837 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1916 34),Z3397,(R u65 Z129 65)⟩,⟨(R u80 Z700 80),(R u123 Z2204 123),Z3826,(R u80 Z700 80)⟩,⟨(R u82 Z1109 82),Z2499,Z3957,(R u82 Z1109 82)⟩,⟨Z1516,Z2872,Z4111,Z1516⟩⟩,⟨⟨(R u79 Z334 79),Z1997,Z3595,(R u79 Z334 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2254,Z3875,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R (R Z2620 u55 55) u59 59),Z4016,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u123 Z2940 123),Z4132,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),Z2045,Z3675,(R u65 Z443 65)⟩,⟨Z935,Z2329,Z3909,Z935⟩,⟨Z1268,Z2700,(R Z4042 u91 91),Z1268⟩,⟨Z1777,Z3010,Z4162,Z1777⟩⟩,⟨⟨Z618,(R Z2115 u97 97),Z3759,Z618⟩,⟨Z1057,Z2377,(R Z3933 u76 76),Z1057⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2762,Z4064,(R u60 (R u28 Z1414 28) 60)⟩,⟨Z1850,(R (R Z3224 u125 125) u128 128),Z1850,Z1850⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
