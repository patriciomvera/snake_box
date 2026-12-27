import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123159127523406) (lf 155659) (lf 155659)) (lf 96768768688294) (lf 6241820693) (lf 3490079)) (node (lf 3422724115) (lf 3825541145) (lf 123709890978005) (lf 3514795)) (node (lf 8043492070650799079562) (lf 1745097) (lf 132506789159081) (lf 119856431841296)) (node (lf 96218610196615) (lf 15906480331) (lf 112434676543674628493180980) (lf 1597603))) (node (node (node (lf 188423) (lf 15033213024) (lf 188423) (lf 188423)) (lf 132503030849681) (lf 1630359) (lf 3440943)) (node (lf 117108525670547) (lf 102816351084699) (lf 9298154428528259072156) (lf 3178861)) (node (lf 10671571094) (lf 1646665) (lf 62129722712109) (lf 13087473688)) (node (lf 15637815465) (lf 13960339658) (lf 68727329366077) (lf 933923))) (node (node (node (lf 221195) (lf 16913309820) (lf 221195) (lf 221195)) (lf 7717937171) (lf 1794139) (lf 3522875)) (node (lf 10330573028832560988180) (lf 12685107381) (lf 12987084341976316444752) (lf 3309941)) (node (lf 1843353) (lf 15638143177) (lf 139104127393965) (lf 10469531676)) (node (lf 129204361732267) (lf 132505178595533) (lf 8658067569) (lf 138550143057966))) (node (node (lf 3154370577) (lf 16443154611) (lf 120960977617050) (lf 3342667)) (node (lf 50031738707987) (lf 1515697) (lf 2007269) (lf 3359103)) (node (lf 1417385) (lf 129207314800843) (lf 132506990739664) (lf 13087522846)) (node (lf 7315365933) (lf 1728595) (lf 3514795) (lf 14631329882)))) (node (node (node (node (lf 1335431) (lf 128656685744206) (lf 1335431) (lf 1335431)) (lf 11745444006) (lf 14832836821) (lf 3309861)) (node (lf 5570453523) (lf 12416524441) (lf 139103053766869) (lf 3359079)) (node (lf 51131384569883) (lf 1876181) (lf 1630362445917470794) (lf 9664512016)) (node (lf 3288670247) (lf 15906611405) (lf 1135041811574325428) (lf 14631067738))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 11879653521) (lf 53332287332377) (lf 3309875)) (node (lf 2080579607) (lf 846779546229620890) (lf 6510338079) (lf 3285391)) (node (lf 10671562897) (lf 5973352521) (lf 68727060930637) (lf 10201374744)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (node (lf 5033385995) (lf 16912449638) (lf 5033385995) (lf 5033385995)) (lf 98968060313746) (lf 51133398212635) (lf 3547567)) (node (lf 1269787) (lf 139100906021045) (lf 123709823844560) (lf 3424633)) (node (lf 319523) (lf 50033081294923) (lf 9298240007367613317292) (lf 123155772080156)) (node (lf 129204361715851) (lf 114912858284177) (lf 8657969249) (lf 119859250413626))) (node (node (lf 5301854219) (lf 16443220149) (lf 1810525) (lf 3162451)) (node (lf 120407194837147) (lf 680003) (lf 1612345848116297798) (lf 3473791)) (node (lf 1876141) (lf 8043708269824413548682) (lf 1085497268139327664) (lf 10604027934)) (node (lf 12685025453) (lf 12470404363979179180050) (lf 3178773) (lf 1597541)))) (node (node (node (node (lf 1597579) (lf 123159932829786) (lf 1597579) (lf 1597579)) (lf 26941189333009) (lf 16443416725) (lf 3375401)) (node (lf 12013756563) (lf 33539064422427) (lf 139103322218709) (lf 3506535)) (node (lf 10478164998020038606860) (lf 56630151012359) (lf 130307900137643) (lf 138548129792016)) (node (lf 7046897705) (lf 5436465223) (lf 7852466233) (lf 1335397))) (node (node (node (lf 891803995751907463) (lf 1876070) (lf 891803995751907463) (lf 891803995751907463)) (lf 8855234388183685070992) (lf 6510288921) (lf 3473719)) (node (lf 87421443301523) (lf 68723570860085) (lf 1843297) (lf 3482023)) (node (lf 1843359) (lf 7047028745) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 58827831877675) (lf 62127843434513) (lf 139104127525053) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 16107061360) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 12765570287955624935450) (lf 3260741)) (node (lf 32437539397651) (lf 12684992669) (lf 125359560868002) (lf 3539321)) (node (lf 1368227) (lf 58829174300683) (lf 62129454063665) (lf 128653330300956)) (node (lf 8633913990596238000266) (lf 132506252353741) (lf 3227907) (lf 12483084346))) (node (node (lf 9961593105863934033926) (lf 3422871575) (lf 53332555816989) (lf 3391835)) (node (lf 102815008776339) (lf 1728707) (lf 1908841) (lf 85771570872336)) (node (lf 3154452519) (lf 5436448843) (lf 1666395641519816786) (lf 131951999451166)) (node (lf 1433647) (lf 14698569875) (lf 3490073) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 11879702697) (lf 1777863) (lf 3309867)) (node (lf 1220629) (lf 1414163272302936090) (lf 139103322218653) (lf 3391851)) (node (lf 2080595991) (lf 113812943986823) (lf 129207784521898) (lf 10939990040)) (node (lf 12416524455) (lf 114912858300615) (lf 1693423836420833336) (lf 15704342563))) (node (node (node (lf 900812294652502150) (lf 16108003440) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878454323) (lf 15101272265) (lf 3391803)) (node (lf 10671546515) (lf 68723570810909) (lf 106390194929471084095537232) (lf 3391859)) (node (lf 1286289) (lf 13490512009) (lf 139104127639757) (lf 10469269532)) (node (lf 58827831861259) (lf 53331750363153) (lf 139104060407996) (lf 11677777966))) (node (node (lf 2080514059) (lf 7852171285) (lf 121510733439131) (lf 3211591)) (node (lf 50029859659795) (lf 9298010295745849426076) (lf 958565) (lf 3391869)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 13577380161131920359472) (lf 10603487262)) (node (lf 3020251149) (lf 132506252353681) (lf 3350935) (lf 138550948364346))) (node (node (lf 14027202705) (lf 170427658059798) (lf 68725987057741) (lf 3375457)) (node (lf 120409073901723) (lf 1646787) (lf 7047274537) (lf 95667175669776)) (node (lf 6912598055) (lf 7315529805) (lf 2007157) (lf 11678277678)) (node (lf 3154468903) (lf 6241820755) (lf 3391773) (lf 933955))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825253454) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 7852433429) (lf 3522847)) (node (lf 3422740499) (lf 466985) (lf 123709890977997) (lf 3539297)) (node (lf 8043618171440365453450) (lf 1876169) (lf 128108407095464) (lf 123154966773776)) (node (lf 95668787273890) (lf 13758980237) (lf 139104664330421) (lf 13825064995))) (node (node (node (lf 319495) (lf 15369764960) (lf 319495) (lf 319495)) (lf 11879686289) (lf 118761350283414) (lf 3457327)) (node (lf 810733705035423890) (lf 103366643826858) (lf 9298167940976408625308) (lf 3244397)) (node (lf 10671595673) (lf 5436416071) (lf 68726792478797) (lf 113259898847256)) (node (lf 12416524425) (lf 13960339654) (lf 68727329235005) (lf 1335410))) (node (node (node (lf 352267) (lf 15704342630) (lf 352267) (lf 352267)) (lf 92487031319405306755432466) (lf 52233044189259) (lf 3178813)) (node (lf 10330573028832560988168) (lf 12685107373) (lf 15101305049) (lf 3252619)) (node (lf 1843345) (lf 14564270217) (lf 9298240007368016167116) (lf 13087506460)) (node (lf 129205167038635) (lf 114912858316945) (lf 8658067553) (lf 12482797626))) (node (node (lf 5301854225) (lf 12685090997) (lf 120960977551514) (lf 3440975)) (node (lf 85232590957988797898440714) (lf 12617973936) (lf 57731273482311) (lf 3383707)) (node (lf 1482921) (lf 120410416439435) (lf 132506990739632) (lf 113260301500446)) (node (lf 11879686315) (lf 63228026200147) (lf 3547567) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 131955220676686) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 16443449557) (lf 3326245)) (node (lf 10403094675) (lf 101716906541208) (lf 121510733455517) (lf 3408231)) (node (lf 51131384569877) (lf 1026937276964864194) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 3825541159) (lf 15906480269) (lf 8658001977) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 15033319520) (lf 13355786375) (lf 13355786375)) (lf 16174686377) (lf 5973385241) (lf 3359031)) (node (lf 1677910023) (lf 102816283967642) (lf 6376087631) (lf 3375473)) (node (lf 1302681) (lf 7047094345) (lf 68727060930605) (lf 15369175064)) (node (lf 1400875) (lf 53331750412361) (lf 14020102025498824769596) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 50033349713947) (lf 3178821)) (node (lf 17044376608779) (lf 139100906021037) (lf 1859683) (lf 3449251)) (node (lf 352291) (lf 58829174317131) (lf 1974385) (lf 10469810204)) (node (lf 129205167022219) (lf 132506252353743) (lf 3162371) (lf 123157785346106))) (node (node (lf 3154370567) (lf 9002857885867424759956) (lf 53332555817045) (lf 3277139)) (node (lf 120407060603027) (lf 811075) (lf 1612345848116297766) (lf 3506559)) (node (lf 1876149) (lf 8634004080183119200394) (lf 64329148555347) (lf 15369224222)) (node (lf 15906250925) (lf 12470512450370236071954) (lf 3277077) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 14630559834) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 9003002018649834406036) (lf 3162411)) (node (lf 14161240211) (lf 32439015923739) (lf 123709890928797) (lf 3539303)) (node (lf 12684861595) (lf 12027628456416746422278) (lf 129758144512202) (lf 85772107743256)) (node (lf 7046766601) (lf 52232104534087) (lf 8657903673) (lf 1876131))) (node (node (node (lf 22541666230281) (lf 15704342629) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 5973286937) (lf 3506487)) (node (lf 10268893331) (lf 33539064438813) (lf 53332690051161) (lf 3506545)) (node (lf 10537345169) (lf 14027399367) (lf 139104396091627) (lf 10201481240)) (node (lf 32438747488267) (lf 62128917192781) (lf 139104597410012) (lf 123156980039726))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 12765561280206010400794) (lf 3293509)) (node (lf 32437539397643) (lf 16980091053) (lf 827491) (lf 3187075)) (node (lf 1400995) (lf 58829979607051) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 1417261) (lf 123709085556881) (lf 3260675) (lf 128655343566906))) (node (node (lf 1187857) (lf 170428060811302) (lf 68725718605853) (lf 3490139)) (node (lf 120407194820755) (lf 1859779) (lf 7584161895) (lf 86871082516496)) (node (lf 56628003282983) (lf 6241755211) (lf 1666395641519816754) (lf 10604134430)) (node (lf 26941189349415) (lf 981901281160872082) (lf 3522841) (lf 15705071722)))) (node (node (node (node (lf 73735) (lf 131956025983066) (lf 73735) (lf 73735)) (lf 132503030849705) (lf 1777815) (lf 3326251)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 139103053717661) (lf 3441003)) (node (lf 52228882915351) (lf 13490512007) (lf 1941613) (lf 95667712540696)) (node (lf 15637749927) (lf 114363102478534) (lf 1693423835615526968) (lf 15704809578))) (node (node (node (lf 900812294652559497) (lf 933989) (lf 900812294652559497) (lf 900812294652559497)) (lf 63225475784723) (lf 15101272217) (lf 3440955)) (node (lf 10671546503) (lf 68723570745373) (lf 12987084341976450695256) (lf 3424627)) (node (lf 1843357) (lf 14564335817) (lf 139104127639725) (lf 10940022812)) (node (lf 90067113590792198824411146) (lf 62128917192721) (lf 1056863) (lf 128654538260526))) (node (node (lf 3154255883) (lf 12416622771) (lf 121510733373595) (lf 3342663)) (node (lf 32437673615371) (lf 12685090993) (lf 1876195) (lf 3416479)) (node (lf 1384611) (lf 120410416455883) (lf 132507057856721) (lf 10940039198)) (node (lf 7315234859) (lf 8265082710607389065360) (lf 3416479) (lf 13825065027))) (node (node (lf 936845489248239752) (lf 1515577) (lf 53332555702301) (lf 3440993)) (node (lf 120409073868947) (lf 1679555) (lf 7584161865) (lf 102264245534736)) (node (lf 56628003266567) (lf 7315628109) (lf 8389566579) (lf 12482723875)) (node (lf 1360113478899417126) (lf 7852433491) (lf 3359007) (lf 1597554))))) (node (node (node (node (node (lf 1138823) (lf 15369617486) (lf 1138823) (lf 1138823)) (lf 11812593834) (lf 14832804051) (lf 3178789)) (node (lf 5570224147) (lf 466969) (lf 139103322218715) (lf 3162467)) (node (lf 1286173) (lf 1745101) (lf 1925227) (lf 9664503824)) (node (lf 92370185240710) (lf 14832771277) (lf 138554908639412) (lf 13825761358))) (node (node (node (lf 581639) (lf 15033221216) (lf 581639) (lf 581639)) (lf 16174686381) (lf 1777753) (lf 3522863)) (node (lf 1237015) (lf 103366643826842) (lf 6510338139) (lf 3309933)) (node (lf 1302685) (lf 5973286983) (lf 68726792478765) (lf 119856968712216)) (node (lf 15637881001) (lf 13893189830) (lf 68726792364093) (lf 16912449571))) (node (node (node (lf 614411) (lf 16107044966) (lf 614411) (lf 614411)) (lf 102816485367955) (lf 52233044189211) (lf 3326269)) (node (lf 10268893333) (lf 12685107357) (lf 15101305041) (lf 3375481)) (node (lf 1008893188419813520) (lf 15638012041) (lf 8855504637150434525356) (lf 113260167282716)) (node (lf 102816082649227) (lf 123709085573321) (lf 1056881) (lf 13087752250))) (node (node (lf 5301985297) (lf 12416622741) (lf 990912328639266970) (lf 3490127)) (node (lf 87421711769747) (lf 581699) (lf 57731273482279) (lf 3408255)) (node (lf 1876137) (lf 129206509461643) (lf 132506990543024) (lf 119857371365406)) (node (lf 12684992683) (lf 63227623530515) (lf 3383707) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 13825359950) (lf 1204363) (lf 1204363)) (lf 26941189365777) (lf 16443482325) (lf 3211559)) (node (lf 10403111059) (lf 1531963) (lf 139103053766861) (lf 3424615)) (node (lf 10478020865789331144716) (lf 1630279) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 3825606697) (lf 1695823) (lf 7852597337) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 6510288969) (lf 3408183)) (node (lf 2080563219) (lf 1548349) (lf 6376087583) (lf 3441009)) (node (lf 1302673) (lf 5436416009) (lf 110016382146554406048989228) (lf 10201382936)) (node (lf 32438747504683) (lf 62128917192783) (lf 14020102025498287898684) (lf 13087653934))) (node (node (node (lf 13624254603) (lf 15704408170) (lf 13624254603) (lf 13624254603)) (lf 3825639475) (lf 12765570287955625001034) (lf 3195205)) (node (lf 32437673631771) (lf 139100906021021) (lf 63229100089443) (lf 3473785)) (node (lf 417827) (lf 58829979639883) (lf 62129722695761) (lf 15369207836)) (node (lf 6862972516324592599178) (lf 123709085573265) (lf 3187075) (lf 12483076154))) (node (node (lf 5301854215) (lf 3825623079) (lf 53332555817037) (lf 3342675)) (node (lf 120407060603019) (lf 1630403) (lf 1612345848116068390) (lf 3539327)) (node (lf 1026919682631073954) (lf 8634058123378647646346) (lf 64329148424243) (lf 10604036126)) (node (lf 15906349229) (lf 14698586323) (lf 3375385) (lf 835651)))) (node (node (node (node (lf 1597587) (lf 15369715802) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 14564352199) (lf 3244331)) (node (lf 14161436819) (lf 1414163272303001642) (lf 139103322218701) (lf 3211625)) (node (lf 14832345243) (lf 12027736542807803314182) (lf 129758144512170) (lf 86871619387416)) (node (lf 89464347826477860678582280) (lf 5302214727) (lf 1693423836420964440) (lf 835619))) (node (node (node (lf 92918464454791) (lf 15705350250) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 15101272277) (lf 3522871)) (node (lf 10671562903) (lf 68723570860077) (lf 53332690051153) (lf 3539313)) (node (lf 1286297) (lf 14564270279) (lf 132507057873101) (lf 138548666662936)) (node (lf 58827831894059) (lf 53331750395921) (lf 139104597409980) (lf 11677769774))) (node (node (node (lf 42333143965709) (lf 16912449650) (lf 42333143965709) (lf 42333143965709)) (lf 7852204085) (lf 12765570287405265141786) (lf 3342661)) (node (lf 50031738724379) (lf 16980091037) (lf 860261) (lf 3219847)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 13577380161132188991536) (lf 10469916700)) (node (lf 3288703019) (lf 132506252353737) (lf 3293443) (lf 131953878499386))) (node (node (lf 3288473613) (lf 170428060811286) (lf 68725987057749) (lf 3244381)) (node (lf 102815008776331) (lf 630857) (lf 62129454243913) (lf 9663963152)) (node (lf 6912548903) (lf 7315497035) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 3288719403) (lf 1744981) (lf 3244315) (lf 16107044931)))) (node (node (node (node (lf 2617319431) (lf 14630666330) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 1728711) (lf 3359023)) (node (lf 10182981059645553156114) (lf 103916399648939) (lf 139103053652125) (lf 3457387)) (node (lf 1288081172555055126) (lf 13893165191) (lf 68727060930667) (lf 102264782405656)) (node (lf 12416589993) (lf 114363102478534) (lf 2072701) (lf 16107044899))) (node (node (node (lf 1138699) (lf 1876082) (lf 1138699) (lf 1138699)) (lf 3959840787) (lf 14564270233) (lf 3473723)) (node (lf 711652314142883974) (lf 11658617006051033448476) (lf 12987084341976450695248) (lf 3473779)) (node (lf 1253521) (lf 15638077641) (lf 139104396091597) (lf 95667980976156)) (node (lf 90068884478223274941366282) (lf 101553901283135817486237712) (lf 25636634718) (lf 131953073193006))) (node (node (lf 2080514055) (lf 12685058227) (lf 120410684874907) (lf 3162443)) (node (lf 50029859659787) (lf 1548473) (lf 1908965) (lf 3441021)) (node (lf 1417379) (lf 129206509478091) (lf 132507057856689) (lf 95668115193886)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 3449251) (lf 13826023502))) (node (node (lf 1204243) (lf 3825639449) (lf 68725987057693) (lf 3473761)) (node (lf 120409073868939) (lf 1745091) (lf 7584161833) (lf 13087408144)) (node (lf 6912532487) (lf 14027432139) (lf 7852679253) (lf 12483584058)) (node (lf 97318524510375) (lf 6241853525) (lf 3408159) (lf 16913031292))))) (node (node (node (node (node (lf 1204359) (lf 13825261646) (lf 1204359) (lf 1204359)) (lf 11812593830) (lf 16443416787) (lf 3195173)) (node (lf 3422773267) (lf 12416622745) (lf 123709890977949) (lf 3309923)) (node (lf 51129237069845) (lf 1876173) (lf 59930565173291) (lf 15369109520)) (node (lf 1384489) (lf 15906513101) (lf 134705476960436) (lf 14630469667))) (node (node (node (lf 4764917767) (lf 128657893703776) (lf 4764917767) (lf 4764917767)) (lf 132503030833297) (lf 6510288981) (lf 3162419)) (node (lf 1677910035) (lf 103366643761306) (lf 6510338127) (lf 3342701)) (node (lf 15100797085) (lf 7047028807) (lf 59930564993069) (lf 123155503644696)) (node (lf 15637749897) (lf 1712209) (lf 14020102025498824900700) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 933990) (lf 2885902347) (lf 2885902347)) (lf 102266662445218) (lf 51133398278219) (lf 3350935)) (node (lf 7969822186296669536392) (lf 16980091067) (lf 15101272273) (lf 3408249)) (node (lf 1335331) (lf 1663051) (lf 9298226494919463764140) (lf 119857237147676)) (node (lf 129205167055019) (lf 132505178595529) (lf 1056865) (lf 113262180548666))) (node (node (lf 3154370571) (lf 16443187381) (lf 120410617757850) (lf 3244369)) (node (lf 102815008792731) (lf 614467) (lf 56631493189671) (lf 3441023)) (node (lf 1482925) (lf 129207314768011) (lf 132506722107568) (lf 123155906297886)) (node (lf 15906218155) (lf 63228026183699) (lf 3244303) (lf 1876035)))) (node (node (node (node (lf 1335435) (lf 138552290541646) (lf 1335435) (lf 1335435)) (lf 62125695688749) (lf 14832803989) (lf 3309863)) (node (lf 12013723795) (lf 33539064487963) (lf 139103053766813) (lf 3457383)) (node (lf 10478164998020038606868) (lf 56630151028807) (lf 1630361895557480490) (lf 9664610320)) (node (lf 7046832169) (lf 5436465227) (lf 7852597305) (lf 1876003))) (node (node (node (lf 13356032135) (lf 835685) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 53332287234073) (lf 3424567)) (node (lf 2080563207) (lf 33539064504349) (lf 6375989279) (lf 3457393)) (node (lf 15100797073) (lf 7047159881) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 58827026571307) (lf 53331750412305) (lf 139104664395965) (lf 113261375242286))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 12765570287955625000986) (lf 3227973)) (node (lf 50029859676187) (lf 16980091061) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 811043) (lf 50033081278475) (lf 62129722695729) (lf 10469818396)) (node (lf 8633859947400709554314) (lf 132505178595473) (lf 3195139) (lf 15369453626))) (node (node (lf 5301985311) (lf 3825524759) (lf 68725987057755) (lf 3359067)) (node (lf 120409073885339) (lf 1663171) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1368103) (lf 1679437) (lf 63228563054643) (lf 128653464518686)) (node (lf 15906218125) (lf 14295916691) (lf 3424537) (lf 1597542)))) (node (node (node (node (lf 873787397950750854) (lf 14630568026) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849709) (lf 1777875) (lf 3260715)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 123709890863261) (lf 3359083)) (node (lf 1302559) (lf 13893181639) (lf 129758144315562) (lf 10200834072)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 1693423836420964408) (lf 1335398))) (node (node (node (lf 900812294115631238) (lf 16107044965) (lf 900812294115631238) (lf 900812294115631238)) (lf 7717953587) (lf 14564368537) (lf 3359035)) (node (lf 10268893319) (lf 68723570860061) (lf 53332555800657) (lf 3359091)) (node (lf 15100780697) (lf 15638012103) (lf 132507057873069) (lf 86871887822876)) (node (lf 58827026554891) (lf 62128917192777) (lf 139104597278908) (lf 15369355310))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 121510733439179) (lf 3162439)) (node (lf 32437673615379) (lf 139100905906333) (lf 893029) (lf 3375485)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 13577380161132188794928) (lf 138548935098396)) (node (lf 4094009387) (lf 123709085524113) (lf 3326211) (lf 12483182650))) (node (node (lf 5436219409) (lf 170428060712982) (lf 53332555767837) (lf 3318163)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 7047274569) (lf 10939924496)) (node (lf 3154436103) (lf 6241787981) (lf 1666395090623021106) (lf 11677319203)) (node (lf 3288719399) (lf 5973385299) (lf 3375389) (lf 16107724912)))) (node (node (node (node (lf 4764803079) (lf 138553095848026) (lf 4764803079) (lf 4764803079)) (lf 16174686383) (lf 1728663) (lf 3408175)) (node (lf 86321931657363) (lf 103916399583387) (lf 8265136760400524181660) (lf 3539307)) (node (lf 10671579287) (lf 927851487757353094) (lf 62129722712141) (lf 10201096216)) (node (lf 11879653513) (lf 114363102478534) (lf 68727329366109) (lf 16107462768))) (node (node (node (lf 2885787659) (lf 16912449637) (lf 2885787659) (lf 2885787659)) (lf 7718002739) (lf 1008925627771322520) (lf 3506491)) (node (lf 1253401) (lf 11658900734476825231388) (lf 12987084341976450662480) (lf 3539315)) (node (lf 15100747921) (lf 14027399305) (lf 139104396091565) (lf 102265050841116)) (node (lf 102816082665643) (lf 123709085573325) (lf 1056893) (lf 11677876270))) (node (node (lf 3154255879) (lf 12148170901) (lf 120960977617098) (lf 3244363)) (node (lf 50031738740763) (lf 1548465) (lf 1941733) (lf 3539325)) (node (lf 1482915) (lf 129207314784459) (lf 132507057660081) (lf 102265185058846)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3482023) (lf 14630469699))) (node (node (lf 1812111379) (lf 466997) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 6862900449933387776138) (lf 1679561) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 7852679221) (lf 1597475)) (node (lf 96768768688294) (lf 7852466261) (lf 3440927) (lf 119860592590926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215e38182130f65 0x21660a4814f09d5 0xe8242dc33b0615 0xccc1d0485d874e) (w 0x184384485f874a 0x218e371868890c3 0x18822fdc6e30bf5 0x13cc41248658d96)) (q (w 0x21a6218872c90cf 0x10c4398486b89e6 0xf0c1d0486d9052 0x21a6434882490df) (w 0x1ab2438c6cb0d91 0x1f2a439c6c90d96 0x10f4185487581be 0x1b24365867a887b))) (q (q (w 0x165243cc4bf10ef 0x37c3e8487b89e6 0x1b842de487d902e 0x1b8c362487f8bca) (w 0x220e37186e09103 0x12fc442c5bd0cf2 0x13a443186c4910f 0x18da444c4f310f6)) (q (w 0xeec384488b8dc6 0xeec379488d908a 0x19dc304488f8ee2 0x224617b81590ca6) (w 0x13bc449c5df0d1d 0x225e430876c912b 0x16f4441c8830d89 0x18aa44dc87b1133)))) (q (q (q (w 0xd8422f48819102 0x227e0e382a2913b 0x228617782f30a25 0xe92451c30d0749) (w 0x229e00b88a5863a 0xe8a454c37d10b5 0x1b8c35548ab86fa 0xc2a370c6e1115b)) (q (w 0x16621e1c3c30792 0xcfc01848af90ee 0x22ce2f186029163 0x14bc32786c30d45) (w 0x71c104452f85ee 0x22de0bc81fa916b 0xe8a45cc1ab054d 0x11c43a948bb874e))) (q (q (w 0x1bac2de48bd9036 0x16f42f186ec8dd7 0xe8a301c603117f 0x71c3af48c1861a) (w 0xeec25f48c38eba 0x12942548764918b 0x20442568766918f 0x1b4c31348c7918e)) (q (w 0x232619b85028c4f 0x16d2465c2170409 0x1582466c1e503ce 0x14cc28948cf8a66) (w 0x234e16287d891a3 0x234a46ac28702d9 0x179436b48d385aa 0x2366340867e91af))))) (q (q (q (q (w 0x18ba332c6810cc9 0x3b400b48db8bba 0x1b8c33748dd81d6 0x18fa470c67911bf) (w 0x1b6c31c48e38bc2 0x238e471867291cb 0x239e3f08789002d 0x5a46fc8df0dad)) (q (w 0x5a3fec7a70ffa 0x5a474c78d0fca 0xc2a475c7c50efa 0x16f2476c483078a) (w 0x22fc31a46e78dce 0x1254248830a917f 0x235614488d491df 0x23c6246835b08c5))) (q (q (w 0x188a21bc4370879 0xefc185443d8bbe 0x4400a80fe8c47 0x1e4e3c9801691e7) (w 0x3dc00b48f58616 0xbc422f48f781e6 0x129440a48f985de 0x129440f48fb9046)) (q (w 0x220413b48fd905a 0x178431948ff8b32 0x16ca480c60104ee 0x17fa481c4df09c2) (w 0x1ac4374490591b6 0x18962f18624920f 0x1b62484c48d0615 0x1784300490b8db6)))) (q (q (q (w 0x180610a816c8bc3 0xa8a486c64b05ed 0x16d2487c15302aa 0x2354488c4df09c2) (w 0x1e9c0b6490f921e 0x176430547a79082 0x86430045d982b2 0xb8c0f182a28c03)) (q (w 0xb1c152460b8586 0x245607c81209227 0x3e407a80f111cd 0x3d40788016922f) (w 0x246e10f82e29233 0xa5c48ec8e50c59 0x22bc260491f84f2 0x248636d8670915f))) (q (q (w 0xe8a491c5bf0ee9 0x249e4778925862e 0xf543ee880511dd 0x171c3b349298796) (w 0x2196432862e9257 0x1d72331c6cb0cc5 0x117a496c7af095e 0x13cc276492f86c6)) (q (w 0x1de43d680169263 0x1f743c280169267 0x2094254876c926b 0x24e6266876e926f) (w 0x1334413493b8ee6 0x24ec254882b127b 0x1dac2548822927f 0x1e34254875a9283)))))) (q (q (q (q (q (w 0x25162e388249287 0x15942b1833d0a05 0x1db4066874e928f 0x171c41449498fa2) (w 0xd042b3494b8b8a 0xdf41ef43418676 0x25361d183a50676 0x20424a7c5df0d5d)) (q (w 0x25463a4882d08e6 0x254e0f281ed0a2d 0x2556180830507bd 0x1a5a4abc8670aa5) (w 0x256e36289598dc6 0x154c4aec8730b35 0x258616e82a492bf 0x258e0b081670515))) (q (q (w 0xc344b2c3e10845 0x25a6105820692cf 0xa8c15380910491 0x25b603087b292d7) (w 0x25be3c6896b037e 0x18ec4b8c6cb0d75 0xadc11f82970ae6 0x1d244b787cb019a)) (q (w 0x4d414388d50ece 0x1334411878d0256 0xb74415857b104a 0xe1c0f3854691ab) (w 0x1ecc2b385630402 0x219c0b781791052 0x18b42cb827309e2 0x1ae42f285db0d8a)))) (q (q (q (w 0x208c2dd85730d6e 0x15ec4138825099a 0x3bc0a2496f905a 0xdf41b64973918e) (w 0x25de1d18975874a 0x81c255802f1002 0x25cc07c89191022 0x1cc46a8963039e)) (q (w 0xb84413878d0fca 0x109421148d5809e 0x5bc016845d11fe 0x23a418e8207074a) (w 0x12bc07d81cf1002 0x231c39389630152 0x1c0c096813d0ece 0xa94151804f11aa))) (q (q (w 0x25bc119823f0f96 0x9ec2dd82e105ba 0x20b4415857b0f1a 0x20a410f87b291ab) (w 0x9cc433897382f2 0x176c362862d0b2e 0x25bc35b86b90bca 0x209426685bb0ae6)) (q (w 0x25be416857b104e 0x1ada4bcc8ad0d2d 0x146c2b1497b8dc6 0x158c1c3854692fb) (w 0x25fe0b281a50ace 0x1ffc4c0c31d0745 0x5a4c1c0f91232 0x1d8c3b080fb1302))))) (q (q (q (q (w 0x261625484a7118e 0x261407c87e11305 0x25d24c1c4a7094a 0x245c3ff87e1063a) (w 0x25e4285497581f2 0x1dc428e84f30aa6 0x26163b789371276 0x13c4c183a712ea)) (q (w 0x12a425384a50b76 0x26124bac1ab02a6 0x10741d249838b76 0x231c3b18467130b) (w 0x4824c3c4a9094e 0x6640c14989816a 0x263618e80309317 0x263e17682f10845))) (q (q (w 0x154a4c8c179102d 0x1aac4c9c51d09e6 0x1adc1e385e50ee2 0xf841f685710616) (w 0x2dc1d18423074e 0x1dcc2bd85bb063a 0xaaa4cac761086e 0x8cc11f875f01de)) (q (w 0x1adc28785730356 0x166436285e50d2e 0xd6c4ca87150862 0x16ec18e83a5068e) (w 0x1dcc2bd84a70ec6 0x256436b49978952 0x14742d385091333 0xc5c1d183c70ee2)))) (q (q (q (w 0x1184234848b0616 0xd8c1ad801707e2 0x265c46e8987068e 0x250c4a088c70b76) (w 0x24dc3b084a70ec6 0x122e25487730af6 0xc2c1e389930ee1 0x1d842dd8385074e)) (q (w 0x265e4bd86aa9327 0xf841f689930ae2 0x15ec23384630736 0x1b6c31649938ee6) (w 0x1074233499b8d72 0x235c35b49939326 0x8fc15b85730b56 0x3f445348d78b76))) (q (q (w 0x2504463899301f6 0x1d7c49b87611286 0x1dcc2bd873711ae 0x21dc26049938eea) (w 0xe9c21888ae933b 0xc744ca83a30e2a 0x15ec25387630b76 0x22be23e84a90ee6)) (q (w 0xb6c4c1897f02d9 0xaac15281ab04c6 0xe9c059808f12c6 0x128c20483a30846) (w 0x5c07d83f108c2 0x1d844a0835b115e 0x129c3b1899306c6 0x11f446b875f1286))))))) (q (q (q (q (q (q (w 0x9ec3b7848b0e6e 0x24dc49d87730af6 0x231c46a84a90eea 0x146c2b0877085b7) (w 0x165c2d384f109e6 0x1adc2f286c50dae 0xe6404b82330ae6 0x128c20782db0842)) (q (w 0x5c1f880fb08c2 0x250c4a085bb115e 0x15ec46b875f0ec2 0x264c1ad83630ee6) (w 0x1dd4245873708fa 0x9ec3b789371276 0x235425484a70ec6 0x3a425142db918e))) (q (q (w 0xbec17e88f908ce 0x235a207c2ef05e2 0x25e4286498388fa 0x1f1c07c89609327) (w 0x1adc2b98233047e 0x10c42cc86c50bca 0x15ec266812b0e46 0x1ffc4048807101a)) (q (w 0x129c252827b0b76 0x2ec05c801692c3 0x119c0908363132b 0xc7445d84c0933f) (w 0x3dc39f801708fa 0xf844cf80f901e6 0x13342b98571047e 0x159444648bb8b76)))) (q (q (q (w 0x169c260851b074e 0x22ec2dd874f08fa 0xeec2b2884a9177 0x169c260851b074e) (w 0x16ec3a8870b08fa 0xe9c2b288509343 0x169c260851b0a3a 0x268445d875508fa)) (q (w 0x177435b86d90cf6 0x1b1c36485e50bb6 0x22ee2dd85990d8a 0x159c464c4dd1191) (w 0xe8c1dd885112fe 0x137c2a349a1874e 0x159c2b183c11347 0x1474279895e934b))) (q (q (w 0xbfc2a3495f8b76 0x269426e8503128e 0x257c42649a592fe 0x268442389a510a2) (w 0x258c45d857b0e1e 0x4b4170812504f6 0xb6c20788d512c2 0x257e46a84311177)) (q (w 0x26860ad815f0515 0x269e12d82630549 0x169c4d4c90b0d8d 0x21b4435851d0b2e) (w 0xb8445d89a50966 0x1cbc4b187330af6 0x9ec2dd89a112be 0x4ac16d88d512c2))))) (q (q (q (q (w 0x25d415144b385b6 0xb8416e89a5054a 0x15cc119823f0f92 0x166436285e50d6e) (w 0x4ac39289630862 0x205c40e84cd0af6 0x16ec4b084b31032 0xb6c46a84a504f6)) (q (w 0x5e410387c08967 0x179434484eb02de 0x214c279859b0d8a 0x1cd41708431134a) (w 0x9ec2dd812b12c6 0x212426684a7101e 0x2354259884f10aa 0x107c4cf42db85b6))) (q (q (w 0x117421144b38242 0x6fc102486b929a 0x5e410387b29177 0xd1c45148d582de) (w 0xaac0f281ce9147 0x12ac408495f854a 0x1b4c2e549619002 0x564001860512eb)) (q (w 0x26860d781b7133f 0x16624d2c57d0b31 0x1b6c35c49ab8862 0x15cc4cd8274935b) (w 0x26be14287269337 0x4ac39149b18256 0x26d62bd87749367 0xa4dbc3470a11)))) (q (q (q (w 0x1a2a4dcc5cd0b96 0xa1413b49bb91ca 0x82410a81d0937b 0x1a5c28649bf840e) (w 0x270e10f85669383 0x26e24e0c5e51381 0x56408686050136 0x834108807500b6)) (q (w 0x15ec2ba407583f6 0x27160f181d0821b 0x6524e3c2090f65 0x822019c4f90066) (w 0x26fc0cac15102a6 0x27140f282e2937f 0x25324e2c2db03a2 0x27141028079043e))) (q (q (w 0xe941d1845d0846 0x3e40798017063a 0x654259811f01ee 0x5440c1494d881e) (w 0x13342bd89828307 0x1e5c3d1873b0efa 0x1ff447480170f36 0x263419f803a9307)) (q (w 0xb6417149c58306 0xb660b081630456 0xb6405d83cf1389 0x3cc4c1831d0746) (w 0x103c16d80f701f2 0x260a4a6c125129a 0x3c0a981550556 0x48425980bb0172)))))) (q (q (q (q (q (w 0x4b443549c9881e 0x260c05d831d074a 0x3dc07c80f3129a 0x4ac20781251392) (w 0x20ac253880c90d7 0x203c253882c929b 0x14c10487ae9307 0x24d4233816f02f2)) (q (w 0x2ec05c841f04ee 0x1794090862b014a 0x16643e386c501f2 0x11f4142843111ae) (w 0x201c3a28723099a 0x15ec2dd84a71012 0x2726029846691af 0x2ec05c841f11d2))) (q (q (w 0x1f2c07c82ab0242 0xa144b78233047e 0x49409588d70e4e 0x21ae435894d1306) (w 0x258425284a70ffd 0xe8c18e891691af 0x130415683a7054a 0x4943a3847d0b56)) (q (w 0x15cc119823f0f92 0x177435b86d90cf6 0x1b1c36485e50bb6 0xa1421885990d8a) (w 0x15ec2dd812b0e4a 0x207426684a5103a 0x25862528819102e 0x25be15b81250e91)))) (q (q (q (w 0x25bc2d58445052d 0x17942ee86d70c76 0x8fc2b986b70d76 0x97412444458b76) (w 0x48415382ab0172 0x254428780e70356 0x11143e5878d0886 0x209441384cd0af6)) (q (w 0x235c4b0882b1022 0x266a221c86b11fa 0x20ac09080a51362 0xe8c1e0836c92df) (w 0x246407a831d074a 0x169c28e882912de 0x177436b869b0886 0x15cc35b86bb0bca))) (q (q (w 0x1f2c3c687e50b76 0x209c266857b088a 0x25844158811104a 0x110e43588fd11ae) (w 0x246407a831d12ed 0xe9402988e892df 0xaac21080bb0172 0x110c119896f0242)) (q (w 0x13342bd84450f96 0x209c412882b1022 0x235c4b087e50f1a 0x143a221c86b11fa) (w 0xab40d585ab1332 0x11162dd82a50556 0x16ac28782ad1171 0x17942ee86d70d36))))) (q (q (q (q (w 0x8cc2b986b70d76 0x119c2348347088a 0x20a2222c5bb08c2 0x1a6c1e385090a3a) (w 0xd1c1ad85dd0616 0x15c41d283a30d76 0x1f941f0841d07da 0x1662435c82b0af6)) (q (w 0x1f942128437135e 0xb4104896c9173 0x1840b789c692c3 0x1c9c054828511fe) (w 0x25842118425086e 0x200418e87e50b76 0x20a41e78703095e 0x143c28481ab0a3a))) (q (q (w 0xd1c1d1882b0af6 0x12bc400831d074a 0x219c4b988d491ff 0x1c9c142859704ee) (w 0x22e421180a5016e 0x17942ed86c50c5a 0xd6c47f86970d32 0x3f4474831d074a)) (q (w 0x15ec2dd844501f6 0x12bc400886b1056 0xc74016842291ab 0x1ecc46e80ed137e) (w 0xa6c15b81b50e92 0x209c3f280c9052e 0x23fe41587cb047e 0x6d4414891b0f65)))) (q (q (q (w 0x169c28782ad0a3a 0x119c23483470b56 0xe924b0c5bb08c2 0x106445c896f86b6) (w 0x18ec34d896111fe 0x17942ee86c50dae 0x8fc2b986b70d76 0x200443588d50f96)) (q (w 0x20ac3b3857b095e 0xb6c2dd882d104e 0x24fc4a18941118e 0x130216dc443126e) (w 0x1cdc2ee847d0cf6 0xa142cc848b0d92 0xd6c1d384370e2a 0x109420c83a50746))) (q (q (w 0x1d8c4a088c70b76 0x1dcc2bd8761094e 0x11f42d5448b8952 0x3bc1518737055a) (w 0x8cc11f875f088a 0x1d72364c4a90b76 0x21ae0b781790412 0x13bc052830d0845)) (q (w 0x21ac316868b04f2 0x1b242b986b90bb6 0x1a2e25487730af6 0x1cdc07d82b70ebd) (w 0x11a446e80170b56 0x261c22f831d009e 0x6ac2878347074a 0x16ec34d86dd0d16)))))))) (q (q (q (q (q (q (q (w 0x1d8c49b8943118e 0x1dcc2bd8761094e 0x1c52345c48b0952 0x2dc45786c9850a) (w 0xc741d2842306b6 0x3bc07e80170e6e 0x8fc3af844501f6 0x1a2c2ee86bb0ae6)) (q (w 0x24dc4a18941118e 0x15ec3b084a70ec6 0x111624584a90ee6 0xf1c284851d0ee1) (w 0xd6c2ee830b0d36 0xe941d186bb068e 0xf8420e83ed0ae2 0x1d843b9857b088a))) (q (q (w 0x12a43b187750ede 0x24dc49f82db094e 0xb6e22188c71282 0x1524221c3c70615) (w 0x10741f683890736 0xa6a222c46708c6 0x178c320448b847e 0x190636f848b0bc7)) (q (w 0x11a407d85a70ebe 0x107418e845f002e 0x1114064804f074a 0x15ec28d81e70356) (w 0x13443b985130a32 0x1d8c3ba876106c2 0x16ec46389411286 0x1a2e25484a705b6)))) (q (q (q (w 0xadc457c57b0b55 0x22944c1874508fa 0x103c07980e9002e 0x235634584a70b76) (w 0x16a407282b70e8d 0xc742bd851b11ce 0x1f8426883a50a26 0x235447d88fd11ae)) (q (w 0x1a2c25282db0b76 0x11f415b85aa91ab 0xa142cc48ff8b76 0x108c09184250e4a) (w 0x39447380bb063a 0x15d41f088ff0e8e 0x16ec47e88d70af6 0x1b1411f868b094a))) (q (q (w 0x1aec31b85e50dae 0x23fa4b0c63b0bba 0x260c3a289738af6 0x23544b0836101d2) (w 0x1a2c25382db009e 0x18dc2f286d702a6 0x2586259874491ab 0x25844b984b3101d)) (q (w 0x1a2c253840f024a 0x2d4142872492e7 0x484052827512e6 0x54c34584a511aa) (w 0x18dc2f286d7047e 0x235631c85db0c5a 0x1c8c4b9c2851355 0x107c4e4801692ef))))) (q (q (q (q (w 0x103c09080bb0172 0x1d1a4ccc1530d16 0x23f415b89ab824a 0x32434584a51332) (w 0x8fc46a848b052a 0x2e409048d58356 0x5c1b088a4935f 0x3e402780f30f8e)) (q (w 0x129c16d840f1332 0x26660a988d50d16 0x2676218899d12e5 0x26744e3c12b0e49) (w 0x1d1c1d1847d074e 0x16ec48b80e7063a 0x4824cec4a50af6 0x18ac13b89c9814a))) (q (q (w 0xa144b986c50bca 0x5e44ce89890e4a 0x1f242bd81c70f62 0x266447e88d7102e) (w 0x129416d85bb11aa 0x3cc45348d58d16 0x144c0f38445009e 0x203441e84d106c2)) (q (w 0x1a2c25382db081e 0x235440e88d502a6 0x134428c48a7894a 0x203441e87a306c2) (w 0x26660bc84ee91ab 0xb6c40e840f11a9 0x229c34584a7094a 0x55c26d84d091ab)))) (q (q (q (w 0x27364ca81209397 0x129c1b089cf8f0a 0x229c4e5851906ce 0x2746345840f05b6) (w 0x222e14b888b0dad 0x1d1411f82b711fe 0x32407c80e90f8e 0xd844c1857b13a2)) (q (w 0xb6c20789cb0a32 0x2354453868b094e 0x1b1c4b989c6881f 0x15ec2dd86d90bb6) (w 0x23fc4d54983894a 0x15ec4ce87c91306 0x11f42d348ff894a 0x265447f81209307))) (q (q (w 0x1e24268851906ca 0x23ec47e88d70fc2 0x1a2c45388d5081e 0x18c2207c2db094a) (w 0xaac3e5468b8bbe 0x231a453c233047e 0xd941d248d58242 0x1e343f28421132a)) (q (w 0x13c028851891fb 0xadc44585aa91ff 0x23a407289510e92 0x16ec48c87cb047e) (w 0x231c416878d0fca 0x39c3e540e58192 0x114c2ba8951047e 0x1b1c45c842307c2)))))) (q (q (q (q (q (w 0x17942ed866f0d6e 0x208c2dd86d70db2 0x39418e80c91022 0x23543f289cb11fe) (w 0x20b42bd88c711fa 0xd741a3840f1056 0x1452337c2db11ae 0x494463488b8a36)) (q (w 0x22e44b28452933b 0x17942ed86c50ce2 0x208c2dd862b0c5a 0x90402d800288a7) (w 0x17342e5845304e6 0x61c14281590c0a 0x2714393870302f2 0x71c095812d0f66))) (q (q (w 0x146c0f082b90a2a 0x1d2408185a70b56 0xd74337899d12a2 0x16ec1d283a3068e) (w 0x204441087e30f16 0x6400380c9104a 0x272c47f80e5063a 0x231c47e88d50fca)) (q (w 0x20ac416857b05b6 0x9ca072c8d7081e 0x26c42dd859709ca 0x18b435d8573104a) (w 0x17942ed85dd0d8a 0xa5c31b86390c76 0x16a2229c40f047e 0x114c415466f8a36)))) (q (q (q (w 0x15ec4154453881e 0x1d2415b84530ce3 0x20b407c80e90f96 0x114e06480e5081e) (w 0x11a43e586410b4d 0x1074474845f01f6 0x19c406485bb063a 0x6ac47f882b105a)) (q (w 0xd84289851b0a32 0x3943b384af1002 0x114c20787e51396 0x20041b083a505b6) (w 0xb6c2298767095e 0x1112229c0e5081e 0xd8428c851303ce 0x229c41544459396))) (q (q (w 0x19c620f81208c83 0x12bc40048a788ce 0x1f9416d8767088a 0x114c072840f1046) (w 0x39420f84669173 0x235622988b90242 0x48446a83671329 0x1e3407284531172)) (q (w 0x39616d840f0fca 0x19f426084311365 0x129c2dd86af0bbe 0xeec109855885b7) (w 0x114e279859a881f 0xd9c17784a7139d 0x244c3e5467d86c2 0x1452357c233047e))))) (q (q (q (q (w 0xec44ab48b98a66 0x16ec28d85331052 0x19f43c689cc91ab 0x48233ec2ef06ce) (w 0x23f633e88d711fa 0x27324abc5671035 0xd9447e84a50f12 0x19f6177867d11ae)) (q (w 0x23f625384a90ec5 0x23f440084af0ecd 0x2596463836111fb 0x16644cec5790b65) (w 0x16ec35586c511aa 0x6ac10449ab81ca 0x18dc139829b02de 0xbc10349cd8c56))) (q (q (w 0x10942dc842305be 0x179435589ab11aa 0x1c0c03287b3139a 0x23a411f89b1025a) (w 0x3e407988010f96 0x3941b0845d08b6 0x1e344ca882b0192 0x2594177867d00a2)) (q (w 0x16e4206849e9357 0x1804288826b139f 0x81c10482df05c2 0x6ac31c848a8c03) (w 0x86431682050bb6 0x18040b7818504e6 0x208c3c680c901ca 0x1c46b835d1056)))) (q (q (q (w 0x494081808b0122 0x19f414689ab00a2 0xcc0ac408b92ca 0x172c2e6860503ea) (w 0xce02d805f0006 0xa6c14b81d7055e 0x9cc31685db0c72 0x1f404587b302f2)) (q (w 0x1d2408187270e06 0x324092812b025a 0x1e2c4b2867d00a2 0x26ac41288210fc6) (w 0x812045c611051a 0x68c4c64103838e 0xb8c08189c51316 0x26322e5c31d0746))) (q (q (w 0x1552300c197033e 0x1454414851b10ce 0x18044e281c7043e 0x26544e585bb0416) (w 0x246418e83a300a2 0xbbc4b2867d0f1a 0x172a4c5c9ab11ae 0x4ac4c585cb858e)) (q (w 0x235c028899501ca 0x1e3448c86ab1356 0x4b417789650cfa 0x8fc045498b92ca) (w 0x22e415898b0f96 0x9cc4c5c1790f65 0x2636315823f139a 0x5bc0bc88b50f65))))))) (q (q (q (q (q (q (w 0x274e16382a293a3 0x273c2da49d581ca 0x8cc4ea8511053e 0x1f2c07389d104e6) (w 0x22c2f2862b131a 0x20ac41280c901ca 0x235c1ae89650cfa 0x22e4b289b11356)) (q (w 0x26ae3c283610f11 0x15e44e7c2ad0b6d 0x1b1431c8973052e 0x18ac31685e50bb6) (w 0x67c01d49d18b76 0x67e20c80310686 0x82416f85110b71 0x5bc0bc87af040e))) (q (q (w 0x4ac39189d104e6 0x116c07c87c7047e 0x39446b894d100e 0x19f404584a70192) (w 0xeec2ac49d592ca 0x1c0440d84f313af 0x1794355812d043e 0x71c3e4823f139a)) (q (w 0x1ec410382090416 0x12942dd816f02f2 0xeec4ae855893b3 0x82c10f881b09e6) (w 0x9ca4aec4a50b76 0x8fc245891d923a 0x40c10287c90356 0x255a4aec4a512ba)))) (q (q (q (w 0x166c1d383bb09e2 0x11a433c86c50982 0x9cc31589d10bca 0x10c425285bb047e) (w 0x1f242e5891692af 0x1c0439280c912ae 0x27141d145cb894a 0xca300c31d0c02)) (q (w 0xa5c14d857f0566 0x1844362863912e6 0x18ac31685e50bb6 0x1f2403e823f04e6) (w 0x172c300891711ce 0x1c04218895d0f62 0x4ac09687470e4a 0x1f7c3c385bb024a))) (q (q (w 0x129440b89d91026 0x14cc2d940338192 0xd84019881c8b97 0x26ac4ca80e513aa) (w 0x14404584a5094e 0xce4b2867d05de 0x26ca300c285138d 0xcc3008361050a)) (q (w 0x259404584a5094e 0x3e4245871c8067 0x179431b84b30192 0x13cc1dd85530d56) (w 0x6ac28d85330e62 0x1bbc4e585190a26 0x1cb438c87210e46 0x129c2dd82850e66))))) (q (q (q (q (w 0x4b401980e51362 0x12a4393408b8256 0x84c0fd46118e2a 0x32424588c302f2) (w 0x179430e8637130e 0x13cc1dd85530d56 0x6ac28d85330ee2 0x1bcc4e585190a26)) (q (w 0x16ec25487730ec2 0x187649b803301ca 0x122c3e581c712d9 0x18de0d587030c6e) (w 0xb8c20e85b108bd 0x15541d3820b0736 0x19f628d85bb0aa6 0x1f2c13c81c71315))) (q (q (w 0x32408d80cd0d5e 0x1aac2f2862b0c6e 0x14cc41488670cfa 0x12bc28c85131002) (w 0x20ac3b387491396 0xcc072861d0fca 0x184409a813d126e 0x22e045827b050a)) (q (w 0x1802308c23f0aed 0x22c46389b1094a 0x55c17984d08117 0xe8418b83de89a3) (w 0x231c09683df874a 0x144c29c853311ae 0x39401988fb09a2 0x272c0a985188c3b)))) (q (q (q (w 0x18de23382f10966 0x117c33ec4891211 0x122424688f48d5f 0xc7422f80f701e6) (w 0xbb4199841d0c6e 0xcc07283a50742 0x23dc23346378c3a 0x154a3efc41d0636)) (q (w 0x1bfc27983bb05b6 0x16ec40088071016 0x2354456898c85b7 0x129c41287030f96) (w 0xc40fe807b05b6 0x5c211833b0686 0x3cc08f8057039a 0x119c06480f701f2))) (q (q (w 0x11a431b894d0116 0x14cc29d851b091e 0x144c26f830b0fbe 0x54c072848d0912) (w 0xcc30e89cb0a32 0x19c622c86708677 0x22b63f284a70fb9 0x22b430e86710675)) (q (w 0x2354381433b8c6e 0x26342f2812d0d56 0x39425388250f96 0x272c289894d0116) (w 0x3e40648637115a 0x1874019833b08c6 0x1aac25a855291ab 0x273409685e505b6)))))) (q (q (q (q (q (w 0x202c3e384f3047e 0x73446a8801100e 0x118c06480f701f2 0x146c29d85330676) (w 0x272c28c851302a6 0xcc07285bb129a 0x18dc456861d0116 0x117c244830a8117)) (q (w 0xe94176841d062e 0x1344289853911fa 0xcc072808b1282 0x12a43b040338c3a) (w 0x22e4a1801711d2 0xb6e0b385871199 0x59c466840b0b0d 0x3ec04681d10846))) (q (q (w 0xb1c072433b87e2 0x123c46e8460896b 0x10dc05984228c3b 0x9842db4637802a) (w 0x2376151896b11ab 0x16e446e81e7039d 0x242628d899c91ef 0xb6c0e7495d8ae2)) (q (w 0x25ae164824892cb 0x115c4af896511ba 0xfb41d2836308ba 0x151246ec41d07e2) (w 0x161c18585b3078e 0x1ecc254875c92db 0x262e0308702930f 0x267623485790b6d)))) (q (q (q (w 0x19e436284c112e6 0x3ec23049ab8862 0xc2c04584891367 0xe8c1ad8317063a) (w 0x250446380e50742 0x2dc04549c791fa 0xe6421b86370846 0x23f44a088c706b6)) (q (w 0x3ec18e808a939b 0x23f44638467074a 0xa9c244896493ab 0x116c47b49d988c2) (w 0x237425a89d513b2 0x231c4a0894311fa 0x119a47bc0e50066 0x237447b80fd06c6))) (q (q (w 0x2504463803301ca 0x24ba46ec8fd1286 0xe9420e83170cfa 0x19f247bc01106c6) (w 0xe9422f82ed062e 0x209c254876e93ab 0x27341e4814493b3 0x123c18583170746)) (q (w 0xd6c17788f70912 0x231c072894113aa 0x1ac434e49cd91fa 0x143c4edc63d0d63) (w 0x1f2c4eec1b50916 0x27743af49df9056 0x3244ef84a90ee6 0x27541a389cd08c2))))) (q (q (q (q (w 0x23f44a088c701ca 0xcc4ec8937127e 0x25b246ec8dd130e 0x22c40c1816102c6) (w 0x22c1ad84570616 0xfc41f683a50746 0x2374178841f083a 0x250447e88f70066)) (q (w 0x16ca0c1c0e5118e 0x1514458c5b904d2 0x237618583c712da 0x161c10281eb0b65) (w 0xe8c46e816705b6 0x10741f6845711bb 0x237249bc35b05de 0x81246ec30b062e))) (q (q (w 0x81249fc1e703d6 0x16e44b6c1e503d2 0xa7c104493f927e 0x234045802d137e) (w 0x16e42d9840b0846 0x250447e88f70066 0x231c230818301ca 0x16dc2058422930f)) (q (w 0x744045829f005a 0x157c10282070676 0x250c1cc89870a8a 0x237449b846111ee) (w 0x23f417788c706b6 0x60c49f80331282 0x65c102408b81ca 0x26fc0e881850677)))) (q (q (q (w 0x22c1d189c7063a 0xbbc47b8943127e 0x250447e8183126e 0x22e0728033118e) (w 0x8240cb802d0309 0x9842c34197840a 0x12d415285b511bb 0x65c16d854503a2)) (q (w 0xe8c45483c70846 0x122422d830b062e 0xbbc1ad89370116 0x23f447b89430066) (w 0x60c07288c71282 0xe9420e89d48117 0x231c4a088fd0116 0x1e4c4ea408b81ca))) (q (q (w 0x107417680f701e6 0x60e18e84210242 0xb6e3c684a50f11 0xb7c34486e31355) (w 0x12d62dd895709de 0x5bc0bc89bf0f61 0x4b43928701096a 0x32404580e50256)) (q (w 0xcc40c84cd0f92 0x1ec2344c4a5103a 0x12d40b781790412 0x4ac09687250e02) (w 0x1f242668689009e 0x206440e88170c02 0xc3401980e5094a 0x48416d89190192))))))))) (q (q (q (q (q (q (q (q (w 0x12d6176808b0842 0x1a264df804f0411 0x13bc139868b0d1d 0x1b8e34487b28d17) (w 0x1a2c3c4c16f02f2 0x1f2c26689b1047e 0x12d441388251056 0xe9c0c182db1232)) (q (w 0xcc072831d0742 0x1084090830d05da 0x1f7c18541838116 0xbb43c6882305b7) (w 0x1e1440282da896b 0x122424684b5094e 0x3940c188d708be 0x60e20e82ed0116))) (q (q (w 0x16e42d982690b0d 0x116c18282db8702 0x39446b836b100a 0xb6a244c0510066) (w 0x23ec1b6830506fe 0x122a16dc03301ca 0x5e40da84ef1376 0x6543bc877d099a)) (q (w 0x5c3cd87970f46 0x129c244831d122e 0x3241868033094a 0x60c02882db01e6) (w 0x22c210812105da 0xbc4ef86e2896b 0x209441588e9099a 0x3cc25a80f9104e)))) (q (q (q (w 0x60c1a3805105b6 0xbb421081210192 0x16da0c1c08b0066 0x16640b68579059e) (w 0x1a2449f86c50302 0x263421287b30bca 0x13344d8842313be 0x20ac3e588e9132a)) (q (w 0x16ec3c68827104a 0x3e406481830066 0x394481808b01e6 0x1b8e11f8296896b) (w 0x8142ef87a90c7a 0x14240e8855f0d3a 0xab428d81ed0a8a 0x22a420585b70b66))) (q (q (w 0xcc00480bb0846 0x240c04580f90192 0x12241d1835b01ca 0x116c22e84b5094e) (w 0x60c1a3805105b6 0x5c0ca89328ef3 0x14416d80f30ef2 0x268403a47798116)) (q (w 0x9dc139857f0106 0x1b1430f862d0b32 0x17942ed81870bee 0x1a5c34c86fb138a) (w 0x7b42a28509079e 0x16cc14282ad0a36 0x22a4205871d0b6e 0x642118425086e))))) (q (q (q (q (w 0x1f343e18017132a 0x27743be873f0ef6 0x16ec3bc81f102f2 0x3cc07c80c90066) (w 0x394481808b01d2 0x129c24483a306b6 0xb6c22d845d096a 0x1d60c1834700a2)) (q (w 0x157c0bc82050f75 0x7b42a2827303a2 0x16dc2d9828513a2 0x10dc454840b0e5e) (w 0x1f4c4ca823f0846 0xcc03a879b0107 0x240c04580f90192 0x12241d1835b01ca))) (q (q (w 0x116c22e84b5094e 0x60c1a3805105b6 0x1f444ee877880eb 0xd1c01980751086) (w 0x14416d80f90192 0x6d428640758116 0x8142ef87b90d3a 0xa5c0e8855f0c7a)) (q (w 0xab428d81ed0a8a 0x22a420585b70b66 0x1f444ca823f0846 0x32401984cd0f2e) (w 0x394481808b01f2 0x129c24483a306b6 0xb6c22d845d096a 0x1d40c1834700a2)))) (q (q (q (w 0x1e6c041884280eb 0x3e4064803300ea 0xd6c07289030116 0x12d425384890746) (w 0x14416d845b08ba 0xa6203ac183068e 0x1efc0da850d13b6 0x15140e8855f040a)) (q (w 0x16cc156851b03da 0x108c454840b0b6e 0x21343d187d7132a 0x22c07c80c90066) (w 0xe8c1ad80e51206 0x117425a84a70912 0xd1c02882db08b6 0x242203ac0750306))) (q (q (w 0x13044b9850908d2 0x176c33c86c50d32 0x9dc315862d0bca 0x13342188179074e) (w 0x180439287b10746 0x235c40c881d102e 0x22c01980e50b76 0x2682041c4a50306)) (q (w 0x96404d8193003e 0x25cc2cd850f09de 0x1a6434780c10186 0x176c2ef85ed0d8a) (w 0x18ac31686310bca 0x10c4142817904ee 0x201c39187af099a 0x20243c187db1006)))))) (q (q (q (q (q (w 0x12cc30e8961129a 0x3942dd84a70106 0x107c05283470066 0x5c0298197016a) (w 0x1d409080bb0172 0x25ac155401f8116 0x146c0da85b50f96 0x176c34c85090a1e)) (q (w 0x9d44cd862d0af2 0x19044d887b3099a 0x7c41388251056 0x39400b8053032e) (w 0x2e405283470066 0x1d404581210176 0x20e36d8698803f 0x26f4287809b8c5a))) (q (q (w 0x24cc3be8179036a 0x65438c82ab099a 0x5543cd87970f46 0x2ec00f800f02a6) (w 0x48405280b9016a 0x22c019834700ea 0x23a42538934803f 0x13e40d8815880eb)) (q (w 0x166c24586050afe 0x1b1431c85cd12e6 0xc4c2f285db0cae 0x9cc345862b0c5a) (w 0xd0c142803102de 0x10dc18587230642 0x108c204848d084a 0x1e0c00c85bb08be)))) (q (q (q (w 0x133440288030fb6 0x8fc1d284a7100e 0x15e4095897681d3 0x18ec14b82ad0b6e) (w 0x1aec2f285dd0d8a 0xf8433885770d6e 0x1f1c266823f01d2 0x16ec2538809100e)) (q (w 0x3244a6803301ca 0x3cc03a80bb01f2 0x235c04588a701ee 0x1d60c1801f074a) (w 0xab428d85790b69 0x1ae414b85090ae6 0xe4c2ed86390d32 0x1e24139868b0c5a))) (q (q (w 0x20043e584cd047e 0x1d441388251362 0x253445380c901f2 0x39400f83a511ae) (w 0x7e0c1808b0066 0x7c17783a51159 0xb1c2db401f8306 0x1d616385b48067)) (q (w 0x1a6a045c55f0a89 0x143c072c6bb0d96 0x178c14a40e98ae2 0x64e28d85608307) (w 0x119a0cac40d0b71 0x19a20cbc2ef05e2 0xb6e32582598da6 0x192c1a1c6d30cb9))))) (q (q (q (q (w 0x203a1c9c2f706aa 0x120447644898af6 0x12d61e584c88967 0x257a260c36108cd) (w 0x155a2e6c2ab02a6 0x16ec22945db8416 0x17de0b7827688a7 0x155a300c51d0b59)) (q (w 0x1b2c346461d8a3a 0x1906241830a8c73 0xc2a32ec02f0845 0xc5c1cd46698812) (w 0x1a2e02782048ce3 0x155234bc0f30241 0x1a660fd84eb0a0e 0x15842b281a10a05))) (q (q (w 0x10d421c830a8d37 0x1ade1e585648d3b 0x190235cc69d0845 0x257428446418902) (w 0x188434786988d77 0x17942ee85df0d56 0x9dc315862f0c62 0x5e42dd828509e6)) (q (w 0x1ac428645dd8426 0x179619a83a28bbf 0xe92310c3c50c45 0xf2c1cd462385da) (w 0x1c8438c80168c57 0x188e17786228c5f 0xbdc00189750c95 0x8d411e899e8c97)))) (q (q (q (w 0x56e0ad80168d33 0x16ca38cc3d50615 0x1a04359440b8816 0x1de61b0839a8d67) (w 0x1f023bec4850b6d 0xdfc23047858b6e 0x220c2cc478988ce 0x1e4e2bd878d8b7a)) (q (w 0x1b923e1c8850975 0x16f422687db9242 0xd241a7864a889b 0x117c028836a8693) (w 0xe242a3434f88c2 0x1f7e07c82a48a8f 0xa4e28782930aed 0x1422441c22b0ac5))) (q (q (w 0x37c08e48a78a3a 0x22b627885669153 0x114238cc3d10e31 0x151a463c34d019e) (w 0x235e2b3856103d6 0x23b613082690545 0x166a47dc0cd0239 0x21e6279843110f2)) (q (w 0x114247ec2371121 0xcec104490988de 0x24661a383a08677 0x24de22788e10975) (w 0xd5c2eb86470cc1 0x14e4289493f8006 0x19fe359867e9283 0x1ace27a83b70aa5))))))) (q (q (q (q (q (q (w 0x47245fc8bf04e9 0x241413a49438c06 0x255e1d68552929b 0x1ef24aec3ab097d) (w 0x22a24afc4bf075a 0x1b942de46038c06 0x258623e87c28dcb 0x11c43e082cd0e79)) (q (w 0x11bc3c2896b88de 0x1b6436d86e48f0b 0x1f0a4bac5a70db3 0x11a43c2497788de) (w 0x195632a82f68f0b 0x13a42de89070d1d 0x1322347c7bd09e6 0xf2c1d04907874e))) (q (q (w 0x2636098875c930f 0x265637c80630eb9 0xa6c4d5c5e30dd9 0x21cc2a949c78b7a) (w 0x50438d487390f6 0xeec09e86f8939b 0x276616387a893a3 0xa5a31ac6490c69)) (q (w 0x4d438d49db856e 0x277e13d82e293bb 0xca01ac03500f5 0xe1c26449e191de) (w 0x1b842de49e38712 0x279627984e88dc3 0xe82327c64f05ed 0xa144e649e786ca)))) (q (q (q (w 0x27a61d38918939b 0x117a4f5c35d0741 0xe7a4f6c35f0906 0x37c228439f861a) (w 0x194e32982f693df 0x16f2297c1df0a5d 0xb6c17b46e98dd2 0x27c611786f885b7)) (q (w 0x16f2339c6810ce5 0x226c3de49ab9356 0x1a3e34787b893e7 0xda24f9c9f30f71) (w 0x27d628a851300a6 0x1a324d5c9ab052d 0x16cc3e046638cc6 0x27de44284bc8d1b))) (q (q (w 0x113a4fcc2ad05c5 0x22724fdc5bd0fb6 0x1f6c22849fd8902 0xa923edc0d50b7a) (w 0xbcc4e549ff858a 0x161e27085869397 0x9222c4c4e10b11 0xbc41f9424982aa)) (q (w 0x7360a981cc87e7 0x73a0e8c15303a1 0xbbc1b441cf82a6 0x6160a8818486d3) (w 0x161218fc2ed063d 0x554123458589c2 0xdb6177836c848f 0xdaa2a2c4df0a89))))) (q (q (q (q (w 0x137c2a4436b85de 0x150e26f85428a93 0x2372281c4dd0a05 0x52c0de48dd89c2) (w 0x21ee2e2887a837b 0x160227fc4d509fd 0xb9418a458189b2 0xd661738358862b)) (q (w 0xd521abc2e706ad 0x534121435585ce 0x14c626b85308487 0xfa2296c4d70a59) (w 0xba41f543e985d2 0x6ee0a581ba87d7 0xc4a0bfc14902fd 0x53c267431385ca))) (q (q (w 0x25ce2e38972899f 0x22a2045c4df0115 0x129448448a9895a 0x23162e488c49213) (w 0x1112444c5c51111 0xb9c49f4445832e 0x26860a589a0927f 0xd220cfc41b033d)) (q (w 0x12944bb434985ce 0x24de25289368837 0x21e24b2c15312c9 0x175400148798b8e) (w 0x175e2eb80028bab 0xa2e7c5cf0005 0x174c00145d18ba2 0x174e30281588007)))) (q (q (q (w 0x562302c60702b1 0x193417b41598c12 0xbde32882f68c0f 0x17e22dec6ed0b79) (w 0x1b2c2f745f98db6 0x17c634085f08bdf 0x1a122f9c6490be5 0x1b4c32b46098da6)) (q (w 0x184e36986128c93 0x18122e7c6d50b9d 0x1b5430346058daa 0x174636185d08c0f) (w 0x185a326c6c30c9d 0x1aa400146178d52 0xbde35482f68007 0x194a2eac6770ba9))) (q (q (w 0x191c30d464f8cee 0x191632386448c37 0x5a2ebc6470bad 0x57c00b415182a2) (w 0x55e0ab801682bf 0x5a0a3c147002d 0x55400b415382a6 0x5760ae801682ab)) (q (w 0x5a323c791002d 0x1e5c00b46518eb6 0x195e3d180168ca7 0x5a33bc79f002d) (w 0x1e6c00b46818e76 0x5e37b80168d0b 0x5b2004c00902d9 0x4c0b6400f801e)))))) (q (q (q (q (q (w 0x5b63c0816c8027 0x133e26982eb099d 0x2372354c19b1191 0xbcc0ab46c3880e) (w 0x51e3bf814682af 0x5b2323c7e90c8d 0xe1c045416d8fd6 0x19463b086508117)) (q (w 0x195a329c7ef0ca5 0x1fdc33b46578ff6 0x1a063a186808cef 0x5a342c7f30d09) (w 0xb1c48740178dfa 0x106e2e1841a8d97 0x7ac0b085030acd 0x1b5634d86d39346))) (q (q (w 0x55236dc0d513b5 0x1b92376c00f0012 0xd3422646f79242 0x1d6e19488908e77) (w 0x1e0627b84f91121 0x4023c8c04f039d 0x17323cbc2a5009e 0x155a3cdc00d0126)) (q (w 0x4c44ca479f8dc2 0x1fae0a189948f47 0xe82314c5d50c51 0x17143de47ef86b6) (w 0x232629e869a8fef 0x15842b381eb1345 0x229c35886e891bb 0x1512487c7bb0f7a)))) (q (q (q (w 0x154a4bbc5b703da 0xdfc1d046e18dc2 0x4c0048932932b 0xb1c2dc49db801e) (w 0x27e613d89f89403 0x11823cfc51d0f3d 0x28160648a0387c2 0xd22503c37d08bd)) (q (w 0x113c228834987ce 0x2a44a14a098956 0x1d7438d80cf1417 0x283639e81310282) (w 0x28344c6c4ad1319 0xc2c24087b10926 0x176a507c7ad0f6e 0x4743ae45db8a36))) (q (q (w 0x284e0f385489423 0x277a50ac5130a32 0x4ec50649df8416 0x1fae09887ea941b) (w 0x285e296864f0d49 0xf643d14a1983c2 0x1e8e25a87af0992 0x133443d895b114d)) (q (w 0x282c38d487b8af6 0xf74097813f0eba 0x1d72097ca0f0992 0x1ae4052811f1286) (w 0x1184064812f0732 0x1edc18583ed08be 0x4be50784c90f5a 0x1ec24adc45d0741))))) (q (q (q (q (w 0x283c3d18a0d025e 0x1e8e3f587ae825f 0x1edc1858435025d 0x26343d8412f8f5a) (w 0x282e098892c931b 0x994160823105c5 0x28e051816302ce 0x1640ba8521133d)) (q (w 0x18d44ac82770a12 0x1b443628241046e 0x104c2bc85971336 0x13cc26680190146) (w 0x1ee44e680ff017a 0x1d7435c80a5011a 0x1eb40a0813b0262 0x1ddc3d587b50f6e))) (q (q (w 0x117c1cc8051068e 0xf3437c84b50f7a 0x282c44e87bb0992 0x24ca051c98d08c2) (w 0x1efa132c637016e 0x10d44c683ed0146 0x1eb43db830b025e 0x14a444840a3941e)) (q (w 0x82c2ac412f8a56 0x1ae64bb85b28c6f 0x28524bbc34708bd 0xa7c0e6498d86c2) (w 0x15e42bd868c939b 0x282e13485b88d1b 0x16cc2dc82690b0d 0x285616a873c941f)))) (q (q (q (w 0x14c250dc37f0a25 0x2876287850903b6 0xfaa4edc7b713b5 0x25ac2dc43eb85b6) (w 0x28542dc496b88d2 0xc5250ac46908e2 0xb542dc4315804a 0x16540c884fe943f)) (q (w 0x21c4266856b0f1a 0x1a543518a1d0dce 0x1cec1f186070c9a 0x13fe3728083069a) (w 0x1eec1a684cd0a11 0xc2a34ac51b0a66 0x159224dc49b093a 0x12761d383af13e2))) (q (q (w 0x1ea2353c5d90d4d 0x127425c46118c22 0x102a4f8c6eb11b2 0x89c4ed440b8812) (w 0x1a543dc4227845a 0x102e2058a0e845b 0xc52149c29308a9 0x12dc30383970cb2)) (q (w 0xea427f4315885a 0x165a27fc4b90756 0x276e27e8559031a 0x1cf2510c51d0b4d) (w 0x11c44eec43113ba 0x1bac46c84bd097e 0x7842964a23875a 0x28220f0c5a70b56)))))))) (q (q (q (q (q (q (w 0x1d7406789430042 0x1be409981290e7a 0x1ddc3da84bd075e 0x10b421384310e36) (w 0x4ce37588d90ce6 0x14b63e0853313e1 0x16542d384f10325 0x1b9c438852d0af6)) (q (w 0x12e41d386e51216 0x5620c9c6eb11b2 0x16ac12981910a4a 0x1e4c32785950b4e) (w 0x1cec27f83e30af6 0xeac1d481930f76 0x21c448581330972 0x1bac37386e511b2))) (q (q (w 0x1ef43bb87ab0f6a 0xd3418a41339446 0x1ed429986950f76 0x1f04235846d0f56) (w 0x28543e0419388de 0x1994041819308de 0x1ef409986eb0dca 0x8b43e041939446)) (q (w 0xc561808a0e845b 0x2364116849d097d 0x11bc37280830dd6 0x64c51187bd0266) (w 0xccc2b041338f7e 0xcf42b14193866e 0x89c1ed422d8aca 0xc0418285610ac6)))) (q (q (q (w 0x9a42ca84f1141e 0x89e2dc85b30af2 0x11fa1edc38106d5 0x221a23fc64d0cea) (w 0x2241f4449d875a 0x144a044c5730ae2 0x24ca27fc53506be 0x117c23183f101da)) (q (w 0xebc09c86f88a5b 0xd6233ac47d0e7a 0x138c2668397008a 0x197c12c86750112) (w 0x165427b864d121a 0x25c43d587b50af6 0x1bac33286e710e2 0x1efc3dc847508f2))) (q (q (w 0xe3c25f43598266 0x1eec3dc84cd0a12 0xe34113851b0a66 0x1b9c43884690962) (w 0x1bac46c86e50106 0x23644af83590f82 0x2772113c7bf0dd6 0x2d4508435988fa)) (q (w 0xdec29744e3814a 0x14be27985530ab2 0x7941b389cd08c1 0x16e42898515080e) (w 0x1ef429985cb141e 0x1eac3da85050a5e 0x197e4e587c108d2 0x142c0ac81b113b1))))) (q (q (q (q (w 0x16dc275851b02ea 0x15e42bf858d0d1a 0x193c48682590112 0x13343bb87ab0f6a) (w 0xdec1b985088ceb 0x25c431c867486e7 0x1eec37280830dce 0x197c3dd84cd06e6)) (q (w 0x1ba4041894f0f72 0x11a41ac87c10dca 0x109c21681330f62 0x89e3df8227096e) (w 0x1a940f043598f86 0xea425e41e18c9e 0x1eac3da850503c2 0x15ec2a58427085a))) (q (q (w 0xb6e16d80888cbf 0x197c3dd84cd0a46 0x25c448588d90b4e 0x1ee437386e50dd6) (w 0x1eac3da87bf0af6 0x4cc1138427085a 0x7940e6465f86b2 0x19d623085b9053e)) (q (w 0x19f40c982650845 0x9963db87ad0cea 0x9941f68457141d 0x144c28a835f06ce) (w 0x1422132c5331396 0x19d62e9834b0a4e 0x143c29380430375 0x185c17b834b0a12)))) (q (q (q (w 0x15cc044823f0cd6 0x24321a5c7ab0f6a 0xf44dc46178cea 0x2dc45f89330482) (w 0x1ddc3d580a50166 0x146c22c8a0e8ceb 0xd444b285090556 0x8fc4dc87a9007a)) (q (w 0xfb42bb82330482 0x185c33a842307c2 0x13ac186831102ea 0x16342c8857f09d2) (w 0x20c3dc84cd0696 0x1b9c372863912e2 0x1edc3df82650f76 0x10943bb87ab0f6a))) (q (q (w 0x10c438d8427085a 0x1f0409987b106b2 0x15ec51041338cbe 0xeb411389f68697) (w 0xa9a099c1330f7a 0x11f425d4227858e 0xd6612e824886a3 0x185e1558591854e)) (q (w 0x2ce05b80b31265 0x4ce09987eb0f65 0x1df232fc0950f35 0x27d233ac579055a) (w 0x25f2346c5331396 0xe2450946958416 0x1aea39dc5130a32 0x118423183e1068e)))))) (q (q (q (q (q (w 0x1e6e29a85128d77 0x1fae204838510b5 0x16e242dc5350ac1 0x25024a9c53b12a6) (w 0x244124435f86be 0x6ea4a0c2a3054e 0x15c2309c5d30c26 0x13b24afc6e712e2)) (q (w 0x9a42c4496589e2 0x14ec16b85b884d3 0xc0418280a285af 0x6e41f385d68b13) (w 0x25ac32a87a90526 0x1eac3da846d08d6 0x142428d850f0eee 0xd261f183488527))) (q (q (w 0x11a423882d70e79 0x19e425d87b285af 0x1c6442d49cd90fe 0x27661d3856490b7) (w 0x117a4eec0a90239 0xc2a4f8c3890702 0x14fc2da49f5870a 0x284616182e29413)) (q (w 0xe82509c347073d 0x12c1c94a1586c2 0x28860f381cc8727 0xd5a511c3470749) (w 0x22721a1c90d0686 0x283a512c40d080e 0x1e6a513c30b0a72 0x2604499479b86ba)))) (q (q (q (w 0x256c2314a2993ce 0x12ea515c361113a 0x2464284487790ee 0xecc30349198a36) (w 0x7542854a2d8cb2 0x62c0ac85210aaa 0x15fc2cd84eb0c9e 0x13cc1db83b30afa)) (q (w 0x1eac3da87bd13e6 0x1b1435584cd0eee 0x20c373863910fe 0x19620eac7b90dca) (w 0x28b41894a2f8c0e 0x274425e4a2d897a 0x10c438d887f0cf2 0xde425e49d18f7a))) (q (q (w 0x19e436b85a703c2 0x21fc2a587ab0f6a 0x7863e085050af6 0x28c618b83990d35) (w 0x28c421183e10899 0x1ec41a383650166 0x78429982650a26 0x1c6c213842d084a)) (q (w 0x1efc4e689d10862 0x1ebc3db84d10f66 0xa451640b38266 0x1ef434784f309d6) (w 0x133409987ab0f6a 0x1b9c31c887f0cf2 0x1ee43e18427085a 0x13e40ba84ea83c3))))) (q (q (q (q (w 0x149429188fc84cb 0x11362bd85a70ae6 0x13ac268c26d0b2d 0x142c0d589d289f3) (w 0x12f41d385610a36 0x8fc3d484f909e2 0x1b1433c85730466 0x1f040f086e50106)) (q (w 0x109c31c8265089a 0x1b9c4b887c3085a 0x1ee4266887f0dae 0x7863da87ab0eee) (w 0x18142938a230a11 0xa418986590c0e 0x163427484eb061a 0x109c13281e10afe))) (q (q (w 0x18e404187c3085a 0x1eec26686e70dca 0x1eac3da87b90166 0x1ecc09987af0eee) (w 0xd8442e40b38f7e 0x113618684e883c3 0x24ca27cc37f0cd1 0xf241d1831913ce)) (q (w 0xf261ae886e8633 0x1edc3d683190616 0x13ac01483128633 0x18161c085608a4f) (w 0x19c2221c3c10885 0xe043694607878e 0x181630288dc8cd3 0x2372334c6690d35)))) (q (q (w 0xe4a338c3a3066e 0x20c4a7850b0d66 0x133437286e9121e 0x147409987ab0f6a) (w 0x23721c9c7bb0f7a 0xc341ad84e909e2 0x13a2369c3a30742 0x229429647778656)) (w 0x11f439e846906c2 0x1ecc059846f0f62 0x296c1330f5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1835103),(25,139104597278907),(26,7674638261116055158919),(58,139104597409979),(65,3416427),(68,111838108835827811588194388),(69,1067481768574460076),(77,2974007),(81,8301953677456122576942),(89,8264925041732094754862),(114,3039595),(116,35063092001900240965287978),(129,129205167063215),(134,1666400589322010674),(151,20771479616325677961960456857401491490),(153,783696710215524398),(163,80273610948643),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(191,10847144907794660253702),(193,1950091627960090666),(194,11275657350),(201,132506990485703),(202,1139545411738575036),(203,14698438810),(207,8006684156393656811655),(221,10994520702001000833034),(222,10994736874783114616842),(230,837765199746654346),(231,1053937981860438154),(232,1053944578930204810),(234,39880369329765922200179382213734441006),(240,129207314800721),(275,139100771664026),(278,132506990485680),(289,11289920815357093109778),(291,12483723443),(292,12081062034),(300,3187027),(306,196819494387753),(308,138554908508349),(329,18582440449218798859426628188563482451122263231973940439400454),(363,626468690690550892281985720366),(364,9298244482926741102748),(365,61479147849322818512665291973406031938),(379,14794739153262386675778),(393,1468216364308684806),(394,139104060408009),(396,71032214254187507040264238),(399,113263121064070),(413,11745444009),(416,132505715417264),(417,2150183031385254387290908018622474),(420,2332724719933924086383570313297926),(421,114852675792885824166387804),(423,70730278001252019864174786),(424,106390195055573523063570461),(426,12175256455500821782538),(427,12175328513094859710474),(428,12685041810),(431,1139539913509396685),(436,981897982156300426),(437,1053955576194228362),(438,1053962173263995018),(441,1630361895557636173),(457,21925133984009569416454519193170720110093093404718),(463,114363102478407),(481,8412670175645416308881),(484,129206509478033),(493,1067481768373346442),(495,8855446075510261104784),(500,1522266157712302098),(501,282280555201983913344918634514),(505,119860996235410),(517,139104060408025),(519,111225898279992692725637137),(525,68725987041368),(539,1026940025743884441),(542,3481903),(545,8892357580805304344770),(546,9298217484421070184602),(550,1612398074985767010),(553,13872460506818700574776),(575,2515266406971510306941989988876316),(580,1135020363647705166),(581,1414193508872699930),(589,9335079443521531822237),(590,4722875442960160981071),(601,68917073748282960456048834),(602,1085491220020134095),(608,1058466323049865370),(615,194620672491619),(616,13872528067960540389415),(625,86444616258517399339647002),(636,8412710712439840768194),(639,1085496717980950733),(641,15638003880),(659,886463599420017561080022237255),(662,71032656827401198189133870),(663,4103511361706824287961695936856609728141787202),(664,13429788193594314162220),(673,1135039063399416012),(674,1080994218401956012),(675,9298226494919463903404),(676,1135039063399170220),(704,13724936101522781667380),(706,16913440948),(707,16443408564),(708,1013427025824710702),(712,842271548018737298),(734,28992077918),(741,1139544862318485724),(742,8633918497494601515146),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,13577871088677286715472),(750,279806791444627780446594449425),(751,1914089222441615402),(752,3514655),(753,3547451),(754,119310971953353),(759,3449113),(760,3514649),(761,3547417),(763,170435509944342),(764,3416349),(765,3383583),(768,114852675792884724251983932),(769,4722789871266356781078),(770,9298244509318241714379),(771,132505044336841),(772,3187043),(773,102816686686381),(776,111832501286838182271926318),(777,2028384577127457100133599765872650),(779,102815746965650),(781,3350827),(782,111225898334040836727767088),(784,8412728724089973891266),(785,1695939),(786,3547439),(787,3186995),(788,11326598117525976858630),(789,1085491219147604166),(791,684627416971264024),(794,3547447),(795,13577600845760602898512),(796,3449191),(800,8412728729038447247554),(802,3350845),(803,80273610948709),(804,3187015),(805,2028448957264014187361744988487686),(806,14647165200672710262850),(807,14942313105852063088706),(808,711649014735487006),(809,80273610948710),(810,15052993570294320398402),(811,80273610948722),(814,972892979441352839),(815,1053958323832209555),(817,2941263),(818,3514703),(820,76171219020332837100937416),(823,14020592919508079771708),(824,76171219020321841917558985),(825,3514715),(826,1139534415480660029),(827,1080944184179867760),(830,9335079443522806939842),(831,3023201),(832,702641815480746012),(834,1053922586415644778),(836,1053944579131490459),(837,96768768565387),(838,76473450479734596329636034),(839,72541969220330036088324142),(842,132506721296433),(843,120407194779795),(844,2028404386283890317982686632820742),(845,1085497267870892232),(846,1026944424662892738),(851,13466573562360965169186),(852,15637995687),(855,76472970792326687528386754),(856,3481963),(857,111225898279994892151955529),(859,1085497267669557424),(860,9335151511563212128460),(861,7505387898412236316570225952514146),(865,16443400371),(868,86871619608606),(869,1139513522478481561),(873,7261726632733512537842250461012066),(874,76171219020332837100945608),(876,25569525854),(877,11585118278274758623261),(880,4722875449008146071632),(881,1414193508939948058),(882,27918336094),(883,28186771550),(884,28455207006),(885,28723642462),(886,68915929865480813025755282),(891,23287824478),(908,8892357587952331268290),(925,9298240006267967611082),(941,16617155289764583561958767352223170594),(955,13208332681419164295238),(956,1058466322915647686),(958,1139544861244612796),(960,2129908054257763068531062230843426),(962,73751374862455614747664430),(964,120410617782426),(966,576524530286788664),(968,1053937981860438171),(969,4722929496051294076984),(971,539798683541831705747122258066),(973,1085496717980852429),(975,38690238422652149052342320),(977,123708883976238),(979,1135006073687965820),(993,576514084926357592),(1005,38689094629935189449990173),(1007,986391685037965471),(1013,1026942225639678146),(1015,120410483581133),(1019,131953073332270),(1022,1134987379708313724),(1067,8264925050529462878257),(1068,196819561537571),(1069,596758131887771846590951170242),(1070,13893189713),(1071,13893189833),(1072,79171682689055),(1073,3383655),(1074,2548015),(1075,123152886472800),(1076,123155503693913),(1077,765698804984111134),(1078,1080987066072694873),(1080,3449209),(1081,316947713075276781219874537552),(1082,8264979067335235330075),(1083,13909421545661928276056),(1084,34155954870293304623693849),(1085,37783175123059703584325706),(1086,981886980193509403),(1087,27717009502),(1088,3088695),(1089,132506990739625),(1090,23690477662),(1091,576514084926324816),(1092,4280153588489935061062),(1093,129207784259693),(1094,1080943082252017745),(1095,8855148803293056737310),(1096,2028448957264014187371642338213922),(1097,3481959),(1098,1914086473058533414),(1099,86871083106351),(1100,25301090398),(1101,4722888962555740143704),(1102,1058466873409683663),(1103,1058449279075893423),(1104,15839617219),(1105,13892149319),(1106,13893189767),(1107,13356005721448725102666),(1108,1288079525166702614),(1109,113813212455110),(1110,132505111232617),(1111,14020102025498757660732),(1112,139104060407989),(1113,3547423),(1114,129205167055014),(1115,1360143715536330794),(1116,1139543212648317098),(1117,102816149790893),(1118,8855419025868775497821),(1119,576512433108434966),(1120,13960339527),(1121,8670739917045080899614),(1122,12987016787982040104977),(1123,856686849419560108616812060701),(1124,9335137994165515296968),(1125,132502896615594),(1126,139104596893867),(1127,1139543212648366288),(1128,1139543212648317130),(1129,103914385932346),(1130,1139531664621740211),(1131,76171219020335037466517712),(1132,3514721),(1133,3449143),(1134,9298244509318241714380),(1135,3121499),(1136,2892123),(1137,2842939),(1138,3416379),(1139,981864992377716826),(1140,1008886590141939808),(1141,837749804301860922),(1142,134702725243050),(1143,9335079445721964413122),(1144,1139531116141191322),(1145,878304192523108507),(1146,64080595611984007657504902),(1147,1139536064748839051),(1148,14765744323),(1149,10551960980964509982742),(1151,129207784136843),(1152,157783676993558),(1153,16980418780),(1154,2547999),(1155,123709823844433),(1156,12765709902292852490266),(1157,3416445),(1158,14315123807345938333762),(1160,16980418748),(1161,139100771729562),(1162,120409073901718),(1163,842260551895662682),(1164,13356510176840503877730),(1165,132503769120943),(1166,173176839880742),(1167,2213875028713502097430),(1168,3416411),(1169,138549069357086),(1170,13960339657),(1171,76472970819354333009273026),(1172,9335137992517120303182),(1173,123155906568222),(1174,927837191353917486),(1175,990912328639307915),(1176,1612350795918393382),(1178,927821796849270862),(1179,38689205310399632647012378),(1180,8633787858466026315806),(1181,1053929181136314398),(1182,8634085096041432768608),(1183,262466865186225991416331452422),(1184,103366643843242),(1185,576512431430516758),(1186,15033442406),(1187,1085497267870630056),(1188,837756402579324955),(1189,16107962497),(1190,157783677091862),(1191,3481969),(1192,9298167939323382202461),(1193,1139539913106604205),(1194,1080987070167130256),(1195,111225898279994892219064399),(1196,3383659),(1197,986404330831208603),(1198,106390194929471083827028041),(1199,4722888963654916227154),(1200,4722929486155689426973),(1201,12416557208),(1202,1612416766616059942),(1203,118757322809415),(1204,11745411121),(1205,626468993401625645455355109422),(1206,12685009069),(1207,120410416455878),(1208,3449203),(1209,206715971444761),(1210,4722929496601989464156),(1211,120960977616971),(1212,3023211),(1213,3383667),(1214,132506721845357),(1215,76171219020309195453202601),(1216,13960339591),(1217,114852675792886373586575389),(1218,14161666250),(1219,132506252337354),(1220,10671571097),(1221,1008885487811026975),(1222,76171182131347190535807180),(1223,14497112214),(1224,119852807610407),(1225,1661887643308867626),(1226,121509995208909),(1227,3039601),(1228,1612345298024710191),(1229,4280162592937591848982),(1230,139100838338653),(1231,2028404384168011861222355525255174),(1232,2170465435547780508135207559380998),(1233,1135037413930401964),(1234,13872528067409711112248),(1235,102816753819802),(1236,3121529),(1237,4722789854223926706202),(1238,3416435),(1239,10671571091),(1240,123155973406777),(1241,990912328639144083),(1242,1134993975368638494),(1243,1630414672786972770),(1244,14351864145614343323654),(1245,2941243),(1246,170426852646934),(1247,1053944579131490442),(1248,1860046026913169450),(1249,132506722107567),(1250,517521504752677637928898396295),(1251,4722789853673566847002),(1252,10671570967),(1253,227),(1255,139104597278781),(1257,139100771729578),(1258,9335079442422691389642),(1259,111225898279992692725645329),(1260,132506990280785),(1261,113652604423937924214161449),(1262,1288081172555055129),(1263,12616933425),(1264,76473561128677689083314363),(1265,130307229155533),(1266,1612350795918622790),(1268,13892198475),(1269,129206576603341),(1270,1058469622188753101),(1271,104575551798932479471476767),(1272,130306826453197),(1273,72541969220339931693121582),(1274,8412710709691464351938),(1275,576514084926357584),(1276,11811659833),(1277,4722789871818260496410),(1278,8670983144970466771151),(1279,102816283861146),(1280,139104060407995),(1281,120960977158227),(1282,120960976576539),(1283,990912328639324365),(1284,1139544862318100653),(1285,1139545411738632373),(1286,8301818529879513849902),(1287,139104060408020),(1288,102816686669997),(1289,114363101438023),(1290,129207314809039),(1291,2271899778577775247328590166507564),(1292,2271899778577775247328590166507581),(1293,1062978719844114637),(1294,901329760961728956335557017674),(1295,139104060407965),(1296,1067455377946534026),(1298,1103511116020621519),(1299,76473229087281614337671362),(1300,8670906577177113935918),(1301,1058466873409667279),(1303,12064621030353373036610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d429683930f71 0x1ecc059846f08f2 0xc2a1c9c7c10f7e 0x22741e083c707da) (w 0x11a43db87ad1456 0x1ecc059846f0f62 0x1b4a296c1330f5e 0x19e431c84bf074e)) (q (w 0x1ee4266887f0dce 0x1ecc059846f0f62 0x4cc3d787bb0f82 0x15ec21682da8da7) (w 0x1ee426686e5135a 0x11d43d587b50da6 0x1ecc059846f08f2 0xe4c29687bb0f82))) (q (q (w 0x104a16dc7c10f7e 0x106420943938b0a 0xfbc05089f30af2 0xe8c1ae83170616) (w 0x1edc3d68a290742 0x2cc238873d08d2 0x12fc1d381330f5e 0x2863d9887f0cf2)) (q (w 0x1eea0eac1d50f65 0x19e425f81d50142 0x732050c7b310fe 0x25ac289851506ca) (w 0x15820eac53305ae 0xc3427484f11232 0x18e425f83a70746 0x1b9437386790106)))) (q (q (q (w 0x7543dd84cd10fe 0x1efc3dc89cb0142 0x2cc16d87b30f62 0x14ba050c1330f5e) (w 0x21fc35584b7085a 0x1ee44e581d50f7a 0x16743d587b50a0a 0x2cc3d987b108d6)) (q (w 0x1a3a0eac1330f5e 0x13aa16bc7b9099a 0x1924189802909e6 0x1ef416b8325121a) (w 0x11ac23687ab0f6a 0x133409987b30166 0xb5e3dc86e70c72 0x1d74224805d0525))) (q (q (w 0x184205ac0b509c6 0x108c1f084070f0a 0x10b4218871b016a 0xf041e386f90616) (w 0x1edc3d683a3079e 0x1eec26684250f62 0x15c42238a1c816b 0xcbc32786a50b1a)) (q (w 0x152c05a830d09d2 0x20c4d6863905ae 0x1b9437385e10ce6 0x1eec3dc84cd0dd6) (w 0x1eac3da80a103aa 0xb6c2ce81330f5e 0x1ec43df846b08da 0x1652050c7b30166))))) (q (q (q (q (w 0x14f450740b58d8a 0x15843de41d5860a 0xc3427484f10a9a 0x14241d383a30a36) (w 0x19e40418639097e 0x133443f86e50dce 0x117c44e83470f76 0x1ebc05984690f66)) (q (w 0x1efc3dc80a10266 0x1aec1d3895a8527 0x19e404189ad097e 0x1eec266887f0dca) (w 0x1ebc1b0898485af 0xb5c14980a10266 0x2cc23487b30526 0x4cc3d780a105b6))) (q (q (w 0xf7a149c7bf0f72 0xa7c2db8a250632 0x23fc0498533039a 0x254c23185190a26) (w 0x11a444e836106be 0xb6c05081330f5e 0x13a216bc0b31396 0x964044858d0a4e)) (q (w 0x1ed4216890d0c92 0x26b431c83730f56 0x133437286e70106 0x11043d982d70f76) (w 0x1efc3dc80a10266 0x286059829307fa 0x1512059c8c90615 0x256c22f4293860a)))) (q (q (q (w 0x156216bc35b11e2 0x22642cd42db89e6 0xcbe2bd89f28633 0x2821b2c5e50145) (w 0x1a6c19743ef8276 0x1ebc05085890c42 0x10943d687b70266 0x104e4ca84a0865f)) (q (w 0x15ec197851b12e9 0x1ec423980a10872 0xcbe1f7873d0f82 0x1322223c8e30531) (w 0x1624310832f0826 0x4cc3d787ad0f6e 0x1a72197c3ef0142 0x2842c486210fde))) (q (q (w 0x1eb43db81330f5e 0x188449243ef865e 0x1edc09987af0b12 0x28424180a30f5a) (w 0x162431083ef0992 0x4cc3d787ad0f6e 0xcbe3df80a1065e 0x1ec21f7c8ef144d)) (q (w 0xe72209c0a1141a 0xd92271c45f082a 0x104c24284c905ae 0x1edc2c48621065e) (w 0x4cc3d780a10f5a 0x1e8c2e387b28143 0x178c14c41338142 0xcbe2e380a085af)))))) (q (q (q (q (q (w 0xd9605085bf0f81 0x1edc3d688c90d39 0x17143de83cb06ca 0xcbc3d980a10266) (w 0x17143de83cb0bca 0xcbc3d981330142 0x104c49384c88827 0x4cc3d683650f6e)) (q (w 0x1fda1b2c32f0f66 0x4cc05083650796 0x16d2050c32f0f66 0x82c171413383d6) (w 0xd9606a844e865f 0xaaa209c0bb0241 0x10c420d4527838e 0x162615b85ac8a5b))) (q (q (w 0xa642f2c1ab0409 0x13ec27e812e8c23 0x1a3e0e582aa8c93 0x1a9606b80db0bad) (w 0x132424b84930615 0x125e07c84668927 0x1aee153825d0555 0xa9a369c4910b71)) (q (w 0x88410246f981de 0x1e160e382a68e7b 0x8123d1c19b0a05 0x2c409047a98abe) (w 0x61410440b181e6 0x87c10347ad8676 0x118c049845e8f5f 0x1ede28d89d88f6b)))) (q (q (q (w 0xe8c1d2837d06d9 0x14541c083688f73 0x66c0c247bb8a32 0xa9c04882a28f83) (w 0x1fde20385868fdf 0x1182437c21f0ac9 0x265c2a948998cfa 0x238e13082489193)) (q (w 0x23c628789790ab1 0x251a47ec1e70409 0x20b2487c161042e 0x2e434b4919914e) (w 0x24ce04781548d2f 0x119c231840513e9 0x6140b081d092a7 0x1eb402789bf0f5a))) (q (q (w 0x25ae438859692b7 0x8124c2c1c50c2d 0x5441044995843e 0x247414b499782a6) (w 0x14645108512923b 0x274618684ee939b 0xe941d0833312a5 0x254e1b085188667)) (q (w 0x5ce0bd8173133d 0x16dc2da8389093d 0x2766266857082f7 0x279e1728a2f0625) (w 0x7ea2bac9ad0ae9 0x8fc13949f38c4a 0xbac269899e93eb 0x28761128a10941b))))) (q (q (q (q (w 0x165a510c0650e05 0x16bc1344a239352 0x16be0f6854884d3 0x2092513c3bb10a1) (w 0xf1c3384a2982f2 0x19c61d388ac878f 0x22b611a82b10529 0x1462515c4cd0ae5)) (q (w 0x1dc2516c5150702 0x1d7a517c70d00c6 0x1bc3794a3180c6 0x18437f4a3380ca) (w 0x28251aca330ec6 0x1bc3b34a37925a 0x1d8c06687449473 0x3343a94a3b8f8e))) (q (q (w 0x145251ec7d50ee2 0x17042a94a3f8a6e 0x255e2e489569483 0x28b428a85af054d) (w 0x60e0c185bc8b5f 0x290e0dd85d50c31 0x195a522c21d0e1d 0x195e41e800f0012)) (q (w 0x291e28d84691401 0x292610c82150011 0x3c00481530401 0x3c004815102da) (w 0x3c00488ea9497 0x5b45254a4d8f9e 0x293e07c82aa9497 0x2932528c1e50409)))) (q (q (q (w 0x4c5254a4d8026 0x116420283f29497 0x240078650880b 0x11663b580130ed6) (w 0x16e42da840d0b0d 0x1b74279896a94a7 0x159c1c389a292d7 0x6641034a558ac6)) (q (w 0x21dc2cc419d833a 0x25b64b682a690ef 0xa8a52bc09508cd 0xb2c4a04a5984c6) (w 0x6560ca858694b7 0x243a52ec8cd03ce 0x14ec28a490f8a7e 0x25b60df896c94bf))) (q (q (w 0x161252cc25b14b1 0xeec4054195832a 0x11c43ab4585875e 0x3c44744a6188de) (w 0x1c4a531c7cb01ea 0x10c43924a658862 0x29a638c856694cf 0x1cfa43cc3bb10f1)) (q (w 0x158a535c7cb08e2 0x1aa41d14a6d8a66 0x29c60cc818494df 0xdaa539c34d072d) (w 0x54a1b5c4670f12 0x3e40cb84130d2e 0x3e41534697838a 0x269c12482a494eb))))))) (q (q (q (q (q (q (w 0x1d1c23e881e94ef 0x1943ff4a7994c2 0x12244064a7b8e02 0x1c442bd870e94fb) (w 0x2a062bd881c94ff 0x1512541c0650ddd 0x6041034a858712 0x1eee0e387ba950f)) (q (w 0x1282544c1c70a31 0x2542250c2ff0602 0x14743b7495194f2 0x16d454285b69517) (w 0xc2a546c267150b 0x81a1e9c3d307ae 0x19f424f4a8f805a 0x103424d838511de))) (q (q (w 0x94c1bb875a8937 0x169c2a981dd031a 0x6362e085550b52 0x155224fc3ad0979) (w 0xb1c171475b89e6 0x14cc50585ca9523 0x16d424d85b89417 0x2a4e38c84c88937)) (q (w 0x1d9254ac5330b69 0xd342284a97869a 0x2a6e07784609533 0x1b862e0851d0dc1) (w 0x1d9254ec1b50a15 0x11a42dc4a9f88de 0x16fc2e3882c9543 0x133444a86e89547)))) (q (q (q (w 0x2a962188714912b 0xf76180830507b9 0xb8a553c34d109d 0x7fa554c21505a6) (w 0x70410241ff8356 0x8ac11284588383 0xf2c1ec8a349557 0x66e0cd8206955b)) (q (w 0x2e44cb4aaf8342 0xf1e17f83c69563 0x2ace17f836d10bd 0x24d255ac1310edd) (w 0x25420a8c1510c46 0x198255bc46908c2 0x13402b461b8c36 0x8cc2bc826a9573))) (q (q (w 0x43c14b85ab0132 0xadc2fc88e51216 0x195403385d68133 0x9ae2c1830a821f) (w 0x9a2045c1eb0115 0x24c2024269881a 0x151e26f8546880b 0x27ba27cc2ef09f1)) (q (w 0x170430e49ef895a 0x1bb600986ec8c3b 0x1802457c5bf115d 0x5a448746018b82) (w 0x231e25588c6921f 0x127a506c14f1419 0x23e41a7449f8b92 0xba617483ea9577))))) (q (q (q (q (w 0x290a1a1c2e70685 0x171444d43eb8296 0x1e4e2df87929137 0x4ba4edc5c513b5) (w 0xbe4346412f89ae 0x192626a86488d1b 0x1e020b9c14902e5 0x14c1b4478189aa)) (q (w 0x1bb2521c5130a2a 0x172435946ed82da 0x127e253849e8d67 0x26121a5c5c50695) (w 0xbfc3464985801a 0x14be2e2852e8d1b 0x1c255ec1e70a89 0x2842038c5d10bce))) (q (q (w 0x116c1b645e792c6 0x1f3c5264abf80a2 0x1400380fe949b 0x2b0e26684ea9583) (w 0xb8a562c3610665 0xebc3884ac792c6 0xebc3a24ac9901e 0x79c0e84acb8de2)) (q (w 0xe84102851100a6 0x268e17f89a2959b 0x81a567c1d10409 0x137c2b14ad182de) (w 0x268c2814ad389ba 0x1d9c0a186f29347 0x2b5e1d683b115ab 0x73256cc4f31091)))) (q (q (q (w 0x73628a851300a6 0x2b6e38183b11001 0x152256ec36110bd 0x211a2a4c515145a) (w 0x4c4cb4adf89e6 0x5b45248ae1801e 0x143a571c2150432 0xc0418f4ae5869a)) (q (w 0xe842af851295cf 0x6fc4654ae986c2 0xe61a280389197 0x512575c21f150d) (w 0x15a576c3cf0796 0x29bc10340578716 0xb04525438b8ace 0x2341524a6f8586))) (q (q (w 0x2bc62998a0095df 0x282629f81951411 0x2bce41e857b1081 0x4c3fe857b0cad) (w 0x2bd65798009001e 0x145257bc2151175 0x4c0ab4af9838e 0x2bee26d8009001e)) (q (w 0x214257ec2151421 0x184a57fc8530af6 0x144080461383ae 0x165a580c7ef054e) (w 0x295c1524b0389e6 0x3bc2314a5781f6 0x1cdc09a8714960b 0x2a360b38a8c960f)))))) (q (q (q (q (q (w 0x2c2636184050b6d 0x2a1452982930b0d 0x2c2e22d8b008527 0x2c362a481eb0a29) (w 0x2952587c2130de5 0xd1c23349a39346 0x2c4e02983a09623 0x1b662df86d9115d)) (q (w 0x1ada58ac3cb0acd 0x1b643b946b78456 0x1d9c23e801f055a 0xb1439b82c70eea) (w 0x2c6611f8274962f 0xe7258dc2c90549 0x249c39a4b1d88ae 0x3c009862e963f))) (q (q (w 0x2c8639580090e56 0x2c8e009800902a5 0x24d2592c179100d 0x3343a34b2780ca) (w 0x2a7407285729653 0xe92072c23f099a 0x133440b4b2b8842 0x20041a68810965b)) (q (w 0x2ca606f8b28965f 0x5e454e809b04e5 0x292a04dc23f099a 0x5bc0ff4b3195a6) (w 0x1c3c032880c83ff 0x2cd62e389f69667 0x1ccc2e384310f85 0x239a59bc01f1056)))) (q (q (q (w 0x2ce634088e908e2 0x3c009800911d1 0x2cf62e388869677 0x1cda567c005159d) (w 0x1d8a59fc0d501be 0x1cfa5a0c4ab095a 0x2b3c0c24b43819e 0x2d1e0078016968b)) (q (w 0x194a59dc8231675 0x20c400780130012 0x7ec43289f49693 0x209c41281b502f2) (w 0x195a432c82b0f96 0x1843b746578026 0x146c1a3850c9697 0x2d2e5a5870a969b))) (q (q (w 0x16f25a7c0610ec9 0x2d3c38049f393e6 0x2d460308772969f 0xf3c2b34b538e1e) (w 0x2d5e2e086e896ab 0xcea5acc0cd13b9 0x70c52f4b5b838e 0x2886510880094bf)) (q (w 0x81251cca391001 0x11c0de4b0d961a 0x5625aec295052e 0x2d7e26c818b04aa) (w 0x11425b0c48f0b6d 0x17bc33d4447888e 0x19ee23a864e8bdf 0x13b25b1c5e50529))))) (q (q (q (q (w 0x11d432a4b659182 0xd9c28c4b6788f2 0x2576216895c96d3 0x176233dc4790cf5) (w 0x142a5b5c28304fe 0x11bc25e4b6d8d62 0x2dc61b183a096df 0x261a5b9c0db1371)) (q (w 0x14441d04b7586c2 0x14745b68b5696ef 0x2de61ec856496af 0xe8a16bc2d70b79) (w 0x13c44be4b7b8326 0x145e1ae851692fb 0x1eb4002802f0f71 0x5bc1004b7d8412))) (q (q (w 0x17041dd8b6e96ff 0x2b36566856496df 0x26e25c0c3871429 0x96c48d4b83815e) (w 0x146c5504b8584ba 0x2e1e116867c9543 0xd925c4c6210991 0x8fc4d54b8b88e2)) (q (w 0x2e3e15985d2971b 0xb8c5c8c2670b6d 0x2e562e28b029727 0x2d525cbc47113ed) (w 0xe241854b9989e2 0x2e625cdc5650682 0x8bc5aa4b99845e 0xa0c0b88272973b)))) (q (q (q (w 0x2e8608c8278973f 0x174c5b9c0d716e5 0x2e8415a817702e2 0x18d44e38295115a) (w 0x2e0a456c5bd0bc6 0x6d40c14b83815a 0x174c30484ce8307 0x133c2bf85729747)) (q (w 0x17525d2c68702b2 0x15925d3c06b00ce 0x10245cd4ba98a66 0x2eae21284c89737) (w 0x2eb628c804f0665 0x2ebe13382630b69 0x2ec615684690b6d 0xc2a353c6a70a61))) (q (q (w 0x19d42cb4bb38a02 0x1d542bd87568ceb 0x18a63148242976b 0x1dd25dbc1bf14a9) (w 0x17d40714bb980c2 0xe9c03d40e38ba2 0x17d603188008ba3 0x5bc0fb82070141)) (q (w 0x21c31441f78416 0x11bc2d54629829a 0x2ef6030870c9777 0x8125dfc0610e21) (w 0x1843784bc1853a 0x1bc403187449787 0x1bfc1d6870c978b 0x18c38745858b0a)))))))) (q (q (q (q (q (q (q (w 0xebc3ff4bc7901a 0x2f2625d84bf08de 0x2c8a5e5c06f0ee5 0x1c3a591c16d001e) (w 0x14e428b4bcd80c2 0x4c00781008a2f 0xb2c1648b3a979f 0xdc4035810e97a3)) (q (w 0x113c22883e707ee 0x27dc3e189210652 0x43e06784710dca 0x2f4e38685330e15) (w 0x92400681cf0fdd 0x195e41e865697ab 0xf6a5ebc06f0ee1 0x1c021edc0530a22))) (q (q (w 0x1dd25ecc71108de 0x33c40d4a9f953e 0x2c8c1554bdb8ea6 0x11dc32a4bdd8dda) (w 0x1943a24bdf88f6 0x1f1c037875e97c3 0x1bc51d894297c7 0x2f9e03086fa97cb)) (q (w 0x28625f0cbe10de1 0x28662d385ab06f2 0x27dc490837108a1 0x4025f4c46d0dca) (w 0x2d1a080c005000e 0x1d525a3c0090026 0x9843764beb88fa 0x11441a4844e97db)))) (q (q (q (w 0x202428e880a8693 0x240098676889f 0x1fd44484bef801e 0x2952448c79d106e) (w 0xa925f8c56303da 0x78c59140938126 0x5e456141a18342 0x28261698a0897e7)) (q (w 0x1f525fac16f13e9 0x2a125fbc7d11606 0x202a5fcc167059e 0x2c3c3b84bd797ae) (w 0x58c0b38230961f 0x1c4403187748463 0x1bec06686f097f7 0x2ee65dc871097fb))) (q (q (w 0x239a5ffcbbd0ee1 0x3e009800f0012 0x1c8a5f7c83917dd 0x20540074c018862) (w 0xebc21886ee801f 0x300e25d84bd1802 0x2d1a602cb2313a5 0x10c439a4b478e0e)) (q (w 0x3026218871c980f 0x302e3a2847d101d 0x12fc25d846f1591 0x214c23e8752981b) (w 0x300c2378c06981f 0xeb44364c0d981a 0x12c425d84bd1802 0x113c4074885910a))))) (q (q (q (q (w 0x304e07382a69823 0x732504c1671411 0x28244e58c158a66 0x207c5338bc8982f) (w 0x2f266018c0d17b2 0x30363ec80df103d 0x18438080df0df5 0xe8c51a4c19823a)) (q (w 0x30761d68c0e9837 0x307e40683af0e1d 0x3086429879310a1 0x2a1246ac2cf11a9) (w 0x13cc18c41338266 0x15042038aba9847 0x15062db85b90b0e 0x103a535ca6b0f91))) (q (q (w 0xd844e6440f89e6 0x1c3428e875a939b 0x28aa612c7110e16 0x309e428884b15fe) (w 0x30a647d88a90e8d 0x2542615c51d12e9 0x11f456541e183c2 0x11f45324ac99592)) (q (w 0xeec3a94acb980e 0x180440d4c2d8de2 0x2afe1bf8abe985f 0x15a01cc1a70071) (w 0x5245af405783de 0x2a361318a8c83df 0x2e2a539c4ab14e5 0x12a447d4b5f894a)))) (q (q (q (w 0x216e183885a8953 0x2572577c08f15dd 0x170c4c144a7894e 0x1d6e2e2875a92bb) (w 0x103a4c1c4a516dd 0x2b4c4a3440f8b8a 0x184e0a58612928f 0x1a9a50bc4d7142d)) (q (w 0x53434c46a789ae 0x1a6658582a6829b 0x216a087c4a5021d 0x171c25344a585f6) (w 0x216e2e18bba894f 0x1e7a54cc4ab1531 0x2b4c5cd479f8b82 0xd2625583489617))) (q (q (w 0x1bc2255cc271089 0x2c8a5b7c70108e2 0x1bb46024b8b83ce 0x16dc0ea826a9737) (w 0x73a135c16b0cfa 0x103c40d4bbb83c6 0x209a207c8170e02 0x14840ac4c058a3a)) (q (w 0x30c60668be6984f 0x241a619c0630e45 0x1e4c56c490788d2 0x254436c4c358632) (w 0x1d6a61bc82b105a 0x7b42a44c398a3a 0x1d3c06a88169877 0x264e4c9861c987b)))))) (q (q (q (q (q (w 0x30d618c8c3515bd 0x2ed24d1c9a3128d 0x2a042d685a908e6 0x30d461045ad8b52) (w 0x2ed60cd89a29503 0x215c4144c2194aa 0x13ac01489e690af 0x30d60a18a348053)) (q (w 0x30fe42282130e11 0x202a620c0630e15 0x13cc5a44c4380c6 0x31165f78af50b2e) (w 0x2f62623c65b0625 0x29943a44c498776 0x70610a81c09897 0x28ba626c1311869))) (q (q (w 0xb8a517c1310286 0x1dca168c2d1042a 0x33414b4c4f80c6 0x23f46104c51856e) (w 0x23bc2dc48fd928e 0x17d62fa87029843 0x314e38a80630ddd 0x11c424f88e11531)) (q (w 0x2ca43b248e181aa 0x4c45184c55967e 0x31043b74a318f8e 0x13cc4eb8c249883) (w 0x30960a9854893af 0x4ba62bc1c71619 0x1ed262cc7990fe2 0x265a62dc3610e76)))) (q (q (q (w 0x39c34049978c46 0x7245b44c5d81e2 0x317e247846096d3 0xf0618283c10165) (w 0x318645c81e51829 0x251a5c3c5b1170d 0x110c1d14c638a36 0xcd419c80c698cb)) (q (w 0xce63d18206866b 0x1e8e3b78a990ec5 0x2dc2633c4cd15c9 0x8e40b94b71879e) (w 0x1d9425787fe82e7 0x4ec5604b419682 0x2894089877c98d3 0x1dac2578804944b))) (q (q (w 0x1db4257880698d7 0x1dc4257880a98db 0x1c54257872298df 0x31ce032880498e3) (w 0x31d640b84ad0ed9 0x31de40f84ad0ee9 0x31e63b584ad1029 0x31ee32884af1269)) (q (w 0x31f63ba84af101d 0x31fe32884ad11cd 0x320640d84ad0ee1 0x1d763d884ad0eb9) (w 0x1ec639284ad0e29 0x1db43b9887b0ee1 0x320c256881c9907 0x320e6408c7510f6))))) (q (q (q (q (w 0x321640c84ad0edd 0x1502643c4ad0e01 0x283c2a2816703da 0x7c242834f07da) (w 0x3226257880c8a83 0x2564453893b099a 0x16ec28e85530d56 0x1dbc25788089277)) (q (w 0x322664487729917 0x117c4bd83e113b1 0x24ec2a983470d56 0x14742dd84f30af6) (w 0x1dca49dcc891916 0x2222646c81d095a 0x133443d88899426 0x323e41e883515e6))) (q (q (w 0x324617682ef0735 0x2104579851d10e5 0x21ce27985bb106a 0x31fe008801518fd) (w 0x16ec28489790aa5 0x147446489d892f3 0x321c58748c98b76 0x2ca643cc810426)) (q (w 0x117a059c4350872 0x324e00f862b082a 0x19a633484dd0c09 0x1b5646e84dd0da9) (w 0x1b5246ec3cb0165 0xe8c18b869b0712 0x325e33483a0992b 0x137626e84df0ac1)))) (q (q (q (w 0x31ea64cc3f11365 0x1d7a64dc011002a 0x24b264ec7c7095e 0x12bc3794c9f955a) (w 0xd9c22f44af8dfe 0xe1c20543679576 0x2c64d43878d3a 0xf84334845e9937)) (q (w 0x1664362897b13b2 0x16ec0ea8c7d0af6 0x326c34e8439084a 0x10ec638828518d6) (w 0x3224645801f0992 0x71c51b49d998da 0xd3e503834e9943 0x7c50789e30a81))) (q (q (w 0xa140a08c708a83 0x25dc43d4a07803e 0x2764212841718de 0x31b4644801f0992) (w 0x1c64637487b9916 0xe9c1a7893b07da 0x326c635801f10f6 0x105c4f8487b98da)) (q (w 0x102e00f869d0816 0xd3c1f687190a81 0x21ec63e840b0992 0xd3e64d8c6b003e) (w 0x102e34e841713d9 0xc7c63d808d0845 0x7c1468c688a83 0x6a60d4800890f7))))))) (q (q (q (q (q (q (w 0x157c2888205193d 0x71c64f493b803e 0x21ec64e893b0a2a 0x118426483d50a82) (w 0x7c4f6836708be 0x84c0a184ae90f7 0x122c64e81c7125a 0x156428d85150356)) (q (w 0x1b342f1894f0aa6 0x31bc27985970da2 0x16ec23080c910f6 0x281c26483a718da) (w 0x145243dc57b003e 0x146c1098c9d1942 0x4342a98559047e 0x1b14366897b129e))) (q (q (w 0x31bc25784f30b2e 0xf841f6871907a6 0x31ac2dd857b10f6 0x13241d38c6d1936) (w 0x2b021e9c01f140e 0x15042dc829f0226 0x7c1ea85331172 0x21c433a86e28227)) (q (w 0x16ec35a86ad0bc6 0x50c1ee44af803e 0x12bc2a9851b141e 0x7c26483a70b76) (w 0x165c2bc803287bb 0x12be2dd86ad10e2 0x146c28a829f0b71 0xf7464e84af0aa6)))) (q (q (q (w 0x3240898c6f09e6 0x31b42dd846106ce 0xd7c50384c9074e 0x326c20583d318fa) (w 0x272c644801f18d6 0x6a463d4113869e 0x2da416782dd05be 0x5e42bc8a370b6e)) (q (w 0x32744fa859702de 0x1ab4257863510e2 0x14ec27985530d6a 0x31bc19e833f0a36) (w 0xfb438c83ef141e 0xf4c63e811307e2 0x102c26483a7140e 0x326c4e58c6d069e))) (q (q (w 0x7c2dd8c6b1912 0xbbc1ad869c8227 0xa140a087148353 0x20c44398838867b) (w 0x324c26e81a8867f 0x323c420434f803e 0x10940d488311072 0x44c1a784e3003e)) (q (w 0x240c0d484e2869f 0xd3e089801f069e 0xd3c3bc84151139 0xd3e00f84c90226) (w 0x1a7426d898d067d 0x3fa19fc01f084a 0xd6e046801f0276 0xfa433580590005))))) (q (q (q (q (w 0x1ef410481ab01d2 0xa144cd824100c2 0x1fd4398870d099a 0x211442587710f3a) (w 0x6ac105899281d3 0x21840518209040e 0x16ec3b688430a3a 0x13344bc4367803e)) (q (w 0x253c31b43d38a3a 0x165c05186cd040e 0x1cbc385828500c2 0xd9c27983d30ede) (w 0xd9e2bd801f0b76 0x20e407483f50c41 0xf2c1d3857b06ce 0x7c1df83c5079a))) (q (q (w 0x6ac10588f081d3 0x17740518209040e 0x214c38884cd09e6 0x3a442788490e6a) (w 0xf341e583a70b76 0x3a600f83bf078a 0x82435581ab1381 0x177428e80a30aa6)) (q (w 0x1ccc56f884d10aa 0x3a442888470e1e 0x16ec05e8019005a 0xf141e683cb074e) (w 0x66052801f077e 0x3140af839311e9 0x108c0468019016e 0x118422f83470732)))) (q (q (q (w 0xcfc1e28441125e 0xf2c47c83a7077e 0x66089801f069e 0x20d441884f31191) (w 0x20e4420883d15e6 0x641f083ed0c42 0xd3c1e583a711f2 0x188200cc113003e)) (q (w 0x22744c683ed09b6 0xd3c00c83bf0796 0x6600f811311f2 0x28040458ac70a89) (w 0x24bc1ad8141058e 0x108c1df83cb13fa 0x11841c3845f0732 0x64481862107da))) (q (q (w 0x23e4089801f069e 0x13540bc86128033 0x13bc2d485090096 0x142c11f823709d2) (w 0x28ac186851b04ca 0x31d41d1869b099a 0x218c4ac897b1216 0xa142cc86c50d8e)) (q (w 0x109421d84390f62 0x2d0400f85bb096a 0x3214646857b18f2 0x2224641402d8032) (w 0x1334640857b1682 0xb45d58c8d18ea 0xb600c8c85003e 0x21c427584d11455)))))) (q (q (q (q (q (w 0x1aac356886312f6 0x31d427984cd0aa6 0xe9c1e58c810a3a 0x7c2dd8c85005a) (w 0x64646857b1682 0xbbc1ae869c805b 0xbb429a869c811b 0x10e4046862b0d36)) (q (w 0x2341d040a3896a 0x2365a08c79003e 0x2de3e484ad0ebd 0xb400f808d0991) (w 0x1ec2046c01918ee 0x2f600f82850282 0x81c0b789f5016d 0x321c3ae8515038e))) (q (q (w 0x154c2ac851b0416 0x1b443668635129e 0x272c2dd80bd0b2e 0xe9c1e68c7509e6) (w 0x323463b857b005a 0x7c04683cb1902 0x2372016c0191682 0x2792046c01f1922)) (q (w 0x114c36288631182 0x31d4266808d1902 0x31e42648425017a 0x7c0168b41191a) (w 0x31fa046c019190a 0x280405b40c58016 0x28ac2a9823f0a36 0x1b14366897b129e)))) (q (q (q (w 0x16ec35c85790b2e 0xb41df80bd074e 0x31d42798c8d190a 0x7c04683cb1902) (w 0xfba046c0191682 0x7c26484350872 0x15e44e7829481d3 0x21c405b8597047e)) (q (w 0x1ad435684af0bc6 0x146428d81ab0aa6 0xe9c64685bb0a26 0x31d427989cb017a) (w 0x23407483cb1902 0x7c63c802d018a 0x21aa089c0191682 0x1b8c4fa8b190236))) (q (q (w 0x12bc31a85e3016e 0x144415685530d6a 0x16ec2d985b70a36 0x31d42798113191a) (w 0x7c1e58c81017a 0x31e406280e9074e 0x645a0802d011a 0x82c081875c867f)) (q (w 0x9dc2ac80b702f2 0x29431a894f1632 0x165c21186d10d9a 0xe6419f8579080e) (w 0x2f463a84f30226 0x18841d38c8d0b76 0x3a41c383cb1902 0x31e4062802d011a))))) (q (q (q (q (w 0x6600c8b41003e 0x5e428d886f146d 0x218c48584eb0b4e 0x13c42cb86c50d8e) (w 0x6423485bb11ae 0xd2a016cc7d18d6 0x13340168c6f12d6 0x11a42dd857b18da)) (q (w 0x64645848518fa 0xb65038c89003e 0x227a046cc35003d 0x16ac1198c9d055a) (w 0x18d448582751632 0x108c36886c7014a 0x270c27883370b2e 0x11a42dd808d146e))) (q (q (w 0x28da074c57b0032 0x165c278808d1386 0x146c2d386dd10e2 0x16ec07484570a26) (w 0x1a74240830b08d2 0x15ec2418c9b18d6 0x6400f848518fa 0xadc08d873681d3)) (q (w 0x71c64e8b190916 0x14540d5808d146e 0x242c2d585a70a36 0x1b4436386350bc6) (w 0x3a463784f30b2e 0x16ec2bd89cb18da 0x31f4644848708d2 0x64503802d090a)))) (q (q (q (w 0x2494185402d803e 0x7c2418481011b 0xa140a0872a81d3 0x6464880e90227) (w 0x232074c02d003e 0x64240848309ba 0x46e0168c91003e 0x20d462289a90695)) (q (w 0x5a441c8841107a 0x2634046816b02ca 0x3a44e58c910236 0x121423485bb005a) (w 0x6400f84810906 0xb600c801f098a 0xd1c13689d10735 0x25644bd88a70ae6))) (q (q (w 0x16ec2d386d710c6 0x2c8a046c51d099a 0xf2c64a40e9844a 0x31e45a08019003e) (w 0x220458c411b805a 0xf2c493811a867f 0x31e45a08019003e 0x288a08dc02d018a)) (q (w 0x16ec2bd834b011a 0xb45a0801908d2 0x249c63b408d89e6 0x2d0400c801f011a) (w 0xb464280c518f2 0x7c08d8c81098a 0xb463a8c8d0032 0x2dc5808518811b))))))))) (q (q (q (q (q (q (q (q (w 0x7ec4fa81ab05be 0x270c105875d02f2 0x21c42cb84f10ace 0x1b7c36e86250c6a) (w 0x31dc28d857b0b4e 0x16ec477869b0926 0xf2c63a801908d2 0x272c3cd869d017a)) (q (w 0x7c5a080c518f2 0x7c1e58925005a 0x46e0168c8d1682 0xa6c15b8b3f0e8d) (w 0x2304498434f847e 0x2dc0e3875d02f2 0x146c28a81ab069e 0x218c48588af0b4e))) (q (q (w 0x1b4436286c70bc6 0x13e424980bd0b2e 0x23bc63b873b0af6 0x64234801f0b76) (w 0x13cc0628c791682 0x2d04492802d1902 0x23408d89cb191a 0x7c262802d18ea)) (q (w 0x2c9c00b40198032 0x23628e8c58805b 0x6600f81310031 0x48200fc15d1849) (w 0x9940ac408f811e 0x7e0ab801e816f 0x19da05ecb1d0991 0x1eb2062c0f101ea)))) (q (q (q (w 0x280c086411b838a 0xd6e2998a42869f 0x214a1aec01910fd 0x2a621b3c5c50b7e) (w 0x30bc40c43878dee 0x20041c388268727 0xe2434d43878032 0x13cc42c4385870a)) (q (w 0xe561ca89e48713 0x27da1cdca8b0ee1 0x301441443bf8032 0x1ffc1d6881a87a7) (w 0x101e1a688a687bb 0x644088a670f85 0x64480811c882b 0x115e299822c88a7))) (q (q (w 0x117e3b183ad0ee1 0x206a240c5c51015 0x171c40044838b8a 0x124e2e38b3a8917) (w 0x209a256c5c50ee1 0x2840da84af8b8e 0x171c40844e38032 0x14ee2e2884489f3)) (q (w 0x2b822a0c1790e11 0x113c28540098012 0x20b2227c80f1012 0x4d414543d387a6) (w 0x16ee07384128b33 0x21122eec1c502a5 0x64373461382f2 0x19d621388908c6f))))) (q (q (q (q (w 0x179a35ac0191109 0x179e1638a850266 0x1b1e163879713a5 0x1dba366c01913f5) (w 0x8ac07446d1952e 0x1b7600c887681d3 0x12fa08ec0190239 0x6425d44bf8032)) (q (w 0x1b7e00c88c48977 0x12f2228c01908a1 0x6425c44bd8032 0x115600c84548973) (w 0x1f0a1cbc019072d 0x643c946e78032 0x1d1e00c88fa8def 0x1e323aec019117d))) (q (q (w 0x642de47798032 0x1b9600c86e48b7b 0x1ba2375c0190dd5 0x644e346e98032) (w 0x1e4e00c89428f1b 0x221a050c0190141 0x643ed47978032 0xd9600c83648f63)) (q (w 0x2252370c0190dc1 0x644af47bd8032 0x1f6e00c88788f87 0x27723ffc0191135) (w 0x644ba48318032 0x1b6600c86d89083 0x111a430c0191355 0x645ac44478032)))) (q (q (q (w 0x21ae00c8b3c90c7 0x2d5a437c0191669 0x640c148738032 0x1e7e00c879e8307) (w 0x2e5a43bc0191159 0x644f948798032 0x7de00c81f690f7 0xb5a43fc01917d1)) (q (w 0x6460142d78032 0x221600c8b8c9103 0x308a443c0191501 0x6461548898032) (w 0x226e00c8c36912b 0x306244ec0191851 0x641a8489f8032 0x22b600c8bc886a3))) (q (q (w 0x2f9218cc0190631 0x644b048bf8032 0x127600c849c9183 0x1efa00cc0190c05) (w 0x4c43b9460380c2 0x232610280a0918b 0x87c05048f180ca 0x23ee5a2820691eb)) (q (w 0x111a480c6050741 0x1bc3b0444781aa 0x24be4798196925b 0xf2c3838c730141) (w 0x2b4c26e822f043e 0x24b649687dc8e0f 0xf461e8855b1485 0x156e08e88a91685)))))) (q (q (q (q (q (w 0x1dca49dcbcf17b9 0x310c3864943978e 0x80e10180a092b3 0x10a6214842f0ca9) (w 0x1aac25e837b0aad 0x12f2217c3b30cf2 0x192a4afc3a908da 0x195a03fc40100fe)) (q (w 0x1a3a200c289050e 0xd7436b468f81ea 0x25ae0d582d692c3 0x12ea4bac1b50f19) (w 0x7742ec49778862 0x25ee0e387ac92f3 0xec44f2866314e5 0x14cc22b8c208763))) (q (q (w 0x264e1d383968cc7 0xda2131c2630b6d 0x13402b436986fe 0x2502026c3a100f6) (w 0x824050407b94b2 0x26a63398a989337 0xd2224ac49503a9 0x8fc13c434980da)) (q (w 0x14f42998aba9357 0x21c02481729383 0x121434688ee82e7 0x4400a80169387) (w 0x271e0648792802f 0x156e44e855b0f91 0x227629988a10935 0xdf6289837d1485)))) (q (q (q (w 0x273e2ac835d0d55 0xd5e1ab861b0379 0x1b9230dc9610b51 0x33c41845758aea) (w 0x237e46f845093a3 0x220a4ecc3cf0ac9 0x258430049dd8a36 0x177e2ef86e88c03)) (q (w 0x12ea4b0c2c5054d 0x1ac437449ed88de 0x14742e0861a93e7 0x27de06787928c37) (w 0x9224fdc46f093d 0xeec25e49fd812a 0x281e52e807a9407 0x1152511c47108a1))) (q (q (w 0x15be1a68ae50ade 0x155a3efc2c70fbd 0x28de1dd8a03148e 0xa4a521c28905c5) (w 0x291e0df8a8504c2 0x297616488ed0b69 0x812540cbaf14a5 0xd74362455d8aba)) (q (w 0x2a5e33286ea9517 0x177a560c2850ef1 0x1e4415145df869a 0x11bc1df4ae1854a) (w 0x2c765db820495e7 0x192a593c2871235 0x27bc04283f7008a 0x84339887f06ca))))) (q (q (q (q (w 0xca406687930dd6 0xd52325c3bf0dce 0x1a7425a435586e2 0x170c23e83be966b) (w 0x2d06238886e967b 0x1eb2511c0d51445 0x15ec4204b438356 0x2d5e1ea8640968b)) (q (w 0xcc23086c30549 0x174a361c485058e 0xa4a15dc2b90576 0x27cc2874a8d951a) (w 0x206c06f87d48a1f 0x1a3c0e5859093e7 0x7b42d885468b23 0x2d665bf80a08d1f))) (q (q (w 0x143c31c81b509d6 0x20a44a588670c6e 0x2dfe41284cd128e 0x2e365518a091295) (w 0x15ca5cbc4cd1049 0x1b9441689ad0af6 0xa8c1198b8d14a6 0x8941e94bab82ce)) (q (w 0x1b942da8083153a 0x1f2c0b38b8d032a 0x7a40f581e31756 0x20aa0cac82b104e) (w 0x209c3d98195172e 0x2a743d94195842a 0x23342da82010a36 0x15cc2bc857b105a)))) (q (q (q (w 0x5bc5cb89ad0106 0xb8c13d89f5047e 0x2e3437285bd0c6a 0xa620f4c827032a) (w 0x1ecc0da818302e6 0x224c275816f0402 0x1b94374886711ca 0x251c5bf84cd1052)) (q (w 0x74c0b08b8d104a 0x65441388210fc6 0x7a40f281ed055a 0x59c161894082e7) (w 0x142a0b9c1730f96 0x20944a384cd07a6 0x79c52986e50106 0x2e340b981ab03ca))) (q (q (w 0x654413816102ce 0x8fc3c641739056 0x74e14286ee832b 0xb9c17585090fe1) (w 0x7a61b08bac83cb 0x7ae41581410e65 0x620f6c12d1665 0x4c45a940198152)) (q (w 0xb3460942018286 0xb9e3f58b0a859b 0x209210bc2170dd9 0xe6c2aa47eb927a) (w 0x2ae21cdc7710eea 0x2a7c3b343838706 0x161456d88288fe3 0x1b762e386dc8b0b))))))) (q (q (q (q (q (q (w 0x184249ec13d0e59 0x1f2a308c5fd11ca 0x138e2718a9f8b8e 0x2ae65378aaf1639) (w 0x1a6256dc87112e5 0x274c11388d5022a 0x22c24d4699858e 0x2af2585c85f0742)) (q (w 0x2c2c55f8a010702 0x81c5718261054a 0xb1c57b81c7150a 0x22ae45583a49403) (w 0x2efa58ec5c517dd 0x2dfe09889230b7e 0x16fc3d34b8d8286 0x2eae2df8854972f))) (q (q (w 0x1c0a4c5c5c71315 0x17145de4bad8b8e 0x2ede1e584dc975f 0x29a252dc16714b5) (w 0x1a745494bb39766 0x296c2a24bbd890a 0xc744b74abd957a 0xc041f6889892df)) (q (w 0x2bbe5778120977f 0x12925c5c4df1715 0x3d462e44a5860a 0x28fe0e18a3e978f) (w 0x7521a8c5c306a1 0x172450141d5891a 0x27b62e189ec891b 0xb9a217c5c9085d)))) (q (q (q (w 0xc245df42e795a6 0x235e26e88d68613 0x126a34dc4dd0d35 0xf2c051449b9222) (w 0xe1617f83848147 0x150a004c16d0011 0x170444a416d957a 0x22562e188c08a87)) (q (w 0x16b22c8c00d0b21 0xb2c50345ad8b7e 0x23062e389d68597 0x291a443c367110d) (w 0x188c58549d7838e 0x22262e288889407 0x2d12183c3070709 0x440f443858b7e))) (q (q (w 0x12762e4849c83d3 0xf421e0c2fb0781 0x59c16543d18796 0x43e2e3810e8597) (w 0x2b82501c9111405 0x182a503c5b90a7e 0xfb45de460b92c6 0x264e1a38992948f)) (q (w 0x28f255ec0d50e91 0x1c32585c1170b8a 0x16fc3884b458b8a 0xb1c4888b9a977b) (w 0x2efe2e287529737 0x2b525e4c5c50fa9 0x2b243734bdd80ca 0x24ac4bb4ac98f2e))))) (q (q (q (q (w 0x235437649778ece 0x2f965578a6c8ddb 0xdf42b281a10ac1 0x1dd20d0ca2d0a6a) (w 0x1c543b287670a5a 0x158605487248a5b 0x1c9c14280a90eb9 0x2a42294a2d8ece)) (q (w 0x2a9e553881e97d3 0x18a2601c0a90f25 0x301613c8277049a 0xb8a609cb030ed9) (w 0x192a2edc5b90bb6 0x2a2c609464b88e2 0x30660d0835a9517 0x85a3edc2850fb5))) (q (q (w 0xc743dc42178436 0x15541d68c109843 0x2e2c28c4c238ab2 0xc342764c258a26) (w 0x22dc0bc8551073a 0xf2c58944ed874e 0x30a621c84c88aa3 0xbc0a84c2b8d36)) (q (w 0x266a0a8c8b501e2 0x1f52617c16f02f2 0xeac5b34c35875a 0x319261bc4bb097e) (w 0x146c34d4c43862e 0x11a42628385188b 0x1dac3b088ef0eea 0x2a2c3b84c598ee6)))) (q (q (q (w 0x248c38a828518b2 0x1dac3b088ef136a 0x12b2545c1410ee6 0x14745204c59975e) (w 0x33c59f873e9483 0x1d343a188ee98bb 0x31743e447438932 0x27e43714b299652)) (q (w 0x236c2fe88e51632 0x129434e4c5d8bfe 0xa601484e8894b 0x1c4a131c26704c5) (w 0x62c2754c69850a 0x13fc0d04c6b8322 0x13fe2e188408343 0x31b63e984cd0fa1))) (q (q (w 0x80a637c1b5116d 0x1fa0f9c20b03e6 0x272c28c4203865a 0x14cc50d835a98e3) (w 0xebe1d7879686b7 0x2462226c4f10899 0x246641488270fd6 0x304a334c669130d)) (q (w 0x30e44264a1b936a 0x46a61cc84710aa 0x19cc228411b800a 0x31d65b58b0298e7) (w 0x19e425c854d0709 0x4f461644b986ba 0x94c4bc4c2d8a96 0x2e924bcc5a90aae)))))) (q (q (q (q (q (w 0x14742958649049a 0x2d9c33d8c2d12f2 0x1ffc2ca819109f6 0x15ec3a087390e96) (w 0x1b143558c6908ea 0x18dc4b8835d0dae 0x14ac5b541918b8a 0x12dc5b389db12f2)) (q (w 0x1b1436b8191085a 0x1ce43a5835d0d56 0x6462bd85c50e82 0x1d2c39f82b516d5) (w 0x2141f442b58e72 0x1764127810d04ea 0x133c30d879f03ba 0x18dc31a89710112))) (q (q (w 0x165c58184fd0b7a 0x1a1c12c835d0d8a 0x12dc5b3867b121a 0x11e40c886f7085a) (w 0x1ce43a58a6108ea 0x15ec2ce85c50e82 0x93c5d240898e92 0x165c58184fd0c92)) (q (w 0x646295857b0b8a 0x94c15a828d0579 0x195432786450322 0xe144b8852b0a52) (w 0x1ce43a586370db2 0x15ec2a185c50e82 0x109c216835d0d8a 0x64604487490b8a)))) (q (q (q (w 0x6441ae84b90169 0x15ec2e287490112 0x2c0c3a740898282 0x15ec2e2835d0d8a) (w 0x1452044c08918d2 0x24c36340b59876 0x1b843b84093858e 0x2a445441918eea)) (q (w 0x96616f8a6e849f 0x40c10f89cb1619 0x2b943cc42b5838e 0x9da15ec14b029e) (w 0x5bc22944758152 0x14a62e18af28973 0x170e08e805d16e5 0x19160a5814f0a15))) (q (q (w 0x23a363c9cb18ad 0x2cda3a0c24901e2 0x4c4095882b08e2 0x49453a8755103a) (w 0x29da3a0c7410582 0x1d0414e82a1011e 0x21ec0bc88468e97 0x1d2c171820b12f3)) (q (w 0xa74098882b0b8e 0x1d063df87410356 0x50c41585c70eb9 0xa1405480610e1e) (w 0x1efc11987410ee6 0x1ccc09e8b528e97 0x1d063a087bf0e96 0x25323a5c13d0e65))))) (q (q (q (q (w 0x25360548831050a 0x1efc030813d0e1d 0x2984095877294c3 0x2bce096870e94c3) (w 0x2c0e37588d9091a 0x11f440e87df10a9 0x4943aa47df88e2 0x2c0e2e38b030fbe)) (q (w 0x1d0458181311055 0x18044264b0390a2 0xa9456282ad0c03 0x20f442a89c708fa) (w 0x2c362e388510ff6 0x171c58689c71225 0x271c4fb881c938f 0x4e441587550b8e))) (q (q (w 0x1bc387880d0286 0x2c0c3b980610152 0x298439987410f7e 0x27de09c8754938f) (w 0x16f4459881d13a2 0x2c0e399812d0ee6 0x2c363df8a61179a 0x4c441587df166d)) (q (w 0x1d045308b0d0ee6 0x4945a847df8eaa 0x2984581870f0fbe 0x10c439947df8f7e) (w 0x2bc43c84b039056 0x21544e989131412 0x2c0c373846908fa 0x1d0453089c71056)))) (q (q (q (w 0x2ccc09c87550286 0x3bc4ff47918f7e 0x20ac23e8b369607 0x2154581875514c2) (w 0x2c363ef87411226 0x15441e58a150b99 0x1d041558b0d0f22 0x16f22a8c7df138e)) (q (w 0x300c3b947919166 0x298439980f9161b 0x15462a880c90fbe 0x23bc0c983a31385) (w 0x2b845788533098a 0x20ac5d582c71412 0x1d044e385510b8e 0x20aa2a8c7fb107a))) (q (q (w 0x1d063df85c70402 0x2312100c2010f7d 0x643a547df93a2 0x15443eb87730e82) (w 0x1efc3b98bcd103a 0xba400083428033 0xed41dc86e707ee 0x11c43d8887916be)) (q (w 0x49409687550e1e 0x637586731076 0x1b9c1fb823d05d1 0x2d7c1da83b912ea) (w 0x1c3c06a847110f2 0x20ec092812d0eaa 0x207400086eb0ce6 0x15443eb87bf0032)))))))) (q (q (q (q (q (q (q (w 0x6100882b0e82 0x11c43d8838f10f1 0x200cc1250eaa 0x1dca11ec7bf00de) (w 0x20ac000823d0032 0x1f5c40e87410402 0xe340f640018aa2 0x663df8bcb0f7e)) (q (w 0x272c0f6c1e91399 0x644068551107a 0x6d44bc40018002 0x213441585c70fae) (w 0xa6c08482948033 0x16c092814d0eaa 0x64108820d00be 0x2cdc2e386e511ca))) (q (q (w 0x2fc41d87f91056 0x4c43eb884d036a 0x1efc30187730002 0x50c41540018aa2) (w 0x218c4fb40198b8e 0x17e0008af280b7 0x17c3b9879100b5 0x1f5c000870f0032)) (q (w 0x663a580018aa2 0x1ccc3df812b16a1 0x600c870f0002 0x1e5c23583ab0ca9) (w 0x23644af84290dce 0x21422a40198dd6 0x1bac33980d90f26 0x2a2434c894080b7)))) (q (q (q (w 0xa3c13a405f838e 0x16f431a80a90f26 0x44b58204817f 0x1d543b980cd056e) (w 0x5363eb88551756 0x264431847d03d5 0x22cc57182e105be 0x441e85bd0dca)) (q (w 0x2eac42a814d019a 0x2663eb87550ee6 0xe9c1e58b3d1055 0x87c5668000829b) (w 0x1d540008851029a 0x11f4246414d90aa 0x19e452281311056 0x20720f5c00106ba))) (q (q (w 0x20f406480d5158a 0x1541ab42018ff6 0xa6422881d9007e 0x17e447289210222) (w 0x1d545d581ea807f 0x804300405590aa 0x4c4415847d05ae 0x53402a82050356)) (q (w 0x1d5415b8bab0002 0x15604c88550fae 0xd7433c843106a1 0x44639987551056) (w 0x2cf20a6c3ad1679 0x20ac0888129183e 0x4c404c41118eaa 0x215404c80550222))))) (q (q (q (q (w 0x26609d80559756 0x4d40928b0d0e65 0x16745d5828d00aa 0x44622b889c80ab) (w 0x4a6116849b0ac9 0x1dcc2348131166d 0x1ccc13380bf0b6e 0x67450484010cae)) (q (w 0xb5c156891b04f6 0x2fe02a88550002 0x2a40ecc4b9040d 0x100409887330ee6) (w 0x410f891b04f6 0x7ae50485c71056 0x178439988631189 0xab414c863f0282))) (q (q (w 0x20ac09d875503d6 0x2fc02a88550b8e 0x2824557865680ab 0x433e8a0b14da) (w 0x2fe3fd883d08ae 0x250a0f5cadf0ab1 0x171442842018262 0x8460df8a5a841b)) (q (w 0x174103816f1809 0x236c00087f90082 0x87c513423d8c6e 0x1ee216bc001148a) (w 0x31d2174c3a500a6 0x147c2d986550af2 0x10b42a9851b0a42 0x20ec3fc87a115be)))) (q (q (q (w 0xd74355863710e2 0x1e5c1df83fd08d2 0xd5e42688470b8e 0xd5c42a8adf0dc1) (w 0xac43eb4357909a 0x16a40ee810302b2 0x20ec3d0818f0a9e 0x8d432441dd8002)) (q (w 0x14ac36387d716ba 0x1fe43d085570b4a 0xd74355800103e2 0x14142a586e511ca) (w 0x16340ee43b990aa 0xff41ae86d70772 0x19ec30c83570f2e 0x20ec2e383bf0ff2))) (q (q (w 0x8d45ae41dd90aa 0x40f886c70fae 0x8d637288e50a0a 0x167c11a89db0bb1) (w 0x154c2ac85a503be 0x19ec5b3861903ba 0x21c441d87f90f42 0xefc1ae86ab0c6e)) (q (w 0x21541ab854b0b8e 0x7762e38797085a 0x20ec3fc852f108d 0x1674282835d0d56) (w 0xff41ab81dd085a 0x7762e38797077e 0x8d621881350e65 0x24345c1804300a9)))))) (q (q (q (q (q (w 0x1d5423d8747019a 0x2a443b981350fae 0x20ec3fc87a10256 0xefc1fe86eb0bc2) (w 0x1ccc21681dd10a2 0x10042e387970862 0x7744288001121e 0x171c3cb84310e66)) (q (w 0x2cf411a875480ab 0x171c3cb805510aa 0x87c0f5885080ab 0x171c1ae86ab0002) (w 0x211a02ac0550416 0xe8c0b7830d1262 0x41d6880d040e 0x10c418c41dd874e))) (q (q (w 0xb8c593827b0e66 0x429f8657059e 0x159c27885650b8e 0x7ae02a83a705ae) (w 0x4f409c8beb166d 0x307c0f588550962 0x15440683ad10a2 0xeb44288567155e)) (q (w 0xb5c1d38001101a 0x77442841eb80aa 0x81c1d186a90ace 0x171c31b86390002) (w 0x7ac02a82d7074e 0x4460888ba880ab 0x77602a80991055 0x1e7c42a82cf0935)))) (q (q (q (w 0x86410a88510cae 0x1fec105808b043e 0x7ae1d3884d0002 0x8d63c980cd0479) (w 0x313c40683cb0419 0x1ccc38780a9046a 0x5040a187550ee6 0x154415813b0262)) (q (w 0xce42b341eb83d6 0x7ae0f58001043e 0x8d4355820b1871 0x7ac4288bab06ba) (w 0x1f5c361881c841b 0x1e4c06480cd019e 0x8342e280551056 0x1ccc38787550152))) (q (q (w 0x5040a1813b0ee6 0x20ac0f588510262 0x2ecc47e41eb80aa 0x83618082ff043e) (w 0x1d543b980a90469 0x50c09d81310e1e 0x30e410580551056 0x834428835d0d56)) (q (w 0x7ac0a087330002 0x20f43fd80551056 0xf141eb8200841b 0x146c26283148403) (w 0xf544288adf0aa6 0x7ac02a882b074e 0x8d6106835d0d56 0x12143aa87df1039))))) (q (q (q (q (w 0x20ac0a087330932 0x8d461442d780aa 0xb5c02a882b03d6 0x8362de88b3041a) (w 0x1144406834710bd 0x33c2fe8921118e 0x20ac098877313a2 0x11a4614423580aa)) (q (w 0x4ec3aa884d046a 0x15441581410e66 0x20742428c28846b 0x1544158bab046a) (w 0x20ac10681eb0402 0x315c04c41eb80aa 0x272c02a882b0002 0x4c4163805e8133))) (q (q (w 0x1d5443187d68403 0x4ec10087730e66 0x404c81310282 0x7ac4e580551056) (w 0x17142de88b30a96 0x2a411e88308133 0x1dcc399870f051a 0x4c40a0814303ba)) (q (w 0x410f80551056 0xf420eec5bd1166 0x20ac5d48a6d017e 0x410f89cb00aa) (w 0x45d581dc8003 0x60f5809910a2 0x15ca02ac21f0715 0xf942bb40998b42)))) (q (q (q (w 0x1a8c4dc864d0476 0x153c29886a70d42 0x11401281df031e 0x224c561887b064e) (w 0xdd437289ad0dd2 0x1a7205fc4cd0a1e 0x1c8c395872113d6 0x224c1cf89e4831f)) (q (w 0x1c8c31085c50dd2 0x77621a872b0e42 0x142c12981d70f01 0x1b5c35885950b52) (w 0xd7437483f90d8a 0x16fc37b83850f86 0x1a6c39a851b0af6 0x1cac38f87170782))) (q (q (w 0x7ae39684cd06de 0x5bc19181f305b5 0x143c27589e50356 0xd1c35588930052) (w 0x7741ae86e90afa 0x1cc42e284f30ffe 0x1cb400084cd03d6 0xdbc21c84250e52)) (q (w 0x1c8439186210d3a 0x63c39784350e56 0x1cac39087230c42 0x15ec3ff418f886a) (w 0x1cac00083ef0e6a 0x10d421c84250e42 0x14d461541dd8e5a 0x7743988719060e))))))) (q (q (q (q (q (q (w 0x10d439587210d3a 0x7ae031871483bb 0x1b620f9c0650e35 0x15ec30d420d856e) (w 0x15ec4f08734846b 0x10e421287ff0af2 0x4398872b0e42 0x6c4285423b8e5a)) (q (w 0x19542ec823d8a42 0x15f435889e5061e 0x1ba431c825518d6 0x1c7431b83190ffe) (w 0x13cc00084cd0476 0x1c7c38b87310b8a 0x1a741b784250e52 0x774397872b0e42))) (q (q (w 0x2ca0eec72d031e 0x1c8421a81dd0e32 0x87c0f940b38e56 0x15a4156866e83e7) (w 0x13c437781f305c6 0x1b5c13d85950286 0x10941ae87790d8a 0x10d40ee8719031e)) (q (w 0x1cd42df872b0e42 0x15ec000418f8166 0x2cc39a818f03bb 0x63e0a18a828167) (w 0x151c34d83011885 0x63c39184b50796 0x2cc390872b0e36 0x2fc20c7c27b143a)))) (q (q (q (w 0x87c1608a4b155e 0x9ec50e818f1236 0x2b1c52a418f8e56 0x2c820f9c21f17e2) (w 0xab416085a913ba 0x9cc119860b15c2 0x13c40f9871b02f2 0x1b1436b818f0b2e)) (q (w 0x16fc2de835d0c6a 0x63e39a81dd0e5a 0x210423487a90991 0x457c857b0a36) (w 0x16fc05981c71396 0xf64541423b8e6a 0x1cac05184c90e46 0xf2c1be40a38166))) (q (q (w 0x22dc105856516ae 0x169c28d85150356 0x189436b80a308d2 0x1cac4e585bd06ba) (w 0x1c6c39a85bf0e42 0x63c39a81dd0476 0x4ec38940a38e5a 0x63e23485ab056e)) (q (w 0x50c0988c530e45 0x1b5c0c784b50477 0x1cd42df80b306ba 0x1cd40ee80a30e3a) (w 0x63e54b8a728147 0x2a4c47789250475 0x1c8439580a30e32 0x7ac391423b8166))))) (q (q (q (q (w 0x13241ec86ef096a 0x2cc051823b0922 0x18438d40a38262 0x8ee266840683d7) (w 0xb5e52089070695 0x179c2bc84d10ae5 0x25c456182d70e6a 0x1aac36286d71126)) (q (w 0x13341ae86e90c6e 0x42e280b30e5e 0x28c398872d09e6 0xb1c02f81ea85af) (w 0xb6e16b89cb022e 0xb5c16d8c5703d5 0x1c520f5c0a31396 0x50c37781eb0262))) (q (q (w 0x170415b886083d7 0x2842f2819485af 0x1bbc38a8213019a 0x4ec0a181310e26) (w 0xd7435585590416 0xe9c39684f30002 0x1cc42e281eb0e3a 0xb5c58f42138146)) (q (w 0x334264872b047e 0x4ec38981310e2a 0x2cc10981eb0e3a 0x405187310e42) (w 0x4c437787151866 0x7fc14a40a38286 0x8fc31a85e313ea 0x11ac236890c8167)))) (q (q (q (w 0x84e0da887683ff 0x8fc0ca8a050ae9 0x1aac33c8a3685af 0x82c17fc35d05b7) (w 0xc3e2e28730860f 0x171c18ac0a30e4d 0x142c266872c8647 0x146c0d586e90d62)) (q (w 0x40c540807b0e5e 0xc8c00082c705c6 0x1c9c18387308673 0x874377832303d6) (w 0xeec4354307843e 0xc1e18383388647 0xbce17982ef1511 0xe344aa81510745))) (q (q (w 0x17c22d836902f6 0x45447f82011512 0x17e01982c70f0a 0x12020a8c86b0ecd) (w 0x188c500433980c6 0x1b9a1abc2c71222 0xdd63f2836f8b8e 0x1eca1bec5c70e4d)) (q (w 0x8a401a439f9442 0xee60e98276806b 0x25321dfc5c7097d 0x2dbc25d43c1819e) (w 0x24447143c58dbe 0xbfe2e482fe87a3 0xf5e5e18c310f25 0x209c03081430e15)))))) (q (q (q (q (w 0x171c4138ab50b8e 0xf960f884e287b3 0x1941f7c5bf101d 0x101e0988c588803) (w 0x10e64a584358286 0x6d41f2814317cd 0x5040f5445787b2 0x74c0a08bac83d7)) (q (w 0x9d413d8a91045e 0x32408e85ff11b6 0x12064e982270466 0x10e422b80611546) (w 0x50c5de44918356 0x115c03084810922 0xda22bc4390356 0x108c06383350056))) (q (q (w 0x10941ba84368057 0x45429e81450056 0x2c2452e825f08d2 0x8ac1178b9b0dda) (w 0x89c4e98a1d1522 0xb1c03d82c71222 0x29408b81eb1546 0x6ac21c84570152)) (q (w 0xf940a0871c8057 0x6d422b80a90056 0xb1c03d402b87b2 0x2a2c3038a34806f) (w 0x8ac55586ed0d32 0x274c01b8a1d1522 0x4c43af876b1246 0xf640da84390286)))) (q (q (q (w 0x29ea01bc02b0356 0x13bc34886731532 0x5e42668423061a 0x280c4a284090916) (w 0x2afc0008b0902f6 0x2e6c376826108d2 0xf6421c822b044a 0x24444e9812d059a)) (q (w 0x47c06482c714ea 0xf940d58aa3044e 0xae01b802b1256 0xb1c015807b1521) (w 0xdc1f281ab1546 0xde4e482788057 0x142c00084cd1289 0x187c04185b50a36))) (q (w 0x2512063c20b03f6 0x12bc55180c702f2 0x89424982610056 0x5e43b640c78456) (w 0x1db208ac13104e6 0x454318843d116e 0x5041198715050a 0x1158262))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,14794586003383372562438),(4,1026919682832433320),(7,981883686357368922),(9,1026919682631073939),(11,107212048482320),(12,1010197761372883686390122430489),(15,76171182131329593450250374),(20,7261360160768999016160686343028808),(21,128651517878315),(22,7600716163088030679087),(25,139104597278907),(26,936841640957542535),(27,1396203305994436646),(28,128103306305670),(31,567608602161276519391595796364699631829009),(38,71636529590043332133920904),(42,132505111486639),(43,130302598029450),(45,576510785048797203),(47,626471413208894537028995506320),(56,193138595101796551330933850118),(58,139104597409979),(61,103366643884202),(63,16617236399593237087901235419493253126),(65,3416427),(68,702630269064978460),(69,130307833077937),(70,579393721486876025016562384936),(71,98416962257043),(73,76472601821403770323714204),(76,111830250518345513156714546),(77,34760602292582298973306927),(80,1425454),(81,15100739608),(88,120407194804371),(89,130872714015390714659561528),(90,9298240006267967348906),(91,1000363754403922464456093040674),(94,68010158000120707809927366),(95,11693395901397533929811390012770551132068507861026),(98,8855279415932480438384),(99,596757829360988868478092976175),(113,1825580289944514897476308764278790),(114,35063092006408789804146735),(116,1085492866602901675),(128,981871590655615111),(129,129205167063215),(134,1666400589322010674),(135,2332724721747607905148502559416349),(136,9335137998015148032176),(137,15369773113),(138,8301841003894031073310),(141,12550791307),(142,157232243359766),(148,9335137998562622144688),(151,2535581007851665260734022372622370),(153,9335151511563211866289),(163,80273610948643),(166,563012082338488349),(168,1008893183855820830),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,1080994218401956027),(185,128657894252640),(189,76473561110659443088392348),(191,10847144907794660253702),(193,4722848401019082522671),(194,11275657350),(198,34714767393885933500583382057903757640672481845282),(199,4722848418062922276934),(200,76171181784504590567866398),(201,132506990485703),(202,576523978181787674),(203,14698438810),(205,128104917229737),(206,12416573609),(207,8006684156393656811655),(208,72846451628441024945823924),(212,8412728727938801459403),(221,10994520702001000833034),(222,10994736874783114616842),(224,15772016813),(230,8707921672960638042284),(231,1053937981860438154),(232,1053944578930204810),(233,83572547854352),(234,139104395944141),(236,6494042074668958171158),(238,1024117),(240,76170997614356407949959249),(242,199027308986435),(244,8670996659618042208395),(245,15101026328),(246,71032804635591001771557038),(247,1819518574713471015),(249,9298244509318241443992),(251,401447),(255,117269494288334069109948482),(256,9335110971469380149423),(257,136128400686889749762659555718424179056646),(262,563013181514407965),(264,139100771705005),(265,21270183498708504413061608527297265695),(267,8892357563211104788655),(275,139100771664026),(278,132506990485680),(280,1080963428250927248),(282,563013182924087356),(285,896306371617738378730550288463),(286,13355951674954057474093),(289,11289920815357093109778),(291,12483723443),(292,12081062034),(295,1288079525166702617),(300,1026924631440089256),(305,139102986379445),(306,196819494387753),(308,16443482301),(309,76473450407667105881620661),(329,9335133493863080427692),(346,138554237214895),(349,117270416639030957860732957),(350,1630431714076123171),(357,139100771786925),(358,1139513521471742109),(360,101166815223965),(363,66499000329233421088284714),(364,9298244482926741102748),(365,1020139063828902778260771176465),(371,1085489020795371696),(372,1053962173465280683),(377,129205704024239),(379,14794739153262386675778),(383,9334894736556268322833),(387,1139513521807228952),(388,1139531116543754394),(391,131951596937240),(393,1468216364308684806),(394,10201333784),(396,70375724220472),(399,113263121064070),(401,62128917250065),(407,12617973809),(409,8412701699742960730266),(412,1080977168923877393),(413,11745444009),(414,123705661792286),(415,1697920285397155862),(416,132505715417264),(417,262473514573395310948597170186),(420,57491443542417847953778846112267100186),(421,14020088509202183315548),(423,111833755868118620042059826),(424,1585335794821431325),(426,12175256457150223441930),(427,76473413460128614833283238),(428,12685041810),(429,76473450479738995382894798),(430,3383424),(431,1139539913509396685),(434,12765561280206010277917),(435,16913399937),(436,995415378242396298),(437,8634062630277010899082),(438,1053962173263995018),(439,6510313560),(441,1630361895557636173),(446,123155503915032),(449,111611974221965),(450,68727195140188),(451,579423645832091459789945266202),(452,196820165517347),(453,1085481873298555055),(457,940906974040123966614305194044),(458,13208377720165357969483),(459,1504246261309063238),(461,7464550728467797512414501032820766),(463,1008919577906774112),(471,576514084523597841),(472,279806791444641315438356643857),(476,11437665952010669834256),(479,193520556769360),(480,409855055962021913),(481,8412670175645416308881),(482,871575679870109450539054669912),(483,1135039612953682121),(484,129206509478033),(488,16443138203),(489,9298240005718076661856),(491,56220806644819972243841046),(493,130305953980587),(494,8855419053355559501905),(495,8855446075510261104784),(500,1522266157712302098),(501,163425616307353245215308726278),(503,138552290582606),(505,119860996235410),(512,1135020364452454417),(514,14832787611),(515,1080987615291777071),(517,8670996659068286476482),(519,111230030823565154772009007),(521,10671571079),(522,8265123213312120291418),(525,68725987041368),(532,123314123386405014953541657),(535,1855545175393804336),(538,131956495884335),(539,1026940025743884441),(542,3481903),(545,8892357580805304344770),(546,9298217484421070184602),(547,27808651491857247890653213),(550,1612416773058781282),(551,896344759624742151614636867626),(552,1558296054712582170),(553,252222471934263318),(554,1558295504352788506),(556,810742502202261534),(559,8855364983771751915550),(570,1396146673360822297),(575,2515266406971510306941989988876316),(577,131956026122330),(580,1135020363647705166),(581,123159127793742),(582,1585329197751697425),(585,1008905284121591937),(586,139104395993293),(587,986403780672577695),(589,9335115465721481019580),(590,62128917250127),(591,1585329197751697487),(592,1135028616763613340),(594,72846451646456524242100418),(595,193520556695625),(596,10551974491763392094230),(597,13651725653608265285682),(598,131951999590430),(599,128657893892202),(601,68917073748282960456048834),(602,1085491220020134095),(605,1585337444088905816),(606,1585337444088905808),(608,1058466323049865370),(615,194620672491619),(622,16175112400),(630,7261850416460390540085381659222058),(636,123159933100122),(639,563013732344275036),(641,15638003880),(647,576519582752784426),(651,1139539912234213546),(659,1058448728716075162),(660,68725987041360),(662,9298167939323516878878),(663,500916249433730844048614312445708524388418),(669,16107184230),(672,79167991635984),(673,563013732679901276),(674,1080994218401956012),(675,1135037413930541228),(676,9298240006267967209642),(685,10552519497145680912406),(686,1085497817961980074),(688,981868287690530839),(695,7343088965789655503642497999257626),(698,576524531696025650),(704,13724936101522781667380),(706,1080987069696835665),(707,16443408564),(708,114852675792881974466011165),(712,1058448727440834699),(716,101716906541213),(726,114857251004273410274328636),(727,76171182131347188388020378),(733,102815008792711),(734,3539072),(737,963203791195364248658964037649),(741,1139544862318485724),(742,8633918497494601515146),(743,14499438098204019736582),(744,792713258406576209),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,911200341589544677946864574544),(750,7158178969948368552070),(751,4722852930459380867114),(752,3514655),(753,3547451),(755,9335151511563211858072),(759,2892057),(760,3514649),(761,3547417),(762,1008919575893114911),(763,170435509944342),(765,3383583),(770,9298244509318241714379),(772,3187043),(773,102816283992216),(776,10589223828054994280474),(777,131948911910951),(779,102815746965650),(782,13577366650333239574576),(784,8412728724089973891266),(785,1695939),(786,3547439),(787,3186995),(788,282270278373146871828672757766),(789,1085491219147604166),(791,684627416971264024),(794,3547447),(795,3440768),(796,3449191),(800,8412728729038447247554),(802,199018853261347),(803,80273610948709),(804,309519165997612314212440637474),(805,2596396046595079620666413895901213),(806,14647165200672710262850),(807,14942313105852063088706),(808,711649014735487006),(809,80273610948710),(810,15052993570294320398402),(814,972892979441352839),(815,1053958323832209555),(817,626470506330030859573341421744),(818,3514703),(820,76171219020331187833528520),(824,132502963167313),(825,3514715),(826,4868055632764935815341953088061480),(827,1080944184179867760),(830,9335079443522806939842),(831,3023201),(832,702641815480746012),(834,1053922586415644778),(836,1053944579131490459),(837,96768768565387),(838,9335137998014477091017),(839,130307833176253),(842,132506721296433),(843,986391134476787871),(844,9334966834837874622622),(845,132506990543048),(846,1026944424662892738),(850,123615100291544634567647238),(855,76472970792326687528386754),(856,3481963),(857,13577312604388663763017),(858,8855364980475297538140),(859,1085497267669557417),(860,9335151511563212128460),(861,102816485294234),(868,86871619608606),(869,1139513522478481561),(870,576511335945879578),(872,8634058098081557733406),(873,1139540463198052540),(874,9298244509316631068872),(876,68727195009084),(877,11585118278274758623261),(878,522470889263661112),(879,1585329197751664657),(881,1414193508939948058),(882,3408000),(883,70375254491224),(884,3473536),(885,3506304),(891,68727194976312),(892,986391685037899933),(899,16175112417),(908,8892357587952331268290),(925,9298240006267967611082),(926,132502896590993),(929,1139534415615557660),(931,1288061931101593622),(941,1657386792527913008),(942,70372502683670),(955,13208332681419164295238),(956,70376529526840),(958,1139544861244612796),(960,259998541189180248672323338274),(962,1058449279075868826),(964,120410617782426),(966,576493191252230170),(969,70370824765462),(973,1085496717980852429),(975,563012083009585200),(977,856725236946700783730016108570),(979,1135006073687965820),(982,11745443974),(983,16174669990),(986,120960977551507),(987,132502963200081),(988,1053962173465280650),(989,71032730812578761746538634),(990,4722884455657577693222),(992,15637733510),(1005,508963389251461137),(1013,1053965465825337440),(1015,103366643761299),(1016,9298167939323516395550),(1019,16443400372),(1022,1134987379708313724),(1023,63779258556504),(1067,8855446057364291846193),(1068,196819561537571),(1069,14020088509750865256508),(1070,13893189713),(1071,13893189833),(1072,576493741612089370),(1073,1288061931101593625),(1074,70730425426523139606970415),(1075,123152886472800),(1076,123155503693913),(1077,6510280784),(1078,1080987066072694873),(1079,6510313552),(1080,3449209),(1081,563012083009732650),(1082,8264979067335235330075),(1085,576487143736950822),(1086,981886980193509403),(1087,576514084724908058),(1088,106393072869272052497653852),(1089,132506990739625),(1090,576523978249035802),(1091,138554571948088),(1092,62129319903288),(1093,129207784259693),(1094,1080943082252017745),(1095,8855148803293056737310),(1096,594245071879327059109264850984),(1097,3481959),(1098,68725987016733),(1099,86871083106351),(1100,76472970792326687394119834),(1101,9298167939323382202428),(1103,86446239720610822038478870),(1104,15839617219),(1105,13892149319),(1106,13893189767),(1107,13356005721448725102666),(1108,1288079525166702614),(1109,13893214406),(1110,871585958027251676400141205601),(1111,1711436585595797564),(1112,139104060407989),(1113,3547423),(1114,129205167055014),(1115,1360143715536330794),(1116,1139543212648317098),(1117,102816149790893),(1118,8855419025868775497821),(1119,510087517066062512721049673750),(1120,7464550728467797449355859845718064),(1121,8670739917045080899614),(1124,11812552750),(1125,132503701938349),(1126,139104596893867),(1127,1139543212648366288),(1128,1139543212648317130),(1129,103914385932346),(1130,139102986346675),(1131,9298244509318241820880),(1132,3514721),(1133,3449143),(1134,76473450448213247966961858),(1135,1715922041670549530),(1136,34156102444244244965580829),(1137,16443138194),(1138,3416379),(1139,981864992377716826),(1140,1008886590141939808),(1141,837749804301860922),(1142,134702725243050),(1143,9335079445721964413122),(1144,96768432398353),(1145,878304192523108507),(1146,16174686254),(1147,1139536064748839051),(1148,14765744323),(1149,8633913992795529773224),(1150,9298244509314483347624),(1151,129207784136843),(1152,9298244509318241714383),(1153,16980418780),(1154,2547999),(1156,12765709902292852490266),(1157,3416445),(1158,14315123807345938333762),(1160,16980418748),(1161,139100771729562),(1162,120409073901718),(1163,842260551895662682),(1164,896344759624742161511382515786),(1165,132503769120943),(1166,2213875032012842385434),(1167,2213875028713502097430),(1168,3416411),(1169,138549069357086),(1170,13960339657),(1171,76472970819354333009273026),(1172,9335137992517120303182),(1173,123155906568222),(1174,113262785183791),(1175,986395533261389980),(1176,1612350795918393382),(1177,873796744135131270),(1178,927821796849270862),(1179,38689205310399632647012378),(1180,8633787858466026315806),(1181,564566551271195428713596698780),(1182,9731620888),(1183,262466865186225991416331452422),(1184,103366643843242),(1186,15033442406),(1187,132506990280872),(1188,837756402579324955),(1189,16107962497),(1190,27489871282201),(1191,3481969),(1192,1135030266030686301),(1193,1058470171944542378),(1195,13577312604388730871887),(1196,1080977169931173919),(1197,1053944579131400326),(1198,14020088509751603503133),(1200,102815746990234),(1201,12416557208),(1202,1612416766616059942),(1203,118757322809415),(1204,11745411121),(1206,102816082665626),(1207,120410416455815),(1208,3449203),(1209,206715971444761),(1210,4722848400468722704410),(1211,12987516721075648184345),(1213,129205167054982),(1214,132502963200105),(1215,76171219020309195453202601),(1216,13960339591),(1217,12987070839973862924305),(1218,102816082509963),(1219,132506252337354),(1220,10671571097),(1221,1008885490025619487),(1222,76171182131347190535807180),(1223,14497112214),(1224,119852807610407),(1225,1504317188130594886),(1226,16174669994),(1227,932341339932147846),(1228,1612345298024710191),(1229,11409866798),(1230,139100838338653),(1231,2028404384168011861222355525255174),(1232,2170465435547780508135207559380998),(1233,9298244509314483323048),(1234,13872528067409711112248),(1235,102816753819802),(1236,15827788350986566361114),(1237,1396179110363185174),(1238,3416435),(1239,10671571091),(1240,123155973406777),(1241,990912328639144083),(1242,1134993975368638494),(1243,1630414672786972770),(1244,14351864145614343323654),(1245,2941243),(1246,170426852646934),(1247,1053944579131490442),(1248,76473450488742895968469198),(1250,517521504752677637928898396295),(1252,10671570967),(1253,227),(1255,576522881690370096),(1256,1288079523287638041),(1257,139100771729578),(1258,9335079442422691389642),(1259,76473413374560222181712043),(1260,1085497266461343889),(1263,12616933425),(1265,130307229155533),(1266,1612350795918622790),(1267,30226244894692669781499910),(1268,13892198475),(1270,1585335794821455960),(1271,12765561280205473407007),(1272,130306826453197),(1273,8855419042361449373723),(1274,1396179110363332646),(1276,11811659833),(1277,12987070839973862924367),(1278,14161445043),(1279,102816283861146),(1280,5132043909859139143672128660136102),(1283,626470506293101322287468396718),(1284,16980517037),(1285,1139543212648267957),(1286,29922832695026112912244742),(1287,139104060408020),(1288,102816686669997),(1289,114363101438023),(1290,129207314809039),(1291,277331515939597768003812868140),(1292,4237315833064222388369022851401518292576829506),(1293,931007077698989339636171997214),(1295,139104060407965),(1296,1008919575893114927),(1297,12765583798203610259485),(1298,626468692572326017162544390299),(1300,123151745146919),(1301,13651113095330943262770),(1302,8264852997334478094386),(1303,131956495745103),(1304,1013423178338746385),(1305,86871082917935),(1306,113260302041135),(1308,1008919576832639023),(1309,7600896314770914394139),(1310,8855274911783164182555),(1311,1085496717980688557),(1313,103365905555609),(1315,626470506071762928445131686082),(1316,1026919682966675591),(1317,8412526042313250930856),(1318,837768498281513018),(1319,986391134678106271),(1320,103915661418669),(1321,139104060145844),(1322,9298244509318241452204),(1323,986399381686542483),(1324,102816753819818),(1325,139100771688618),(1326,1139540460647653546),(1327,1139539913509134509),(1329,8264857502583775559738),(1330,702645111263797276),(1331,981868288160776281),(1332,72846340947976033335263408),(1333,8265123232005697019962),(1334,1139543212648366256),(1335,8412566580757278351528),(1336,12416508038),(1339,846779546699251858),(1340,1135026963334570077),(1342,138552290484302),(1343,138548129734672),(1346,9335151511563211866284),(1347,96768768680071),(1349,1013431425616298014),(1350,9335133493863080468652),(1351,96768768532615),(1352,139100771778736),(1353,72846193360509896266252482),(1354,1139544862318485692),(1356,12765628834750780792858),(1357,990912328639144093),(1358,13355929156955920621615),(1359,123157785616442),(1360,139100838273117),(1361,16913268865),(1362,711652310518538270),(1363,9298212975317508284491),(1364,139100570378413),(1365,1085466478122352670),(1366,1085491219281461295),(1367,15637799081),(1368,7158124917955404841094),(1369,1053962173465305226),(1371,9298167934925336166493),(1372,623994626214566591084444909743),(1373,8634067138824709456076),(1374,8264843959346414444571),(1375,128657693171867),(1376,70376529526809),(1377,13208386729564038815782),(1378,8670996655768946098330),(1380,76169927396920721639481432),(1381,9297861658260877844569),(1383,8633913992795529773191),(1384,11812593703),(1385,16175112368),(1386,86867861291024),(1387,711630868967972894),(1388,138546787524713),(1389,231454983069721),(1390,129207314800841),(1392,8633923006042299809964),(1393,125356406612143),(1394,13355924648408021327914),(1395,117111814414470),(1396,8892389113699948421297),(1397,132502896582791),(1398,8892272009660182266008),(1399,846779544954421395),(1402,1135006073687965813),(1403,12550791341),(1404,1062978719843836079),(1405,124806650757288),(1406,102816686661805),(1407,138554572185712),(1408,65893947393870761792094364),(1409,120409074057373),(1410,990912328102273181),(1411,86863432089624),(1413,8855274910681839951899),(1415,8855148803289835233310),(1416,120410617364555),(1417,114363102224523),(1418,1085495068646301872),(1419,1008910232930467870),(1420,1396179110363332630),(1421,1139513522210095258),(1422,1080962878159519873),(1425,1026919682631098536),(1426,113254932537383),(1427,1085470876437438617),(1428,8043618172539943247899),(1429,13893189783),(1430,981847947866824794),(1431,8265123242997524987979),(1432,8892141388229699272872),(1434,72846193360509895662207170),(1436,67707889381477186628796509),(1437,1008905284121591904),(1438,68725986951197),(1439,711654509138894875),(1440,53332421509149),(1441,11745148971),(1442,131951060066320),(1443,810742502202146832),(1444,98967590600806),(1445,1053929183887835183),(1446,1630433370859986986),(1447,981871589849776175),(1450,1085495067438088337),(1452,96768432128039),(1453,129205167055017),(1455,12765583798204147130397),(1456,1139544860841705629),(1457,11585348008035310067762),(1458,13208805619304965660710),(1459,123315045737123898500644930),(1460,1058470171944280203),(1462,1914089222441812010),(1463,8043483056850581823504),(1464,1085487920612253835),(1466,1085496717913841871),(1467,1067482318263410859),(1468,1085497267669303441),(1469,1085497266528706761),(1470,1053962173465092266),(1471,1135030810820223023),(1472,1067482319001608397),(1473,14351864145615215845386),(1474,132503299317935),(1475,626470506071744914045481230512),(1476,68917073743777711762563266),(1477,130304208887976),(1478,138553565650991),(1479,960671695881713977011655163933),(1480,1139531664621772981),(1481,1139531664621740208),(1482,1693417239149862968),(1483,1135006073687965825),(1484,132505043869801),(1485,1139513522142937256),(1486,132506722099345),(1487,170427658133545),(1488,1396143374825938971),(1489,262474119626695491017844785186),(1491,14942159963120948469778),(1492,1139543212648169648),(1494,123154967044112),(1495,1080943084063547423),(1496,139104596238397),(1497,596756016009261034817843495081),(1498,76171219020335583732293804),(1499,132506520920271),(1500,1134993977180651567),(1501,1053939631262097546),(1502,138548129832976),(1503,131951865372700),(1504,851283145924149423),(1506,927827294809219100),(1507,842260551895662620),(1508,131953878638650),(1511,564566551012904980684949651611),(1512,9335061411529963667552),(1513,9335119933581074186256),(1514,70729097265499619890413740),(1515,1080977170870698031),(1516,9298140877039728304144),(1517,8855419025868774957083),(1518,711621522984656926),(1519,123314123386407213708361757),(1520,927827294809350172),(1521,927843788423381039),(1522,9335137998011658264745),(1524,252222471934263321),(1526,1103507265045233832),(1527,1080962878159519856),(1528,9298244509318241558704),(1529,13208386729564038815791),(1530,1396207701423775800),(1531,113647882318670430227349560),(1532,1139544862251368629),(1533,1134993977180651599),(1534,6862891436128740794384),(1535,1080950781652107311),(1536,927825092632322126),(1539,1134990677303369817),(1540,837753100084912186),(1541,9298086840441269624910),(1542,9298140900131283918875),(1543,9298239962829606887517),(1544,9298240005716868702286),(1545,113644856791426966202286110),(1546,76473450479738993033724076),(1547,1139543212647989422),(1548,626470506330030860124707995828),(1549,936857584748593199),(1550,76171181775491893016797263),(1552,1053962173464789127),(1553,61149599567608198992587028488545640496),(1554,1058470170803470504),(1555,1000289707918863523600560095266),(1559,11409350695),(1562,8855274878243026100282),(1563,8276094666767776804783863443873858),(1566,981870487519322139),(1567,1080943082251624495),(1568,1053929183887835215),(1570,132505111429229),(1571,1837511533753065478),(1572,76170370064718250629636177),(1573,1008892088639234076),(1574,15101181999),(1576,11585118260681968443421),(1578,981871590654828571),(1579,9298240006267967332527),(1581,76171182131347190535807123),(1582,10589223795069578067990),(1583,1139531116342124698),(1584,76473450479738993235148974),(1585,132502963683437),(1586,8892357580805170053314),(1587,109412029908202684592807978),(1589,1612345298024603689),(1590,1053944575104409658),(1591,11142315362309506465839),(1592,15772237994),(1593,1932094823784333338),(1611,9298244509316631093448),(1612,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc37883c10e01 0x4ec0a0822f00c2 0x82c08a41fb8efa 0x2fb208ac23303f6) (w 0xac08a41fb89c2 0x8ac11281fb018e 0x31e11780c716fe 0x8c208ac0a90145)) (q (w 0x50c5d7425f8286 0x4c406384ad066b 0x2f52063c0c71296 0x7c412d82470596) (w 0x2a8a063c0c705c6 0x31e06382cb971a 0x11821bac1311245 0xb1c12343c1890a))) (q (q (w 0x31c12e8b8d07b3 0x31c12e83d887cb 0xa6a063c3e51546 0xa6e31a85e31742) (w 0xbb4177862b0fb9 0x313449382ca87b3 0x1374165892907b2 0x23721f2c2cb1252)) (q (w 0xf9462684b51206 0x24aa1ecc2cb07b2 0x2e4a1f2c3d91316 0x102616582cf045e) (w 0xf9221ccc5d0239 0x4e402644098812 0x14fc2048493034e 0x8bc5ce89d9079e)))) (q (q (q (w 0xf6424582cb07ca 0x2b0c4dd829487cb 0x171c3f24409847e 0xab4204800088af) (w 0xb8c4a28a29153e 0x8ac27881a51522 0x2a7c04d80008903 0xb2c25782c70923)) (q (w 0x124224cc51b07b2 0x7c44a2849915c2 0xdf41428161018e 0x12042b1851b0256) (w 0xb2c25783e50b8e 0xf9611583d90056 0x2512240c2c715c1 0x146c000857901ca))) (q (q (w 0x124c16788b10b6e 0xf6416584af02e6 0x3192072c5c707ca 0x12462818301066e) (w 0x126616982cf0925 0x126450380e5153d 0xf6406381f107ca 0x124434a40e58596)) (q (w 0xa1441188650136 0x122c22b84af0b8e 0x2514146812b06fa 0x182c570437d87b2) (w 0x4ac000837d153e 0xf6424c80c703e2 0x2e645f9437d8596 0xa6c0308693175a))))) (q (q (q (q (w 0x2a7c4a2823f02f2 0x31c01581f115c2 0x24ac24c848b095e 0xb2c1ec8a0906fa) (w 0xdf65048ae08537 0x2a7a14dc29b0001 0x2a440bc82ad0812 0x13c40d289450936)) (q (w 0x115c4418565045a 0x26c4a243e58456 0xb8c570827b153e 0x12bc1f2851b0d1e) (w 0xa6c000822b02c2 0x31c16583d901ca 0x2eb2015c1f10056 0x1bc495812d00ca))) (q (q (w 0x504145409b8056 0x3132072c2e3018f 0xae04d802b071a 0x252a04dc48511f1) (w 0xa6e256802b066a 0xb2e16982cf1639 0xac4a581310535 0xabc11c82968057)) (q (w 0x2a406f84528473 0x99c54a877d0906 0xb3c01582e304f6 0x2f243e28662852f) (w 0x9ec0648be88537 0xa5c14d8a91134e 0xa5e167802b02d6 0x4c425687610cc5)))) (q (q (q (w 0x1c84331830e8537 0x5ac015829b052e 0x2dec3464297859e 0x1b4c24288ef0e32) (w 0x5ac2998a0b1142 0xa6e5c682cf0056 0x2e3414b81f104be 0xa5e1178b7884bf)) (q (w 0xa6c12f81790a75 0xb8c111840684bf 0x97c14582cb163a 0x2bec5cd8c148447) (w 0x44214dc02b03e2 0xa6c0b4822505a6 0x88e12f802b0446 0x15945de83cb0801))) (q (q (w 0x2e5c1128537052e 0xac12f822306ce 0x4441638c168447 0x2e3421a81650456) (w 0x50401581f10446 0x116c22884f88447 0x187c48989210192 0x8ac45b81fb039a)) (q (w 0x2a54234820b044a 0x7c448885b90222 0x22e40d589450a66 0x2a8c4a588d1068e) (w 0x31820e6c02b0446 0xac0f881cd058e 0x272c1118aa31296 0x87c22b81288057)))))) (q (q (q (q (q (w 0x73601580a11296 0x7ee01588fb0141 0x87c0c28a8f0cb9 0x1ebc111c02b0142) (w 0x244c019840505ce 0x124c5c2826703f6 0x2b4c088891b08ae 0x14fc01580a1043e)) (q (w 0x246c0ce894b039a 0x73601580a11296 0x284171819d01c9 0xb8c5c881cd0056) (w 0x24c111820681cb 0x96c01580a1034a 0x159c0d28a4b03f6 0x4ec0988ad30222))) (q (q (w 0x130c171814112c6 0x121401580a1098a 0x762049c1cd01ca 0x3942428483019e) (w 0xb8c13d813b177e 0x2840a0830f0152 0x73409884ad0056 0xd5c19c40938126)) (q (w 0x80409988ed03fa 0x12b410e8b451396 0x85410c8b1d0262 0x284049821f039a) (w 0x2c2c4a640e58056 0x411f8131095a 0x2f240a0830f0276 0x284049821f01ca)))) (q (q (q (w 0x31c2049c1cd0056 0x12144a540e58356 0x124a099c093170e 0xb4c242813302ca) (w 0x252a099c093059e 0xb3c169849317ca 0x73601580a10126 0x93c031803f0bf9)) (q (w 0x120c18784ad01aa 0x2ea45df8bc9168a 0x7340a08131098a 0xb1c16a82ad0266) (w 0x16c445084690a0a 0x73201fc02b0126 0x292a01fc03f0286 0xb4c01f890317ca))) (q (q (w 0xac0508093059e 0x218c0668610807f 0x2efc1568131095a 0xc3c1638bc905aa) (w 0x24c0e68141007e 0x24c16f802b0142 0x4ce16f8092807f 0xac0508b310595)) (q (w 0x73604982cf05a6 0x247c18f80a50845 0x27040b78acf18aa 0xf5426384c5040e) (w 0x66c58a85670ac6 0xb4c156802b0142 0xfc04982c705aa 0x411f8133039a))))) (q (q (q (q (w 0x33421c41d98262 0x7ee5df84ad022a 0x24c16a813103b2 0x76600081330282) (w 0xfb462a82851239 0x29a4103816f0146 0xbc409881fb0336 0x504000823f03b2)) (q (w 0xac05081cd02ca 0x4cc04982d5055a 0x21412a899e839b 0x135401381b90362) (w 0x19140f285770ae6 0x25c456184ef0a16 0x18f431d88930d62 0xab4371891d123e))) (q (q (w 0x8fc0b7851b030e 0x81c4a284af099a 0xfc4a5819b0ac6 0x126401580a10266) (w 0x2b0a013c1cd0126 0x15ca042c8930b26 0x133404286bd0b16 0xf8423284f8810b)) (q (w 0x14242bb83470896 0x214059869f0d7e 0x8fc26680270192 0x1a3c28d84af055a) (w 0x158c103894502de 0x4cc01f894b0336 0x24c24c802b0142 0x28c2013c001039a)))) (q (q (q (w 0x50c0cd86fb162a 0x293410c8bc9153e 0xb4c16782c7004e 0x9e01580a10126) (w 0x18c1f783cb0715 0x9c1b3821f1546 0x50c5de802b0142 0x2a8c1ba80271546)) (q (w 0xae2de8027804e 0x21613c803f8c6a 0xc443268777031d 0x143c0dd83eb0c2a) (w 0x9c31b8639069a 0xdac04a8a4e8127 0x4ce141812e8167 0x2c920cdc027139d))) (q (q (w 0x1b9a0ddc54100ca 0x9c2188ac1133a 0x10c437b8711039b 0x19438181d30dde) (w 0x302c36e40658002 0x1c8c14281cd14fa 0x19440081d99802 0xb7c092812b0262)) (q (w 0x10c40a84065946a 0x764037871508be 0x4e40a1813d1472 0x19411782df025a) (w 0x76601384ba80cb 0x16520f2c0270b35 0x9c2cb41fb804e 0x88e01385568403))))))) (q (q (q (q (q (q (w 0x169a112c0270aa5 0x9c2aa424f804e 0x97e01385a884ab 0x16aa14bc0270979) (w 0x9c2ac429b804e 0xb4e01389a48597 0x24da187c0270eb9 0x9c1ae431f804e)) (q (w 0xce60138778866b 0x1b921abc0270c6d 0x9c375435d804e 0xdd601386e886cf) (w 0x1e4a1eac0270f19 0x9c3de43d9804e 0xfbe013886087cb 0x21ea0c1c0270305))) (q (q (w 0x9c50c4401804e 0x1026013887e880f 0x2fda21ac0271101 0x9c4424439804e) (w 0x115e01388ac8897 0x162218cc0270631 0x9c45f4465804e 0x105601384148907)) (q (w 0x652245c0270d99 0x9c2874195804e 0x124e01385de8923 0xe6a24cc0270c95) (w 0x9c564439b804e 0x12b601385748937 0x25d2257c0270d69 0x9c60944b1804e)))) (q (q (q (w 0x12e60138ac0896b 0x30da25dc0271459 0x9c61144bd804e 0x130e01385da897f) (w 0x621c3c027070d 0x9c50d4019804e 0xebe01383ae898b 0x2fa02dc02700b5)) (q (w 0x9c0c740bf804e 0x84e0138212831f 0xb6a16bc02705ad 0x9c1e242db804e) (w 0x9e01383d6878b 0xf5e20a886f070d 0x108a263c0051841 0x99c019840505ce))) (q (q (w 0x2b4c4d18a4b1522 0x2bdc0c08413043e 0xbe00580bb005e 0x2a340c0c95107ad) (w 0xa7c07c80c905c6 0x2bdc2dd812b040a 0x131c096802f0b0a 0x1346098841301f2)) (q (w 0xa8c1e885e70301 0x161426882df03fa 0x131c09680c9005e 0x4c4095841301f2) (w 0xc041f9402f8b76 0x1c01884230076 0x6062c281808077 0xc0638187eb0761))))) (q (q (q (q (w 0x20021d8c58507ad 0x209441488270602 0x2b6c35643019022 0x146c18088bd0446) (w 0x15e41d884690b72 0xc340c085e7060e 0x1614000819f0076 0x1ebc14f820b0432)) (q (w 0x131c0178209040e 0x104c07c80c90b76 0x2ec096812b0262 0x315c1e8805e805f) (w 0xb7c10f82a31396 0x4b401781c70206 0x274c62b402f8826 0x8140aa8157043e))) (q (q (w 0xbcc0e380f101ea 0x17e11382b48077 0xee01781c70076 0x40e17e843f131d) (w 0xec10f8ad31571 0x67e0b0897e8303 0xa2a180cc071059 0x60448d819f134e)) (q (w 0x60610f803b0256 0x29da0bdc58702f5 0x6041638a91135e 0x275c4894181843e) (w 0xa2e0c08227058e 0x12bc4138b2f1231 0x2ac2183c3750d62 0xbc31181210236)))) (q (q (q (w 0x185c4c280b28763 0xc1a059c03b0d2e 0xec1d880b312a2 0x4ac092828b0302) (w 0xd9a059c1310002 0x5ea0c0c4731352 0x25040a982fd0262 0x47c081417b858e)) (q (w 0x57c17c81310256 0x3240c087fd02f6 0x3e40738917178e 0x265c49a803b0d0a) (w 0x2cc078802f01ea 0xee01f8276805f 0x2db201fc23f061d 0x2024059c375099a))) (q (q (w 0x2cb42854103900e 0x47e1ba86b10926 0x5ee103827b17e9 0x6063e983e50fa1) (w 0x1db43b789391539 0xbe60a081148517 0x1f42183c4f31585 0xdba1d8c7d317e6)) (q (w 0x1f1a1e8c7cb14d6 0xf5e3ea87cb093a 0x108a1f9c23f0961 0x146c12f4405880a) (w 0x6ac248443f855a 0x83623e820c8927 0x112a258c89306e9 0x9b42b944c78192)))))) (q (q (q (q (q (w 0x134655e881084db 0x21bc4a784690985 0x87c08844e386ea 0x142e0d580b289f3) (w 0x91a287caaf0011 0xa1437b425d84ba 0x14c64b883568a3f 0x1caa29ac4851205)) (q (w 0x44c5ca4537826a 0x2bd41ab88711692 0x44e0b4816502d6 0x44e08987071071) (w 0x35429dcb9b0f9d 0x5ac1ae89211532 0xc0c3a1816902ca 0x14d440a890308d2))) (q (q (w 0xb2a29ec8350226 0x2841d183a712d2 0x27945f9816f061a 0x2d2426684f3060e) (w 0x18e40b4816502d6 0x20e41ba894f06ae 0x20d429e8805176e 0x6ac223853a8597)) (q (w 0xb2c6128515068e 0x5a40b284db02d6 0x16d415683030e86 0x240c23484df09c2) (w 0x40898535102a 0x12340968b468227 0xe9c3b584dd1072 0x112c4378679019a)))) (q (q (q (w 0x5a40b2816b066a 0x11a415681131046 0x16d416a874d1206 0x1f3c00084df09c2) (w 0x5a40b581651736 0xc0e28e80b28597 0x22bc27f82530265 0x242c25b8427172a)) (q (w 0xd5c1ae87ff10e2 0x1e9c3f3878f15ea 0x5ac0b481650596 0xe9c26e8839076e) (w 0x2d2400081131046 0x4ce0b5816902ca 0x21ac3a684310a6d 0x1e9c0898823167a))) (q (q (w 0x5940b481330596 0x121c47c411382d6 0x168414a413391e6 0x1c0c5ec829682cb) (w 0xfb431080bc82d3 0x260a05ec11305e2 0x5ae1dd861d0cfe 0x194c342817907c9)) (q (w 0xd9c2f0889e8597 0x1d7c0bc89aa888f 0xd5c46d84470eda 0x1e6c08981a0888f) (w 0x6ee0dd84008343 0x23ba185c1130615 0x44c21b44878226 0x11160898444886f))))) (q (q (q (q (w 0x275226dc1130cf9 0x44c47b44dd8226 0x1386089869c89bf 0x4a29ac1130e31) (w 0x44c19940138226 0x14de08986ae8667 0x292229dc1131131 0x44c549453d8226)) (q (w 0x12ce08984b28a7f 0x2b8a221c1130885 0x44c53745518226 0x15560898bce8aa7) (w 0x102a2abc1131645 0x44c0d4440b8226 0x156608986408353 0x22074c11301d1))) (q (q (w 0x44c49d40098226 0xf0e08983c28ac7 0x2eca0f4c11303d1 0x44c50045698226) (w 0x15f60898a468aeb 0x85a252c1130949 0x44c56242178226 0x16260898c188b0f)) (q (w 0x2e222c5c11318c9 0x44c12c458d8226 0x7b608981ec84b3 0x13e2088c1130221) (w 0x44c59a44f98226 0x44e089850e8b27 0x2840da8a290801 0x1f2c413820b043e)))) (q (q (q (w 0x26e41578b8e8a1f 0x8fc06980d10306 0x3460b8817707e6 0x60a0b8ca290141) (w 0x411f89f513f2 0x236c050882702e2 0x27242fb417186ae 0x8140e8868b040e)) (q (w 0x9ec0b9835711b6 0x5ce28787cb02e2 0x1f2c287820502e1 0x5bc4d8803a82ef) (w 0x74434582071392 0x143c3e5817102ee 0x5c40b982e314a2 0x1a2201dc7cb0a1e))) (q (q (w 0xd5c4e488db17ea 0xbc3e5823f061e 0x2fc20b8c9b10002 0x20b9c21f176a) (w 0x1f2c3a480cd0896 0x5de1568a9105aa 0x1d9c0bb8a5102e5 0x5ce48d821f02e2)) (q (w 0x37c3a48b611021 0x81c0b78453019a 0x2c9c13387270152 0x1d9c3e5819d1676) (w 0xb7413d821f02e2 0x67447e8a0902e6 0x268a0bbc173043e 0x146c2854267833e)))))))) (q (q (q (q (q (q (q (w 0x99c0008129040a 0xb7441281771176 0x209c3f2821f02e6 0x21c40ee8b9482e7) (w 0x20a4546882d06ae 0xb7413d882502e6 0x20bbc2e11176 0x20b410281ab0606)) (q (w 0x209c0b988291522 0x1d6a133c177104a 0xcd4355882507a6 0x9b45ca42dd9052) (w 0x42bc87eb060e 0x18e44b882dd150a 0x82c16f835710e2 0x20a40bb8afd04ce))) (q (q (w 0x5de412882702e6 0x5fc2e984cd0479 0x2c6413c828104fa 0x173c3068001047e) (w 0x1c9c38185c300ba 0x35c3a481350272 0x1e2c1ec874701b6 0x17843e588210fc6)) (q (w 0x20c1ab88db06ce 0x8f6413882906ba 0x112c3f582b3016d 0x1f2c410878b0472) (w 0x1642ea8001104a 0x4f43a48703019a 0x2b40548727026a 0x18e42f1823d015e)))) (q (q (q (w 0x1f8c3c583570056 0x5dc3b381f10f96 0x30a05bc17102e6 0x5c61bb80c10406) (w 0x26d411985310ae5 0x315c00082a30996 0x1dd43cf876f1186 0x1d7c160877103e2)) (q (w 0x223c22c86f305fe 0x86410e82150ee2 0x1d9c3af820b043e 0x5e425884ee82e7) (w 0x2b4427741778f56 0xbac17283570c72 0xb940bb87ed043e 0x27920bbc7ed05d6))) (q (q (w 0x2e0428942038962 0x80a10ac361131a 0x5dc3fa82eb05ca 0x128c55d41778fda) (w 0x1d9c05483d88407 0x259c2bb423d8e4e 0x107426e426789d2 0x3fa136c361074a)) (q (w 0x92207fc4630f6a 0x71c02f427d91aa 0xa061e7898080bf 0xdba16ec9770e29) (w 0x312442942e18862 0x19e41df841b06de 0xc940fd42e5866a 0x282a0fdc4f709d2))))) (q (q (q (q (w 0x72c45c42eb86b6 0xd6e1ed8a0e85ff 0x12dc0ff8325031d 0xbac2c4445382ee) (w 0x1fbc266849285d7 0x241408e44938002 0x3144d744a384ea 0xa0c4fa40c597ae)) (q (w 0x10c4dc85d302ea 0xacc15783d9015e 0xd5c1f7819511b6 0x20dc3ce807d047e) (w 0x1f5407987710192 0x2114075875301f6 0x214a03ec00102ee 0x161414b40eb98be))) (q (q (w 0xb8c517821d1052 0x1f4405846108d2 0xb8a079c3350cf2 0x96c07980a100ca) (w 0x3ce04a825d048e 0x146c12e85b50955 0x26b423383470a12 0xdd41ae84cd0d62)) (q (w 0x212c0008233108a 0x25403e80f30982 0x250415686d881e7 0x211212ec853039e) (w 0x97416182af8926 0x13044258001001a 0xd1c157425d80fa 0x8645e082af9096)))) (q (q (q (w 0x1d412e8af717de 0x26cc234878902da 0x3cc1228467068e 0x97604a807d0982) (w 0x1d611383db00e9 0x1d462b80c50141 0xdac23380071396 0x1f404a800d04ba)) (q (w 0x23c5eb407581e6 0x3aa047c07d0142 0x1e743b88a3d0426 0x3160bb87d5106e) (w 0x4943a980d1006d 0x236c11f83f3018a 0x20dc3ce80a106ae 0xfc4260884b0002))) (q (q (w 0xde0bb87d500fa 0x2164df816f0109 0x13040068121014a 0x8fc01b807d07e2) (w 0x91a062c0010faa 0x2075c0f304c2 0x1cc405487d5007e 0xfc40758097013e)) (q (w 0xa14062877100fa 0x1f404b809f0e62 0x1eb204fc0eb07e2 0x3400382d103a2) (w 0xdc03e83f10982 0x27c052803f04f6 0xf5201fc7d50002 0x28f43ea823f1686)))))) (q (q (q (q (q (w 0x400380c5007e 0x9a41574037806e 0x119c4d984c104ba 0xfe01b807d07e2) (w 0x26cc15684690db1 0x244c429800107e2 0xdc03e803f054a 0xdaa01fc08f006f)) (q (w 0xdc04a803f0f0a 0x1f4152807d001a 0x23e01b8bd6807f 0x23e04780b91229) (w 0x23c050852706d5 0xfc403e8037001a 0x1d41348460811f 0x1f401f808f012a))) (q (q (w 0x1d6266884a807f 0x1c32047c2ad0529 0x218c03187530272 0xd9c2f087710e62) (w 0x18c09e870c813f 0x1f5401b880b013e 0x2c404fc771007e 0x2c414287308163)) (q (w 0x2c44e48b188163 0xd5c46d87d500fa 0xfe04f8001007e 0xdba03ec8bd03b1) (w 0x4c441488bd10da 0x27e095803f024a 0x1dc409d8bdb07b1 0x1dc417c803f013e)))) (q (q (q (w 0x1641de403f813e 0x19345c1866700d2 0x27e0bb846b03fe 0xa058c1771341) (w 0x5dc2ea400382ee 0x3160bb85d68173 0x11fa075c1770a5d 0x5dc17b40f382ee)) (q (w 0x9760bb864e848f 0x1952134c1771219 0x5dc4dc42af82ee 0xb460bb85ce8587) (w 0x1922097c177025d 0x5dc35242f782ee 0xf6e0bb83ea877b 0x6321f5c1770f01))) (q (q (w 0x5dc50b418d82ee 0x11ae0bb8b6687df 0x2e0a23fc177174d 0x5dc5ef449382ee) (w 0x38e0bb80e2896f 0x43a203c177080d 0x5dc314410f82ee 0x10a60bb84288983)) (q (w 0x126203fc17700fd 0x5dc038449982ee 0x12f60bb84bc80e3 0x2fa00cc1770031) (w 0x5dc04940bf82ee 0x7fe0bb81fe8127 0x342109c1770425 0x5dc0b840d182ee))))) (q (q (q (q (w 0x5de08b8b2882e3 0x16b204dc09b0af9 0xb1c1be44dd8b3a 0x13a62a588c086fb) (w 0x1e7a241c1170905 0xd8c199450b874e 0x7a44ad450f8022 0x1408d89cb0666)) (q (w 0xb62002c3630022 0xd8c638411b833e 0x1dd2027c50f009e 0x67e3b38737167a) (w 0x1c2c2a083e50e11 0xfb429b819f00c2 0xc341d384430002 0xe944c3885f0742))) (q (q (w 0x3b41b1801116e2 0x284027850f01ee 0x311c1f241e9800a 0xec40bc80c509ea) (w 0xfcc3ea87d10ef6 0x314426f884e85b3 0xb643e98751047e 0x178c31c8021015a)) (q (w 0x4015835707b2 0x3b4064803d071a 0x13c0f480050142 0x2076c50f01fa) (w 0x3b43b7875f07e6 0x32400280a1009e 0x1628780f701fa 0x904027c2c304d1)))) (q (q (q (w 0xf6a076c27505a6 0x2b9428480f783b6 0x12c456140fd869a 0xb4e2bd8b9483d3) (w 0x1fa16cc4851415 0xefc196801b08da 0x236406180c103b2 0x128c02086330be2)) (q (w 0x5c203fc0a904ea 0x7641df801b01ba 0x178446c80c3023a 0xc7a00dc0a90be2) (w 0x90c06e846d0ada 0x17ac31382c3048e 0x204201809d0bd2 0x30c0608331003a))) (q (q (w 0x3b4260401d84a2 0x374011846d0656 0x1a0c08e81d9077e 0x742f685f30bf6) (w 0x25cc0f2827704a2 0x1fc00d86cf0c66 0x1c8a00dc4310152 0xb0c2e9401d850a)) (q (w 0x20605f80b280ff 0x24b4016c12d0059 0x2760a980a10c46 0x3760a986230fb9) (w 0x71c47580df0329 0xdd43588c670fe6 0x37404e81530356 0x3b600088e70ca6))))))) (q (q (q (q (q (q (w 0x18ba0b8c425131d 0x5f409180c50032 0x49c47489c904f2 0x10407080d50d02) (w 0x23ac0ca823f0192 0x236c63387f3038e 0x41ba83570d62 0x51c0d580ed0ec2)) (q (w 0x239c32980dd0c8e 0x80a00cc153013a 0x6140cc8a910272 0xbcc10e8143040e) (w 0x1bf417d82fd05e2 0xe3400c865100c6 0x3860a9809d01ba 0xf641b780a502e1))) (q (q (w 0x65c47c80c908d2 0x3b60a980190ca2 0x1f94091c133032d 0x54c00c80e101da) (w 0x3240ca800081c3 0x125c47581ab032e 0x6417782f101c2 0x123c497401982a6)) (q (w 0x13942b940e191f2 0x49e0318bd281db 0x1141f1842d009d 0x2d7c0ec829706e2) (w 0x11c433988d913de 0xabc1a980c4809f 0x1024228802107ce 0x19cc06783d90916)))) (q (q (q (w 0x27c1a4413386ce 0xb0c0ff409f87b2 0x11241cb8025064a 0xe120a3c06901b2) (w 0xeb404f417188de 0xd9c33983a90756 0xb0c26c85d2813f 0x8fc0d681b30ae6)) (q (w 0x147c3ec41998296 0x666506819883cb 0x80e36c84730111 0x1962121c47f02b1) (w 0x2243a9424785a2 0xae436c40898eae 0xb46052827684eb 0x15ca17dc47d0709))) (q (q (w 0x1dc217ecb9f1746 0x1cf4050431f898a 0xd2662a844a865b 0xdb2110c2210141) (w 0x11921a9c05108ba 0x6f21b1c47d0f6e 0x2e42e98619173e 0x8e402182b30926)) (q (w 0x2bc05681950896 0xace11f84a9019a 0xbdc1b8c2830401 0x10b42138407011a) (w 0x225459e895d08fa 0x1b1441987990af6 0x11f413a83350dae 0x23409a8750811b))))) (q (q (q (q (w 0x3a4171408d909e 0x25040f386cb0526 0x212a13ac2c714a6 0x18416d80a1043e) (w 0xb8c09e820b0e16 0x1f4c1638275050e 0x1e6409a87510566 0x22cc095876f1066)) (q (w 0xcd401585e30c6a 0x1cba046c001011a 0x1c2a13ac08d0862 0x87c10e884b0646) (w 0x21ac33883188567 0xacc444884b05b7 0x23439782851086 0x4e45a5427584ea))) (q (q (w 0x4943a882750142 0x6cc14c42b38ea2 0x7343e982ad01a6 0x213c47280c50066) (w 0xcac2bc8469096e 0xc641b7889506ba 0x20cc3cc886b0972 0x10c414282750142)) (q (w 0x1cbc05380ab0566 0x9441874033811a 0x29e12e86c10b02 0xcc41df85ef0185) (w 0xa1418c80a70656 0x23439780330862 0x11f423d84771066 0x1cbc21884b90566)))) (q (q (q (w 0x1cbc218836f011a 0xb8439740a7811a 0x42c37140ab811a 0x17c447280c1020e) (w 0x30658c86330c5a 0x3043e982c70399 0x29c055847d109e 0xa1421882b30066)) (q (w 0x282019c08d0e5e 0x3641ec408d840e 0x8c01283e4814f 0x11c02484908157) (w 0x1265ad80a0808f 0x282060c1bf0141 0x123c3a440c392da 0x29b4167811281a7))) (q (q (w 0x41e15a80a081b3 0x183a02fc05f0141 0x2042085c17f0172 0x82c16d411390ea) (w 0x6fe1db886a82ff 0xa5a128c4930ba5 0x186213ac3a908f2 0x2e20dec1bd0172)) (q (w 0x15dc267868700da 0x1414234846107c2 0xace56e84da8533 0x16342318a2501fd) (w 0x141b08123090a 0x1f541d6886e856b 0x255a17bc7c70f96 0x12f218cc4d509ae)))))) (q (q (q (q (q (w 0x9d425382af084e 0xcae1c388108647 0x2d62198c11f0205 0x10b407543878416) (w 0x12741cbc6ab084e 0xeb43e6833505ee 0x3aa17bc7d50f8e 0x127424f84a7084e)) (q (w 0x19da1d4c319075a 0xd840028037114a 0x109c2168406806f 0x1b5c23785290836) (w 0xa3c1a743ab866a 0x15ec1c2825f08d2 0xca4203428f8192 0x1d2214bc29703b2))) (q (q (w 0x34a1a7c3c118be 0x249418540d3890a 0xcdc34d43c38786 0x163219bc533119e) (w 0xf1c33443db890e 0xe5c43744038796 0x3aa1cbc335093a 0x27a075c2f506ee)) (q (w 0x27cc405879d106e 0x30d43e3409f87ba 0x16c03482c285eb 0x21bc1a684530622) (w 0xbd43e9886b031e 0x1f343bd87d10f8e 0xbd639d8462831f 0x22e460a81e30221)))) (q (q (q (w 0x27c42d941e398c2 0x15dc2bc83e10d72 0x21cc3d243118ae6 0xd360a5814f0f32) (w 0x42e0c581490215 0x1c020c5c13b0905 0xf76454855b0272 0x1c5a203c0b70141)) (q (w 0x1c72218c739026a 0x9dc224c285027a 0x35c085827888bb 0x5da085c23f1632) (w 0xcfc4b9446d8276 0x1c9440f857b050a 0x15e4256433f8ac2 0xce019882688ef))) (q (q (w 0x1c2223cc48f143d 0x5e43a780610272 0x8fc1f98ba1019a 0x11fe1ab88db0066) (w 0x118a241c9911741 0x122e2478479169a 0x11fe050847f0001 0x1b5c424851d051d)) (q (w 0xa3e1ab8971066a 0x15dc2b983fb07d1 0x19b414784cd07d3 0xd5c4b880af077a) (w 0xd3411f80d701be 0x14840d880b2851f 0x42c266857303de 0x2c6413c80230172))))) (q (q (q (q (w 0x236c0f8834d051e 0x35c06d835712e2 0x25c411f84ab047e 0x11fc019800106ae) (w 0xa441aa850c8047 0x11ac1c9886f093e 0xcd436b86790cc2 0x1474409835d0106)) (q (w 0x2bc02e83dc8217 0x1474359810b077a 0x21f44f98c0d0f0e 0xcc06f80db0046) (w 0xcd4355847f016e 0xdc2011c3670bc2 0xac42e9857b09fa 0x1334422882f1092))) (q (q (w 0xb0c001866b07d2 0x6540eb814b0372 0x1104000844b047e 0xd5c4b883350d8a) (w 0x11bc0ee85428217 0x77640b8849108a 0x136412b82650ba5 0x75c0dc85730926)) (q (w 0x112c11f8195099a 0xf641ab89710c72 0x7be019834d0002 0x41d383a1013d) (w 0x206c4848529068e 0x42c0ee81ef10a6 0x8c1ec80ad015e 0x19cc23f80b70066)))) (q (q (q (w 0x4d44b1402386ce 0xe0444685450986 0x123c23c813908c6 0x45c422894905aa) (w 0x27e06483350d56 0x127c1bc854d0051 0xd1c234850910de 0x14ec23384610642)) (q (w 0x15cc1f084d907f6 0x19e411f84cd0aee 0xd5c4b88639066a 0x384000835d0106) (w 0x2aa2070c0c9022e 0x15140b381610b32 0x123c23c84630702 0x45c04f80e1147a))) (q (q (w 0x9ec5ca409f8192 0x11a42db84c30af2 0x4e438083bb091a 0x21f44f9817705aa) (w 0x1aac33c80df013e 0x95204fc3350d8a 0xa0c27e89f50312 0x4d43a782390ba6)) (q (w 0x133428388450e5a 0xc33583e909a6 0x75c0a581b90586 0x4225823f032a) (w 0x236c19a86ab0882 0xac2f1835712e2 0x126409a874e81c3 0x20bc3ca88170e5a))))))))) (q (q (q (q (q (q (q (q (w 0xafc02783e88217 0x136412b86430cd6 0x6e42b984930006 0x65426681d70296) (w 0xd5c4b8844b047e 0xf6405780ad06ce 0x2a4070810b0002 0x27c1ec80ad015e)) (q (w 0x2dc01980230b3a 0xa6424f400388fe 0x8fc17a8361100e 0x35c06d80c91396) (w 0xcd433c88450f2a 0x11da011c35712e2 0x317c027c5b707c2 0x8fc01182d5091e))) (q (q (w 0x45c4a480c90002 0x8e001882510fa 0x21ac16b85a30601 0x4e4257858508d2) (w 0x8fc0d58295026a 0x334044802b0bc6 0xbd41b081c10a92 0x27e00189cb0192)) (q (w 0x27c0bb8135067d 0x21ba04fc00101be 0x9a4070c3b301d6 0x9bc5ca888907fe) (w 0xc4c1f4893109a6 0x124c1de865b0cda 0x2bc27983a910b2 0x167406b80db01be)))) (q (q (q (w 0xcd436286ab0cf2 0x8fc1ab89710c72 0x161416784e281b7 0x161c103821d0aa2) (w 0x2c6413c827b02de 0xd5c46d850501b6 0x36e11f80c9032e 0x11e44058139024d)) (q (w 0xc8406d8a3d006e 0x141408b83090616 0xd7c06481970046 0x8e00189cb013e) (w 0x2c6400782890ac1 0x138c234827b04c6 0x4e438083bb091a 0x8c4f9817705aa))) (q (q (w 0xcd433c80df0382 0xc04f835711b6 0x4e42fa400f8002 0x1d2406482f506c2) (w 0xb540274023819a 0x8fc01180d3069e 0x3343a480c91396 0xc00781130002)) (q (w 0x10c0eb81bc801f 0x112c0ca80ad0296 0x7c428283d90042 0x3e000800f0006) (w 0x8e0378b2504f1 0xde391813d0dfd 0x8c054806f00c2 0x236c050800303da))))) (q (q (q (q (w 0x8fc4e5800f06ae 0x28406f84828007 0x13e11f835711b6 0x66204fcb9f0ba5) (w 0x7e44fa8253173e 0x2b40578067035a 0x13c1ec844b032a 0x236c050823f0006)) (q (w 0x4007835712e2 0x3e21681be8007 0x13344a481350e59 0x10c41de866d07d2) (w 0x8fc08b80af0152 0x13e06b80df019a 0x13c069cad104f1 0x87c1ab88db12e2))) (q (q (w 0x13e0018033047e 0x13c10281ab07a9 0x4001821f047e 0x35e1e7838a809f) (w 0x212206dc97d0165 0x20bc4a482130916 0x2e840a4899102f2 0xfcc11f80c901be)) (q (w 0xd5c46d81b5022e 0x284000835d0106 0x2d8a027c033009e 0x87c0bd891b055a) (w 0xd5c46d8003047e 0x34a075c02b0bc6 0x2069c35711b6 0x7b44c840eb81d6)))) (q (q (q (w 0x464050802304f2 0x272c06f835711b6 0x1c1404f4023847e 0x9ec12982e3045e) (w 0x18424981f913ea 0x52c0d981ad055a 0xd5c0ca844b11b6 0x8c00180a1047e)) (q (w 0x8c1ec804f01d6 0xe00080eb009e 0x1244284824101ed 0x118c1f083470aee) (w 0x127c3e4846908c2 0x19e43e587c7031e 0x20c1ab8971066a 0x2ac63687d506ba))) (q (q (w 0x8e00187d10fa6 0x2b0c2468327096d 0x1c406280e30302 0x2144df824102de) (w 0x1dec3e68441000a 0xd5c31c83350cf2 0x2ac636804703e2 0x13e1c687d10fa6)) (q (w 0x1b7c246842d03fd 0x1f2405380710586 0x2ac011838d009e 0x1f3463680470232) (w 0x1f4c3e587d10ef6 0xc3ea83350cf2 0x8e00080c903e2 0x11e3e983070fa1)))))) (q (q (q (q (q (w 0x92c05980b9184d 0x26fc2a881ab007a 0x5bc0ba82070412 0x1f443bd87cd008e) (w 0x1f541ab86390fa6 0x8c1ec80ad015e 0xc4a011c0010006 0xf605780ad048e)) (q (w 0x1ac12082370161 0x11e1ab88db04f2 0xd5c31c83070fa5 0x28400087d102f2) (w 0x8e00187d50046 0x1842788b9d0df5 0x13e08b83b117c6 0x5bc0d580db1585))) (q (q (w 0x28410f8207040a 0x1f4c3e88001009e 0x8c00183570c72 0x102400782688047) (w 0x7b41e187c907ea 0x19c5f183c90926 0x7c403086fb0232 0x1dec3e687c5022e)) (q (w 0x1f544e580230f96 0xf4498404f8006 0x27e1ab8639001e 0x16406dc13d0df5) (w 0x1f443bd838d013e 0x2a438e87d50f96 0xc8c17b409f8006 0x36e03180da81bf)))) (q (q (q (w 0x2a438e809f0f8e 0x1aac070409f8006 0x87437d40e1866a 0x9a42498059040e) (w 0x22241ff857b01c2 0x1dec3e68439001e 0x428287cb0fa2 0x28419a86c50faa)) (q (w 0x9bc0b78023009e 0x1c72027c003013e 0x10bc36f8429026a 0x5f40fb8071018a) (w 0x1f2c3e8877b0f9a 0x1660f886790006 0xd9c2f081350ab5 0x8c06487c50b0e))) (q (q (w 0x1c6027800307b2 0x9dc03882850e39 0x236c19a87d500b2 0x156c1c6804106ae) (w 0x1f2405383670bc2 0x3243e280230b0e 0x166027800307b2 0x2840bc845d088d)) (q (w 0x1f1408b858700b2 0x236c00080230fa2 0x13c1ec80c906ae 0x31406f40598006) (w 0x1bec10e80d30482 0x2f8c031806d0142 0xf6402080590f8e 0x1dec3e68117009e))))) (q (q (q (q (w 0x8c28287cb0fa2 0xc19a86790002 0x29ac1b080fe8083 0x7241d3886f08d2) (w 0x87c09a82050716 0x8c02087cb022e 0x13e00180a90e3a 0x10244848067127d)) (q (w 0x78c08c87c90fb2 0xe3402780a103da 0x8c28287cb0ef6 0xd9c33980411396) (w 0x13e00180ad015e 0x1f1c05480db0e39 0x234a027c003009e 0x1f242ad83a70a52))) (q (q (w 0x1f2c3e285870716 0xf6406483670bc2 0x5bc13b827b1236 0x236c011821f040e) (w 0x104027800306ae 0x18c22486fa8047 0x5bc13b80230f8e 0x236c020821f040e)) (q (w 0x8e001804f06ae 0x2e741e784f116c9 0x5e45f180610df6 0xd5c31c80230142) (w 0x10400187d1022e 0x156a011c2f90007 0xf6406485870276 0x17843e280030046)))) (q (q (q (w 0x50c37d404186ce 0x104027c7c700c6 0x278c4c640418006 0x1661b08513056a) (w 0xc08b81230816 0x11b400140719396 0x1c404fc02307b2 0x87409d8bc480e3)) (q (w 0xf64066823f01a6 0xc0c580a1014f 0x1c401180cd8002 0x2dd402740418082) (w 0x332038c0410006 0x1045ba807105f2 0x246c05040418006 0xc1e5805480e3))) (q (q (w 0x106020809e819b 0x26da069c13b0005 0xc340ac83a50a42 0x1304636818118d6) (w 0x50c37d805d0172 0x26fc0b78277049a 0x2141ec80870196 0xac31a80050046)) (q (w 0xd7404183570c72 0x1f443bd87cd0006 0x1cfc02780410fa6 0x13e00187d501a6) (w 0x8c042823f0001 0x10602780050082 0xc01180a70001 0x9a020c041009e))))))) (q (q (q (q (q (q (w 0xc06981430046 0x9e02080238142 0x8e01380cd0045 0xf6451d806317f9) (w 0x8c0a182f9022e 0xe04f80d30006 0x652011c2f907b1 0x9e1b0875f01ca)) (q (w 0x26d41068973160d 0x133404c40418eea 0x2662027c76d0516 0xa2c2668179017e) (w 0x20c1ab86390eda 0x6d43ac876906ba 0x21603b8c6e80bb 0x150430989831091))) (q (q (w 0x260c3ba408782f2 0x2663b286f30ee2 0x1d7c19a86c50081 0x30241eb40418006) (w 0x117c3f8886e813f 0x2e62138296814f 0xabc2bf85210bb1 0xdcc2b983fd12ae)) (q (w 0x127c279800f04ca 0x1dc411f8939093a 0x1d643af87630eda 0x1aac1b388d90ed2) (w 0xd5c4b88639066a 0x28aa05fc35d0106 0x172065c8070912 0x25c411f8183009e)))) (q (q (q (w 0x13e1ae808306ae 0xf42066c20b0375 0xec3b340d39812 0x324013403b8006) (w 0x9e1b0800308c6 0x272c39d40db8566 0x9e06d8361004e 0x4d416a81cd0e29)) (q (w 0xdbc09e8aa481b7 0x1cdc5a08471111e 0xd0a06dc00301b6 0x10241db804b07c6) (w 0x2d045118b5f032a 0x19cc3b48737167e 0x36c04c404b86ce 0xd9c46c804b0272))) (q (q (w 0x1d9c3af8505071a 0x9c00187650ee2 0x1c7460481e4804f 0x9b44e582148097) (w 0x6541a380e48133 0x299453380d51446 0x1f206ac3670ce6 0x354069407d878a)) (q (w 0x4ac1b388d900fa 0x105206ac125025a 0x35206dcc070db6 0x209206ac0270132) (w 0x1f2c4d889f5185e 0x6540d5802b0c6a 0x49404c84d10f96 0x188c01380d50f96))))) (q (q (q (q (w 0x24e42798028804f 0x1b7c1fe847b0eda 0x4d43798737091a 0x23643b4838d027a) (w 0x3c1ab863906ce 0x1db2014c0030ee2 0x1c5455282851112 0xa600187710052)) (q (w 0x2665a089e91445 0x9c00180290ecd 0x35623e84648053 0x1f5437d8c090dbd) (w 0x38646681d081bf 0x31ba071c5510409 0x28454e8bf30a9e 0x15e45fc80e101c6))) (q (q (w 0xac31284cd0ae6 0x20c1ab89710c72 0x38e11f800506ba 0x396434888d10d5) (w 0xa140708c2f13e9 0x38c2b987310af2 0x18d401980e5099a 0x141ab89710056)) (q (w 0xd9c46c80df047e 0xa4095812d004e 0x299c04c8a6481bf 0x2661b3867301a6) (w 0xd9c46c80df00fa 0xa4092812d0256 0x34e28e80d480fb 0x34c39a87db0e21)))) (q (q (q (w 0x12c11f84ab01ca 0x25c419a86d70112 0x9c019807d06ae 0xa4092812d0256) (w 0x6d4068840080fb 0x1d2405b80a110ae 0x1f441087cb0f16 0xcc014812d024a)) (q (w 0xe5c3b64027804e 0x117c3b187710ed2 0x104001859d0a0a 0xa601380030ece) (w 0x1d9c01480bf0065 0x21a2014c003004e 0x1414600886d0752 0x1aac1b388d90b3a))) (q (q (w 0x4ac2c2886b066a 0x1060138029025a 0x303c044814d180d 0x126c437807d9816) (w 0x1614092812b0082 0x1060138029025a 0x27d443381f70335 0xac31a87cb1362)) (q (w 0x4b42c280411052 0x21a2020c0270052 0x23845338311099a 0x2994600886d047e) (w 0xcc092812b013e 0x11a4435835712e2 0x4b42c2804110de 0x21ac03e80270052)))))) (q (q (q (q (q (w 0x1614092812b10de 0x1f60138029025a 0x10403e80b7073d 0x40138029025a) (w 0x21ac59e8c06804f 0x6ac04784f88053 0x8fc4e5851503c6 0xac2f180010a66)) (q (w 0x10601380030ebe 0x4e439b8363033d 0xcd436b8775045e 0x1c54552851e80fb) (w 0xe9c50a8762811f 0x2a942968151075e 0x1d7c020807d0de6 0x22da04fc003004e))) (q (q (w 0x87c1f780a1035a 0xa6c2b283ff0416 0xe9c19483b50a36 0x35423e82b7112a) (w 0x27c09a8737033e 0x1dd4282854b0eda 0xcd436b802b0c4a 0x1d7c020807d0de6)) (q (w 0x362020c003004e 0x272c0f184f9043e 0x27e013807d9412 0x11f41d38a1501b5) (w 0x8fc6038a65167a 0x21aa05bc02b0bc6 0xd9c46c81d903c2 0x10d205bc0b7017f)))) (q (q (q (w 0x236405b849b1596 0x4ac000804b06ce 0x27c0208125025a 0x2b0c2c789f48083) (w 0x15cc10f820702de 0x17449c823f0142 0xac31a876d0ebe 0x16741ab89710c72)) (q (w 0xcc025c0010006 0x2ca02ec0270082 0x87c10281ab02ca 0x24e411f80a10ae6) (w 0xac2f1876d009e 0x43ba835712e2 0x17401380330ebe 0x732027c0030082))) (q (q (w 0x302414282db05be 0x124202ec0270e3a 0x25c42bb83e11622 0x734396409f86ae) (w 0x324156809f099a 0x2840da83f30306 0x282400281d1132a 0x21461e40b7847e)) (q (w 0xe9c02a80a107e6 0x2640ec83bf16de 0x2364312805d016e 0x4ac01983670056) (w 0x9c0278125025a 0x74c0bf40558082 0x21ac0da8085116e 0x202ec02b0c4a))))) (q (q (q (q (w 0xf1c281405580aa 0x21610f81f30236 0x2fcc059820b12f9 0x225204cc1b518de) (w 0x2de3ec873f1812 0x46c23e8c6308c9 0x1741058c0714ca 0x1b5c015862518de)) (q (w 0x212202ec0b7066a 0x1743a78869112a 0x9c01980850142 0x13c092812d0256) (w 0xeba02ac04100aa 0x17637d87c71812 0x7a423d827f07d5 0x21a453283fd0362))) (q (q (w 0xab4322886b052a 0x159c48d851b074e 0x1f044fa819d1106 0x81c567816f030a) (w 0x28240928033043e 0x20c01585e30c6a 0xd9c46c843506ba 0x4b4013805d047e)) (q (w 0x154020804f0256 0x264084874e8107 0x20c05083f30306 0xac31281250066) (w 0x236421a83570c72 0x9c02e823f06ce 0x104027812b025a 0xebc3a2404180aa)))) (q (q (q (w 0x202ec6f11896 0x11f421a40418082 0x17624d805d180e 0x172041c9950141) (w 0x494020836711b2 0x154027812b025a 0xee03e803a8083 0x15ec4fa80ed0401)) (q (w 0x26c4027c001047e 0x20b441280030ece 0xcd4362802b0c6a 0xec3e5835712e2) (w 0xd92013c0270082 0x1cdc3b283491762 0x3fc4c987628077 0x121402c8b690992))) (q (q (w 0x139c2b580a10076 0x27d4133857902f2 0x25c421280a5096a 0x199433986350c72) (w 0xd5c444830f0d8a 0x8fc19a83670056 0x1db4279875f1396 0x1c5400082850ee2)) (q (w 0xee00181410276 0x8fc58c80a504cd 0x18e401586351272 0x1094000835712e2) (w 0x50438a82851112 0x1dc43b684f30076 0x9c09880030ebe 0x1b1419e831e8077)))))))) (q (q (q (q (q (q (w 0x4c40008003066a 0x64201dc03b004e 0x1dbc3b184f315ae 0x282020c7710eda) (w 0xcdc1d14055843a 0x131c1e040598796 0x16e43fb82ad0002 0x14cc24282d90b96)) (q (w 0x1f44e582ea80fb 0x4c4001875f00b2 0xc025876e80b3 0x4c4013803b00b2) (w 0xa14027403b804e 0x1b144b881410e2a 0xac19a83570c6a 0xc3af876d0eea))) (q (q (w 0x9c098803b004e 0x9e0e380a08007 0x73a01dc21b0141 0x714050404b83e2) (w 0x16610c80a0809f 0x271203ec1fd0141 0xcec050408583e2 0x2de0f8865e8133)) (q (w 0x282068c7ad0141 0x14f405040d3930a 0x3663dd80a081ab 0x28206dc8b50141) (w 0x2a3c05040df8aa2 0x38e55780a081c3 0x282072c5530141 0x2e1405040eb950e)))) (q (q (q (w 0x3de0f8823081db 0x28207fc1f10b99 0x2be405040098012 0x42e0f88bba8213) (w 0x282089caeb0141 0x85c05041178aea 0x46e12c80a08233 0x282091cb7d0141)) (q (w 0x844050412798ae 0x52e0f8837c8293 0x2820a8c55d0141 0xe2c050415985e6) (w 0x5de0f8848082cb 0x2820bdc5dd0141 0xbc050417d9196 0x5ce0b980a0805f))) (q (q (w 0x2720bfc97b0141 0x35c050409d83e2 0x35e0b7899a8143 0x60626c84d30ae5) (w 0x2112050c2210141 0x26c55d407580ea 0x181204dc48503aa 0x162c1d0830d12ca)) (q (w 0x21bc44d41838886 0xe9c509418992a2 0x63e29288908317 0xa0c8c28d0005) (w 0x9f44e9417f82fe 0x5fc003861708b6 0x272c0138519024e 0x116c13e41958006))))) (q (q (q (q (w 0xc11389d30122 0x17c00141978a32 0x1614271895880bf 0x15403e811702e6) (w 0x101c0608a8d1522 0x45e0018191058e 0x1fbc0b9c8e31509 0xb1c08b8a5b13a6)) (q (w 0x116c50741998006 0xc744b783a502da 0x2a1414980190b06 0x13c060829f01f6) (w 0x35c183419b8006 0x6760ca819881af 0x143423483471609 0x1334424851d070a))) (q (q (w 0x2c0c11984ab013e 0x25c41ba86b101de 0x27920d6c00306ae 0x224c26684911146) (w 0xbea0d8c1ab06ea 0x6c60d888490a3a 0x148c29281fb0ce9 0x2bfc1a88265046e)) (q (w 0x214c03a84ab0166 0x6b404481b1108a 0x1b1433c8033080e 0x25c41ba8893066a) (w 0x12420d8c1ab06ae 0x224c266844f072a 0x201a0d9c3750d62 0x6cc0a6c849029a)))) (q (q (q (w 0x2cf41c784908367 0x6cc405885300ea 0x101c0d680890367 0x6c60d881ab0066) (w 0x6d641283d30165 0x257415686f90111 0x212428e857b046a 0xa8a0dcc00301ae)) (q (w 0x12ac11980990236 0x224c19a86d70372 0xc1ab897106ea 0xc1c1c384be8237) (w 0x224c19a86ab09e6 0x63a0a6c14d06ea 0x8dc4ae818f884e 0x9d4253835104ca))) (q (q (w 0x214c03a84ab15fe 0x19e40a6880b108a 0xdd444983350dae 0x101a0a6c35712e2) (w 0x6740d880330236 0x27f41b5411b832a 0xc35d82ab01a6 0x6761818774832b)) (q (w 0xa0d8c1b5104d 0xb0400141b9848a 0x6f616480028377 0xa0dfc1c30005) (w 0x9c00141c18396 0x3ee07d8002804f 0xa077c0ef0005 0x3d400140f981f2)))))) (q (q (q (q (q (w 0x70e150800281eb 0xa073c0e70005 0xb1400140f181e2 0x71e1518002838b) (w 0xa0e4c2a70005 0xa9400141cb8552 0x7461558002839f 0xa060c0c10005)) (q (w 0xb1c001404f809e 0x75e14e800283ab 0xa0ecc29f0005 0x245c00141e18d96) (w 0x7964d3800283c7 0xa05bc0b70005 0x245400141e99422 0x7be4d9800283db))) (q (q (w 0xa0f8c7ef0005 0x185c00141f38b5e 0x34e069800283ef 0xa0fcc2270005) (w 0x64453141fd9522 0x36606c800283ff 0xa06dc0db0005 0x2a6c00140c38186)) (q (w 0x81652c80028403 0xa103cb010005 0x295c00140e581ca 0x83658b80028413) (w 0xa108cb1b0005 0x2f44001421393a6 0x3fe07f8002842f 0xa10cc5630005)))) (q (q (q (w 0x2504001407b80f6 0x87652e80028437 0xa10fc2cd0005 0x27fc001422192c2) (w 0x4260848002844f 0xa024c0490005 0x5b400142318b22 0x8e664c800282db)) (q (w 0xa11fc4970005 0x2bbc001424594be 0x93651f8002848f 0xa129c6990005) (w 0x244c001425794b6 0x49e093800284b3 0xa083c1070005 0x52c00141498292))) (q (q (w 0x7ae0f580028297 0x24a133c6bb0005 0x56400140938322 0x5de0bb800282b3) (w 0xa0bdc17b0005 0xbc001417d82fa 0xe17f8002805f 0x6a07ec19101f9)) (q (w 0x264004401b8322 0x30e13380c30133 0x3aa08dc11b0001 0x38c52a40d581aa) (w 0x23d40ea80e501c7 0x9c08d81cf02fa 0x3ae089855681cb 0x98a0c8c8f51345))))) (q (q (q (w 0x1c40708341080a 0x64135831b11ea 0x46c0ec804f01f6 0x6408d817d01d6) (w 0x642038c04f01f6 0x46c0be80710226 0x9c02780fb0032 0xe640b2407181ca)) (q (w 0xdac08c82e70846 0x2540dc820903de 0x13c08d817b1266 0x9c03881d70386) (w 0x396076824881c3 0x1c408d80e1000e 0x1c4041811a80e3 0x75c0dc829280e3))) (w 0x3b602f819881c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,1139543212648317067),(2,14698537099),(4,98967590600750),(7,7584096329),(9,98967590600851),(11,107212048482320),(12,94018043199622),(13,247617327665761351425360887833),(14,113259898847289),(15,76171182131329593450250374),(17,15099748378),(19,15771983918),(20,1134990675491291165),(21,432),(22,7600774710982698123311),(23,1302574),(25,15705309290),(26,936841640957542535),(27,113254932348944),(28,128103306305670),(29,132503030800430),(30,23576710133406150403743754),(31,131956496031856),(32,9298240005716869103646),(35,2332742053813228848118197135859734),(36,15771967534),(37,1053936882281431087),(38,71636529590043332133920904),(39,11476754478),(42,11879456814),(43,130302598029450),(44,11879653422),(45,50032745373715),(46,871585958248612607484216082529),(47,15771844654),(50,13825876015),(56,1008926726074646574),(58,1080992561147805795),(61,12617982122),(62,97318256042030),(63,247603725516224686323537100806),(64,20605366676720917908702815054700265506),(65,16174628910),(66,517521504531244650350431494191),(67,871585958838629162226337308711),(68,1135039057962623004),(69,130307833077937),(70,11812519982),(71,5829855743162773676062),(73,1193230081073897613502191620003064067022536714),(76,98967590617134),(77,9335137997465191145678),(78,770195809891303471),(79,66194370739048437453832234),(80,132505043869742),(81,15100739608),(83,623994323614131779300588527646),(85,63229100089351),(88,264949393471234821048244518918),(89,517973337956999210),(90,9298240006267967348906),(91,128657021624367),(92,63145469517484062153582066820149117017),(94,8302021240249109831878),(95,76170997614356407949992024),(96,11611234350),(97,11409768494),(98,1841990940500246534),(99,123707474739368),(101,111834936401171100612542514),(102,927838839681441834),(104,11409604654),(105,10335903790),(106,98967389003822),(107,108205133266470459119820846),(108,8670987648019867975726),(109,15771942958),(110,770195809891303502),(111,12081045550),(112,76473413581721406524448915),(113,76171219020304247382417454),(114,132503164829742),(115,10671595675),(116,132503232192683),(117,8892141386030407278638),(118,76473413536693655648288814),(119,14698127515),(120,10671579283),(121,307039356319764441765379637276),(122,10671579275),(123,1080963428250681391),(124,14698143899),(125,14698111123),(126,7342497225312352008637223834566662),(127,1053940179675463727),(128,981871590655615111),(129,8634004031248475471914),(131,16913358894),(132,129758144512046),(133,1053939631060500527),(134,1666400589322010674),(135,284756435760206032662715162653),(136,1139543212648005808),(138,123705258926103),(139,626470204061664436326145179694),(140,1085466478256726062),(142,157232243359766),(143,8043298389475321307178),(145,1053962173465051182),(147,1135039063265132590),(148,9335137998562622144688),(151,309519165997517732022256468002),(153,156547669236556464984392350905939741892637),(163,454633859523945114543345161980447652306971),(164,16979959854),(165,1139543212580814895),(166,41875550224947930735050749643204182045),(168,1085497817961938990),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,15772180526),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(180,106394770294026689950908432),(181,37783101309056312618123281),(182,131957302051020),(184,563013182588461147),(185,76473413581726354796544146),(187,1139539360531972143),(189,873792345753042990),(190,16174653486),(191,15771680814),(192,203417369485362),(193,7261726632733512506316502441189414),(194,11275657350),(196,9298167939323382071356),(197,113804889907271),(198,4237642504136466491770432380115204790121078818),(199,326691843703434843115249789405617702993960),(200,9298244509314214854702),(201,132506990485703),(202,8634062628075571724334),(203,1139539913509396650),(204,76473413581746147012362286),(205,626470204061641925474833883182),(206,623969536612966538943433883678),(207,9298167906338033238046),(208,1085496717980836020),(212,1013430327245922507),(214,623994323983071137433486450730),(216,76171182126842484416577578),(217,5111761502068838953353621488877597),(218,623994323983093632341342158890),(220,12148170899),(221,1548469),(222,16980091061),(223,15772000427),(224,15771984011),(225,12013887643),(226,1548445),(227,12617924778),(228,12617859226),(229,103366039781530),(230,139100838174745),(231,12617924762),(232,11946770586),(233,83572547854352),(234,2072765),(235,12685041835),(236,12684976283),(238,9298239996914131845217),(240,139100637462681),(241,87421577379930),(242,12416622746),(244,12349472941),(245,1843224),(246,14698143894),(247,120960977617043),(248,12617859219),(249,9298240006267967193242),(251,11409768594),(252,16979935386),(253,13873563895874768879689),(254,16980050096),(255,1008893738108371040),(256,120960977617053),(257,5755947164180304060476),(258,12416622762),(259,8043694750227223527580),(260,120410080772243),(262,123157987180574),(264,139100369076378),(265,16980000938),(266,9298240006267967594703),(267,1139533863711998048),(268,8043591158639566766236),(269,12617941162),(270,139104060088490),(271,139099630723229),(272,11409793178),(273,1657386792527724592),(274,1657386792527921232),(275,11946664090),(278,132506990485680),(280,129203287834763),(282,563013182924087356),(284,14765744275),(285,896306371617738378730550288463),(286,1008893188150919194),(287,120410617757855),(289,247603725626923168463912689682),(290,139103993348269),(291,103364764582035),(292,12081062034),(294,132506923581613),(295,1711436585663037532),(296,247603725516224686324409622538),(297,1139522318303051934),(298,1657386792527921200),(299,16979959978),(300,16980000922),(302,1824012830304206920),(303,1711436585663037500),(306,196819494387753),(307,12148097178),(310,139103993290959),(318,139102986330258),(320,132505043869831),(329,9335133493863080427692),(349,117270416639030957860732957),(350,1630431714076123171),(357,70727547518295753483665455),(360,170434436202534),(361,13872514556612506869816),(366,12987516721079675224094),(368,6510313497),(370,76171182054740908705538136),(372,1053962173465280683),(373,9335137998015014060238),(380,15099748375),(382,4126059831139285923338622190640939315199574050),(384,1135030261601239129),(385,4612203994514123972650),(387,13208386732862775025702),(389,116561924391106),(391,3758506006),(393,1468216364308684806),(394,10201333784),(396,1657386792058101839),(405,70730425570698803507068954),(406,132502560841774),(407,12617973809),(408,70730204155676696490369066),(409,986402131405193370),(410,413),(412,7785349176),(421,14020088509202183315548),(425,1053958324973297819),(427,420),(428,12685041810),(429,9335043409777113260203),(435,428),(436,995415378242396298),(437,8634062630277010899082),(438,1053962173263995018),(439,6510313560),(442,424),(449,111611974221965),(450,68727195140188),(452,196820165517347),(461,911200040096166688525549699102),(469,37783212012043701418991707),(476,11437665952010669834256),(483,1135039612953682121),(492,2080587798),(493,76472860098352546236137666),(495,8855446075510261104784),(498,517972787932479526),(512,26391433527334),(513,1135039612953829583),(514,995414278193504406),(515,128657893621806),(516,53332421484570),(519,111230030823565154772009007),(521,10671571079),(522,1008926173499719770),(525,68725987041368),(538,12987435652987310841948),(539,119310703411353),(542,3481903),(543,1711498163213279348),(546,1135036313412165786),(550,1612416773058781282),(552,1558296054712582170),(553,960673812940915499691307376719),(554,1558295504352788506),(555,106394770266998495654314081),(556,810742502202261534),(570,1396146673360822297),(579,1139534415615557826),(582,1585329197751697425),(584,58830449360938),(585,1751918948825358346),(586,139104395993293),(590,62128917250127),(591,1585329197751697487),(592,1135028616763613340),(594,8892389116998886039746),(597,13651725653608265285682),(599,1080977170467922012),(601,8302030249097497796802),(604,7785349145),(605,1008893188150919218),(610,113648324914420262663290910),(615,194620672491619),(622,14020507366508322455612),(624,123709622419650),(628,911200039874400410935493402672),(630,7261850416460390540085381659222058),(639,563013732344275036),(645,941321049181347888),(651,1139539912234213546),(660,68725987041360),(666,1085491219483205826),(671,8892344074404938547394),(675,1135037413930541228),(676,9298240006267967209642),(682,65893098771575330949005467),(683,98967590625448),(684,1013431426891710658),(692,72846082621489861283414185),(695,7343088965789655503642497999257626),(706,1080987069696835665),(707,1058466322848432282),(709,1085484072321990850),(710,8302025743848804311234),(713,8892344074404334502082),(744,792713258406576209),(752,3514655),(765,3383583),(772,3187043),(786,3547439),(794,3547447),(796,3449191),(818,3514703),(825,3514715),(827,1080944184179867760),(856,3481963),(859,1085497267669557417),(860,9335151511563212128460),(868,86871619608606),(872,8634058098081557733406),(874,9298244509316631068872),(876,68727195009084),(973,1085496717980852429),(977,856725236946700783730016108570),(979,1135006073687965820),(988,1053962173465280650),(1022,1134987379708313724),(1023,63779258556504),(1069,14020088509750865256508),(1070,13893189713),(1075,123152886472800),(1076,123155503693913),(1077,6510280784),(1078,1080987066072694873),(1079,6510313552),(1091,138554571948088),(1093,129207784259693),(1097,3481959),(1099,86871083106351),(1101,9298167939323382202428),(1106,13893189767),(1107,13356005721448725102666),(1109,13893214406),(1111,1711436585595797564),(1115,1360143715536330794),(1116,1139543212648317098),(1124,11812552750),(1128,1139543212648317130),(1131,9298244509318241820880),(1132,3514721),(1133,3449143),(1135,1715922041670549530),(1139,981864992377716826),(1140,1008886590141939808),(1144,96768432398353),(1146,16174686254),(1148,14765744323),(1151,129207784136843),(1152,9298244509318241714383),(1156,12765709902292852490266),(1157,3416445),(1170,13960339657),(1174,113262785183791),(1176,1612350795918393382),(1177,873796744135131270),(1178,927821796849270862),(1180,8633787858466026315806),(1182,9731620888),(1187,132506990280872),(1192,1135030266030686301),(1193,1058470171944542378),(1208,3449203),(1216,13960339591),(1219,132506252337354),(1220,10671571097),(1224,119852807610407),(1228,1612345298024710191),(1229,11409866798),(1239,10671571091),(1240,123155973406777),(1242,1134993975368638494),(1246,170426852646934),(1252,10671570967),(1253,227),(1256,1288079523287638041),(1260,1085497266461343889),(1263,12616933425),(1265,130307229155533),(1267,30226244894692669781499910),(1270,1585335794821455960),(1277,12987070839973862924367),(1278,14161445043),(1284,16980517037),(1290,129207314809039),(1296,1008919575893114927),(1300,123151745146919),(1305,86871082917935),(1306,113260302041135),(1308,1008919576832639023),(1313,103365905555609),(1321,139104060145844),(1330,702645111263797276),(1331,981868288160776281),(1336,12416508038),(1340,1135026963334570077),(1343,138548129734672),(1346,9335151511563211866284),(1349,1013431425616298014),(1360,139100838273117),(1363,9298212975317508284491),(1365,1085466478122352670),(1366,1085491219281461295),(1369,1053962173465305226),(1371,9298167934925336166493),(1375,128657693171867),(1386,86867861291024),(1388,138546787524713),(1395,117111814414470),(1396,8892389113699948421297),(1398,8892272009660182266008),(1402,1135006073687965813),(1407,138554572185712),(1415,8855148803289835233310),(1417,114363102224523),(1418,1085495068646301872),(1429,13893189783),(1436,67707889381477186628796509),(1438,68725986951197),(1440,53332421509149),(1444,98967590600806),(1447,981871589849776175),(1450,1085495067438088337),(1467,1067482318263410859),(1477,130304208887976),(1482,1693417239149862968),(1486,132506722099345),(1500,1134993977180651567),(1516,9298140877039728304144),(1518,711621522984656926),(1520,927827294809350172),(1529,13208386729564038815791),(1532,1139544862251368629),(1533,1134993977180651599),(1535,1080950781652107311),(1541,9298086840441269624910),(1544,9298240005716868702286),(1549,936857584748593199),(1550,76171181775491893016797263),(1552,1053962173464789127),(1567,1080943082251624495),(1568,1053929183887835215),(1570,132505111429229),(1572,76170370064718250629636177),(1581,76171182131347190535807123),(1587,109412029908202684592807978),(1593,1932094823784333338),(1611,9298244509316631093448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20fc21684270265 0x22bc1b787a5103e 0x8340e28a790112 0x44e19a86d7055a) (w 0x46e43483030601 0x21ac1b781391891 0x1c42099c1350236 0xd2c246811b027a)) (q (w 0x19e40998a7906de 0xcc0d883350dae 0x73c11984ab0356 0x272c093835712e2) (w 0x6c403880330226 0x44e4e581270356 0x4ce5ec834b0e21 0x155a089c0ed0225))) (q (q (w 0x21b20b2c2870512 0x9ec44381650236 0x5ac424411b8356 0x5962748133102e) (w 0x5d40fd83b5031d 0x2cc1f282e50a52 0x2bfc386807510a6 0xc340b288451036)) (q (w 0x1642ab87b90496 0x46c171820b00aa 0x1b5c36286ab0066 0x3041ba8893066a) (w 0x49c0d581b1009e 0x14740b8411b9396 0x21220b2c8171092 0xdec28e80f318ce)))) (q (q (q (w 0x127c007811f084e 0x12ac0c080cb093a 0xdd435883350cf2 0x115a079c35712e2) (w 0x47e04481350272 0x72a06bc0d702c9 0x214c42d8233055a 0x35c40d8aff0956)) (q (w 0x272c0938033080e 0xdd444983350dae 0x3b4089835712e2 0x200a076c00100e2) (w 0x9c0cc41138632 0x3b40ec80710236 0x94c10d411b8002 0x272c093851903aa))) (q (q (w 0x2bc1fb89e6826b 0x15c413884ef0836 0x214c1ec840903f6 0x206c57f84ab00ea) (w 0x35c41b88450ee2 0xe3406480330332 0xdd444983350d8a 0x46c09a835712e2)) (q (w 0x2be000807101da 0x9c42b783071035 0x6cc60880f303ba 0xcc053833107b2) (w 0x19cc07680c9022e 0xdd4358889306ce 0x9c0d580af00e2 0x206c633880a814f))))) (q (q (q (q (w 0x23fc06c40d7908a 0x19e40a6811e81e7 0x29c0198199066a 0x3b405789cb01e6) (w 0x5cc0e340a780e2 0x29c00040af83e2 0x101413e81c6814f 0x10dc003831d042e)) (q (w 0x9c28b817f0092 0x8f41ec80a5080e 0x49a024c7670192 0x3b402484071396) (w 0x5bc06d4049814e 0x132c1ba889309d6 0x219c412840701e6 0x3b405380491052))) (q (q (w 0x34c06c404980e2 0xaf40a340a781e6 0x19e41d6849d093e 0x1ac41b38665066a) (w 0xcd4355811306ea 0x16e02d80fc81b3 0x26206dcc110205 0x41c0138533043a)) (q (w 0x29a076c04902fa 0x6c39640a79396 0x1db43ca882f102e 0x6ac0a280b3020a) (w 0x232413d81e10a36 0x401981fd0252 0x1c447a840703aa 0x6e02480ed02fa)))) (q (q (q (w 0x6a04cc1bd0131 0x64200dc0490142 0x5f4050c8f501c6 0x3b400d80e38092) (w 0x146c0d583308037 0x75401981291192 0x3b400d80710092 0x38c000804911ea)) (q (w 0x133402d401b81da 0x1ac4424884f154e 0xe8a024c06906ea 0xe9c2668901089a) (w 0x6e017801a80b7 0x8e425989250ab1 0xbe068817b0036 0xe8c05e84b308c1))) (q (q (w 0xbc19981a9063a 0xfc41b5402f8036 0x652038c02702f6 0xbc069807100be) (w 0x12141ad846280e3 0x2606a800881c7 0x8cc03181d3061d 0x6ec0a081cf022a)) (q (w 0x1040a1800901ab 0x3040d580db0036 0xdac00d83ed01c6 0xbc06981f7004e) (w 0xc2076c071000e 0x235c116834500fa 0x14d429f85590a8e 0x107c20b841d01da)))))) (q (q (q (q (q (w 0xdac1f680e30182 0x1c0fb80d3004e 0x400d802f00e2 0x10440eb8096805f) (w 0xc140b686b90b72 0x107421084190b1a 0x13c55982e9090e 0xc6017801b00be)) (q (w 0x164c1d18317090d 0xba2038c3cb092a 0xc40bd807d863a 0x6c017805f00e2) (w 0x25e07082588063 0x4642118ae70ad1 0x6e404a89330aae 0x25c24a84e104b2))) (q (q (w 0x30400d805f02f6 0xd640b94095809e 0x844075409784b2 0x1c04b80e50182) (w 0x30402f8031012a 0xc617c89bc800f 0x5bc01889310ed9 0x164174808d061a)) (q (w 0x1db40ce876e8063 0x50401880a2812b 0x18d406081bb0aae 0x73c1ba88930056) (w 0x29c4046403180be 0xc0c40c408d85c6 0x23204bc817103e 0x6e40eb855700b2)))) (q (q (q (w 0x3040bd803f0062 0x17c03e802f0036 0x6c02f8403005e 0x27440444031800e) (w 0x2340a081c50146 0x25c04a83670bc2 0x6ac003817b007e 0x166017801b00be)) (q (w 0x16406f805501a9 0xfc04a803101b6 0x17c0d5800702f6 0x8ec38440598036) (w 0x1b462080630092 0x162024c3750d62 0x17c00380c10142 0x6ec0f282e280b3))) (q (q (w 0x25c40d40098012 0x92412d82e280db 0x304004407d86b2 0x310402480d68013) (w 0xdd4358800900aa 0x1040d5806d01b6 0x319c3b2400980be 0x1263b6876f0ec6)) (q (w 0xc402c80a10011 0xbc02f80c1000e 0x66a003c0010186 0x2f42114009804e) (w 0x29408a843b063a 0x2543b8402f87b2 0x5ec004802f0063 0x1c064801b01f6))))) (q (q (q (q (w 0xf6a004c0270356 0x9c3dc8ab30832 0x2a141498583009e 0x1c0ec80c10036) (w 0x6a004c009004e 0xc4027c0c90046 0x9c0d580070012 0x2403884028013)) (q (w 0x28a004c0270036 0x278c212843b0972 0x2a142dc857902da 0xc0c3844059890a) (w 0x4fc5fd870d0e16 0xc41ec8063022a 0x28202cc05901b6 0x32400d80590136))) (q (q (w 0x1c0ec80c10356 0x12202cc0270012 0xdd435880590046 0x6c0d580270012) (w 0x65a004c0070192 0x129426440239396 0x8c09381510abe 0x146408488c908b6)) (q (w 0x71a011c9cb0036 0x524242827d0132 0x1c00480fb0036 0xbe01780d0804f) (w 0x1db43b884f30735 0x100c19a86ab005e 0x32400d88c90416 0x9c00380090046)))) (q (q (q (w 0x1040278006805f 0x8c01780270083 0x2404180070012 0xf2c4c080d08047) (w 0x24091801b026a 0x75405740278046 0x9c05380090292 0x9c05380410046)) (q (w 0x4dc080402f8046 0x232401d8115030a 0x32400d83d91336 0x76c02180928077) (w 0x14241bd83e307ce 0x1243d1893908aa 0x1dbc3b187650da2 0xbc01d87690eda))) (q (q (w 0xd9c1ba86730d62 0x240118027014e 0x1e00080070192 0x1e00381310035) (w 0x299a004c02107b1 0x21bc4358a6508e2 0x4e425d885d0037 0x30fa010c3df027a)) (q (w 0xe9c111822509e6 0x8401f81430742 0x75410483350d56 0x68c2e84021800e) (w 0x12ec02b81fd0036 0x50c09e81390452 0x14e41048021146a 0x2e2c0f3804b0a22))))))) (q (q (q (q (q (q (w 0x7540038a530a36 0x9641198249001a 0x103c06789088037 0xd1c1c180351772) (w 0x254443783a70742 0xab4044820d1136 0xcd435583670ce6 0x8e1e689808043)) (q (w 0x9e4578473169d 0x84011802f9772 0x22415683350dae 0x89c00f81cf0aae) (w 0x272c0e081bf042a 0x7e124801b000e 0x141d383cd0311 0xab40e280ff1626))) (q (q (w 0x140174021839e 0xab40e280ff0112 0x8e01083350dae 0xcc030813317fd) (w 0xcd436b80310362 0x7c01181ce805f 0x7e00d80070492 0x4f44a888af0601)) (q (w 0xcd436b889b017e 0x316c0a181c5055a 0x1c5c08740239396 0x254417082dd082a) (w 0x236425d81390112 0x8cc0c0813d06ce 0x50c1ab8971039e 0x8e4e58c5b0046)))) (q (q (q (w 0x7145dc80270111 0xd615683350dae 0xee4c880871451 0xec20089df04e5) (w 0xd5c46d836711b2 0x632020c1cf0466 0x10ac2198043825e 0x133c3ff8b9509e6)) (q (w 0x15cc0a782bb0c12 0x2ee4013857b0572 0xfc09d81eb0112 0x73c11981810082) (w 0x1b5c4b88023006a 0xcd41ab86ab0d8a 0x6fc62d8013030e 0x4e0d589cb0a0a))) (q (q (w 0x2adc266834b1091 0xcd436b81ad013e 0xcc1ab89710956 0x43c1a587a48047) (w 0xcc011806d12a2 0x60419a86d70362 0x2241ab89710956 0x8cc4fe81390286)) (q (w 0x8a010c1ab0042 0xbc07f80b70466 0x31c0f44023801a 0x12c0b080210046) (w 0x3400980310216 0x6c0d58007003e 0xa460e8c0a8027 0x22409e8a39095e))))) (q (q (q (q (w 0x28d200fc0070286 0x7c51a40218272 0x1c00d80130042 0x7e44e581f28027) (w 0x80c40c401b8026 0x2b645f9401f846a 0x7ba010c849109e 0x8400f86d908d2)) (q (w 0xab405b82330956 0x88410d81f703a2 0xdd4449801303f2 0x1c00d835712e2) (w 0x294c0f382928027 0x444006804a8037 0x75450480e90492 0x4c00381f904b2))) (q (q (w 0x4e401c804c801b 0xf3c4ec8b9d0502 0x7e4078711027a 0x276410c81a70099) (w 0x8e09c8b55079e 0x1c0c0a082f90771 0x161c01187010756 0xd5c46d85050a96)) (q (w 0x1c8c00e8474804f 0x760378a35027a 0x8c3828a7f004d 0x82c00f801d0b0e) (w 0x10f445b806f00c2 0x5e41ab88db06ea 0x137400f4027800e 0x864156801f8456)))) (q (q (q (w 0x18400e83610a36 0x145411081c900de 0x5e401381ab0a32 0xcd436b824d000e) (w 0x8a013c35711b6 0x18440387090b0e 0x2d24115800700de 0x145421f81c88047)) (q (w 0x93401380228053 0x8e009800d1396 0x1d9c35b8511130d 0x152c22287650756) (w 0x9e3ba87690a0a 0x1cc09e808f15a9 0x1b5c0148027146a 0x26d43ba8459066a))) (q (q (w 0x93400680070046 0x9ca011c0131396 0x11a013c23704fe 0x2040db81af04a2) (w 0x213c26683e504ca 0xdd444987a5107e 0xd5c46d8179004e 0x1411980fe8053)) (q (w 0xf3c26681690ae6 0xc1436a8033074e 0x23640c183c70806 0x25c41ba889306ce) (w 0x90a017c00706ae 0x2cc20081df0f06 0x133412082650162 0xbc40480cb1006)))))) (q (q (q (q (q (w 0x15ec035806f00c2 0xdd444980270052 0x5e41ab897111b6 0xf3c64b4029800e) (w 0x1844038709078e 0xa6003802900de 0x2ac292804500fd 0x2c2017c0b30922)) (q (w 0x9c120802f004a 0x5e413289990ae6 0x26d43b787751272 0xa43ac87690eda) (w 0x25c446d83751126 0x4c011800706ae 0x2c54106400d801a 0xba009caab05c6))) (q (q (w 0x260403240238162 0x960fe80f700f2 0xdd421e832f116d 0xfe41bb825c804f) (w 0x9541c2868709f6 0x83c29584cf0446 0x15ec08682fd0ae6 0x60446d83350d56)) (q (w 0x2114424835712e2 0x6ec12580270f2a 0x8cc0dc8155004a 0x7940e781ab0382) (w 0x1c00681bb04ce 0x6ac13340258a0a 0x5dc1308bf88053 0x50c019402f82ce)))) (q (q (q (w 0xca01ac3030e16 0x8cc13c82f9060e 0x18401a81ab0396 0x236c1ba88930042) (w 0x5e401781bb06ae 0x90403580228043 0x1d442584ab04ca 0x843ce883710a6)) (q (w 0x25c41ba88930496 0x6c2010c02f06ae 0x118c03681710286 0x1842868709068e) (w 0x11a428e83750d62 0x211442488430696 0x8401483350dae 0xc9c01e4021805e))) (q (q (w 0x1dbc0bc83068047 0x224c010876d0ee2 0x34003802506ea 0x960bc84008043) (w 0x1f4105822f112e 0x7240e781ab0372 0x8400680070376 0x27641e78b76801b)) (q (w 0xa60c9858a8043 0x2854171828715d9 0xd60dd80ef15d2 0x242c23780b913d9) (w 0xe62fd86790bfa 0x11a42508c45049d 0x20942c9813b0796 0x14142fe890b0072))))) (q (q (q (q (w 0x205c424882f0a96 0xfe49e87088073 0x474020c0610152 0xd401cc0070072) (w 0x1bc403879b0af6 0x272c003876d1092 0x306a01ac00d0192 0x194117855f063a)) (q (w 0x8140f8815505c6 0x940d58515038e 0x6ec4e5800d11fe 0x843774045800e) (w 0x1bc03080a90e46 0x109455684c88043 0xe1419c876708d2 0x843ba89b5011e))) (q (q (w 0x1ec143851b04ee 0x82c171894704f6 0x5e41ab88db008a 0x6ec0b18007006a) (w 0x3bc5768a14806b 0x32417180390512 0x237a01cc76d0456 0xd1c40b84dd08e6)) (q (w 0x14644a9874f0a36 0xab40ec81c50a2a 0x1bc403857b0072 0x1c3b68b491092) (w 0x684126800d0192 0x8201cc9cb006a 0x86c07485571486 0x146c00f85548043)))) (q (q (q (w 0x7640e2851512a6 0x5e400e8021055a 0x1b5c4e58035049a 0x1bc1ab88db066a) (w 0x1c01c806107b2 0x1d9a00ec00d0192 0xa240d2808f162a 0xf2c54584c8803f)) (q (w 0x4c106850109c2 0x4e555801f05c6 0xb8c144808f17b9 0x764445825e803f) (w 0x1d8c4da801f055a 0x116455587750026 0x1c19a86d7003a 0xd40d0824d001a))) (q (q (w 0xb4c39a40139396 0x7613d82870e62 0x59c2a481ab004d 0x2a401f801d0376) (w 0x18419a86c51396 0x34064801307b2 0x109c021401d800e 0xc9438a81410ece)) (q (w 0x24c414187ff050a 0x5e44da84c509e6 0x1da43b687750ee2 0x1b5c449801d0eb2) (w 0xcd41ba86ab0d8a 0x7612580070026 0x9ec14482d30e61 0x82c17182890e6a)))))))) (q (q (q (q (q (q (w 0x6ac0df8557004a 0x7e19a86c50436 0x272c00f81d90169 0xf6400e80a9007e) (w 0x34064801300c2 0x2d410d401f800e 0x4f436484c48043 0x1db40d58025161e)) (q (w 0x8419a86c50ee2 0x1c009801d003e 0xa418540139396 0x116c1bf8369081a) (w 0x23440ec85b90b6a 0x272c45c85330006 0xc4c00787028007 0x2ffc37789310282))) (q (q (w 0x3e1ba8893000e 0x75428c8139040d 0x1c4c394810e803b 0x78409c83150e4a) (w 0x6ac012820b03fa 0x31432d800f003a 0x5e403380ad0012 0x272c122826d007e)) (q (w 0xc1ec80a900c2 0x4c00680c900de 0xe243ce4009800e 0xdd4449803f0012) (w 0xc1ec80610152 0x4c00680c9000e 0x254c452809c8013 0x3e47f80fb06c2)))) (q (q (q (w 0x2a40308009006d 0x324003806f07b2 0x2a842284009801a 0x1d941d38347044a) (w 0xc3400783a3074a 0xc3b884f31262 0x75400680c91396 0xcd435583670ce6)) (q (w 0x1c3b683751126 0x3e0398ad48007 0x28d409e8715039a 0x243b681790006) (w 0xe00981d5000e 0x324003804107b1 0x1bd427b803c8013 0xcc1e78bf307ca))) (q (q (w 0xf1c0bc84030daa 0xdd44498183060a 0xf2009c00702f2 0x1bd45f983e509ea) (w 0x13aa00ec1790e16 0x1e7403a89990046 0x7e0bc83751126 0x7409e83070e5d)) (q (w 0xdd44498013003e 0xf64054806100de 0x240bc80c900ce 0x4e003800d0006) (w 0x1e0c5f9802307c9 0x240bc80131012 0xf6403783751126 0x34064800300ce))))) (q (q (q (q (w 0x8040cf4009800e 0x14455f835306da 0xe9445583a70796 0x2fcc2788b9d1836) (w 0xf9418683751126 0xe72009c1790ede 0x229c1a381f50a16 0x3400987710062)) (q (w 0x1dd449c83750d62 0xc3b783e5061a 0x1c004876d02f2 0x4e459e87368027) (w 0xf945198391001e 0x4c3b1800702f2 0x1db4001876f0eea 0xe8403240098012))) (q (q (w 0x1f410e8abf0116 0x2440e1824904fa 0x2041f2400f8296 0x1cbc39487170027) (w 0x7410d813d0356 0x754007801f005e 0x2a42ce83751126 0x2a401f817900ce)) (q (w 0x3241ec806100de 0x95c057401d800e 0x4c0d5800f03aa 0x1d643b4876f02f2) (w 0x242ce801d0eda 0xe0018007001a 0x754017801b0435 0x54c0fb4009801e)))) (q (q (q (w 0x3e11889af001b 0x27ec47440138006 0x239c3fe89350cee 0x7620980028037) (w 0x1c002893301fd 0xbc1248258800b 0x860968002803f 0x4940d5805d0361)) (q (w 0x2364001898903ee 0x84003801f06ce 0x4b4066401f8026 0x52c0fc807d0356) (w 0xb42010c003000e 0x1740908a291362 0xd9c46c8003024a 0x4b4003802b0c6a))) (q (q (w 0x2624009801f0042 0x7400189af0006 0x1aac5a0840e8027 0x16145f08a21066a) (w 0x1c4e580e705d6 0xc096801301f2 0x4ac21a8a20803b 0x2364073801d12a2)) (q (w 0x4c07c800706ce 0x10d200ec003025a 0x244a8832b0256 0xd9c46c812d003a) (w 0x3e407380c9000e 0x3a004c0030026 0x7b2007c0030826 0x14c5954005800a)))))) (q (q (q (q (q (w 0x7e41c680dd0242 0x2400181d5048e 0x1620980048027 0x1dc61f84ed0e19) (w 0xec0da840110de 0x7dc4a880530356 0xd9c46c8125001a 0xd5c31c802b0c4a)) (q (w 0xc09680070066 0x3c00980050012 0x3600180090826 0xdbc437805b10d1) (w 0x26f200ec3570c72 0x7451487271392 0x18d40928951001a 0x4c00280330056))) (q (q (w 0x3c4c48413000e 0xc4d780030012 0x1e9c28d84fe800b 0x55c109851515ea) (w 0x56c0af815d1672 0x3d40ff815502a6 0xc07c80f101ce 0x84c2888a52801b)) (q (w 0x31cc20a400f83aa 0x924007895106ce 0xe8c1a3808502c6 0xc74096812b114a) (w 0x24003800d0176 0x3e407880e70192 0x21ba006c003000a 0x2ce416584510316)))) (q (q (q (w 0x3d406481e303fe 0xd9c33980f101ce 0x3e40068c2101f2 0xc003800501ea) (w 0x4c400140058012 0x2c000c001000a 0x1617880008007 0x2003c2ed0001)) (q (w 0x5400040098022 0x3617780008017 0x2007c77f0001 0x2c00c40118fd2) (w 0x2009c0090006 0x15400b4015925a 0x1d8400a80631192 0x4c00180010fba))) (q (q (w 0x6c10f8b388033 0x19dc3f283ad10de 0x8fc1b388d90fba 0xc00480130032) (w 0x400680050016 0x23e4234886e800b 0x114a00dc0010fca 0x21bc06c811d0926)) (q (w 0x1a400d87e1093a 0x1f941d683670bc2 0x1fcc3b086770fba 0x44007801502b2) (w 0x2c00180090002 0x18c0a18016801f 0x43b080030002 0x4c400087dd001e))))) (q (q (w 0xb400c4005800a 0x2600580030012 0xcb400b88f511e1 0x43ee80050012) (w 0x1c1d280030026 0x1a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h27 h31 h55 h59 h60 h61 h80 h91 h95 h96 h107 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4105,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3465⟩,⟨(R u1 Z414 1),(R u27 Z1402 27),Z2356,Z3763⟩,⟨Z666,(R u98 Z1736 98),Z2692,Z3908⟩,⟨Z949,(R u98 Z1937 98),Z2990,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4133,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1218,(R u123 (R u107 Z2216 107) 123),Z3539⟩,⟨Z492,Z1490,Z2380,Z3810⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1799,Z2757,Z3927⟩,⟨(R u82 Z1009 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3195,(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4152,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u27 Z1251 27),Z2276,Z3596⟩,⟨(R Z588 u16 16),(R u96 Z1527 96),(R Z2461 u16 16),Z3848⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1839 98),Z2799,Z3947⟩,⟨Z1053,Z2040,(R u63 Z3266 63),Z4033⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z637,(R u96 (R u80 Z1649 80) 96),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R u82 Z906 82),Z1892,(R (R Z2906 u119 119) u128 128),Z3968⟩,⟨(R u18 Z1094 18),Z2064,Z3337,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3495⟩,⟨(R u1 Z426 1),(R u96 Z1437 96),Z2361,Z3784⟩,⟨Z681,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R Z3016 u121 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1225 96),Z2236,Z3560⟩,⟨(R u27 Z518 27),(R Z1498 u125 125),(R u63 Z2392 63),Z3823⟩,⟨(R u80 Z808 80),(R u34 Z1810 34),Z2767,Z3932⟩,⟨Z1021,Z2013,(R Z3199 u61 61),Z4018⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4157 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1285 u91 91) u121 121),Z2285,Z3620⟩,⟨Z618,Z1533,(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2805,Z3952⟩,⟨Z1065,Z2044,(R u63 Z3272 63),Z4055⟩⟩,⟨⟨(R u7 Z315 7),(R u82 Z1332 82),Z2329,Z3697⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u82 Z912 82),Z1900,(R Z2911 u128 128),Z3973⟩,⟨(R u82 Z1113 82),(R Z2086 u43 43),Z3412,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1188,(R u98 Z2163 98),Z3508⟩,⟨(R u65 Z449 65),Z1455,Z2367,Z3791⟩,⟨(R Z695 u16 16),Z1765,Z2736,Z3917⟩,⟨(R u18 Z985 18),(R u7 Z1965 7),(R u60 Z3087 60),Z4003⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4142 u115 115),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1231,(R u60 Z2242 60),Z3577⟩,⟨Z539,Z1507,Z2435,Z3830⟩,⟨(R u96 (R u80 Z813 80) 96),(R u34 Z1815 34),Z2779,Z3936⟩,⟨Z1032,Z2021,Z3223,Z4024⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4162 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),(R Z2300 u61 61),Z3637⟩,⟨Z624,(R u96 Z1540 96),(R (R Z2538 u115 115) u121 121),Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2878,Z3956⟩,⟨Z1074,Z2051,Z3321,(R Z4059 u115 115)⟩⟩,⟨⟨(R u7 Z323 7),(R u27 Z1355 27),Z2333,Z3735⟩,⟨Z656,(R u98 (R u65 Z1694 65) 98),Z2647,Z3896⟩,⟨(R u27 Z922 27),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3977⟩,⟨Z1129,(R u107 Z2103 107),Z3437,Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u96 Z1213 96),(R u123 (R u107 Z2204 107) 123),Z3524⟩,⟨Z459,(R (R Z1471 u31 31) u61 61),Z2371,Z3803⟩,⟨(R u7 Z735 7),Z1779,(R (R Z2752 u119 119) u125 125),Z3921⟩,⟨(R u82 Z998 82),Z1985,(R u60 (R Z3094 u59 59) 60),Z4007⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4146,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1242,(R u107 Z2254 107),Z3591⟩,⟨(R u107 Z551 107),Z1519,Z2456,Z3835⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1829 98),Z2787,Z3941⟩,⟨Z1043,Z2029,(R (R Z3227 u125 125) u128 128),(R Z4028 u115 115)⟩⟩,⟨⟨(R u7 Z302 7),(R u18 Z1308 18),Z2309,Z3644⟩,⟨Z631,Z1551,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R Z2884 u55 55),Z3961⟩,⟨(R u18 Z1082 18),Z2057,Z3328,Z4064⟩⟩,⟨⟨(R u80 Z399 80),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2343,Z3758⟩,⟨Z660,(R u98 Z1730 98),(R u60 Z2656 60),Z3900⟩,⟨(R u27 Z935 27),(R u34 Z1917 34),Z2965,Z3982⟩,⟨(R u7 Z1141 7),(R u34 Z2122 34),Z3452,(R Z4097 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4106,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1178 u71 71) u119 119),(R u34 Z2137 34),Z3467⟩,⟨(R u1 Z420 1),(R u60 (R u27 Z1403 27) 60),Z2357,Z3764⟩,⟨Z669,(R u98 Z1737 98),(R (R Z2697 u115 115) u124 124),Z3909⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z1938 98),Z3010,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1222 96),(R (R u107 Z2218 107) u111 111),Z3540⟩,⟨(R Z506 u66 66),(R (R Z1495 u95 95) u125 125),Z2381,Z3813⟩,⟨(R u80 Z804 80),(R u34 Z1800 34),Z2761,Z3928⟩,⟨(R u82 Z1010 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3196,(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4153 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1260,Z2278,Z3598⟩,⟨(R Z590 u16 16),(R u96 Z1528 96),(R u80 Z2474 80),Z3854⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1840 98),Z2800,Z3948⟩,⟨Z1058,Z2041,(R u63 Z3267 63),Z4051⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3683⟩,⟨Z643,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2597,Z3881⟩,⟨(R u82 Z907 82),Z1893,(R (R Z2907 u119 119) u128 128),Z3969⟩,⟨(R u82 Z1103 82),Z2070,Z3339,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4110,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u98 Z2157 98),Z3496⟩,⟨(R u65 Z437 65),(R (R Z1444 u91 91) u124 124),Z2362,Z3786⟩,⟨Z690,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R u60 Z3084 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1226 96),(R u60 Z2239 60),Z3572⟩,⟨(R u27 Z520 27),(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3826⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z1811 34),Z2768,Z3933⟩,⟨Z1023,Z2016,(R Z3200 u61 61),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,Z2294,Z3632⟩,⟨Z620,Z1535,Z2488,Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,Z2859,Z3953⟩,⟨Z1069,Z2045,Z3317,Z4056⟩⟩,⟨⟨(R u7 Z317 7),Z1337,Z2330,Z3703⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u82 Z914 82),Z1901,Z2920,Z3974⟩,⟨(R u82 Z1115 82),(R Z2088 u43 43),Z3417,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,Z2166,Z3517⟩,⟨(R u65 Z450 65),Z1464,Z2368,Z3792⟩,⟨(R u80 Z700 80),(R Z1768 u43 43),(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R u18 Z986 18),Z1969,(R u60 Z3089 60),Z4004⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,Z1235,(R u60 Z2243 60),Z3578⟩,⟨(R u107 Z542 107),Z1508,Z2436,Z3831⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),Z2781,(R Z3937 u121 121)⟩,⟨Z1037,Z2025,(R (R Z3224 u125 125) u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),(R Z2301 u61 61),Z3639⟩,⟨Z626,(R u96 Z1541 96),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,(R Z2880 u55 55),Z3957⟩,⟨Z1076,Z2052,Z3323,Z4060⟩⟩,⟨⟨Z353,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2339,Z3739⟩,⟨Z657,(R u98 (R u65 Z1695 65) 98),(R u60 Z2652 60),Z3897⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),(R Z3978 u121 121)⟩,⟨Z1130,(R Z2115 u121 121),Z3439,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4129,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1215,(R u123 (R u107 Z2206 107) 123),Z3525⟩,⟨Z460,(R (R Z1473 u31 31) u61 61),Z2374,Z3805⟩,⟨Z737,(R u107 Z1781 107),Z2753,Z3922⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R u60 (R Z3096 u59 59) 60),Z4008⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4147 u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1245,(R u107 Z2256 107),Z3593⟩,⟨(R u107 Z556 107),Z1520,(R Z2458 u16 16),Z3837⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1836 98),Z2788,Z3942⟩,⟨Z1044,Z2031,(R u63 Z3235 63),Z4029⟩⟩,⟨⟨(R u7 Z303 7),(R u82 Z1316 82),Z2311,Z3651⟩,⟨Z632,(R u96 Z1643 96),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R u82 Z901 82),Z1880,Z2897,Z3962⟩,⟨(R u18 Z1083 18),Z2059,Z3331,Z4079⟩⟩,⟨⟨(R Z402 u71 71),Z1394,Z2344,Z3760⟩,⟨Z663,(R u98 Z1731 98),(R u60 Z2664 60),Z3902⟩,⟨Z936,(R u34 Z1922 34),(R u60 Z2966 60),Z3985⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3460,(R Z4098 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3488⟩,⟨(R u1 Z421 1),(R u60 (R u27 Z1404 27) 60),Z2358,Z3765⟩,⟨Z671,(R u98 Z1739 98),Z2700,Z3910⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1942 98),(R (R Z3013 u121 121) u124 124),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4135 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 Z1223 96),Z2223,Z3543⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3816⟩,⟨(R u96 (R u80 Z806 80) 96),(R u34 Z1801 34),Z2762,Z3930⟩,⟨(R u82 Z1011 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3197,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4154 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1267,Z2280,Z3604⟩,⟨(R u80 Z592 80),(R u96 Z1529 96),(R u80 Z2476 80),Z3858⟩,⟨(R u80 Z825 80),(R u98 Z1841 98),Z2802,Z3949⟩,⟨Z1063,Z2042,(R u63 (R u60 Z3269 60) 63),Z4052⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1328 82),(R Z2327 u125 125),Z3686⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2598,Z3882⟩,⟨(R u82 Z909 82),Z1894,(R (R Z2909 u119 119) u128 128),Z3971⟩,⟨(R u82 Z1107 82),Z2074,Z3341,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4111 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1185,(R u98 Z2160 98),Z3500⟩,⟨(R u65 Z443 65),Z1447,Z2363,Z3787⟩,⟨(R Z692 u16 16),Z1746,(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u18 Z981 18),Z1958,(R u60 Z3085 60),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,(R u60 Z2240 60),Z3574⟩,⟨(R u27 Z524 27),Z1500,(R u63 Z2398 63),Z3828⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1812 34),Z2776,(R Z3934 u115 115)⟩,⟨Z1025,Z2019,(R Z3201 u61 61),Z4021⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4159 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1290 18),(R Z2297 u61 61),Z3633⟩,⟨Z621,Z1536,Z2499,Z3862⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2871,Z3954⟩,⟨Z1070,Z2046,Z3318,Z4057⟩⟩,⟨⟨(R u7 Z318 7),(R u27 Z1343 27),Z2331,Z3706⟩,⟨Z653,(R u98 (R u65 Z1689 65) 98),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z1903,Z2922,(R Z3975 u115 115)⟩,⟨(R u82 Z1120 82),(R u107 Z2091 107),Z3432,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1210 96),(R u107 Z2198 107),Z3521⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2369,Z3794⟩,⟨(R u80 Z701 80),(R Z1770 u43 43),(R (R Z2748 u119 119) u125 125),Z3919⟩,⟨Z995,(R u7 Z1971 7),(R u60 (R Z3092 u59 59) 60),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,(R u27 Z1236 27),(R u107 Z2250 107),Z3579⟩,⟨(R u107 Z545 107),Z1509,Z2437,Z3832⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1827 98),Z2782,Z3939⟩,⟨Z1038,Z2026,(R (R Z3225 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨Z262,(R Z4166 u121 121),Z262,Z262⟩,(R u18 Z1303 18),(R Z2302 u61 61),Z3641⟩,⟨Z628,(R u96 Z1542 96),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,(R Z2881 u55 55),(R Z3958 u121 121)⟩,⟨(R u18 Z1077 18),Z2054,Z3325,Z4061⟩⟩,⟨⟨(R u7 Z356 7),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2341,Z3745⟩,⟨Z658,(R u34 Z1719 34),Z2653,Z3898⟩,⟨(R u27 Z926 27),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨(R u7 Z1132 7),Z2117,Z3445,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4130 u121 121),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1216 96),(R u123 (R u107 Z2210 107) 123),Z3536⟩,⟨(R Z484 u2 2),Z1478,Z2375,Z3806⟩,⟨(R (R Z747 u16 16) u31 31),(R u107 Z1790 107),Z2755,Z3924⟩,⟨(R u82 Z1007 82),(R (R Z2006 u71 71) u111 111),Z3177,Z4009⟩⟩,⟨⟨⟨Z194,(R Z4148 u121 121),Z194,Z194⟩,(R u27 Z1247 27),(R u107 Z2258 107),Z3594⟩,⟨(R Z559 u91 91),(R Z1521 u32 32),(R Z2459 u16 16),Z3839⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1837 98),Z2793,Z3943⟩,⟨Z1046,Z2034,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4030⟩⟩,⟨⟨(R u7 Z305 7),(R u82 Z1319 82),Z2320,Z3661⟩,⟨Z633,(R u96 (R u80 Z1644 80) 96),(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨(R u82 Z902 82),Z1881,Z2898,Z3963⟩,⟨(R u18 Z1087 18),Z2060,Z3333,Z4080⟩⟩,⟨⟨Z406,(R u27 Z1397 27),Z2345,Z3761⟩,⟨Z664,(R u98 Z1732 98),(R u60 Z2665 60),Z3905⟩,⟨(R u27 Z937 27),(R u98 Z1932 98),(R u60 Z2968 60),Z3986⟩,⟨Z1156,(R u34 Z2128 34),Z3462,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3489⟩,⟨(R u1 Z423 1),(R u96 Z1432 96),Z2359,Z3773⟩,⟨Z678,(R u98 Z1740 98),Z2707,Z3911⟩,⟨Z970,(R u98 Z1943 98),(R (R Z3015 u121 121) u124 124),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1224,(R u60 Z2235 60),Z3553⟩,⟨(R u27 Z515 27),(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3817⟩,⟨(R u80 Z807 80),(R u34 Z1802 34),Z2763,Z3931⟩,⟨(R u82 Z1012 82),Z2011,(R Z3198 u61 61),Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4155 u115 115) u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1283 u91 91) u121 121),Z2281,Z3613⟩,⟨Z615,(R u96 Z1530 96),(R u80 Z2479 80),Z3859⟩,⟨Z830,Z1852,Z2804,Z3951⟩,⟨Z1064,Z2043,(R u63 (R u60 Z3270 60) 63),Z4053⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),Z2610,Z3883⟩,⟨(R u82 Z910 82),Z1898,(R (R Z2910 u119 119) u128 128),Z3972⟩,⟨(R u82 Z1109 82),Z2083,Z3385,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4113,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1186,(R u98 Z2161 98),Z3505⟩,⟨(R u65 Z446 65),Z1453,Z2365,Z3789⟩,⟨(R Z694 u16 16),Z1752,(R (R Z2726 u55 55) u61 61),(R Z3915 u121 121)⟩,⟨(R u18 Z983 18),(R u7 Z1962 7),(R u60 Z3086 60),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4141 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2241,Z3575⟩,⟨(R u27 Z529 27),Z1506,(R u63 Z2402 63),Z3829⟩,⟨(R u80 Z812 80),(R u34 Z1813 34),Z2778,Z3935⟩,⟨Z1027,Z2020,Z3222,Z4022⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),(R Z2299 u61 61),Z3635⟩,⟨Z622,(R u96 Z1539 96),Z2511,Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2872,(R Z3955 u115 115)⟩,⟨Z1072,Z2047,Z3319,Z4058⟩⟩,⟨⟨(R u7 Z320 7),(R u27 Z1349 27),Z2332,Z3733⟩,⟨Z654,(R u98 (R u65 Z1692 65) 98),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z917,Z1905,Z2932,Z3976⟩,⟨(R u82 Z1121 82),(R u107 Z2094 107),Z3434,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4127 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1212,(R u123 (R u107 Z2199 107) 123),Z3522⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),Z2370,Z3801⟩,⟨Z724,(R u107 Z1777 107),(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u60 (R Z3093 u59 59) 60),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4145,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u27 Z1239 27),(R u107 Z2253 107),Z3589⟩,⟨(R u107 Z547 107),Z1510,Z2446,Z3833⟩,⟨(R u80 Z816 80),(R u98 Z1828 98),Z2783,Z3940⟩,⟨Z1039,Z2028,(R (R Z3226 u125 125) u128 128),Z4027⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2307,Z3642⟩,⟨Z630,Z1546,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R Z2883 u55 55),Z3960⟩,⟨(R u18 Z1081 18),Z2055,Z3327,(R Z4062 u121 121)⟩⟩,⟨⟨(R u7 Z363 7),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2342,Z3756⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R u60 Z2655 60),Z3899⟩,⟨(R u27 Z934 27),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨(R u7 Z1135 7),(R u34 Z2119 34),Z3451,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1217 96),(R u123 (R u107 Z2212 107) 123),Z3538⟩,⟨Z486,Z1481,Z2377,Z3809⟩,⟨(R u80 Z751 80),(R Z1795 u115 115),Z2756,Z3926⟩,⟨(R u82 Z1008 82),(R (R Z2007 u71 71) u119 119),Z3194,Z4010⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4151,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u27 Z1248 27),(R Z2275 u124 124),Z3595⟩,⟨Z565,(R Z1526 u32 32),(R Z2460 u16 16),Z3841⟩,⟨(R u80 Z821 80),(R u98 Z1838 98),Z2794,Z3945⟩,⟨Z1051,Z2039,(R u63 (R u60 Z3265 60) 63),(R Z4031 u121 121)⟩⟩,⟨⟨(R u7 Z306 7),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3665⟩,⟨Z634,(R u96 (R u80 Z1646 80) 96),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨(R u82 Z903 82),Z1886,Z2901,Z3965⟩,⟨(R u18 Z1089 18),Z2063,Z3335,Z4083⟩⟩,⟨⟨(R u1 Z411 1),(R u60 (R u27 Z1398 27) 60),Z2354,Z3762⟩,⟨Z665,(R u98 Z1735 98),Z2670,Z3906⟩,⟨Z940,(R u98 Z1936 98),(R u60 Z2969 60),Z3990⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2131 34),Z3463,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
