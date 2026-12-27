import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127008023044231) (lf 3441009) (lf 9518817198302440800262)) (node (lf 48929945346069) (lf 1777753) (lf 1523747) (lf 48929945346069)) (node (lf 100617059360903) (lf 132506789404841) (lf 128657222615126) (lf 100617059360903)) (node (lf 16443154611) (lf 3350935) (lf 16443154611) (lf 16443154611))) (node (node (lf 13356032135) (lf 7315496973) (lf 3219847) (lf 13356032135)) (node (lf 12550627475) (lf 120960977617050) (lf 1597614) (lf 12550627475)) (node (lf 96218878664843) (lf 132507057873069) (lf 131957099724906) (lf 96218878664843)) (node (lf 101717107974297) (lf 3211577) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 918828891648401546) (lf 50033618231379) (lf 13087408144) (lf 918828891648401546)) (node (lf 1310862) (lf 193519952724000) (lf 1876150) (lf 1310862)) (node (lf 15906349229) (lf 134156727894194) (lf 15906349229) (lf 15906349229)) (node (lf 499741) (lf 3408215) (lf 499741) (lf 499741))) (node (node (lf 3422740499) (lf 7852433429) (lf 11678220316) (lf 3422740499)) (node (lf 1400995) (lf 1612345848116068390) (lf 14362001475) (lf 1400995)) (node (lf 102816619602099) (lf 1693419988130136120) (lf 102816619602099) (lf 102816619602099)) (node (lf 696397) (lf 3514795) (lf 696397) (lf 696397)))) (node (node (node (lf 1597575) (lf 14027399367) (lf 3359091) (lf 1597575)) (node (lf 972878685320454292) (lf 48934106505241) (lf 1597603) (lf 972878685320454292)) (node (lf 8486285992611741450374) (lf 1630362445917470794) (lf 15369715802) (lf 8486285992611741450374)) (node (lf 16443220149) (lf 3383707) (lf 16443220149) (lf 16443220149))) (node (node (lf 2885804043) (lf 183623811153934) (lf 3441021) (lf 2885804043)) (node (lf 14698373275) (lf 6241869909) (lf 1876142) (lf 14698373275)) (node (lf 102816082649227) (lf 1657386792527724592) (lf 102816082649227) (lf 102816082649227)) (node (lf 136901614297241) (lf 3178821) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1215980696489771014) (lf 63227757748243) (lf 11678187544) (lf 1215980696489771014)) (node (lf 2214830097) (lf 8634112179769926238370) (lf 16644489336) (lf 2214830097)) (node (lf 96768768688270) (lf 2007157) (lf 96768768688270) (lf 96768768688270)) (node (lf 499769) (lf 3359067) (lf 499769) (lf 499769))) (node (node (lf 14161240211) (lf 14295916693) (lf 13087506460) (lf 14161240211)) (node (lf 1417379) (lf 127558852821158) (lf 1876163) (lf 1417379)) (node (lf 102816619585683) (lf 16712016057) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 3424615) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1335443) (lf 1663051) (lf 3506547) (lf 1335443)) (node (lf 1270030489893355530) (lf 136903762043033) (lf 15436374118) (lf 1270030489893355530)) (node (lf 12416524455) (lf 129758144512170) (lf 15436914790) (lf 12416524455)) (node (lf 101167352135846) (lf 3277079) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403045515) (lf 7583965261) (lf 83572547584016) (lf 10403045515)) (node (lf 1286173) (lf 6241869901) (lf 16241770610) (lf 1286173)) (node (lf 8633859947400709554314) (lf 1085497268139327664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103916399583387) (lf 3359055) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 11745239183) (lf 133605361377491) (lf 13087473688) (lf 11745239183)) (node (lf 270353) (lf 893029) (lf 14631256154) (lf 270353)) (node (lf 7583703057) (lf 8121131093) (lf 7583703057) (lf 7583703057)) (node (lf 581699) (lf 3490139) (lf 581699) (lf 581699))) (node (node (lf 10182981059645284720658) (lf 1761367) (lf 126454307012636) (lf 10182981059645284720658)) (node (lf 1482925) (lf 66528037642343) (lf 15705071722) (lf 1482925)) (node (lf 8929061900174174208146) (lf 208914457788476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876181) (lf 3309929) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1543626759) (lf 99740291233316286277107722) (lf 3375481) (lf 1543626759)) (node (lf 14698127515) (lf 1558296054712647706) (lf 16644333688) (lf 14698127515)) (node (lf 12416524425) (lf 1941613) (lf 16644874360) (lf 12416524425)) (node (lf 1515577) (lf 3522845) (lf 1515577) (lf 1515577))) (node (node (lf 13624369291) (lf 663569) (lf 11678122000) (lf 13624369291)) (node (lf 8117414155484147122316) (lf 121510733455517) (lf 1597622) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 1666395641519685682) (lf 12684992683) (lf 12684992683)) (node (lf 103366643826842) (lf 3490127) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1187857) (lf 8043744303020015894674) (lf 133051108442136) (lf 1187857)) (node (lf 88521156264080) (lf 1941733) (lf 15704997994) (lf 88521156264080)) (node (lf 132503030849705) (lf 1103514964915290292) (lf 132503030849705) (lf 132503030849705)) (node (lf 1630403) (lf 3408225) (lf 1630403) (lf 1630403))) (node (node (lf 47830433718291) (lf 1540278906820018198) (lf 1425443) (lf 47830433718291)) (node (lf 1368103) (lf 66527500754985) (lf 16644595832) (lf 1368103)) (node (lf 7852171285) (lf 3187075) (lf 7852171285) (lf 7852171285)) (node (lf 6912811079) (lf 3457387) (lf 6912811079) (lf 6912811079))))) (node (node (node (node (lf 1138823) (lf 963880284776317062) (lf 3457393) (lf 1138823)) (node (lf 119307817394325) (lf 5973401673) (lf 1523875) (lf 119307817394325)) (node (lf 127005875364007) (lf 9150634525732254580904) (lf 131955757547606) (lf 127005875364007)) (node (lf 12685090997) (lf 3449251) (lf 12685090997) (lf 12685090997))) (node (node (lf 900812294652502150) (lf 14832738507) (lf 3375485) (lf 900812294652502150)) (node (lf 14698111123) (lf 120960977551514) (lf 14362722390) (lf 14698111123)) (node (lf 129204361732267) (lf 1080994217999302828) (lf 133057014022256) (lf 129204361732267)) (node (lf 136901614297269) (lf 3350935) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1171471) (lf 63228026200147) (lf 119856431841296) (lf 1171471)) (node (lf 1261710) (lf 1859683) (lf 15704965226) (lf 1261710)) (node (lf 96218744414351) (lf 134156727763122) (lf 96218744414351) (lf 96218744414351)) (node (lf 103916399665309) (lf 3424599) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 5570224147) (lf 14564368595) (lf 12215091228) (lf 5570224147)) (node (lf 1466531) (lf 1612345298024710182) (lf 14362894422) (lf 1466531)) (node (lf 100617462112403) (lf 1693419987324829752) (lf 100617462112403) (lf 100617462112403)) (node (lf 11953940565911115726914) (lf 3539297) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1204363) (lf 14564270279) (lf 3391859) (lf 1204363)) (node (lf 972878684850651272) (lf 66526426882073) (lf 14362632278) (lf 972878684850651272)) (node (lf 7046766631) (lf 1630362445917470762) (lf 126458467762266) (lf 7046766631)) (node (lf 9002857885867424759956) (lf 3244303) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 5033287691) (lf 183623811121166) (lf 3473789) (lf 5033287691)) (node (lf 120409073868947) (lf 761947) (lf 15436464230) (lf 120409073868947)) (node (lf 129205167055019) (lf 1657386792259289136) (lf 129205167055019) (lf 129205167055019)) (node (lf 833265998702641304) (lf 3293509) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 9731956875) (lf 63228026183699) (lf 12215058456) (lf 9731956875)) (node (lf 2214830097) (lf 8929260084949279064226) (lf 1523779) (lf 2214830097)) (node (lf 96768768655502) (lf 8121131123) (lf 96768768655502) (lf 96768768655502)) (node (lf 466993) (lf 3391835) (lf 466993) (lf 466993))) (node (node (lf 14161436819) (lf 14832836821) (lf 117658213859356) (lf 14161436819)) (node (lf 1482915) (lf 127558852591782) (lf 15435874371) (lf 1482915)) (node (lf 133603213631667) (lf 1121530463204868280) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876169) (lf 3457383) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1597587) (lf 6107537483) (lf 3539315) (lf 1597587)) (node (lf 10537361555) (lf 1117012018828214424) (lf 15704809578) (lf 10537361555)) (node (lf 11342766217) (lf 129758144315562) (lf 15705350250) (lf 11342766217)) (node (lf 12349530290) (lf 3244315) (lf 12349530290) (lf 12349530290))) (node (node (lf 11476787339) (lf 663625) (lf 85771570872336) (lf 11476787339)) (node (lf 85837127663781805736280084) (lf 6241869853) (lf 16644423800) (lf 85837127663781805736280084)) (node (lf 8633913990596238000266) (lf 1990771) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102816351084699) (lf 3408207) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11745222795) (lf 120410953375891) (lf 117657945423896) (lf 11745222795)) (node (lf 10805813401) (lf 958565) (lf 1523813) (lf 10805813401)) (node (lf 97318524526737) (lf 112434528969722038816768052) (lf 97318524526737) (lf 97318524526737)) (node (lf 614467) (lf 3539291) (lf 614467) (lf 614467))) (node (node (lf 954862087250813074) (lf 1540279456911474758) (lf 128653330300956) (lf 954862087250813074)) (node (lf 1876141) (lf 62129454243913) (lf 16107044931) (lf 1876141)) (node (lf 1482805) (lf 2040049) (lf 1482805) (lf 1482805)) (node (lf 1026937276964864194) (lf 3359083) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 13355786375) (lf 129207314768011) (lf 3424633) (lf 13355786375)) (node (lf 120407060603027) (lf 1558296054712582170) (lf 1491118) (lf 120407060603027)) (node (lf 15637881001) (lf 7584194667) (lf 128658296356966) (lf 15637881001)) (node (lf 8120639541) (lf 3195173) (lf 8120639541) (lf 8120639541))) (node (node (lf 13624500363) (lf 7583965201) (lf 12214992912) (lf 13624500363)) (node (lf 10805797007) (lf 121510733389981) (lf 14362787926) (lf 10805797007)) (node (lf 11611234445) (lf 1666395090623021106) (lf 11611234445) (lf 11611234445)) (node (lf 103366643761306) (lf 3539279) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 82209907429036952849072140) (lf 8929188018558074372242) (lf 136349643374616) (lf 82209907429036952849072140)) (node (lf 1335331) (lf 2007269) (lf 16107651184) (lf 1335331)) (node (lf 132503030849681) (lf 1117027413064843444) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663171) (lf 3440993) (lf 1663171) (lf 1663171))) (node (node (lf 47830433718279) (lf 14497276114) (lf 1425571) (lf 47830433718279)) (node (lf 100617059377319) (lf 108807456308923179341512744) (lf 119861129461846) (lf 100617059377319)) (node (lf 12416622771) (lf 3227907) (lf 12416622771) (lf 12416622771)) (node (lf 6912925767) (lf 3506539) (lf 6912925767) (lf 6912925767))))) (node (node (node (node (lf 1204359) (lf 1035937878814244998) (lf 3482023) (lf 1204359)) (node (lf 119309428007061) (lf 8120901719) (lf 1597475) (lf 119309428007061)) (node (lf 127005338427527) (lf 9150666052578913616040) (lf 133055269191766) (lf 127005338427527)) (node (lf 12416622741) (lf 3482023) (lf 12416622741) (lf 12416622741))) (node (node (lf 1138699) (lf 15906480331) (lf 3391869) (lf 1138699)) (node (lf 12550627467) (lf 120410617757850) (lf 14631157850) (lf 12550627467)) (node (lf 102815948431499) (lf 1974385) (lf 102815948431499) (lf 102815948431499)) (node (lf 101717107875993) (lf 3522881) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1140973579) (lf 63228026216531) (lf 133050571571216) (lf 1140973579)) (node (lf 1318945) (lf 63229100089443) (lf 16107618416) (lf 1318945)) (node (lf 792729753094504590) (lf 1099011914909499570) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103916399599773) (lf 3473751) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 12013707411) (lf 14832804051) (lf 12483526684) (lf 12013707411)) (node (lf 1859747) (lf 127008828350631) (lf 14630469699) (lf 1859747)) (node (lf 133602945179827) (lf 16712114361) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745091) (lf 3359079) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1335435) (lf 15638012103) (lf 3424627) (lf 1335435)) (node (lf 1269787) (lf 8120901657) (lf 14631067738) (lf 1269787)) (node (lf 7046897705) (lf 1630361895557480490) (lf 131956025983066) (lf 7046897705)) (node (lf 101717107957927) (lf 3522833) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9597722763) (lf 183623408467982) (lf 3506557) (lf 9597722763)) (node (lf 120409073868939) (lf 6241869853) (lf 15704899690) (lf 120409073868939)) (node (lf 129204361715851) (lf 16175177905) (lf 129204361715851) (lf 129204361715851)) (node (lf 1116994424494424216) (lf 3342661) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 96216999387275) (lf 102158438020455122562727954) (lf 12483493912) (lf 96216999387275)) (node (lf 270365) (lf 8929278099347788546210) (lf 1597626) (lf 270365)) (node (lf 96218677297294) (lf 7852679253) (lf 96218677297294) (lf 96218677297294)) (node (lf 1441184869865881632) (lf 3440987) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 945853788618653843) (lf 14564368533) (lf 119857237147676) (lf 945853788618653843)) (node (lf 1417385) (lf 127008761233574) (lf 15436636262) (lf 1417385)) (node (lf 133602945163411) (lf 208914994790492) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 3178857) (lf 1745101) (lf 1745101)))) (node (node (node (lf 873787397950750854) (lf 7181393995) (lf 3309941) (lf 873787397950750854)) (node (lf 10537361547) (lf 1794139) (lf 16107462768) (lf 10537361547)) (node (lf 12416589993) (lf 1062978719843958954) (lf 16108003440) (lf 12416589993)) (node (lf 12349530278) (lf 3277083) (lf 12349530278) (lf 12349530278))) (node (node (lf 13624270987) (lf 7583965257) (lf 9663963152) (lf 13624270987)) (node (lf 85837127663781805736280076) (lf 761941) (lf 1523894) (lf 85837127663781805736280076)) (node (lf 7315234829) (lf 1666395641519816786) (lf 7315234829) (lf 7315234829)) (node (lf 846779546229620890) (lf 3440975) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11745222791) (lf 133605092909203) (lf 15369175064) (lf 11745222791)) (node (lf 10805813393) (lf 1876195) (lf 1876154) (lf 10805813393)) (node (lf 132503030849709) (lf 136905641320661) (lf 132503030849709) (lf 132503030849709)) (node (lf 680003) (lf 3318163) (lf 680003) (lf 680003))) (node (node (lf 954862087519248530) (lf 1540279456911474710) (lf 131951865233436) (lf 954862087519248530)) (node (lf 1876149) (lf 62129454243881) (lf 16107724912) (lf 1876149)) (node (lf 7852171315) (lf 2031856) (lf 7852171315) (lf 7852171315)) (node (lf 1630279) (lf 3391851) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 981896882577490058) (lf 3449251) (lf 11208351879)) (node (lf 102814874558603) (lf 1558295504352788506) (lf 1523886) (lf 102814874558603)) (node (lf 1400875) (lf 7584194637) (lf 131956831289446) (lf 1400875)) (node (lf 8120639513) (lf 3326245) (lf 8120639513) (lf 8120639513))) (node (node (lf 15944059559947) (lf 7583965201) (lf 12483428368) (lf 15944059559947)) (node (lf 1310874) (lf 193520221224992) (lf 14631223386) (lf 1310874)) (node (lf 12685025453) (lf 133605898215603) (lf 12685025453) (lf 12685025453)) (node (lf 102816283967642) (lf 3342675) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638247921714299016) (lf 8929206032956583854226) (lf 10469269532) (lf 7674638247921714299016)) (node (lf 417827) (lf 1892455) (lf 16241868914) (lf 417827)) (node (lf 1466419) (lf 2039929) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 3473761) (lf 1728707) (lf 1728707))) (node (node (lf 1252013892092182534) (lf 14497276102) (lf 1490979) (lf 1252013892092182534)) (node (lf 127005338443943) (lf 108807751488355205353373736) (lf 15369683030) (lf 127005338443943)) (node (lf 12685058227) (lf 3260675) (lf 12685058227) (lf 12685058227)) (node (lf 5839052807) (lf 3285391) (lf 5839052807) (lf 5839052807))))) (node (node (node (node (lf 1335431) (lf 7047094345) (lf 3506545) (lf 1335431)) (node (lf 119309428072601) (lf 5973401625) (lf 1335363) (lf 119309428072601)) (node (lf 127005875298439) (lf 1925227) (lf 136353804124246) (lf 127005875298439)) (node (lf 16443187381) (lf 3547567) (lf 16443187381) (lf 16443187381))) (node (node (lf 5033271307) (lf 183623811153990) (lf 3416479) (lf 5033271307)) (node (lf 14698111115) (lf 1810525) (lf 1425509) (lf 14698111115)) (node (lf 129205167038635) (lf 1657386792527921232) (lf 129205167038635) (lf 129205167038635)) (node (lf 136901614297257) (lf 3547567) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1140973575) (lf 50033618214931) (lf 10939990040) (lf 1140973575)) (node (lf 2214830105) (lf 133606435250403) (lf 16241836146) (lf 2214830105)) (node (lf 96768768688294) (lf 133605831098546) (lf 96768768688294) (lf 96768768688294)) (node (lf 103915929829532) (lf 3490135) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 12013756563) (lf 16443416787) (lf 10469531676) (lf 12013756563)) (node (lf 10773348927599370633250) (lf 127558852821190) (lf 14631329882) (lf 10773348927599370633250)) (node (lf 133603213615283) (lf 136905641107641) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 3408231) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1597579) (lf 13490512009) (lf 3473779) (lf 1597579)) (node (lf 50029725442067) (lf 136903762043081) (lf 15435874339) (lf 50029725442067)) (node (lf 11879653543) (lf 129207851638955) (lf 133055537627226) (lf 11879653543)) (node (lf 101167352135846) (lf 3178773) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403029131) (lf 1712209) (lf 3383707) (lf 10403029131)) (node (lf 8043618171440365453450) (lf 6241869909) (lf 16107552880) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 16175145137) (lf 129205167022219) (lf 129205167022219)) (node (lf 103916399648923) (lf 3342667) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 9731956871) (lf 120410953392339) (lf 10201096216) (lf 9731956871)) (node (lf 270361) (lf 860261) (lf 14362820694) (lf 270361)) (node (lf 1450033) (lf 7852679221) (lf 1450033) (lf 1450033)) (node (lf 1597507) (lf 3473755) (lf 1597507) (lf 1597507))) (node (node (lf 15944596496403) (lf 16443482325) (lf 15369207836) (lf 15944596496403)) (node (lf 1876137) (lf 1908841) (lf 15704342595) (lf 1876137)) (node (lf 133603213598867) (lf 208914994659388) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876173) (lf 3211625) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1105927) (lf 6107521035) (lf 3252619) (lf 1105927)) (node (lf 12550643867) (lf 1558296054712647754) (lf 16241680498) (lf 12550643867)) (node (lf 15637815465) (lf 129207784521898) (lf 16242221170) (lf 15637815465)) (node (lf 12282380454) (lf 3326235) (lf 12282380454) (lf 12282380454))) (node (node (lf 11476885643) (lf 925777) (lf 10939924496) (lf 11476885643)) (node (lf 121508719763613) (lf 761885) (lf 1491011) (lf 121508719763613)) (node (lf 11879686315) (lf 1666395641519816754) (lf 11879686315) (lf 11879686315)) (node (lf 103366643826858) (lf 3457359) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 783705509597364358) (lf 133605361344659) (lf 126454038577176) (lf 783705509597364358)) (node (lf 10805780625) (lf 1908965) (lf 15436562534) (lf 10805780625)) (node (lf 97318524493969) (lf 136905641320629) (lf 97318524493969) (lf 97318524493969)) (node (lf 811075) (lf 3375457) (lf 811075) (lf 811075))) (node (node (lf 954862087519273109) (lf 1540279456911376406) (lf 133051376877596) (lf 954862087519273109)) (node (lf 1026919682631073954) (lf 66527500755017) (lf 16241942642) (lf 1026919682631073954)) (node (lf 7852204085) (lf 3162371) (lf 7852204085) (lf 7852204085)) (node (lf 5839069255) (lf 3441003) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 13355835527) (lf 1053954476615417994) (lf 3187075) (lf 13355835527)) (node (lf 120409073885339) (lf 120960977617098) (lf 1425475) (lf 120409073885339)) (node (lf 102816082665643) (lf 7584194605) (lf 133056342933606) (lf 102816082665643)) (node (lf 11511308765289616048152) (lf 3277107) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 24740152582155) (lf 1728595) (lf 9664225296) (lf 24740152582155)) (node (lf 10738679950) (lf 193520221159456) (lf 1491045) (lf 10738679950)) (node (lf 15906250925) (lf 134156727894226) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 3359063) (lf 1548349) (lf 1548349))) (node (node (lf 1204243) (lf 7852433491) (lf 10940022812) (lf 1204243)) (node (lf 1368227) (lf 1612345848116297798) (lf 16644522104) (lf 1368227)) (node (lf 1378130076700524562) (lf 1693419988130267224) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1859779) (lf 3490145) (lf 1859779) (lf 1859779))) (node (node (lf 1253401) (lf 14430126278) (lf 1491107) (lf 1253401)) (node (lf 127005875314855) (lf 136905372803303) (lf 126458199326806) (lf 127005875314855)) (node (lf 12148170901) (lf 3326211) (lf 12148170901) (lf 12148170901)) (node (lf 6912794631) (lf 3408241) (lf 6912794631) (lf 6912794631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf92292c1510871 0xe1c1d243e5885e 0xe9620e841a870f 0x100620d841d0801) (w 0x106c293c41d07b5 0xd84295c2c10a53 0xfae1c283ea8a5b 0x5b40c9452f85c6)) (q (w 0x14ce095814c8a63 0x6da29ac16b0325 0x2840dc453782d6 0x28c150453982de) (w 0x38c0b780148a77 0x14f60c3835a82df 0xf6229fc10305d1 0x522a0c425084e))) (q (q (w 0x522a1c4e30916 0x126c25c847f00a6 0x151e1c484228a8b 0xeda2a4c3e107bd) (w 0xf841dc43b7880a 0x152e21783c88773 0x123400a454d87ae 0x120c00a448d89ce)) (q (w 0xe041d64483899a 0xa7a1c0c39d03c6 0xf0a1cec1db03ba 0x10bc1df454f883a) (w 0x12e423f8014877f 0x15462a783b488ff 0x13222a9c103032d 0xf5a2aac4bb050a)))) (q (q (q (w 0x109c2124557877e 0xe84210839a884b 0x122c07b43a181ce 0xc40a6448b89fa) (w 0x6dc033818d002a 0x2f22acc11f0376 0xb6c1a0455b8142 0x6e401b81b68abb)) (q (w 0x158605480c28abf 0x65a2b1c25304f5 0x12322b2c0df01c6 0x159e05480a50142) (w 0x2942b4c0530185 0x7640ee827e8ad7 0x294050847e8adb 0xec621783b08adf))) (q (q (w 0x15ce115857187ae 0x109c1e54575857e 0xa641e0c3c10797 0x15e608182ea8aef) (w 0x11822bdc1030299 0x77c176457d8382 0xe840cf457f83b2 0x11ec2508014833f)) (q (w 0x11ee2b280148743 0x5fc03a45658ada 0xb5416d833e80eb 0x160e09481488b03) (w 0x64a084c0df0211 0xe14201458582d2 0x128c14284b2870b 0x4e40a083128807))))) (q (q (q (q (w 0xfce21783f28b0f 0x1022206c41d0819 0x34c05e442f885e 0x10262a384088b13) (w 0x106c1b783830851 0x5ec0c181b88707 0x107e20f83768837 0xf9a214c42f0831)) (q (w 0xcec171840b084e 0xde41bb80008817 0xde621283fe86ef 0x4ca1ffc34b0671) (w 0xb541654547826e 0xd418b42cb81ca 0x14a41b1458b8066 0x163e20283f88b1b))) (q (q (w 0x164609c813d0291 0xfd22c9c10f0291 0x77415243f5884e 0xd241b0442783b6) (w 0x165e17783628b2b 0x12ba2ccc0a30905 0xc6c1b845258a4a 0x61413680768b37)) (q (w 0xc6c194407780da 0xfa620e83e884db 0x7ca20ec02104fd 0x88c150426b84d6) (w 0x167605180c28447 0x6b2214c42906c1 0xa2c1b0459f81da 0x168e096814c8b43)))) (q (q (q (w 0x16960c981110211 0x111c00a45a7832e 0x108c1b8444788a2 0x107c1d443898712) (w 0xd6a1d4c1e30002 0x12c05f441f8312 0x16a60b5819688a3 0x39a2d5c16b0379)) (q (w 0xb5416443818702 0x16b610582028593 0x101a2d7c23d0581 0x88c152440787c2) (w 0x16c60b583468447 0x64a172c2e50595 0x85c1d445b382c6 0xe410f45b58426))) (q (q (w 0x6e214fc2a1053e 0xe241e445b78152 0xc6c1844389852e 0x6c10780228793) (w 0x155c160401b8232 0x9041d4402384ee 0x10141e74119848e 0xea6186829707f2)) (q (w 0x6240db43f9842a 0x14ac1b144058302 0x872295c2f1051a 0x16e60ed81f3049e) (w 0x5322ddc2ab0535 0x153415e45938b26 0x101c1ef45bd8532 0x16fe0b58340880f)))))) (q (q (q (q (q (w 0x89a2e0c237057d 0x6ea2e1c2c10ae2 0x149c15e45c5837e 0x4bc2d543c38786) (w 0x171e14682bc8a4f 0x78a2e4c2390871 0x31405e43ad875a 0xf1e1f083c68b97)) (q (w 0xdc22e6c0c50181 0xaf41ef83e1085a 0x173e010819487bf 0x12722e8c54d057d) (w 0x7ec13945d382d6 0x175e08a81948bab 0x80a2ecc0ff05d1 0x176e17382e90042))) (q (q (w 0x12722eec1890371 0xd9c0c945df8b52 0x1786054849c86cf 0xd6a0f1c3ab03c5) (w 0x60619f83470302 0xbf219fc07f00f9 0x42e16f82e30216 0xb7e1148571057d)) (q (w 0xf4217ec5730581 0x174c24d43ab87c2 0xf8605682a487a3 0x8aa2b9c1fb044d) (w 0x77c16545d383ea 0x1d603280748597 0xb22172c1d905c9 0x38c0b842c981ca)))) (q (q (q (w 0x9660ee825882e3 0xb321acc2db06b1 0x76410142cd81ca 0x9760ee825c8407) (w 0x4c2099c0e10265 0x76c10e413181c2 0x96e0ee825a843b 0x14f2102c1d90409)) (q (w 0xb6c1ad453d85b6 0x87e0ed821e86b7 0xc8a182c2d70609 0xb5c181432385b2) (w 0x151e07085468607 0x107a2d6c1d90b59 0xb3c17d441f84de 0x8660e9821885f7))) (q (q (w 0x57a1a9c2d306a5 0x75412640dd81ba 0x93602985a282bf 0x4622d1c1d30b69) (w 0x3a42ac411983aa 0xdfe1bf80008ab3 0x21bdc37b0001 0xe6c073400186fa)) (q (w 0xdf61d3838c81cf 0x39a1c6c3a70731 0x105c1bd40e78842 0x61fe800086f7) (w 0xe5a0f1c3d503c5 0xe8c1bf43978746 0x37e06f801486ff 0x52075c0eb0029))))) (q (q (q (q (w 0x36c00a40e581ca 0x386070801481b7 0x52071c0e30029 0x121c00a40e981d2) (w 0xe6e24880148733 0x521d1c4970029 0x117c00a43a7892a 0xff624c801487ab)) (q (w 0x5220bc4930029 0x1c07b4015886e 0x3600680f6800f 0x3da008c01101ed) (w 0x77c16440f78912 0xb3616a82cc8843 0x39220fc2db083d 0x121406d40e583be))) (q (q (w 0xe660e7839881b7 0xe6a07bc4e901ed 0x13dc1d1439b89da 0xe9e27a83a68747) (w 0xff21eac46907a9 0x13c420b43fd89f2 0x562208014882f 0xeca21bc2150ae5)) (q (w 0x740cb44418796 0x3400380e288bf 0xbdc17c838088d3 0x6e409c813085f3) (w 0x2c0348131837a 0x121e2a8822c890b 0x99e1a08267068d 0x6521e0c3c10539)))) (q (q (q (w 0x1c1d04489820e 0xd0a248c00d0022 0x10c0604493847e 0x11c0ff822a892b) (w 0x126612585a2892f 0x2f2220c441052d 0x8541c444f9811a 0xe1c0e643898636)) (q (w 0x16d604b80bc8ae7 0xd822f1c01d01bd 0xacc0e083838706 0x13c06045e58696) (w 0x17a605482a28bcf 0xe0618f831d0701 0x9fa193c31b064d 0x12a424845eb803e))) (q (q (w 0xbee08682fa8923 0xdb22f6c211052d 0x80413e436d8636 0xac00c837e8403) (w 0x57c1de822b044e 0x57e139827700c6 0xd821dec21b0545 0xaf217dc35f05f6)) (q (w 0x17be1b785418a82 0xef22f8c0a90179 0x1d404543bd815a 0xbb410682e88be7) (w 0x165e2cb82ea841b 0x12122fac0670325 0x87c151448580d6 0x96c00580690bef))))))) (q (q (q (q (q (q (w 0xae40f9429f853e 0x35405e41f38576 0x5c215dc0990573 0x17e60cb819502f6) (w 0x10c2e945fb820e 0xa822e9c0c304fa 0xbbc173409b8136 0x17fe0b481968bfb)) (q (w 0xe82121c2430931 0x153414d449982d2 0x9142ea4601857a 0xd9e1b383408c07) (w 0x6e2302c407057d 0x8dc193460782d6 0x101e2038328864f 0xdba304c3bf04e5))) (q (q (w 0x14a415e460b8696 0x78c20a83528a53 0x105612a827a86a7 0x183612b80ab0549) (w 0x26a06ec39f01b9 0x98c12e409b84ae 0x9d61228274873f 0xfea307c24504e5)) (q (w 0xadc1ef46118772 0x8f420385ae87bf 0x184e15b85ee880f 0x185615b80cb0bdd) (w 0x128a1c1c34b0705 0x4141644617850e 0xafa164c12b0296 0xcb40a44619856e)))) (q (q (q (w 0x4a40dd461b8626 0x11fc05284b48c3b 0xc4049847e8c3f 0xc6c18984c28c43) (w 0x188405e46238632 0x844311462181a6 0xe141db83290452 0x189e02a849a8c4b)) (q (w 0xca4095831b0985 0xafc1ee83850c4a 0x112c3108463056e 0x131411e8151050e) (w 0x2842e5804306e6 0x10ec3138545096a 0x9c42aa849b00a2 0x131c30684bc8653))) (q (q (w 0x11f41a8834b0b46 0xd46108805f097e 0xddc073803f00b5 0xfbc086819b0396) (w 0xbec1af836107da 0x7dc0fd81fd06a2 0xec41d2822b0452 0xf8c1eb83db06fa)) (q (w 0xdd411c83250582 0x12fc23e84b70992 0x12d405085cb00be 0x16e09584c2807f) (w 0x101c1ee831b0c4a 0x131411e81510b5e 0x10c194803f06e6 0x151425a80a10b96))))) (q (q (q (q (w 0x126c028843b0c4e 0x2f40498462807f 0x15d2065c0c50196 0x12f413f82ad03ea) (w 0x24c051806908c6 0x12ec06582390086 0x1514028843b007e 0xbf2073c49b00aa)) (q (w 0x9ec13f828103ea 0x66e09581bc821b 0x8a410a84c3096a 0x94c25e83d70762) (w 0x8e4065810d00d6 0x39c02180510876 0x12ec24d80550a8a 0xaac15f40e7807e))) (q (q (w 0x94c25e80e70397 0x10c11c80cb021a 0x1542a280510876 0xfe01f84bb0936) (w 0x12d2065c0a10969 0x43625e80e78152 0x7de046823f0532 0xd240ac818b000d)) (q (w 0x52c0d9811f0362 0x12d430a8375029a 0xa440438083083a 0x126c06c861f0382) (w 0x152c0fb827b0502 0x130415b82bf07ae 0x16401f80c1018a 0x12d2041c4630196)))) (q (q (q (w 0x20e041818b812e 0x52416481b3068d 0x179411f849b098e 0x1324146819d0b7a) (w 0x31404684b906e6 0xacc0a780d70896 0xc0578463097a 0x10ec01f80c101aa)) (q (w 0xa6a0d8c00501ce 0x152c26181f7842a 0x18640a483d70256 0x6c426282370936) (w 0x2340018005015e 0x118c159814f018a 0x30407384bd01aa 0x187a073c43b007e))) (q (q (w 0x1862073c0e70196 0x8fc11b82990a9a 0x12ec1b9827b098a 0xa0414682870992) (w 0x31406b844b011a 0x30406a84630566 0x7320d8c43b007e 0x188a148c19d0382)) (q (w 0xdc424d831b00b6 0x13241b984c50382 0x109414d82110522 0xf5c1ec83870a96) (w 0x2bc0d882bd07c6 0x112c04682950566 0x39c06a846301ae 0x10ec065861f0006)))))) (q (q (q (q (q (w 0x43401f80c1018a 0x39e11c82be80b7 0x4620d8c08300b5 0xa6405a8027063a) (w 0x10940e085bb06e2 0xf5c1ec838d0a96 0x12fc23e80e707c6 0x62c2314027802e)) (q (w 0xa0c1b984c5004e 0x8e40d884bb0aaa 0x32c30f805b011a 0xddc1c78070804f) (w 0x91c120861502f2 0x2d401e80b30b7a 0x70415e83e3071a 0x62c23180d900fe))) (q (q (w 0x23423e84b70976 0x187c00b805b00b2 0x20a013c0270196 0xaac02d80270472) (w 0x173401f80c1021a 0x9e01f80c3007e 0xa9201ec12f0379 0x5f40de403f8152)) (q (w 0x3423f40718376 0x16f2041c4c10022 0x1c04140cb855a 0x43616185fc8107) (w 0x15da0c5c15b0291 0x5320d8c60f048a 0x52a141c14b0a8e 0x3f4174415b82b6)))) (q (q (q (w 0xb2610a830c8523 0xa5a17dc2390b85 0x180a18ec2bd0a9a 0x180a194c1fb090e) (w 0x8721a8c2450782 0x87618b8311044a 0xd02041c4c10105 0x9f20b3c16706ae)) (q (w 0x19c0db4357803e 0x5f40e3435f8376 0xdf61cf827c86ef 0x9ec1c7c20b0409) (w 0x40c0ca43c184fe 0x9ec00f838e87db 0x7c176438f84fe 0x99415143ef803a))) (q (q (w 0x2ca203c3e104b6 0xc5a037c08f00de 0x8aa112c311044a 0x8ec195444b83f6) (w 0x11f615b82bc88c7 0xa6a243c3210621 0x120a25cc2ad0ba2 0x12fe26a800d000e)) (q (w 0x302260c0a90379 0x152420844c380aa 0x132614285bc898b 0x5240a380310bc5) (w 0x153600884be8a8f 0x151a2aac0a50375 0x15621afc1bb06be 0x4040cb4547827a))))) (q (q (q (q (w 0xd04133853c8ab3 0x1026204860a8aeb 0x12e22bbc0a10185 0x3822d7c2150472) (w 0x51c0a5812100aa 0x21c060412182aa 0xd822e6c27b0b77 0x4e40dc43618a52)) (q (w 0x85416f4529837a 0x83410145d18472 0x17f60c181b68bc7 0x183608a8111028d) (w 0x18122f3c0d70bcd 0xe942ca4619855a 0x132612284c88c3f 0x87a297c52f079d))) (q (q (w 0x135a310c2a50446 0x7d40fd82ef0af2 0xec41d2822b06c6 0xa1416083d707b6) (w 0x10f413d8239099e 0x31406b80870086 0x137c0cc80bd0186 0xa0a311c49d0352)) (q (w 0x188a312c14d0246 0x189e0cb816900d6 0x18a60de81270909 0x68424e85290921) (w 0x14a6313818d034a 0x15de0de81430aed 0x95426782850ba9 0xefc212860b09ba)))) (q (q (q (w 0xadc15f83d707b2 0x1822315c23f0382 0x8e4315460983f6 0x119406284d709be) (w 0x10f405e862301a6 0x40c2bb80c300a2 0x6a4313818d0a52 0x15de02a80c28a53)) (q (w 0x7ec17785790735 0xe94115836303ea 0xb041eb83db0762 0x3142a18239050a) (w 0xff400a80bd0aca 0x10c02a805300a2 0x14a40d481990186 0xf6c1d285968af3))) (q (q (w 0x12cc10084030582 0x100c0fd82fc8b2f 0x165c255827d0946 0x165e021801d003e) (w 0xa9c15682a30949 0x6fc30584b08c47 0x12cc0de81bb02d6 0x12741d081250352)) (q (w 0x10940d281a10922 0xd431182bf07b2 0x10e411c85970742 0x34c06b808708c2) (w 0x6a40cc80bd018a 0x9c06185790a52 0x14a60bd85fc810f 0x5122bcc23f0b79)))))))) (q (q (q (q (q (q (q (w 0x5320a2c1150222 0x188e01385fd8202 0x10f423285af09a1 0x294053862789b2) (w 0x28c313462b811a 0x159a313c08d0142 0x105c1ea84830b5e 0x2343158627002a)) (q (w 0x1816302832a8c4f 0xbc411e80d1055a 0x135c21e846509a2 0x24c05184df09b6) (w 0x1864268462b8142 0x254053832b08ca 0x120c178823d01a2 0x137c26d84d7087a))) (q (q (w 0x63408181b70c56 0x16440a7815502a6 0x21c3118149029a 0x189a0dbc0270352) (w 0x3440ed8097062e 0x39400a80e90906 0x7e408c84ce81d3 0xa6426b838f03fe)) (q (w 0xec42a581030456 0x84c10b83d7032e 0x8e415684b9057e 0x10f423284d101a2) (w 0x28c03484d30902 0x3a4050809300ce 0x14c02a8043011a 0x21c0db802700a2)))) (q (q (q (w 0xa042bc85ea81d3 0x8e426485970946 0x16a406484b1055a 0x664027801d0872) (w 0x9c0d484b3011a 0x2941d085e1094a 0x127404b84610142 0xafa08cc0e9010e)) (q (w 0x152c1eb85e70b92 0x187c1a141b78532 0xaf425883db02d6 0x17342518403048a) (w 0x6a42598199047e 0x3342f084a5055a 0x127404b8461004e 0x3340db8213810e))) (q (q (w 0xe842308119055a 0x129405280a1012e 0x23407485e1093a 0x17f42b240e9810e) (w 0x173403484bf014a 0x4208cc1a50342 0x15920dbc0a109aa 0x29408c823d80aa)) (q (w 0x6840d281b7097e 0xab406684c88233 0x146423785090a2e 0x124408080070b52) (w 0x464245847b0657 0x12fc05280a9012e 0x3a407b8491036e 0x6a40d08087011a))))) (q (q (q (q (w 0xcaa074c027034a 0x38425f80a9012e 0x23407b81b70916 0x100c2de4119806e) (w 0x23410982ad019a 0x25c23080a9094a 0x6940748119023e 0x21c01381a10352)) (q (w 0x10e406485ae836f 0x118425681b7009e 0x25c093811f094a 0x3a408c808d0152) (w 0x9c0d081a9034a 0x1540a540c9810e 0x32424e8101036f 0x6a40d28119026e))) (q (q (w 0x3a404380270342 0xe942ca83448193 0x132421083db09ba 0xab40668103057a) (w 0x2340cc8625050a 0x127409184cf09be 0x6840d481a50232 0x11940348067004e)) (q (w 0x120c05184d10126 0x21c07480370192 0xcae0a181968427 0x127424180670426) (w 0x3a40438027006e 0x47c1d042138192 0x46406482130142 0x9c0d281a90342)))) (q (q (q (w 0x32604380e9006e 0x8400e85bb04f9 0x2840d980e1032e 0x2ba08cc56d006e) (w 0x5c406985cd04a2 0x142ac84c300aa 0x50c2e640af8342 0x15940338069032e)) (q (w 0x32408c849d015e 0x21c01380e9006e 0x65c0818204810f 0x9fc13d820b00ce) (w 0x2be24e856500d2 0x3261c7810300ad 0x137c0a981a3097d 0x32c06c828d00ba))) (q (q (w 0x1194043844d018a 0x9f400d82050412 0x254005808d010e 0x44401880c1005e) (w 0x127408183c1047e 0x6e05780a709a2 0x134400d82810195 0x2341e0823f08ca)) (q (w 0x30406280a7012a 0x127408180af0062 0x112414680ca8037 0xbe25984a508c2) (w 0xdc00d814d0939 0x36200dc0af0062 0x14405e805d810e 0xbf2057c01b0186)))))) (q (q (q (q (q (w 0xa040fa80d38472 0x1ac074c27b04fe 0x3140218103032e 0x30c028843d017a) (w 0xe5404885bc8233 0x85c2d180010552 0x7fc0fc83b10452 0x8e416080d307ae)) (q (w 0xec41eb81ca8343 0x8e40d082810ba6 0x8fc12980b109a2 0x4641c784d7015e) (w 0x132c2698481087a 0x14405e80c50086 0x30c029856500be 0x65a00dc49d0036))) (q (q (w 0x12740d6810102f6 0x6dc24e40af810e 0x2bc08cc1150222 0x189425f40af8036) (w 0x68c24e810100aa 0xc0028119015e 0xab4232401b8036 0x4661d88228815f)) (q (w 0x12d20d0c215044d 0x14c00a401b8036 0xdf20e5c05500a2 0x30a0ffc41d0042) (w 0x53202dc1cb00b6 0x404104c1970366 0x29402d85650427 0x16e00d81cb0186)))) (q (q (q (w 0x5a40cb81430379 0x1de03b827a8553 0x30c02882a90875 0x16e00d805b0142) (w 0xaa605085650add 0x17602d805900b9 0x15b407085ff004d 0x25c2bb80c30286)) (q (w 0x17600d812900ba 0x3041cac0550a89 0x8f406043a58ab6 0x1742ad83a5047b) (w 0x2f202ec01b0252 0x156c1d2823d014a 0x14a40d5423d8036 0x6c02e8395028a))) (q (q (w 0x1542fe4145810e 0x1742b581450aca 0xaac2de41458036 0x16c02180e88357) (w 0x284061823d018a 0x6f202dc1450036 0x514050805b00d6 0x129202dc01b00ba)) (q (w 0x9f406282810356 0x107401080c1047e 0x2a40508565003a 0x6340de808d014a) (w 0x17602d849b0036 0x69c24881c501b1 0xe0a074c49b010e 0x1294258828d0556))))) (q (q (q (q (w 0x21c0cc84b30892 0x12c074c0e9037e 0x98c13e801f0aca 0x5ec2ff85a904ba) (w 0x6c0d780c3017a 0x51602d849b032e 0x12e025804f0ac9 0xb040d5c4c50671)) (q (w 0x10e4258834b0472 0x7c13e82810966 0x124401a81a70aca 0x36405b81c50546) (w 0x5742d4823f028a 0x12c05e80c502f6 0x17fc0cb81af0186 0x16c24d801b010e))) (q (q (w 0xd41f080e8828b 0x51413f801f0aca 0x6bc05e80c30096 0x5ec00d85ff0b52) (w 0x3a602d849b032e 0x51600f837d0bd5 0x8cc1c580490455 0xa6c10b824306f6)) (q (w 0xaf41eb83b10a96 0x118406582ad0496 0x127c23c84a50962 0x9fc14081f5094e) (w 0x12b2065c01704f6 0x103419d82c5062e 0x11841568299079a 0xb2c25584a50962)))) (q (q (q (w 0x7b413185b90402 0x8fc12e81e903e2 0x159406c80590196 0x23405280a9012e) (w 0x16a406080c3018a 0x65c0ae801b0bfe 0x16c24d808700ba 0x2f405c80d88197)) (q (w 0x7c2b280a5005a 0x98c134826504fa 0x2a40dd402d8096 0xb6016825c835f) (w 0x9fc00f85550ac9 0x3a406581af005a 0x6c02e85a90bfe 0xb602d849b010e))) (q (q (w 0x176019801f0ac9 0x6cc2b2841d032d 0x9fc02e80c3014a 0x30c06a80c88197) (w 0x156c0b485ff00ee 0x32c002800b0142 0x18a420d849080ef 0x17fc088849b02d2)) (q (w 0x126c01680770142 0x326043801b00b6 0x3cc09d81f30171 0x6b424880d9051e) (w 0xd2c0d540cb810e 0xa9c25884b3057a 0xa4c0f380410172 0x69c06c8281018a))))))) (q (q (q (q (q (q (w 0x5ec03980cb01da 0x65c074825d02ba 0x9f400e82630b52 0xcc025805d0aca) (w 0x8fc2b680bd0186 0x16c24d802d00ee 0x10606480870036 0xbe0628087005d)) (q (w 0xd9c24881270841 0x98c12e802f0346 0x8400e827d0182 0x15940cb81070222) (w 0x29405480970366 0x8fc0648041011a 0x21c24d802d00ee 0x8b200dc05b0036))) (q (q (w 0xadc236402d8882 0xd2c222402f8556 0x8e0fd80228083 0x87202dc3c304e9) (w 0xd24249405d8256 0x52c019813280e7 0x45408880ed0c1a 0x9cc2a8822680ef)) (q (w 0x32604f82a08173 0x652065c5750325 0x21c04440e986d2 0x137c145844c8113) (w 0xa14143845a8277 0x79e14684528357 0x141a0f9c06b02e1 0x150a0d5c1ab03ce)))) (q (q (q (w 0xcc0a341e78aca 0x816102827c8403 0x79a100c2010295 0x87606180a50142) (w 0xa72119c0530b05 0x8f610a82c50a5e 0x7ec11e805d09e1 0x40c27b839b048a)) (q (w 0x150c0ee856f0b62 0x28415480df01ca 0x23405480a50ace 0x90e061823d81f2) (w 0x11a2125c1df0599 0x16040c042698022 0x9d600285fa8303 0xe02147c2d306a5))) (q (q (w 0xb3c17c429385a2 0xa7e1ce829e8537 0x1532134c0f704d1 0xd6c1a042a989aa) (w 0x4042fc42cd84ce 0xb4602180c2859f 0xf02169c2ab0991 0x6c0c9856500d6)) (q (w 0xf64212859a85f3 0xd060b681968673 0xd4e11f82c30689 0x836174820d0609) (w 0x42182c2370045 0x17d405e435b8b66 0xdf61a5861486cf 0x37a19ec33d0595))))) (q (q (q (q (w 0x18021c0c1950202 0x89419142ad855a 0x178c17642258622 0x242b685428647) (w 0xe561a585048707 0xd121cec01b0325 0xb4c1d143458692 0xe960b5857485a7)) (q (w 0x3921e1c4990325 0xb54003800d0022 0x10ee0b0826887b7 0x1702220c01101bd) (w 0x15242e043398672 0x166c1bc826c88a7 0x6ec0e2843a84db 0x5840da4379837a))) (q (q (w 0x82c13541b58386 0x70e13d827f0ada 0x6d2135c01d0329 0x4fc18841b5813a) (w 0x3fc21d413f844a 0xdba22dc193032a 0xb8a039c29900e6 0x7ec0af446983f6)) (q (w 0x14a430683da82bf 0x68c0d383da88db 0xba408d845a88df 0x17742df449381fe) (w 0x4400380e08933 0x44003839a8973 0xa8225fc511001a 0x70e12882230386)))) (q (q (q (w 0x4bc18b833d0379 0x16fa111c3e1015a 0x4fa19ec3a506ca 0x146a09fc311065a) (w 0x8ac11481fb042a 0x7740f281808453 0x5ac1a1418183be 0xcb62c2838083cb)) (q (w 0x1440c543658466 0x3c6078859e87c3 0x3ec29480870359 0x4fc262c14706ca) (w 0x12ec26784a30256 0x132628082c309c6 0x89409f814106bd 0x11aa112c12b0622))) (q (q (w 0xd7e06280cd0b6a 0x524080803503cd 0x2a412c44f1828e 0xb3227bc5390372) (w 0x16c413384f70312 0x133c25d85bf02d6 0x132416285050a23 0x4f424544c98586)) (q (w 0x6441b284f701f6 0x5ac2d8833d06aa 0xb1428281670b7e 0x133c25182250a02) (w 0x138c26483730976 0x7c19141678586 0x40c19782ed0296 0x3b4249432f8a7e)))))) (q (q (q (q (q (w 0xa42106c103041a 0x40c07442918602 0x12ec25183018a7e 0xcf60b384ff0586) (w 0x13f425d820d0945 0x133c0b384ff0586 0x128a106c325067a 0x83428184bb065e)) (q (w 0x59e161816709fe 0x2fa106c12308dd 0x4b40a440bf80a2 0x13ec04d846a864b) (w 0x26e15382ab056e 0x1142111c21b0445 0x4042d4432f812a 0x66c05080a50a86))) (q (q (w 0x128c25d84cf02d6 0x1542ff8542867b 0x12ec081857b049a 0xd5625184cf0256) (w 0x89409f83730989 0x4ac19e83550596 0x128c25d84cf09c6 0x108408185a8827f)) (q (w 0x128c25d84cf0a22 0xcf60438192844b 0xcdc15e815d0356 0x108c216842f0a92) (w 0x56427843378c16 0x4740de837902d2 0xcd4207858f061a 0x324151823f0422)))) (q (q (q (w 0xadc27d846b013e 0xe5419b82a70556 0xdcc28382250a0a 0x128c25d816709fa) (w 0x133c1af813f0a02 0x4fc19c8500844b 0x89428184cf06be 0x150c00e85a8866f)) (q (w 0x26c0de81290186 0x27c25184bb02d6 0x11ac26782ab09f6 0xcac061409b856e) (w 0x141419d815d037a 0xf241fb809b081a 0x324151823f0422 0xadc27d846b013e))) (q (q (w 0x140c19b82a70556 0x12ec2678167044a 0x26e09f85010946 0x150a09fc1430485) (w 0x21c07841678aee 0x4a40b48166844b 0x11ac04b81bb0372 0x26c0df84cf0382)) (q (w 0x30a04dc4a30976 0x5442314167811a 0xd1c13382588657 0x10941e58072866f) (w 0xd56162833a80e7 0x6521afc11b0bb1 0x2741bc436581f6 0x6f409c81c68797))))) (q (q (q (q (w 0xaac1b743f78372 0x5260a9814888a3 0x54e0ab80fb0295 0x55e07b800d0971) (w 0x12aa0c8c0df0321 0x124e25284b10c06 0xb9a25cc2370c09 0x6420ecc1df03b2)) (q (w 0xe4c048419181c6 0x344219439386f6 0xefc0af4433819a 0x441d3415f8762) (w 0x102a25dc00d000e 0xc42205c1fb058a 0x4dc0ab44c58282 0x13261348336826f))) (q (q (w 0x1322278c5f30325 0x1232264c01107b6 0x46008800d000e 0x4225dc5150975) (w 0xa1c22b40118a12 0x9fc01083c089ef 0x8e408c44fd832a 0x1c220411987ae)) (q (w 0x1342003c00d01ee 0xa1c267400d815e 0x12240c840af889a 0x29c2c081c281ef) (w 0x3c1c141c384a2 0x876138821c801f 0x1262197c0d5065d 0x4c007438382c2)))) (q (q (q (w 0x541be83fc801f 0x101a009c3a307aa 0x7b42fb4015806a 0x996310825b04ca) (w 0x7fc10e437d802a 0x13f205dc0bb0152 0x15920f9c19303e6 0x304018836704d6)) (q (w 0x2c00a41ff817a 0x4ee09d84ce86cf 0x133a1fec16901c5 0x406e4441850a) (w 0x404029821c81bb 0x6c0b481950702 0x1226138800f073a 0x137a24cc0d30879))) (q (q (w 0x6c0ff44418882 0x140608f8156899f 0xc92282c0fb0401 0x44c0844325809a) (w 0x72430584588227 0x3440e54459833a 0x10841c182cc8397 0x141e0b585270707)) (q (w 0x14460b585a50b51 0x30228bc1690b4d 0x6420e5c0c50396 0x6460c080e5074a) (w 0xe96155854108a1 0x11460cb806b0bf1 0x21c2c2856b0a85 0x149e24482850356))))))))) (q (q (q (q (q (q (q (q (w 0x6ec0dc816901c1 0x28404b83d48a5f 0xa1413d809a8a73 0x28c2b245418502) (w 0x151630483d68147 0x6f22a6c2a7057a 0x112a2a8c12b02d2 0x2140d6444b8ae2)) (q (w 0x65c03680fb030a 0x5b412a8531082a 0xaf42ab849280db 0x141c01784030946) (w 0x85417d40858ad6 0x12b4251843903f6 0xcbc2b584ab0806 0x162c0614185810a))) (q (q (w 0x141c165818504ab 0x6d40aa8010830b 0x4a402982330b26 0xdd40428185094a) (w 0x7a413182048023 0x14441c7808584ba 0x4400580c30ad2 0x136026818a8023)) (q (w 0x15920c2c5170741 0x9141aa418b8a2e 0x6160088184836b 0x16141ea81c10025) (w 0x30c02880d9010e 0x8e41144205817a 0x11641b083950082 0xec4212804300a2)))) (q (q (q (w 0xaf41eb83d90186 0x149c10285890556 0x61424481850022 0xc5c0ed80e28083) (w 0x8162a8812b037a 0x4416581850082 0x6f409583828023 0x46008851102d6)) (q (w 0x10c02880d30885 0x149c27d80c303f6 0x4428584a50912 0x10604283c08023) (w 0x1412042c0110939 0x15a4042418582b2 0x3ac07182cc8453 0x7241b040eb81ca))) (q (q (w 0xd2c15583a50393 0x26c142823389ba 0x97611482f90022 0x10c02881fb0931) (w 0x120c036809b0186 0x8a4042825d09ae 0x1b42b242638022 0x26c142826280db)) (q (w 0x8a4042825d00da 0x56407d814680db 0x4403684d0810b 0xec00584068023) (w 0xee21381af0a5e 0x1672036c61d0a5d 0x86c203405780ae 0x9762a882050453))))) (q (q (q (q (w 0x81611182050315 0xcd4131c19d0851 0x3242c4823f0892 0x184c2f78461054e) (w 0x12b425582c50696 0x4440d640c98962 0x16140cb841b010e 0x87c0f6825b02d2)) (q (w 0x7b62b582a10546 0x4c06c80870b09 0x30c02881ed016e 0xec0df80c90ad6) (w 0xe82009c0110be2 0x11841de82bb00ae 0x6fc2f78613054e 0x15e258803b0696))) (q (q (w 0x15a0f6c00b0451 0x44165801304ba 0x32401985c48027 0x4424480c30316) (w 0xd2c2f740578026 0x4c10280568193 0x13c2009c2cb0022 0x9ec0ca824f0226)) (q (w 0x1124201801b0b12 0xcc06140578502 0xa3402b80108227 0x4e00985270026) (w 0x7240644057893a 0x98c22640c98696 0x119411f8589066a 0x32415382b70542)))) (q (q (q (w 0x137426c834b058a 0x8e421e418b89ae 0xae404d81fb0b86 0x1194108821b05f2) (w 0x32415382b70546 0x4c0c584d709ba 0x15a42b240138022 0xa1404d82810ac6)) (q (w 0x4e00880570026 0x15e11f854d09ad 0x22e105820f0115 0x120a064c5070321) (w 0x38c065418b8ad2 0x1274213856901ca 0x4c15082570192 0x107c0f241c98022))) (q (q (w 0x5ac06481b904ae 0x4c0e4849d0193 0x9bc29e41b98022 0x8160b685310686) (w 0x26a0c5c0c90316 0x62c128844100ae 0x7240dc80110192 0x4e05280118026)) (q (w 0x28424682d30a85 0x2842b24057811a 0x4e008801300ae 0x4e009823309a1) (w 0x4c14280410135 0x1a42a040578016 0x15c009828503ce 0x29c2cc40138022)))))) (q (q (q (q (q (w 0x28a064c0a900af 0x32400940a3814e 0x13431340138022 0xdc20282cc809b) (w 0x99c03482590aca 0x440b585b10b7e 0x132064c4210026 0x120c04a804d806e)) (q (w 0x62c03380ca8317 0x4c0088375093a 0xd1a064c0c90842 0x42065c06700d2) (w 0x6e624e80c90152 0x32c0c580ad0321 0x4c0dc80110842 0x14d2064c3750192))) (q (q (w 0x157c2c381c70a52 0x64401c8037013a 0x324008849d02d6 0x145c24e409d8026) (w 0xdc30d409d813a 0xcc201cc0390062 0x554190852d045e 0x3ec0f483db0606)) (q (w 0xd240cc81870a7a 0xd0c0c981970a82 0x3ac03380690196 0x32404e80390302) (w 0x461ba80110026 0x33429c40138b96 0x44009849d014a 0x30402884328073)))) (q (q (q (w 0x4c06281cb0126 0x6ba008c0390022 0x45428040138226 0x119201cc14b029a) (w 0x140a2409d8382 0x32e09481bc8193 0x3ae00580ad080d 0xa8c12980350ac9)) (q (w 0x28e05183c10186 0x9b2089c19d0bc9 0x2941d3414582a2 0x7040a241818142) (w 0x11340638464828b 0x46608c82be830f 0xc2419381f50219 0xec41f983850342))) (q (q (w 0xc6c11b84230856 0xf22086c2150b36 0x8ec0a2418b842a 0x6461b984de828b) (w 0x14da098c16f0261 0x166a01bc607006e 0x27c1bc416f854e 0x68611b82c0813f)) (q (w 0xa4a0dcc0970571 0x29401e41c184be 0x5fc0328170807b 0x5c611b82fc80cb) (w 0x21c2c2856b0701 0x72622f85a682ff 0x5ba0e5c23f03c9 0x7c175416f837e))))) (q (q (q (q (w 0x5a400a80e283cb 0x2a401d8139037a 0xee11c8118802b 0x90a08cc10305d9) (w 0x85401641e78202 0x83e1a585a08417 0x28429a80bb0329 0x87e26780268437)) (q (w 0x8a615382110075 0xa72117c22f044d 0x10c0b34233848a 0x176a121c32906a2) (w 0x19c06141d983b2 0x1ce1598072849f 0x11f2091c1230291 0x8c41d641498b1a))) (q (q (w 0x60c0c94231846a 0x3ec28a843b0976 0x9460808180846b 0x7ec15982450415) (w 0x140c02180150a1a 0xc4429084890186 0x9442d585230596 0x50409c81c508ea)) (q (w 0x147408084f5046a 0x13d403640158206 0x4040c080150202 0x12ea0c0c195002b) (w 0x60c0a3860d027a 0x4f60c08129002a 0x13d40a6803100d9 0x54094813d0006)))) (q (q (q (w 0x1b610a82428063 0x58400a80550071 0x5a41d385150302 0xfbc2bd40318062) (w 0x540188196827b 0xc603382a4802b 0x2c05584850c41 0x2ae09785548017)) (q (w 0x9a20c0c2370a55 0x49c189415582aa 0x82e30b8448838b 0x8aa11ac12b0621) (w 0x106c0ab423b8476 0xfbc31242438222 0x94608183230006 0x15720f3c1e70a65))) (q (q (w 0x16ac09c824307b6 0x4460c1811102d6 0x38407281dd0b61 0x65c08886068307) (w 0x15da088c16b0326 0x69c0ca42578152 0x96e052853884b3 0x7b212ec0050a2d)) (q (w 0x29400941ed8152 0x461ae80108027 0xd9a0ffc21b03fd 0x28405d421b815a) (w 0x436155810c8177 0x137a056c0ad0195 0x175a065c44d033a 0x6742954263821e))))))) (q (q (q (q (q (q (w 0xb24308822c833b 0x5560ac815484cf 0xb2c19d815d0aa5 0x682134c3330586) (w 0x76c18b426d8a8a 0xc520edc12b03be 0x372137c3770282 0x46c21d406180c2)) (q (w 0x3c416b8195032e 0x1416740f1832a 0xcdc0348110850b 0xfda034c16b0b62) (w 0x824061428d8836 0x8aa104c0550202 0x44c259422b8086 0x12ca089c4610892))) (q (q (w 0x152c17f84230c16 0xacc1c48297095e 0x12b4230857d042a 0xc8c10482748527) (w 0xdcc26d42b78206 0x48408684da8573 0x59426c809d0992 0x154c2d4801b00ee)) (q (w 0xa54125834107da 0x43608182d503be 0x1540a3854708d9 0x13740ca85330256) (w 0x9c081810d058e 0x72c1d4410d83be 0x16ac1fb811d0312 0x8540b58037014a)))) (q (q (q (w 0xe840508130806f 0x12b42ef8107006e 0x127425882b3058e 0x77c161810d08c2) (w 0xe740344037804e 0x43624e84b102d6 0xd7c0ab81650aa5 0xc8c12885cf027a)) (q (w 0x14fc16b81190206 0x4c600d83ec8243 0x154c09bc17b026d 0x4f400f835f0296) (w 0xb5c09883230b9e 0x43408181190a7e 0xde14a8027006e 0x3c208cc131056d))) (q (q (w 0x46424e82e906d2 0x3c604380370666 0x12bc1b981ab0225 0x128c12284ad0712) (w 0x44e2be84610566 0xf41d080a10519 0x41c0c68113027b 0x46424e808701e2)) (q (w 0x10ea078c0370666 0xf4055812f098a 0x12a407f81070786 0xbb42e78322807b) (w 0x7a403a808a825f 0x44c0ec82e7067a 0x3c4097803d0526 0x46424e84a3048a))))) (q (q (q (q (w 0x174203ac0370666 0x87c06284610566 0x22c01e84ac8117 0x874021804b0872) (w 0x6c2c28195020e 0xccc08c849d00ea 0xe7c13f403d806e 0x16140ca82e504fa)) (q (w 0xeac2f640758036 0xcec05584110b0e 0x116c083815d0786 0x4f2045c1950326) (w 0x3c624e8107031a 0x12cc18c81c508dd 0xa5c10783710422 0x10bc1d584190846))) (q (q (w 0x65c0ae833b0822 0x664043844901e2 0x15f416a82c30116 0x91412584610566) (w 0xf424e80750946 0x1d601b82950666 0x53c26f820d028d 0xe1c20c81cd041e)) (q (w 0x9141348413085e 0x27404d8187089a 0xccc12580870332 0x17fc02a80e48117) (w 0x9340ca808b0a66 0x92c03a81030262 0x9c01b8333007a 0xf61258118806f)))) (q (q (q (w 0x934299805501c5 0xf203ac19b0aa2 0x15fc04b80750b52 0x154141408b8206) (w 0x56c21e40e381ca 0x8b4118804709b6 0xe4c1cb81fd044e 0xee41d581f70122)) (q (w 0xb24120824707f6 0x14c2bd811d07f2 0x48416180e3004a 0x136401e82150682) (w 0x132c26984810206 0x482012c1310136 0x1ec13c4047858e 0xa6410b839303fa))) (q (q (w 0x10441e383ab052e 0x914072826900be 0x11c26e811904ea 0x9340ca8087089a) (w 0x1204265809b004a 0x2c408181310116 0x1ec10b8392804b 0x16c18e85bd00f2)) (q (w 0x4941e54047848a 0x161422d80f701da 0x82c023405b8036 0x44405e84b1018a) (w 0x112423c849f0162 0x128c24e80970b12 0x12a424e805b00bf 0x9c01b80250942)))))) (q (q (q (q (q (w 0x98c09b40258556 0x5340a58381032e 0x15408084cd09aa 0xde04980950906) (w 0x112c15f405b8186 0x22e155823901a2 0x15421e82f90136 0x135c02d804300a2)) (q (w 0xdc2b484b5004a 0xa1c0234037896a 0x10c421a843f008f 0x26c155808b088a) (w 0x6e42c484890162 0x2f406280c30086 0x16e01b80970222 0x17fc045c13f0379))) (q (q (w 0x44428f409182d2 0x13fc15580cf008e 0x115c012848f09d6 0x9c244805b0b12) (w 0x940588037012e 0x11e168802c806f 0xfd41f4818b0215 0x78c1d983b507e2)) (q (w 0x10c144828b045a 0xac416280c300da 0x7ec1228047055e 0x40411e405b842a) (w 0xeac14b406d832e 0x6d412282150822 0xe6c2a183a3082e 0x30a058c15d02d2)))) (q (q (q (w 0xfdc20d818f0286 0xb2c02e80b1037a 0x34624482950222 0x16a402e80b100d9) (w 0x344050823d01ca 0x122401b8025052a 0x15410940b18566 0x2c402a80c30162)) (q (w 0xa5401780468163 0x11cc10a824503f6 0x444165847700ba 0x1224235856b052a) (w 0xd3c030402f88e2 0x9e419a833b0052 0x153c206822d0592 0xf3c1e683b70b1e))) (q (q (w 0x91410a82c5053a 0x16a40f3847708e6 0x96c00b810100aa 0x11ac0fd802f011a) (w 0x2c4238845d08ce 0xdc01284890ad6 0x1342b44017804e 0xa3a017c3070006)) (q (w 0x4d410382c50536 0xdbc13081790442 0x10dc17182e106e2 0xfac21180b3016a) (w 0xf3c2a5838d076e 0x59c0fd81f707a6 0x3e408082f90136 0x132c24084d70506))))) (q (q (q (q (w 0x5b41a2404d860e 0x91421284dd06de 0x8b401683b3047e 0xbe4241809b03f6) (w 0xbc026804300aa 0x3423284b509ae 0xdc00b809d052a 0xc1c2108215018a)) (q (w 0x114c216402d804a 0xb419c84da805f 0x5c04e8295001a 0xba016c0c5006e) (w 0x5dc0cf402f818a 0x1fc0e682f105ea 0x10f406c815108c6 0x13606284d30902))) (q (q (w 0xbcc17a81c1052d 0x53c18984b90422 0xd6c1c08325025a 0x5cc0ce84df0346) (w 0x35c0a982a9089a 0xe1402680510246 0xf5c1ee83870a96 0xc7c2e0823707c6)) (q (w 0xbc1b8836f0632 0x120425a802509ae 0x3426684d50996 0x31401b809d052a) (w 0xbe00b802d09b2 0x9cc171835309b9 0xf5c1df83e50c1e 0x2bc0b181fb057a)))) (q (q (q (w 0x40417c84830136 0x54c154812d01f2 0x48c1f0815b01ae 0x13606284d700a2) (w 0x4041b9801109bd 0x13406c8087032a 0x3425a80250692 0xb426c8295006e)) (q (w 0xb600b802f09b6 0x31406b80e70879 0x342e384de809b 0x15240268373089a) (w 0x136c016836f085a 0xa5400680c5005e 0xb601b8017013a 0xdcc26d849502e1))) (q (q (w 0x26c0fd8037030e 0x133c057802509ae 0xbe00b84b5005a 0x53c19885a3045d) (w 0x73417782f709b6 0x137c06581490302 0x9dc12f807b005e 0xec41df806f0baa)) (q (w 0xf5c18c8387071a 0xaf430983df07c6 0x11942698481015e 0x7ec04e8295001a) (w 0x12d401684cf0136 0xdc0c3802509ae 0x9e2017c017089a 0xe342a780b30102)))))))) (q (q (q (q (q (q (q (w 0x6c414c83d3079a 0x14c060404d848a 0x21c26685310702 0x19419e4061896a) (w 0x26c0d882810112 0x18427c84dd099e 0x133c04d81fb005e 0x135c25a800d005a)) (q (w 0x9414a8037002e 0x29413583a0801b 0x126c2ad80bd0182 0x5e006849d010e) (w 0x8fc12284fd0945 0x30c0fc822a805b 0xa5c046808f0b46 0xdbc1a6802d0532))) (q (q (w 0xec42a58425092e 0x8e415f83d707b2 0x5c06280d70872 0x126c04385350962) (w 0x129c24e80250956 0x1184159857d08f2 0x2ac2564017801a 0x3b425181c70816)) (q (w 0x3e408483a10082 0x974135815d02c2 0x30c0168193032a 0x1274255849b052a) (w 0x9bc055402d8666 0x13c06c402f8066 0x844256802f0742 0x7ec122804700b6)))) (q (q (q (w 0xb40e4801b0946 0xb2c12e80c3017a 0x94255849b0666 0xacc24f84a7093a) (w 0x3423080170892 0x126c08884b0805b 0x34016802f893a 0x128c1f38468805b)) (q (w 0xb0c1ce807301f2 0x12c408683d10b52 0x118401284ab052a 0x1274016808d0afa) (w 0x132019c00d0936 0x6c0ff403783f6 0x23401980370946 0x5c22480c7005a))) (q (q (w 0x126c230857d0566 0x3424e80250956 0x10406480c2802f 0x127424d84a304ba) (w 0x17a016c02f0666 0x25c01682710556 0x3424d849d002e 0x532006c295004a)) (q (w 0xe8a00bc10500aa 0x5a4061805500a6 0xbe10483a2804b 0x19c05284b1098e) (w 0x244132403389ba 0x3428780ad04ae 0x12c40cd84c70912 0x284017403789ba))))) (q (q (q (q (w 0x12c42638037014a 0xce019802f89ba 0xcc017802509b9 0xb7a012c4b1098e) (w 0xa941508211054e 0x4040818010805f 0x45c08782ea8067 0xa8c0b781ba806f)) (q (w 0xf241858211023a 0x14406140478636 0x16e1638024809b 0x92a02fc33306b1) (w 0x5ac01240618666 0x19e19982ca80cb 0x92037c3d10049 0x14c401240738b52))) (q (q (w 0x206199829e80f7 0x17e2044c33304e9 0x14d4012408f8666 0x2762df80248123) (w 0x92055c33303e5 0xccc10d40ad8386 0x2ce19980ba8163 0x114205ac2050049)) (q (w 0xccc02040bb8666 0x30619980ea8083 0x92064c33303d9 0x60c01240d18b56) (w 0x39e088802481af 0xf2075c333073d 0xccc142403d8666 0x41619982b681e3)))) (q (q (q (w 0x92034c0690049 0xccc1be40258682 0x43612781968217 0x11fa087c00d0979) (w 0x122401341118aca 0x15b42b480de8227 0x3425240df8aee 0x48600684d08233)) (q (w 0x372091c2370b85 0x97c2ea40dd82ea 0x4b61df823702be 0x4be0f582d703b1) (w 0x15ea098c40907fd 0x18209ac5530366 0x39419141378a66 0x4be16a812e827b))) (q (q (w 0x5e09580170279 0x159c1198215082d 0xc8a09ec08d0142 0xdaa09fc12b00c2) (w 0x80c1ba81e900be 0x55408b80370b5a 0x11b40cd807107b6 0xc8c03080e50142)) (q (w 0x51c0298055025e 0x43a01bc055027e 0x17e0818143035e 0x17c0be84c1021d) (w 0x40c0a1812f000e 0x412003c03701fa 0x1c0138103026e 0x17e08580c2806f)))))) (q (q (q (q (q (w 0xdc08c80a90016 0x17fc00f80e48017 0x3fc1af811b05d6 0x116c061841b0922) (w 0x2c064849b0952 0x2e01b81190152 0x142200fc08908f5 0x10940234037801a)) (q (w 0xf5c1ec851507e6 0x33c14382bd06e6 0x4415384550a32 0x2a412b808102fe) (w 0x13a40f881ef006e 0x144c16284890916 0xb6c04e82d9046a 0xb5c29f84bf09aa))) (q (q (w 0x3d407780f305aa 0x3d407780830922 0xde22d801181e6 0x27a01cc0110071) (w 0x4412140478022 0x132c05480e68023 0x342724071896e 0x15a424f407180e2)) (q (w 0xaac27282530732 0x170c140827b06ae 0x35421f82390076 0x30c05e8043018a) (w 0x9f201dc1d303a2 0xe6420e802101d6 0x25c04a8093011e 0xec25b80710132)))) (q (q (q (w 0xa1c0bf844e8043 0x12dc24f84cb039e 0x10fc06a80be8077 0x25c01d80b90472) (w 0x8427084cb093e 0x860ea81d303a2 0x474095830d09dd 0x13cc21f858f07c2)) (q (w 0x9cc0918239078a 0x1224270803b0172 0x74c0e884cb093e 0x33425b81d503ae) (w 0xba2010c02108ce 0x5426d403b81d2 0x13e02780c2802b 0x15a00ac015095d))) (q (q (w 0x1c624e80bd0986 0x5ec0d640818242 0x23e0cb8083810e 0x642049c2950241) (w 0x10f4028815b0066 0xefc1eb82c10472 0x15a04ac49d096a 0x1440ad804d0202)) (q (w 0x36204ec49d096a 0x404c8391067e 0x11402180190186 0x92404e843d01a6) (w 0x120404a827304ee 0x8426b81fb018a 0x1004195404589a2 0x137c06582f106c6))))) (q (q (q (q (w 0x16403f80d8812b 0xe4404c804900fa 0xdec00080c30716 0x92402180190056) (w 0x9b40b883050246 0x24c2688045002a 0x31424084b503f6 0x601084d70102)) (q (w 0x44402080a701bd 0x3c40558163032a 0x127425a839d0036 0xcf4035802e8083) (w 0x10c24180af0472 0x1340618569087a 0x31424e80f100ae 0x204020809b0002))) (q (q (w 0x862000c121096a 0x78415a83af06da 0x4b40af842506fe 0xf6401580630032) (w 0x684091802307ae 0x7ec11b817104da 0x6a40ca40238042 0x26c05780228057)) (q (w 0xae409082950902 0x425a802b0047 0xae04080c509ae 0x12d4015801b0329) (w 0x44405681208057 0x12d4000801b00f6 0x48402b80c2805f 0x1ec1c080530202)))) (q (q (q (w 0x127425a8001099a 0x10404380228083 0x12740158101005e 0x426b8081018a) (w 0xcc24e4001896a 0x8e00084df096a 0x4011808f0329 0xc0425a4001896a)) (q (w 0x29c0614023893a 0x8c02d80e300a6 0x424e8103004a 0x8a2011c121096a) (w 0x14ec152843d0086 0x15c05d804d021a 0xf412681210906 0x20406280230112))) (q (q (w 0x127425a80010206 0x65404185528047 0x127425a80010206 0x1dc0ca40018046) (w 0x424e84b501f6 0x154c01884d08047 0x26c1878245003e 0xd7c00d860d00b6)) (q (w 0x1334011824d032a 0x12d424e800101f6 0x407d8258803f 0x2011c49d096a) (w 0xae24e84b506ca 0x31402281810029 0x135c12284d100e2 0x4ec226819909be))))))) (q (q (q (q (q (w 0x26c00084b5034a 0x137a017c02b0036 0xc6062844d0302 0x2140c281b701c1) (w 0x12d400080fb099a 0xc40404033893a 0xbc0128033002a 0xac0cc81a5022a)) (q (w 0x3ec00f84d70046 0x7e24e84b50002 0x15410080250905 0x407d81150296) (w 0x8ea011c49d096a 0x9a40fa840f076e 0x25426b832305d6 0x1540288023087a))) (q (q (w 0x46c09d814b0086 0x69c0d2801b022a 0x5424e800101f6 0x7c011c02b096a) (w 0x2d41488044803f 0x15c15282a1061e 0x26c090829500e2 0x69c0d2801b0276)) (q (w 0xcc09980050056 0x7c042818502b2 0x4076849d096a 0xcc0358196800b) (w 0x12d400080fb02b2 0x8fc0118005093a 0xd42b04001800a 0x3dc08c80058182)))) (q (q (q (w 0x64c250800102d2 0xf41268016803f 0x400f85850206 0x12ca00bc0010122) (w 0x51400a83730262 0x8fc1538313095a 0x10e40df814108c2 0x4c023803f0bd2)) (q (w 0x30c08c80350096 0x3dc07681250166 0xdc0ca815d00de 0xe740898585001e) (w 0x400b8271099e 0x3b405b8376801f 0xe8408480a30026 0x2cc061802d003a))) (q (q (w 0x44c2c281950122 0x413884cf073a 0x140004013801e 0x102c12a84ac800b) (w 0x128c00284a5048a 0x29403384ab0026 0x3c2d3815d0002 0x2001c0f90006)) (q (w 0xe8413581190ac2 0x2001c1950006 0x2a402f40058122 0xc00240158002) (w 0xe007800104ba 0x1884205824509cd 0x5740328417047a 0x138c27681db01f2))))) (w 0x6540c9800903ba 0x4c007856b065a 0xe00080030b0a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,1507511),(3,69823362131477731656982643),(5,1040449174217523315),(6,91),(8,6899915544067912818842),(10,1053962723690430579),(13,1761465),(16,67),(18,100616455217266),(19,182),(28,6899915548466227757198),(29,1121523315976364198),(31,120410617757883),(39,10335953031),(46,8670987648018593210506),(48,15705333875),(50,102816619585650),(51,15436898419),(52,8338910223695779127410),(54,842273747579035803),(57,102816619479154),(58,71031550081333810697650330),(67,1515673),(69,6899884020519520125062),(77,1753174),(88,8080637777418975797363),(100,8670956120622178066547),(104,842273747041992818),(105,396355252263198734),(107,56524034345510701504708722),(109,80273610948643),(110,35363515423647906922577926),(112,873792345753075846),(114,124804368777350),(115,102816619380850),(116,136904835522726),(130,8523413693229625106547),(133,579422134970230590950306078835),(140,1786030),(154,8523238035801190391950),(158,856725236245711023421824852055),(218,111829881547431942942285874),(242,1044962118284206215),(243,1058448729051619470),(260,102816619552903),(263,13872496542212252172313),(273,1058472370967634059),(274,16644513965),(307,32342381646398030214414350),(342,3357703778866424946714),(356,1630361895557619754),(461,1035908187906162790),(472,3383631),(475,3481935),(479,3383639),(510,7158178974346951868550),(518,3449203),(523,1053922586415644778),(525,102816753819802),(531,14698438810),(547,684627416971264024),(579,1085496717980573866),(582,981864992377716826),(584,98967724851368),(608,120409074057386),(635,1035911484024758359),(658,131953073455153),(679,3449175),(688,14698373262),(691,102814740168794),(693,12550791307),(697,1950091627758747680),(711,3481963),(731,120409141239986),(746,1540287703315832914),(767,102816619479187),(784,1053962723422060682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872407 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x64014807901b9 0xb2413c81b5066a 0x163c2a7840d045a 0xb141e783cd076e) (w 0x105c09e8245042a 0x2942b380db088e 0x840fd80010142 0x261048000800b)) (q (w 0x21c033805d000a 0x405480a50006 0x194036400585ba 0x2a408c8001000a) (w 0x2a408c40058002 0x31c156400f8002 0x115c2858471042a 0x1540f381350a36))) (q (q (w 0x2a40468003010e 0xe6a009c001012e 0xc00d80e5020a 0x5e00080a1014a) (w 0x154009813509ed 0x21c000800f002e 0x12aa007c0050006 0x394039806d020e)) (q (w 0x14007806500d2 0x2a405280030036 0x6c04d80010142 0x6c04d40058006) (w 0x9406b400f8006 0x4e00081290012 0x123400bc21504cd 0x77416281fb0c42)))) (q (q (q (w 0x1407084170736 0x1c2ff811d001e 0x24001801b0086 0x40958129023e) (w 0x106c00040078026 0x1c01c80050006 0x30a003c0030002 0x8fc01f4013800a)) (q (w 0xefc11685d50422 0x46410784190762 0x49c24881a70966 0xc04384490332) (w 0x7ec002800101ce 0x129200cc00f0956 0xb1400b85ff0216 0x474001801b095a))) (q (q (w 0x1c00980e70086 0x3c0fd80050002 0xa2c0d384b2802f 0x5c09380190922) (w 0x112400780010956 0x4c0218003010e 0x18401d4007800e 0x6c0058225024e)) (q (w 0x1400080e70006 0x4c20d80068027 0x1e00280030002 0x31402780d30871) (w 0x158405e83fd0086 0x12cc14581190192 0x34400d8491034e 0x7ec04384490942))))) (q (q (q (q (w 0x6f420d800f0956 0xc0008005000e 0xeec29285728027 0x3141fe822d009e) (w 0x46411182110086 0x121c18980c3017a 0x6ec0df80130282 0x12840018199037a)) (q (w 0x400380d100ce 0x3c25581fb000a 0x40858118801f 0x30c00280030036) (w 0x17fc002800101a2 0x3e0078001000e 0x792009c1bd0001 0x46405883fd01d2))) (q (q (w 0x3c00582250186 0x34400d84a10026 0x40018005000e 0x5a403a80148017) (w 0xc00d84c1084e 0x14000800701a2 0x34246400f8016 0x1c0de81690ad6)) (q (w 0x2c00480050002 0x240454007801e 0x40018007031a 0x4e40084009800a) (w 0x2400981190b6e 0xc0028007031a 0x270002 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h32 h39 h48 h55 h59 h61 h62 h75 h79 h95 h96 h112 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1792,Z3828,(R (R u1 Z18 1) u2 2)⟩,⟨Z569,Z2223,(R Z3985 u29 29),Z569⟩,⟨Z960,Z2680,Z4119,Z960⟩,⟨(R u82 Z1323 82),Z3328,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1924 34),Z3868,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),(R (R Z2325 u111 111) u125 125),(R Z4021 u23 23),(R u79 Z656 79)⟩,⟨Z1052,Z2783,Z4158,Z1052⟩,⟨Z1423,Z3582,Z1423,Z1423⟩⟩,⟨⟨(R Z296 u66 66),Z2065,Z3905,(R Z296 u66 66)⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z4043 u27 27),(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3718,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z2137 34),(R Z3943 u23 23),(R u1 Z420 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2619 u55 55) u59 59),Z4081,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1262,(R (R Z3094 u59 59) u64 64),Z1262,Z1262⟩,⟨(R u34 Z1723 34),Z3763,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1826 98),Z3833,(R u65 Z27 65)⟩,⟨(R Z614 u75 75),Z2232,Z3992,(R Z614 u75 75)⟩,⟨Z966,(R (R Z2721 u55 55) u61 61),Z4126,Z966⟩,⟨(R u82 Z1332 82),Z3341,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3876,(R u1 Z206 1)⟩,⟨(R u79 Z660 79),(R u48 Z2330 48),(R Z4027 u23 23),(R u79 Z660 79)⟩,⟨Z1063,(R (R Z2883 u55 55) u64 64),Z1063,Z1063⟩,⟨Z1430,Z3632,Z1430,Z1430⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z2080,(R Z3922 u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨(R u32 Z791 32),Z2537,(R Z4048 u27 27),(R u32 Z791 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2965,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3733,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2152 98),Z3948,(R u65 Z450 65)⟩,⟨(R u82 Z902 82),(R (R Z2642 u119 119) u123 123),Z4090,(R u82 Z902 82)⟩,⟨Z1273,(R u128 Z3115 128),Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z3787,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1852,Z3840,(R u65 Z31 65)⟩,⟨(R (R Z639 u15 15) u29 29),Z2259,Z4006,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z998 82),(R (R Z2748 u119 119) u125 125),Z4142,(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3427,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z2014 39),Z3895,(R u65 Z231 65)⟩,⟨Z671,(R u62 Z2337 62),(R Z4031 u23 23),Z671⟩,⟨Z1072,(R Z2908 u119 119),Z1072,Z1072⟩,⟨Z1481,Z3680,Z1481,Z1481⟩⟩,⟨⟨(R u79 Z334 79),Z2102,Z3927,(R u79 Z334 79)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R u18 Z2560 18) 34),(R Z4055 u29 29),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1202 32),(R u62 Z2977 62),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3739,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R Z483 u2 2),Z2170,Z3955,(R Z483 u2 2)⟩,⟨(R u82 Z910 82),Z2652,Z4094,(R u82 Z910 82)⟩,⟨Z1286,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1286,Z1286⟩,⟨(R u98 Z1742 98),Z3799,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1877,Z3858,(R u1 Z99 1)⟩,⟨(R u79 Z648 79),(R (R Z2299 u47 47) u61 61),Z4014,(R u79 Z648 79)⟩,⟨(R u82 Z1010 82),Z2753,Z4150,(R u82 Z1010 82)⟩,⟨Z1394,Z3458,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z238 65),(R u48 (R u39 Z2020 39) 48),(R Z3900 u23 23),(R u65 Z238 65)⟩,⟨Z722,Z2362,(R Z4037 u27 27),Z722⟩,⟨(R u82 Z1107 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3686,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z353,Z2112,Z3937,Z353⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 (R u82 Z2586 82) 98),(R Z4060 u29 29),(R (R Z829 u96 96) u112 112)⟩,⟨Z1215,(R Z3016 u126 126),Z1215,Z1215⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3759,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z516,(R (R Z2196 u47 47) u59 59),(R Z3981 u23 23),Z516⟩,⟨Z917,Z2656,Z4100,Z917⟩,⟨(R u18 Z1308 18),Z3318,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u39 Z1752 39),Z3806,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1794 u103 103),Z3829,(R u65 Z24 65)⟩,⟨Z604,(R u48 Z2228 48),(R Z3986 u29 29),Z604⟩,⟨Z961,Z2697,Z4120,Z961⟩,⟨(R u82 Z1325 82),Z3333,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1936 98),Z3873,(R Z191 u66 66)⟩,⟨(R u79 Z657 79),(R (R Z2326 u111 111) u125 125),(R Z4023 u23 23),(R u79 Z657 79)⟩,⟨Z1053,(R Z2805 u126 126),Z4162,Z1053⟩,⟨Z1424,Z3613,Z1424,Z1424⟩⟩,⟨⟨Z300,Z2070,Z3908,Z300⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2488,(R Z4045 u27 27),(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨Z1167,(R (R Z2961 u123 123) u125 125),Z1167,Z1167⟩,⟨Z1532,Z3719,Z1532,Z1532⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2145 98),(R Z3944 u27 27),(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2620 u55 55) u59 59),Z4082,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1264,(R (R Z3096 u59 59) u64 64),Z1264,Z1264⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3764,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1827 98),Z3835,(R u65 Z28 65)⟩,⟨(R Z615 u75 75),Z2233,Z3996,(R Z615 u75 75)⟩,⟨(R u18 Z974 18),(R (R Z2722 u55 55) u61 61),Z4127,(R u18 Z974 18)⟩,⟨Z1337,Z3385,Z1337,Z1337⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3877,(R u1 Z207 1)⟩,⟨Z663,(R u62 (R u48 Z2332 48) 62),(R Z4028 u23 23),Z663⟩,⟨Z1064,(R (R Z2884 u55 55) u64 64),Z1064,Z1064⟩,⟨(R Z1441 u96 96),Z3639,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u79 Z328 79),Z2083,(R Z3923 u27 27),(R u79 Z328 79)⟩,⟨(R u48 Z792 48),Z2538,(R Z4051 u29 29),(R u48 Z792 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u62 Z2966 62),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3735,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2154 98),Z3950,(R u65 Z452 65)⟩,⟨(R u82 Z903 82),(R (R Z2645 u119 119) u123 123),Z4091,(R u82 Z903 82)⟩,⟨Z1274,(R Z3121 u123 123),Z1274,Z1274⟩,⟨(R u98 Z1737 98),Z3789,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u39 Z1854 39),Z3841,(R u65 Z32 65)⟩,⟨(R u79 Z645 79),(R Z2275 u112 112),Z4008,(R u79 Z645 79)⟩,⟨(R u82 Z999 82),(R (R Z2750 u119 119) u125 125),Z4144,(R u82 Z999 82)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z3445,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u48 (R u39 Z2016 39) 48),Z3896,(R u65 Z232 65)⟩,⟨Z694,(R u62 Z2339 62),(R Z4032 u23 23),Z694⟩,⟨Z1074,Z2912,Z1074,Z1074⟩,⟨Z1490,Z3682,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z340 79),Z2103,Z3929,(R u79 Z340 79)⟩,⟨(R u79 Z804 79),(R u34 (R u18 Z2561 18) 34),(R Z4057 u29 29),(R u79 Z804 79)⟩,⟨Z1211,Z2989,Z1211,Z1211⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3741,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z2191 u47 47) u59 59),Z3956,(R Z509 u66 66)⟩,⟨(R u82 Z912 82),Z2653,Z4095,(R u82 Z912 82)⟩,⟨Z1288,(R u128 (R u127 Z3295 127) 128),Z1288,Z1288⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3801,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1898,Z3860,(R u65 Z118 65)⟩,⟨Z651,(R (R Z2300 u47 47) u61 61),(R (R Z4017 u23 23) u27 27),Z651⟩,⟨(R u82 Z1011 82),(R u62 Z2755 62),Z4153,(R u82 Z1011 82)⟩,⟨(R u32 Z1407 32),Z3489,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z2021 39),(R Z3901 u27 27),(R u65 Z239 65)⟩,⟨(R u79 Z752 79),Z2364,(R Z4039 u27 27),(R u79 Z752 79)⟩,⟨(R u82 Z1108 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3688,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z377,Z2114,Z3938,Z377⟩,⟨Z830,(R u98 (R u82 Z2587 82) 98),(R Z4061 u29 29),Z830⟩,⟨Z1218,(R Z3017 u126 126),Z1218,Z1218⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3760,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z521,(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3982 u23 23),Z521⟩,⟨Z948,Z2670,Z4114,Z948⟩,⟨(R u82 Z1316 82),Z3321,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u39 Z1763 39),Z3808,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1795 u103 103),Z3830,(R u65 Z25 65)⟩,⟨Z607,(R u48 Z2229 48),Z3990,Z607⟩,⟨Z962,Z2699,Z4121,Z962⟩,⟨(R u82 Z1328 82),Z3335,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z194,(R u98 Z1937 98),Z3874,Z194⟩,⟨(R u79 Z658 79),(R (R Z2328 u111 111) u125 125),(R Z4024 u23 23),(R u79 Z658 79)⟩,⟨Z1057,Z2859,Z1057,Z1057⟩,⟨Z1428,Z3619,Z1428,Z1428⟩⟩,⟨⟨(R u39 Z304 39),Z2076,Z3915,(R u39 Z304 39)⟩,⟨Z777,Z2499,(R Z4046 u27 27),Z777⟩,⟨(R Z1176 u95 95),(R Z2962 u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1534,Z3721,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2148 98),(R Z3945 u29 29),(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2636,Z4083,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1265,(R u128 Z3110 128),Z1265,Z1265⟩,⟨(R u98 Z1732 98),Z3784,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1828 98),Z3837,(R u65 Z29 65)⟩,⟨Z618,(R u48 Z2242 48),Z3998,Z618⟩,⟨(R u18 Z985 18),(R (R Z2726 u55 55) u61 61),Z4129,(R u18 Z985 18)⟩,⟨Z1369,Z3399,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3878,(R u65 Z221 65)⟩,⟨Z664,(R u48 Z2333 48),(R Z4029 u23 23),Z664⟩,⟨Z1065,(R u128 Z2900 128),Z1065,Z1065⟩,⟨(R Z1446 u96 96),Z3641,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z329,Z2089,(R Z3924 u29 29),Z329⟩,⟨(R u48 (R u32 Z793 32) 48),Z2539,(R Z4052 u29 29),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u62 Z2971 62),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3737,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R Z455 u75 75),(R u98 Z2158 98),Z3951,(R Z455 u75 75)⟩,⟨(R u82 Z906 82),(R (R Z2646 u119 119) u123 123),Z4092,(R u82 Z906 82)⟩,⟨Z1277,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1277,Z1277⟩,⟨(R u98 Z1739 98),Z3793,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u39 Z1866 39),Z3848,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z646 79),Z2276,Z4010,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),(R Z2751 u125 125),Z4146,(R u82 Z1007 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z3446,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z2017 39),Z3898,(R u65 Z233 65)⟩,⟨Z695,(R u62 (R u48 Z2341 48) 62),(R (R Z4034 u27 27) u29 29),Z695⟩,⟨(R u18 Z1095 18),(R (R Z2933 u59 59) u61 61),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z1494 u95 95),Z3683,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z343 79),Z2106,Z3933,(R u79 Z343 79)⟩,⟨(R u79 Z805 79),(R u98 (R u82 Z2577 82) 98),(R Z4058 u29 29),(R u79 Z805 79)⟩,⟨Z1212,Z2994,Z1212,Z1212⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3756,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2193 u47 47) u59 59),Z3957,(R Z510 u66 66)⟩,⟨(R u82 Z914 82),Z2654,Z4096,(R u82 Z914 82)⟩,⟨(R u18 Z1297 18),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1746,Z3803,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1900 u103 103),Z3861,(R u65 Z126 65)⟩,⟨Z652,(R (R Z2302 u47 47) u61 61),(R (R Z4018 u23 23) u29 29),Z652⟩,⟨Z1023,(R u62 Z2767 62),Z4154,Z1023⟩,⟨(R u32 Z1413 32),Z3496,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z249,(R u48 Z2031 48),(R Z3902 u29 29),Z249⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z4040 u27 27),(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2958,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3706,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z402,Z2115,Z3941,Z402⟩,⟨(R u18 (R u1 Z838 1) 18),Z2594,(R Z4062 u29 29),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,Z3071,Z1235,Z1235⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3761,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3983 u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨Z950,Z2673,Z4117,Z950⟩,⟨(R u82 Z1319 82),Z3323,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u39 Z1764 39),Z3823,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1811 34),Z3831,(R u65 Z26 65)⟩,⟨Z610,(R u48 Z2230 48),Z3991,Z610⟩,⟨Z963,Z2700,Z4122,Z963⟩,⟨(R u82 Z1329 82),Z3339,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3875,(R u1 Z201 1)⟩,⟨(R u79 Z659 79),Z2329,(R Z4026 u23 23),(R u79 Z659 79)⟩,⟨Z1058,(R (R Z2880 u55 55) u64 64),Z1058,Z1058⟩,⟨Z1429,Z3620,Z1429,Z1429⟩⟩,⟨⟨(R u39 Z307 39),Z2077,Z3921,(R u39 Z307 39)⟩,⟨(R u32 Z789 32),Z2525,(R Z4047 u27 27),(R u32 Z789 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3722,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3947,(R u65 Z449 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2641 u119 119) u123 123),Z4084,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1268,Z3113,Z1268,Z1268⟩,⟨(R u98 Z1735 98),Z3786,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1829 98),Z3839,(R u65 Z30 65)⟩,⟨Z625,Z2257,Z4005,Z625⟩,⟨(R u82 Z997 82),Z2745,Z4130,(R u82 Z997 82)⟩,⟨(R (R Z1388 u75 75) u95 95),Z3412,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z2011,Z3881,(R u65 Z225 65)⟩,⟨Z669,(R u62 Z2335 62),(R Z4030 u23 23),Z669⟩,⟨Z1069,(R u128 Z2903 128),Z1069,Z1069⟩,⟨Z1479,Z3670,Z1479,Z1479⟩⟩,⟨⟨(R u79 Z331 79),Z2091,Z3926,(R u79 Z331 79)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u18 Z2557 18) 34),(R Z4054 u29 29),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1182,(R u62 Z2972 62),Z1182,Z1182⟩,⟨Z1659,Z3738,Z1659,Z1659⟩⟩,⟨⟨Z460,(R u98 Z2160 98),Z3954,Z460⟩,⟨(R u82 Z909 82),Z2647,Z4093,(R u82 Z909 82)⟩,⟨Z1280,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1280,Z1280⟩,⟨(R u98 Z1740 98),Z3794,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨Z88,(R u39 Z1867 39),Z3854,Z88⟩,⟨(R u79 Z647 79),(R (R Z2297 u47 47) u61 61),Z4012,(R u79 Z647 79)⟩,⟨(R u82 Z1009 82),(R (R Z2752 u119 119) u125 125),Z4148,(R u82 Z1009 82)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z3449,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u48 (R u39 Z2019 39) 48),Z3899,(R u65 Z237 65)⟩,⟨Z713,(R u62 (R u48 Z2345 48) 62),(R Z4036 u27 27),Z713⟩,⟨(R u82 Z1103 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3684,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z349 u103 103),Z2109,Z3934,(R Z349 u103 103)⟩,⟨(R u79 Z808 79),(R u98 (R u82 Z2583 82) 98),(R Z4059 u29 29),(R u79 Z808 79)⟩,⟨Z1214,Z2995,Z1214,Z1214⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3758,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z2195 u47 47) u59 59),Z3958,(R Z511 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2655,Z4098,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1303 18),Z3317,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u39 Z1751 39),Z3805,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1901 u103 103),Z3866,(R u65 Z127 65)⟩,⟨Z654,(R (R Z2323 u111 111) u125 125),(R Z4020 u23 23),Z654⟩,⟨Z1051,(R u62 Z2768 62),Z4155,Z1051⟩,⟨(R Z1418 u27 27),Z3559,(R Z1418 u27 27),(R Z1418 u27 27)⟩⟩,⟨⟨Z250,Z2064,Z3904,Z250⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z4042 u27 27),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1500,Z3716,Z1500,Z1500⟩⟩,⟨⟨Z406,(R u34 Z2125 34),Z3942,Z406⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2615 u55 55) u59 59),(R Z4063 u29 29),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z3092 u59 59) u64 64),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3762,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z565,(R (R (R Z2222 u75 75) u111 111) u123 123),(R Z3984 u27 27),Z565⟩,⟨Z952,Z2678,Z4118,Z952⟩,⟨(R u82 Z1322 82),Z3327,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u39 Z1765 39),Z3827,(R u39 Z1765 39),(R u39 Z1765 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
