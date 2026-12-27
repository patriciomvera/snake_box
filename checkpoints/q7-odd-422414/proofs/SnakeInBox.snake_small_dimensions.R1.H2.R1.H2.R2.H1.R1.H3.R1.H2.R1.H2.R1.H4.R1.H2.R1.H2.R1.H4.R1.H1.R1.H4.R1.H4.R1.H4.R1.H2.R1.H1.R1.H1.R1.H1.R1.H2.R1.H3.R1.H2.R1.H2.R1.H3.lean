import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13825253454) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 981897982089117834) (lf 66528306077785)) (node (lf 1140973575) (lf 63225878454323) (lf 5973385299) (lf 3260741)) (node (lf 118207768879251) (lf 66524816023605) (lf 14698569931) (lf 117657945423896)) (node (lf 2147663886) (lf 696393) (lf 136904835915977) (lf 126455514972206))) (node (node (node (lf 4764917767) (lf 15369715802) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 5302214671) (lf 1990843)) (node (lf 113811198697607) (lf 8929043885775664726162) (lf 1761367) (lf 3178841)) (node (lf 119307817394325) (lf 1116994424494424216) (lf 121510666338508) (lf 13087506460)) (node (lf 10805805200) (lf 56630687899719) (lf 7584194667) (lf 131953610063926))) (node (node (node (lf 900812294115631238) (lf 15435907174) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 925773) (lf 3293443)) (node (lf 10134659219) (lf 12685058197) (lf 118211594469526) (lf 3187075)) (node (lf 3959644171) (lf 846779546229620890) (lf 827491) (lf 12483584058)) (node (lf 1417385) (lf 7896134315035445444742) (lf 1990771) (lf 548928))) (node (node (lf 11476885643) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3162411)) (node (lf 117108525703317) (lf 100617327796375) (lf 119311441764505) (lf 15369109520)) (node (lf 1286173) (lf 103916332548268) (lf 127558852591782) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 2007157) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 131955220676686) (lf 1597575) (lf 1597575)) (lf 15637749927) (lf 761933) (lf 66528238960696)) (node (lf 3154239499) (lf 63225878437907) (lf 7852499029) (lf 3211591)) (node (lf 118209782145171) (lf 94298575369917379513745432) (lf 6241869909) (lf 126454038577176)) (node (lf 4362346525) (lf 1679555) (lf 132506789159081) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 113813078204559) (lf 7852630077)) (node (lf 2214731791) (lf 4094074931) (lf 48384350765126) (lf 3309923)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 6241853473) (lf 10469810204)) (node (lf 417827) (lf 56630687883271) (lf 7584194637) (lf 12482797626))) (node (node (node (lf 2885804043) (lf 16107044970) (lf 2885804043) (lf 2885804043)) (lf 1417357) (lf 598033) (lf 3244303)) (node (lf 12013723795) (lf 1499191) (lf 5973401673) (lf 9663963152)) (node (lf 85232590957988797898440714) (lf 35738222026781) (lf 1876195) (lf 1597603)) (node (lf 1876141) (lf 598087) (lf 63228563054643) (lf 14630469696))) (node (node (lf 86321394720907) (lf 11745435793) (lf 133605092925651) (lf 3162419)) (node (lf 1677910035) (lf 828762948696850582) (lf 136903762026649) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 35738154893344) (lf 62129454243913) (lf 16643981347)) (node (lf 100616656707719) (lf 58829979639883) (lf 7852679253) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 15906480331) (lf 136904835801273)) (node (lf 5301985295) (lf 102816619602099) (lf 14295916693) (lf 3293515)) (node (lf 963870386017198226) (lf 136901614297269) (lf 6241869909) (lf 136349643374616)) (node (lf 270361) (lf 1876169) (lf 9150666052578913616040) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 868453) (lf 13356032135) (lf 13356032135)) (lf 783720904639398026) (lf 13893189774) (lf 7785381948)) (node (lf 720655664502898824) (lf 7852236853) (lf 119311441748167) (lf 3309929)) (node (lf 7969822190145161560200) (lf 32989308600346) (lf 1859683) (lf 131951865233436)) (node (lf 1466531) (lf 127007486189767) (lf 132507057627309) (lf 119859250413626))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 25841409253391) (lf 1728595) (lf 3195173)) (node (lf 14161436819) (lf 30239992635415) (lf 66526426882073) (lf 102264245534736)) (node (lf 120407060603019) (lf 4094124061) (lf 1892455) (lf 14362632278)) (node (lf 30239724216359) (lf 860233) (lf 63228495937586) (lf 868416))) (node (node (lf 112710479093899) (lf 16174620817) (lf 133605092909203) (lf 3211577)) (node (lf 3691175955) (lf 35737953558581) (lf 1794139) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 581699) (lf 66528037642313) (lf 11677466670)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 112434528969722038816768052) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 15906480269) (lf 1121530463204868280)) (node (lf 96216999387271) (lf 102816619585683) (lf 16443482325) (lf 3162451)) (node (lf 84122774184073) (lf 136901614280857) (lf 761933) (lf 100066027552796)) (node (lf 4362346525) (lf 1026937276964864194) (lf 59380809351210) (lf 12214640694))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 647241) (lf 3195139)) (node (lf 5570224147) (lf 16443154611) (lf 118761685926086) (lf 3285391)) (node (lf 3959660571) (lf 102816351084699) (lf 106994141370980030466244642) (lf 11678277678)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 7584194665) (lf 12483117114))) (node (node (lf 13624254603) (lf 25841342136334) (lf 63228026216531) (lf 3162407)) (node (lf 117108257235091) (lf 30239925518358) (lf 5973286937) (lf 113259361976336)) (node (lf 981870491076804746) (lf 4362575901) (lf 56631426072614) (lf 15435874339)) (node (lf 56628540203047) (lf 13490512009) (lf 134706483585203) (lf 13825065027))) (node (node (lf 112711552966797) (lf 131952939434128) (lf 8929188018558074372242) (lf 3350935)) (node (lf 5838659591) (lf 66524816023607) (lf 50583642456090) (lf 10201071640)) (node (lf 2214780943) (lf 1630403) (lf 108807751488355205353373736) (lf 117659421818926)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 1117027414004498644) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 15369617486) (lf 1138823) (lf 1138823)) (lf 1384615) (lf 1679437) (lf 66528305946681)) (node (lf 3154255887) (lf 32439284424723) (lf 6241820755) (lf 3293509)) (node (lf 100615582834823) (lf 35737953443865) (lf 14698569883) (lf 119856968712216)) (node (lf 1745010702) (lf 696397) (lf 136904835915945) (lf 11677810734))) (node (node (node (lf 4765048839) (lf 126458467762266) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 5302181903) (lf 1794235)) (node (lf 783705509597364358) (lf 8929061900174174208146) (lf 48934106587207) (lf 3211609)) (node (lf 119307280490633) (lf 1531963) (lf 121510666338460) (lf 113260167282716)) (node (lf 10805772432) (lf 56630687948871) (lf 62129722712109) (lf 133053121708086))) (node (node (node (lf 900812294652502150) (lf 131956831289446) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 630801) (lf 3326211)) (node (lf 10403094675) (lf 16443220149) (lf 1777753) (lf 3219847)) (node (lf 6107127819) (lf 1548349) (lf 860261) (lf 524323)) (node (lf 1482921) (lf 8486430125394151096454) (lf 64329148555347) (lf 1597504))) (node (node (lf 13624369291) (lf 96218677297294) (lf 102158438002440724053245970) (lf 3244331)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 136903762043081) (lf 126453501706256)) (node (lf 86322065875085) (lf 103915929829532) (lf 127008761233574) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 8121131123) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 1515689) (lf 893005) (lf 66528238829624)) (node (lf 5301723147) (lf 92484965266054652776169490) (lf 14564368595) (lf 3293511)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 6241869901) (lf 10201415704)) (node (lf 270365) (lf 1745091) (lf 136904835670185) (lf 102266795671606))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 13893189830) (lf 7315628093)) (node (lf 79724190736521) (lf 7852171315) (lf 48384350765078) (lf 3342691)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 761889) (lf 15369207836)) (node (lf 811043) (lf 98530627489893313900199942) (lf 7584194605) (lf 13087752250))) (node (node (node (lf 5033287691) (lf 16241279082) (lf 5033287691) (lf 5033287691)) (lf 1941677) (lf 7583899665) (lf 3244315)) (node (lf 14161207443) (lf 31339772796967) (lf 8120901719) (lf 10939924496)) (node (lf 102814874558611) (lf 4362575931) (lf 1908965) (lf 13825064995)) (node (lf 1876149) (lf 5973286983) (lf 63779392733266) (lf 827456))) (node (node (lf 95117487743115) (lf 16174669993) (lf 118211795902611) (lf 3277107)) (node (lf 1677910023) (lf 101167352037526) (lf 136903761928345) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 4362567712) (lf 62129454243881) (lf 16644333688)) (node (lf 127005875314855) (lf 50033081278475) (lf 7852679221) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 15369683030) (lf 1597587) (lf 1597587)) (lf 15637749897) (lf 13758980237) (lf 136905574121688)) (node (lf 81605370723237347941498886) (lf 100617462112403) (lf 14832836821) (lf 3342667)) (node (lf 963870386017198214) (lf 101717107875993) (lf 6241869901) (lf 10469269532)) (node (lf 4362346513) (lf 1745101) (lf 59930565173323) (lf 113261912113206))) (node (node (node (lf 7305658333200028598407) (lf 1876074) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837764100167843978) (lf 13893157006) (lf 7248511036)) (node (lf 1204243) (lf 12416622771) (lf 119311441748119) (lf 3342697)) (node (lf 1269787) (lf 32438948806682) (lf 63229100089443) (lf 133051376877596)) (node (lf 1859747) (lf 113812943986823) (lf 131957302001836) (lf 12483076154))) (node (node (node (lf 9597722763) (lf 136355683172466) (lf 9597722763) (lf 9597722763)) (lf 3154460710) (lf 50033618231379) (lf 3260709)) (node (lf 7748434236364146507923) (lf 30790016974886) (lf 8120901717) (lf 9664200720)) (node (lf 120409073885339) (lf 4362575925) (lf 57181517660230) (lf 14630469667)) (node (lf 56628003282983) (lf 7047159881) (lf 16443662563) (lf 16107044928))) (node (node (lf 112711552835723) (lf 131953073684648) (lf 133605361344659) (lf 3277113)) (node (lf 5838659603) (lf 66524279136309) (lf 51133398278171) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 614467) (lf 66528037642281) (lf 11677491246)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 136905641320661) (lf 16107724912)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 1062970472097464460) (lf 136904768684216)) (node (lf 113809185431687) (lf 133603213631667) (lf 14832803989) (lf 3277139)) (node (lf 119307280507029) (lf 136901614182553) (lf 761885) (lf 102265050841116)) (node (lf 4362346521) (lf 1630279) (lf 59380809154602) (lf 15369420854))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 925775) (lf 3227907)) (node (lf 3422773267) (lf 12685090997) (lf 118761685926038) (lf 3309941)) (node (lf 6107144219) (lf 12550824107) (lf 1035953273856082082) (lf 12214255651)) (node (lf 1384611) (lf 118211393151111) (lf 7584186472) (lf 131953878499386))) (node (node (lf 10403045515) (lf 11745452199) (lf 50033618214931) (lf 3211559)) (node (lf 99516339626131) (lf 101717107957927) (lf 8120901657) (lf 117657408552976)) (node (lf 981886983818403986) (lf 95507501207548606221221916) (lf 128108608413863) (lf 15436374118)) (node (lf 56628003266567) (lf 15638143177) (lf 16309182643) (lf 13826023502))) (node (node (lf 918828891648401546) (lf 1466419) (lf 8929206032956583854226) (lf 3178821)) (node (lf 5838921751) (lf 66524279136297) (lf 50583642390554) (lf 10201096216)) (node (lf 1812127759) (lf 1663171) (lf 136905372803303) (lf 119858445107246)) (node (lf 1384489) (lf 120410416439435) (lf 1103514964915290292) (lf 16644595832))))) (node (node (node (node (node (lf 1204359) (lf 126457662455886) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 630859) (lf 66527500640313)) (node (lf 5301739535) (lf 63225878470707) (lf 7852433491) (lf 3342661)) (node (lf 118207768879239) (lf 66524816023593) (lf 990912328639266970) (lf 10201374744)) (node (lf 1318945) (lf 11953940565911115726914) (lf 136905372803273) (lf 131953073193006))) (node (node (node (lf 13355786375) (lf 14630600794) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 16242131130)) (node (lf 927820697673220230) (lf 1482805) (lf 48934106587159) (lf 3318163)) (node (lf 119309428007061) (lf 33539064487979) (lf 121510666272924) (lf 117658213859356)) (node (lf 319523) (lf 47834057990151) (lf 7315742797) (lf 136351656640566))) (node (node (node (lf 1138699) (lf 133056342933606) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 7583932433) (lf 3350935)) (node (lf 12013707411) (lf 16443154581) (lf 5973401685) (lf 83572547584016)) (node (lf 6107389979) (lf 35738222026805) (lf 893029) (lf 1335360)) (node (lf 1876137) (lf 8486466154191170060422) (lf 64329148555315) (lf 13825065024))) (node (node (lf 13624500363) (lf 11745468561) (lf 102158438020455122562727954) (lf 3309867)) (node (lf 954862087519248530) (lf 101167352135846) (lf 119311441666201) (lf 9664544784)) (node (lf 121508719730843) (lf 35738222010401) (lf 1908841) (lf 16241279011)) (node (lf 100617059377319) (lf 58829174317131) (lf 66528306159701) (lf 1876035)))) (node (node (node (node (lf 1335435) (lf 136353267253326) (lf 1335435) (lf 1335435)) (lf 1384585) (lf 7315628109) (lf 66527433523256)) (node (lf 3154239495) (lf 92487031301390908245950482) (lf 14832804051) (lf 3342663)) (node (lf 819738705199775878) (lf 94300641436780481642561560) (lf 761947) (lf 131951596797976)) (node (lf 2214797329) (lf 1679561) (lf 8855486620552901755048) (lf 12214337590))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 113813011087502) (lf 7785513052)) (node (lf 88520417992841) (lf 4094107701) (lf 48384350666774) (lf 3178857)) (node (lf 7969822186296669536392) (lf 32989308665898) (lf 729121) (lf 126454307012636)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 7315497005) (lf 113262180548666))) (node (node (node (lf 2885902347) (lf 16643981418) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 925713) (lf 3326235)) (node (lf 12013756563) (lf 31339772796951) (lf 5973401625) (lf 95667175669776)) (node (lf 120407060603027) (lf 4094124085) (lf 1941733) (lf 13825761358)) (node (lf 1026919682631073954) (lf 7047028807) (lf 63779392733234) (lf 1876032))) (node (node (lf 112709673787531) (lf 16174669969) (lf 133605361377491) (lf 3309875)) (node (lf 3691192343) (lf 100617260679318) (lf 1117012018962530504) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 4362534944) (lf 66527500755017) (lf 100067235512366)) (node (lf 100617059360903) (lf 58829174300683) (lf 8121131093) (lf 868419)))) (node (node (node (node (lf 873787397950750854) (lf 126458199326806) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400875) (lf 15906611405) (lf 136905574121656)) (node (lf 96216999387275) (lf 133602945179827) (lf 16443449557) (lf 3178833)) (node (lf 963870385950048390) (lf 136901614297257) (lf 6241869853) (lf 10940022812)) (node (lf 270353) (lf 1876173) (lf 59930564976683) (lf 117659958689846))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 837765199679471754) (lf 113813011087502) (lf 3162371)) (node (lf 1812127763) (lf 12685058227) (lf 119311441649815) (lf 3244397)) (node (lf 1946378259) (lf 12685107379) (lf 106993846205060452603936802) (lf 136349911810076)) (node (lf 335907) (lf 127008023060679) (lf 130307430383788) (lf 15369453626))) (node (node (lf 10403029131) (lf 3154460686) (lf 63227757764691) (lf 3309861)) (node (lf 86321931657363) (lf 30790016974870) (lf 5973385241) (lf 9664225296)) (node (lf 120409073868947) (lf 35738221912093) (lf 57181517660198) (lf 14631067738)) (node (lf 56628540153895) (lf 14564270279) (lf 16443662547) (lf 16241279040))) (node (node (lf 95118293082253) (lf 131953073684624) (lf 8929206034056162730178) (lf 3309881)) (node (lf 47832446984211) (lf 35737953558569) (lf 50033349713947) (lf 100065759117336)) (node (lf 2214813719) (lf 680003) (lf 108807456308923179341512744) (lf 13087653934)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 136905641320629) (lf 16241279043)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 32438747488267) (lf 1695823) (lf 1121530463204868280)) (node (lf 113811198713999) (lf 133602945163411) (lf 16443416725) (lf 3293523)) (node (lf 101715094462601) (lf 833265998702641304) (lf 121510733455517) (lf 10469507100)) (node (lf 4362346513) (lf 47834058006599) (lf 58830449360938) (lf 126456051843126))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 647185) (lf 3260675)) (node (lf 5570256915) (lf 12416622741) (lf 972895731106496662) (lf 3342709)) (node (lf 3959644179) (lf 12550824091) (lf 1089996469384528034) (lf 12215148598)) (node (lf 1417379) (lf 127007486173319) (lf 16175177961) (lf 133053390143546))) (node (node (lf 11476787339) (lf 11745452175) (lf 63227757748243) (lf 3309863)) (node (lf 117108525670547) (lf 101717107957911) (lf 103972048106303450790821912) (lf 119856431841296)) (node (lf 981886983818403978) (lf 103916399665309) (lf 127558852821190) (lf 868387)) (node (lf 56628540137479) (lf 15638012041) (lf 133605898215603) (lf 14362001475))) (node (node (lf 1171471) (lf 32439284441139) (lf 8929206034056095482002) (lf 3195205)) (node (lf 47832446984199) (lf 66524279136281) (lf 50033282596890) (lf 13087473688)) (node (lf 2147696662) (lf 1728707) (lf 132506789404873) (lf 11677769774)) (node (lf 3825541159) (lf 927853687049044106) (lf 1117027413064843444) (lf 117661569302606))))) (node (node (node (node (node (lf 1335431) (lf 13825294414) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 6241755211) (lf 66528238960728)) (node (lf 43433863553039) (lf 63225610002451) (lf 7852466261) (lf 3162439)) (node (lf 118209782161559) (lf 66524816023577) (lf 1810525) (lf 15369175064)) (node (lf 2214830105) (lf 1646787) (lf 136905372803241) (lf 133052584837166))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 43435675926542) (lf 7852630109)) (node (lf 1187857) (lf 3825639475) (lf 47834326425623) (lf 3228003)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 761945) (lf 119857237147676)) (node (lf 352291) (lf 56630151012359) (lf 7315742765) (lf 12482773050))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 1548461) (lf 925769) (lf 3162383)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 66526426882133) (lf 85771570872336)) (node (lf 50031738707987) (lf 35738222026797) (lf 958565) (lf 1335363)) (node (lf 1482925) (lf 1646665) (lf 64329148424243) (lf 14362001472))) (node (node (lf 7453250302387237781643) (lf 16174669997) (lf 120410953392339) (lf 3326251)) (node (lf 1237015) (lf 101167352135830) (lf 136903762043033) (lf 131951059927056)) (node (lf 121508719730837) (lf 4362567736) (lf 66528037642343) (lf 16241680498)) (node (lf 127005338443943) (lf 58829979623499) (lf 66528306159669) (lf 1876163)))) (node (node (node (node (lf 1597579) (lf 119861129461846) (lf 1597579) (lf 1597579)) (lf 1908905) (lf 14832738507) (lf 136905641107641)) (node (lf 5301723143) (lf 92487031319405306755432466) (lf 16443416787) (lf 3162443)) (node (lf 963853893275631750) (lf 101717107974297) (lf 6241869853) (lf 133051108442136)) (node (lf 4362346521) (lf 1745097) (lf 9150634525732254580904) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 837765199746654370) (lf 113813011087502) (lf 7785513020)) (node (lf 9731940489) (lf 7852204085) (lf 47834259308566) (lf 3211625)) (node (lf 7969822190145161576584) (lf 32989308665882) (lf 6174736416) (lf 10469851164)) (node (lf 1400995) (lf 118211393167559) (lf 110016382146554406048989228) (lf 117660227125306))) (node (node (node (lf 5033385995) (lf 133057014022256) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 12396716463577138528272) (lf 3178789)) (node (lf 14161240211) (lf 31339772698647) (lf 66526426882121) (lf 100065222246416)) (node (lf 102814874558603) (lf 4094124077) (lf 2007269) (lf 14362001443)) (node (lf 1368103) (lf 729161) (lf 63779392602162) (lf 15435874368))) (node (node (lf 95118293049483) (lf 16174653585) (lf 120410953375891) (lf 3326259)) (node (lf 5838675991) (lf 1515577) (lf 1117012018828214424) (lf 10200834072)) (node (lf 8117414157133615939724) (lf 1597507) (lf 66527500754985) (lf 102266258800686)) (node (lf 127005875364007) (lf 58829979607051) (lf 8121131061) (lf 1597546)))) (node (node (node (node (lf 1105927) (lf 14362165334) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 14832738445) (lf 136905573990584)) (node (lf 113809185431691) (lf 102816485367955) (lf 14564368533) (lf 3244369)) (node (lf 1253401) (lf 136901614297241) (lf 761941) (lf 95667980976156)) (node (lf 532513) (lf 1876181) (lf 59380809351242) (lf 119858981978166))) (node (node (node (lf 92919001325703) (lf 16108003440) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 647245) (lf 3187075)) (node (lf 3422740499) (lf 12148170901) (lf 118211661586583) (lf 3309933)) (node (lf 1946378251) (lf 12685107371) (lf 106994141352965631956762658) (lf 11677319203)) (node (lf 368681) (lf 118210990497927) (lf 1974385) (lf 126456320278586))) (node (node (lf 11476770955) (lf 3154427918) (lf 63228026200147) (lf 3326245)) (node (lf 99516071190675) (lf 30790016876566) (lf 8120901705) (lf 13087408144)) (node (lf 120409073868939) (lf 4362575917) (lf 57181517430822) (lf 1876003)) (node (lf 30239724199943) (lf 15638012103) (lf 134706483716307) (lf 16643981376))) (node (node (lf 112710479126669) (lf 131953073651856) (lf 8043744303020015894674) (lf 3326269)) (node (lf 3691175943) (lf 35737953558553) (lf 50583642456138) (lf 102264782405656)) (node (lf 2214813711) (lf 811075) (lf 108807751456828358694338600) (lf 113261375242286)) (node (lf 8486285992611741450374) (lf 113813212455051) (lf 136905641074869) (lf 16241942642)))) (node (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 5302214727) (lf 1990875)) (node (lf 113811198697611) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 3342675)) (node (lf 119307280507017) (lf 1116994424628740264) (lf 121510733389981) (lf 10469531676)) (node (lf 88521223381137) (lf 56630151028807) (lf 1941613) (lf 12214681654))) (node (node (node (lf 110512261177481) (lf 16644874360) (lf 110512261177481) (lf 110512261177481)) (lf 1417387) (lf 7583948817) (lf 3285391)) (node (lf 5570453523) (lf 16443187381) (lf 118761685827734) (lf 3252619)) (node (lf 6107127827) (lf 12550758555) (lf 1876069) (lf 12482723875)) (node (lf 1482915) (lf 127008023044231) (lf 16175169768) (lf 136351925076026))) (node (node (lf 13624270987) (lf 11745419407) (lf 63228026183699) (lf 3326247)) (node (lf 99516339658901) (lf 101717107859607) (lf 136903762043093) (lf 9664503824)) (node (lf 981886983751221386) (lf 103916399599773) (lf 127558852821158) (lf 1335402)) (node (lf 88858040197222780681601030) (lf 1044953874296258696) (lf 1099011914909499570) (lf 14362894422))) (node (node (lf 1140973579) (lf 63225610018867) (lf 1744981) (lf 3227973)) (node (lf 100615582834835) (lf 35737953542169) (lf 14832853203) (lf 113259898847256)) (node (lf 2147696654) (lf 1859779) (lf 132506789404841) (lf 15369355310)) (node (lf 7046766631) (lf 981896882577490058) (lf 2039929) (lf 119860592590926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214442ac43b1019 0x154c1cd84b890af 0x216e26d870890b3 0x217642884db0e19) (w 0x65c42fc14502f9 0x10c2430c82b0f7e 0x216c4234863813a 0x2196013843290b7)) (q (w 0x181a433c4e50731 0x113437148698ace 0x1a9432a486b9086 0x21b61c281b90d06) (w 0x10aa437c4b70855 0xbbc17348718736 0x21d61dc842a90e7 0x1b9243bc2090b21))) (q (q (w 0x17c2194879889a 0x21f61fb839890f7 0x10ca43fc05b0861 0x76412948818136) (w 0x214422686ea9107 0x221e0148432910b 0x10ca444c39b0869 0x223603e888b8736)) (q (w 0x12fa447c44d0da5 0x5140bf4891820a 0x95244ac1971127 0x1b043344897843e) (w 0x226617c82d28cd3 0x226e1eb855b0b1d 0x17f244ec34b06cd 0xd34317489f857e)))) (q (q (q (w 0x15cc2dd48a18bde 0x22962b3860c9147 0x644453c0ed0301 0x22ae159829e9153) (w 0x15ec456c1ef0abd 0x1f4c3b8878d0f9e 0x139c30d48af8fae 0x1f7c3a880149163)) (q (w 0x22d618981269167 0x1ec40a681510029 0x5245bc7ab0e82 0x53c3aac7e30eaa) (w 0x22de45b81530296 0x1d163e187450029 0x1d063d587410029 0x56a433c4e110cd))) (q (q (w 0x520adc15d0016 0x20720aec7910e7a 0x1cf63e3879505f2 0x1e9245cc1ef05d9) (w 0x185a45dc7950996 0x1b0c32848bd89ce 0x19aa45fc1b90ce2 0x18fe329828f0c7e)) (q (w 0x1d4640987510399 0x195a460c67b0709 0x12ea322c1b90c8a 0x6c4176465788de) (w 0xdf426048c3835a 0xee421948c586f2 0x23262e48558918f 0x232e40c857b1029))))) (q (q (q (q (w 0xb0424d816701c9 0x10ac02f80a282cf 0xde41e240a38866 0x233e1fb8430919b) (w 0x98a468c1ef0ac1 0xf1403288d383de 0x235604f84330862 0x1f5246bc35906d5)) (q (w 0x188c31087c908b2 0x236e1ac872e91b3 0x23761bc837f0ac5 0x5246fc5670aad) (w 0x52470c7390eea 0x52461c8c51186 0x3923a6c7db0e9a 0x147c0b540e5856e))) (q (q (w 0x239623584ba91c7 0x6b40fb48e789c2 0x152c2a7861483ef 0x3fc14c82e691d3) (w 0x1de4265878891d7 0x23be1de843291db 0xd44478c21f0661 0x23d61dd843291e7)) (q (w 0x1b7247bc0a10865 0xdec21548f9889a 0x76441148fb86f2 0x8441ef48fd8f2e) (w 0x24062a685b491ff 0x18d2481c02f0865 0x432789058d82 0x86411089078372)))) (q (q (q (w 0x242e10f82589213 0x1f42486c59f0b7d 0xb8a487c84d05f2 0x18d400042e384f6) (w 0xfec21846358c6e 0x24462f185ce8c6f 0x1c42489c23f0465 0x1e2248ac2f705f2)) (q (w 0x18c248bc7bf043e 0x7642ac49198bc6 0x247622688089237 0xcba48fc3af0855) (w 0x14cc2ce4921850a 0x1a6636086989247 0x15942a949258cf6 0x1a3e360868e924f))) (q (q (w 0x24a61c283f10cf6 0x1f5a495c5a10c65 0x10fc3e942fd85fa 0x24be1dc8434925b) (w 0xe62498c3510e39 0x71c13c49338926 0x16fc107858e926b 0x24de1dd84c08b1f)) (q (w 0xc8249cc27b05d9 0x87c3d3493b8382 0x24fe2468398927b 0x184c30d82bf0bf5) (w 0x9dc0e082749283 0x1f3c29987d08383 0x9de21887c484eb 0x16324a1c5650c35)))))) (q (q (q (q (q (w 0x251630986170422 0xb9c4a3c20503ed 0x524a5c2ed1293 0x19ea378c6fd0de2) (w 0x19ee1c28001120a 0x241613e8283120d 0x14ea0ddc1bb0029 0xfc1cc453b8a92)) (q (w 0xf541e0403f838a 0x148c1c98524929b 0x149603184348a47 0x185a448c8671121) (w 0x6e24a7c6130422 0xa4c173463f8c7e 0x254e2f1860a92a3 0x19ea4aac50d09ed))) (q (q (w 0x16d24abc3e307d6 0xcac2e845b5882a 0x12d424f49598b3a 0x16842cb495b896e) (w 0x257e0a284fa92bb 0x258622d84530cf5 0x13ea4b1c30706d9 0x16d24b2c3e90276)) (q (w 0x5f24b3c5bf0496 0xee426049698272 0x25b628684fa92d7 0x21fa4b7c20304c5) (w 0x19e4349487f80c6 0x1a4e00083f30c86 0x10ba4b8c0850301 0x10ec3c2442f80fa)))) (q (q (q (w 0x7ac2bf855e92e7 0x1a1421c838492eb 0x25e610181f692ef 0x14ba4bdc1910de5) (w 0x1434297497d8a36 0x1a16342838492ff 0x12b24c0c035024d 0x159c2a9498381f6)) (q (w 0x261e04b8430930b 0x262625c802f0975 0x262e218802b0855 0x1dc24c6c3170c2d) (w 0xf0c25c498f8696 0x262c1e249919312 0xb40fb43c58856 0xcca4c9c2e505ce))) (q (q (w 0x3ec0be4995828a 0x266610582ea932f 0xb9a4cdc1970ee1 0x81430d499d8196) (w 0x157a4cfc5830abe 0x19fc1c249a183d6 0x157c01883c08cff 0xef42b149a38aba)) (q (w 0x157443b8562934b 0x269e2bd861290ef 0x1ce400a810112f5 0x8242c647398eea) (w 0x130408384ee9353 0x1a0c1c249ab8972 0x15640ff85788d07 0x40437949ad8aa6))))) (q (q (q (q (w 0x26be26184db0976 0x185a492c9250709 0x3ec16a49b189d2 0x1e0443487849367) (w 0x26de2b28606936b 0x16fa4dcc3b90971 0x2140bf49bb8af6 0x39606280e4937b)) (q (w 0xa8a29dc1b30a75 0x6b40fa42a38362 0x17e62a785f883eb 0x17ea23bc37d08ed) (w 0x6cc29e45fb8a9e 0xf061bc83c08a7b 0x11ea150c1b10541 0x6bc117447b86fa))) (q (q (w 0x8ce0d78232845f 0x11d2118c1af0461 0xdf423c447586fa 0x11f61be847c88f3) (w 0x226a0fcc1ad03f1 0xde41e1489b8a96 0xa7e0d8829e8787 0x17f244fc54f113d)) (q (w 0x6bc11a45fd8a9e 0xffe1bd83fe846b 0x10021fec37b07f9 0x152c2c6440186f6) (w 0x16462a585908b1b 0x22aa2d9c54d0b65 0x6bc48948ab8362 0x25361bc894c9227)))) (q (q (q (w 0xfca2bac5430ae9 0xdcc1f843f386e6 0x89e0d3822687e3 0x15e22bbc5430aed) (w 0x151c2f845798a86 0xa3e0d4828e8be3 0xa2a146c1a90519 0x6940ef428b8352)) (q (w 0x16be2a285ae83bf 0x1182232c37508c9 0xdd4231446186ea 0x8960d3822488c7) (w 0x7820f1c1a503c5 0xdc41d641e1834a 0xeae1b883aa875b 0x14d229bc1ab0a6d))) (q (q (w 0x6ac29c45358356 0x239e08088e68a73 0x2352349c3730d25 0x69c48448d5801e) (w 0x255e1b989569213 0x24b0c37512c1 0x190c00046418c82 0x18e631c80008c87)) (q (w 0x231dc63b0001 0x193c0dc40018c7a 0x193e32881b88c7b 0x6e2328c6530371) (w 0x19f41c241b98caa 0xe1634083848ca7 0x191a32ac6c10d0d 0x1b0432c46478d82))))))) (q (q (q (q (q (q (w 0x198636086608cb3 0x193a31cc6c30c71 0x1b0c329464f8d86 0x19f635f86a68ca7) (w 0x19fa31dc6bf0c75 0x1ae4000467f8d7e 0x194635c86508003 0x1a2a1c2c6b90709)) (q (w 0x1a9434846818d4a 0x1a2e352869c8d0f 0x1a0a320c6a50c81 0x19e432646838d4a) (w 0x197e33c865e8c9b 0x19ba333c6790ccd 0x19e433b466f8cf2 0x190e33c86428cef))) (q (q (w 0x520d6c1ad0029 0x6cc00a41bf837e 0x6be0d780148367 0x520d8c1b10029) (w 0x1d1c00a41bd837a 0x1a463ad80148cf3 0x5234ec7670029 0x1c5400a46a58ec6)) (q (w 0x1ae63b580148d4f 0x5235fc75f0029 0x1c0e640158d96 0x3600681cc800f) (w 0x732008c0110399 0xddc29b41cd8e92 0x14d61bb85348a6f 0x14da29cc3770a71)))) (q (q (q (w 0x150429a45378a82 0x14e62a085388a6b 0x14f2360c37f0a75 0x82444d453d8a92) (w 0x6ce1bf81b28d87 0x73233cc36f0cf1 0x1fac34841cd8fce 0x1a763fb869c8d23)) (q (w 0x1a9a352c7f30d49 0x1fec35c46a78e42 0x1afe3f786be8d73 0x235200ac6d70029) (w 0x5ec21346cb8006 0x240238ac4fd095e 0x1c0d847218496 0xfa427b4747801a))) (q (q (w 0x15b42b7886c8e93 0x1d7e4a382ec8eb7 0x1d8e00280cb1295 0x19b23b3c3290b35) (w 0xfd41e2476b8c82 0x10ac02f83fe8fcf 0x1c842df47eb8866 0x1e0c4ae87849137)) (q (w 0x3e4079864291ab 0x19124e0c181137f 0xf8421849c386ae 0x259628a8964938b) (w 0x1dda4e3c0cb08ed 0x27261f083e910ea 0x23824e5c6430d3d 0x27360068011000e))))) (q (q (q (q (w 0x259a4e7c21b10d9 0x9ec43949d18af6 0x274e2d0878490e7 0x1dea4eac5bf0f09) (w 0x117c4ab49d78c3e 0x276e2cf862c93b3 0x18b24eec5a10c59 0x277e27b85cb0b26)) (q (w 0xc4f0c8cd0865 0x171c31849e380be 0x279e1ac863093cb 0x23824f4c5e30a2a) (w 0x178c43449eb80be 0x16ac2d4886c93db 0x27be077818090db 0x27c6321868d0759))) (q (q (w 0x185a4f9c4510975 0xb7c25d49f58bc2 0x1d8e068876293ef 0x5cc0b780c301c5) (w 0x27ee01584c093f3 0x118a4e6c77f1399 0x107c27b4925924a 0x23c33d49fd8952)) (q (w 0x181c100857493ff 0x11644fe460b8c16 0x280e13789cc9403 0xda2502c3e912bd) (w 0x32c23d4a078336 0x16ba504c4bf0972 0x282e3168631047a 0x10dc33f86b50bc6)))) (q (q (q (w 0x134c26b87730efa 0x15f42ae4a0d8f12 0x190a508c3b5141f 0x50c2138a13811e) (w 0x1cdc3b984b90736 0x117c22883e909f6 0x283421b86850e92 0x130c47684d709a6)) (q (w 0x1e2421d87730efa 0x24362b2890c941b 0x28342f186070c5a 0x283621d87850f12) (w 0x283250ac10703e9 0xed42ae4a0d8a1a 0x4fc34d8462942f 0x1d2421b84fb070a))) (q (q (w 0x1e0c3b9877d07d2 0x286626b84cb09a6 0x286250dc3d70b7d 0x1aa2506c789141a) (w 0x286629b84630d16 0x283450ec99b0a5d 0x12b400c8426941b 0xe8c29b4a1f874a)) (q (w 0x11c02684270b3a 0x23043548a1f0c6a 0x13ec21c84370d06 0x116c229878307d2) (w 0x28324fec77913fa 0x41c25f4a0d8a1a 0x12b405c84649443 0x10441fe4a238952)))))) (q (q (q (q (q (w 0x194c357860a87fb 0x172c05f8460944b 0x5444704a278b9a 0x6e41ab836a9453) (w 0x1df429587710602 0x15bc2b686830e6e 0x1df44a985e30c0e 0x28ae28b85190ee6)) (q (w 0x2892516c4130161 0x1df421c843b1456 0x178c28b85190ee6 0x1dec3c4861f0f0e) (w 0x4144bd4a2b941a 0x11bc47047398e72 0x28be073817c92f7 0x165a518c39b097d))) (q (q (w 0x28aa519c40d080e 0x19143594a2b8a4e 0x188c4c7876e946b 0x1e1c2f1877b0c62) (w 0x1a0c35b8a0a931f 0x28ac30f898e9417 0x263e3c48a0d0ef6 0x173451380bf1395)) (q (w 0x11430081dd0b96 0x23843b685530ab2 0x12e44c481070736 0x1cdc3b989af0976) (w 0x1bcc26984cb0986 0x11431a49af89b6 0x28ae2f189dc941b 0x28de2b183d70abd)))) (q (q (q (w 0x12fa51cc08b0cf5 0x4044704a3b877e 0x3540694a3d820a 0x290607c84ae947f) (w 0x13ea521c34b06d5 0x3e44ab47678ece 0x291e1d184a8948b 0x16fa524c6030c61)) (q (w 0xc141b349db93b6 0x18c42f785ed10da 0xed45044a4b8c66 0x15f444d4a4d871e) (w 0x39c4f94a4f871a 0x9ec22885ce94a3 0x147c28e839894a7 0x295e14485ce94ab))) (q (q (w 0x141252cc6270b2d 0xe4c20889410962 0x293c2df889b1346 0x296e29e857b0aba) (w 0x157c2ae803103e9 0xbac15982a294bb 0x27443c24a5f85da 0x29864c7877f0876)) (q (w 0x1852531c2ef06d9 0x3cc2574a6585de 0x10dc51c4a6788ba 0x12a421384550872) (w 0x287e1d18a1f14ce 0x137e27184df0731 0x157251cc4a30b95 0x160450b4a698b02))))) (q (q (q (q (w 0x29ae0858a3a942f 0x29b62ae83d51345 0x29be27584e90731 0x185417382b90bf5) (w 0x3ec379876d062e 0x27fa3b6c0e701de 0x287c21384c50116 0x10dc21c83a314ce)) (q (w 0x287e261852e93ff 0x2502538c4991281 0x27da539c38f0b0a 0x186c2af8a5d08ce) (w 0x29cc4cf89411346 0x25ec25c49f78af6 0x29d61a5836892f7 0x29de25f855b05d5))) (q (q (w 0x1dfc3ba89f712e5 0x28a24fbc98f083a 0x146c38b8a5b029a 0xefc20e877f0a5e) (w 0x1dd429e857b0aba 0x139c3798191131e 0x263c20e857b14da 0x1dd429e89f70986)) (q (w 0x22c31a49f792e6 0x28a60c0817d0176 0x167c2cc83250c5d 0x184c2f085bf0b9a) (w 0x10944ac4a5b8f0e 0x29e6299818102fa 0x29e439c8a0d1181 0xe642f482890806)))) (q (q (q (w 0x119c07385cb0ba2 0x1de425c84bf08a2 0xe6c1d183a7073e 0x1dbc52d85650aa6) (w 0x1dfc3ba862314e6 0x263c39b87730efa 0x1e1c4fb87810a66 0x296451347398f06)) (q (w 0x1a644d683a3083e 0x145c34188c10d62 0x14cc2978439086e 0x16dc39c84c31336) (w 0x1df44fb878112e6 0x1e1c4c785ff0ee6 0xb8a20fc7830ef6 0x190432e42e385de))) (q (q (w 0xfb40ff801f03be 0x15645338983095a 0x1df41d189ff0aa6 0x77e29987370ee6) (w 0x131434186b11359 0x27fc0ef83e50992 0x1cdc3b9877d0746 0x39c51441df8a66)) (q (w 0x23041cd83a7097e 0x159420184390aa6 0x17444a083990bd2 0x1144246818b0b96) (w 0x29cc52a89910e2e 0x25cc2db81df0ef2 0x1dd453087810a66 0x1cdc3b9877d0efe)))))))) (q (q (q (q (q (q (q (w 0x1e1c4c785ff083a 0x139c3bc43e58f06 0x10ec0c881df0de6 0x130c53087810a5e) (w 0x1e1c4c785ff07ca 0x1dec20f85070f06 0x18f4330822483bf 0xfb629985ca87cb)) (q (w 0x155a20fc29905d9 0xc4430b47178aca 0x27de16185fa8e73 0x4ba4ffc13302f9) (w 0x5143b74a0d8076 0x16340e185fa9453 0x296e1f084fc94b3 0xe7c02685a50cf5))) (q (q (w 0x154c2ce8597074e 0x25cc2bd87810a66 0x1d2422b845f12da 0x263c39b87730efa) (w 0x14343c183e90f0e 0x25ca1cfc56503be 0x16844ea49738af6 0x184c2f0862d0b3e)) (q (w 0x77c2868783131e 0x25cc4c7439f873e 0x275622b89d892e7 0x1bcc4bf819b0ee1) (w 0x28043bc89d989ce 0xe7c2618787131e 0x291a0efc1df0a1a 0x17d439c439f88b2)))) (q (q (q (w 0x267e4cf8a5c8e73 0x263a4e6c5b11399 0x14344fe84c313b2 0x170439b87730efa) (w 0x77c4eb84c303be 0x276e28689da93b3 0x1e142bd89a70bc2 0x27f64ec898f0876)) (q (w 0x1e0c3a484511321 0x1de44ec841d0eea 0x1e142c2850d13fa 0x280a4fec98f0876) (w 0x1e1421e86cd0416 0x184c30d85f50876 0x27644c781df13fa 0x11c00d867a93fb))) (q (q (w 0x114c22d8439086e 0xfa43a4896d084e 0x155c3c183a30a1a 0x15944b987810746) (w 0x114e39b87730efa 0x25ce4ec8613131d 0x1e0c2d089db0f09 0x14344b985e10c5a)) (q (w 0x77c4eb89fd08a6 0x114e1f0887083bf 0x13e2438c3e10855 0x25fc255897382ea) (w 0x130c50e498f88b2 0x27661dc855c93af 0x21d2494c0511251 0x5144b649db87ea))))) (q (q (q (q (w 0x1e04299855293fb 0x10ac43a8a018736 0x26e450084b89407 0xf844aa8a0188a2) (w 0x1f44494a619406 0x77c3bb8a798862 0x1ddc530878294f7 0x29863c3856503be)) (q (w 0x12fa53ec5f70c2d 0x1e0a432c3bb10ca 0x167c2df87850b42 0x298430985e10c5a) (w 0xf8450084f694c3 0x275c5304a019406 0xe6c0ba84ae94c3 0x15ec0fb4a7f8856))) (q (q (w 0x1f44e04a818b0e 0x1cdc3b9843114fe 0xf9c34281df0eee 0x13243b9877d0f06) (w 0x13c1f0898f098a 0x1e1c22c84f709f2 0x2a0e03a816894ff 0x29865308a7f0ef1)) (q (w 0x280a53fc3fb0855 0x27641cc856507ea 0x119c3c1853d142e 0x1dfc3ba87791372) (w 0x285e0ef87770f0e 0x267e30d8317133d 0x1e14542c5a10b75 0x1bcc4cf85650af6)))) (q (q (q (w 0x2a1e3c184cd133f 0x2a1c2978191133d 0x1dd450b853d0f06 0x267e530877b13ae) (w 0xe4c316889b13a5 0x1dfc30989410bc2 0xe6c4bd49d38f06 0x14cc501855307f6)) (q (w 0x15944e9497b90ca 0x1de43c3878312f6 0x285e3bd81df0eee 0xdac29786291471) (w 0xf842cb8771032e 0x15942a9839b0856 0x14cc0ef877713a6 0x1e0450b87870f06))) (q (q (w 0x267e4eb8a61133e 0x21d443289eb0865 0x9409649d38772 0xeb2012c8cd005e) (w 0x27ae25584a90042 0xee44e980cb097d 0x102c50549d39372 0xebc5044a0b8c5a)) (q (w 0x28f43794a17871e 0x28e626184db097e 0x13da51ec86511c1 0xe4c4d58a6188a2) (w 0x17c01483ff03ea 0x21d421989c907b6 0x8243c1899f13a6 0x14f44ec83b90ac6)))))) (q (q (q (q (q (w 0x1dec0ef87770eea 0x1bcc0018a149393 0x130c26d8a39097e 0x119c084896a8de7) (w 0xa41cc88e103ea 0x10cc1ed83f507f6 0x1dfc3ba89d310ea 0x272450ac2090772)) (q (w 0x14f41dc89d90ac6 0x27260ef87770eea 0x28e644d85e3136d 0x2872543c0d901a5) (w 0x267c4e48a8991da 0x2a2e22884c09393 0x1ddc3c285671401 0x1dec3c3878103be))) (q (q (w 0x28bc25d4a8d8986 0x172c2cb845109ea 0x28042c786010b3e 0x130c50b8a8d1336) (w 0x1ddc3bf877b143a 0x1e243c0853303be 0x18044bd4a018f0e 0x130c4d784510b96)) (q (w 0x1ddc50084f1143a 0x1e243c0853303be 0x168c2dd497b8f0e 0x155434181fd0372) (w 0x11042f285e70c1a 0x1e144da8567088e 0x14cc39b87730efa 0xfd451c49af8f02)))) (q (q (q (w 0x14433d49b58856 0x167c2cb8599080a 0x7c2b2856d0b7e 0x12b42a9845508ba) (w 0x26d41cd85590952 0x23b44c7877b135e 0x1dcc3be897b0ef2 0x14cc0ef87770e6e)) (q (w 0x1e1c3c187890f02 0x263e329868892f7 0x25ee4cf89c912f5 0x15be2b781d50aa9) (w 0x154a4cfc0fb0301 0x1aec2f849af8736 0x1f421949b58d06 0x280600e83ac9393))) (q (q (w 0x16ea51cc40f1265 0x121c4da4a8d8ace 0x18b42208a8f8562 0x12ea548c4470c66) (w 0x18b2549c4710212 0x2a42547c633151e 0x1dcc3be87830b42 0x28743c2897b0b82)) (q (w 0x17fc4e988ec9523 0x23b60ef87770986 0x1e042b38a850f05 0x2a443c28a1d11da) (w 0x2a4620885be91db 0x276253cc3f714f1 0x15ec4d389b90bae 0x185c16e85de8baf))))) (q (q (q (q (w 0x2a5623485f30976 0x226a51eca791479 0x273253cc3990b0a 0x16fc44d85f50416) (w 0x27362bd89a70c36 0xf144f1861f07fd 0x224a54bca79071e 0x1f404b86cd032a)) (q (w 0xfdc30f84310ef6 0x2a54470876f14f2 0x14ec3bf8a930c42 0x21943c485d70eea) (w 0x1b360ef87770986 0x27f4238859310b1 0x187c3b7877b147a 0x167c2df85650c42))) (q (q (w 0x1dcc3be83cf151e 0x1e0c2eb87810b82 0x77c3bb87890986 0x22aa42cc99b0806) (w 0x185c2ef86210192 0x29e423485f30976 0x14ec3bf86cd10b2 0x1e2426185d70eea)) (q (w 0x28a229dc1df0eee 0x1dec1f084fb0c42 0x1dd41c687e7078a 0x1dfc3ba89cd152e) (w 0x1ddc3c484c30a76 0x23b44bd8a1d03be 0xe341c984ec8a77 0x1d9c1f08a7a8baf)))) (q (q (q (w 0x1dfc2c7859f0c66 0xebc3f546cd8bfe 0x1e0c4cd86cd071a 0x188430f876f0ef6) (w 0x1b360ef877713a6 0x2a22390c4110e41 0x2a4444d47678bfe 0x1c86390858e90b3)) (q (w 0x1d9a455c3e10869 0x23b44bd89d70d9a 0x103c49f453b8a76 0x1d9e335828a8d9b) (w 0xee44ec8a150ac5 0x1664223892891db 0x1dcc3be853311aa 0x1e0c3c285a103be))) (q (q (w 0x77c476877691ab 0x12b4500818091db 0x166c025817e9253 0x24a249fc2230282) (w 0x1a144608655137e 0x146428b8527088e 0x1e044768779127e 0x1df43c285a111aa)) (q (w 0x145c0ef87370ee6 0x1e0c311876f0a32 0x1e1629d850d0ef6 0x226a46ac57b13b1) (w 0xe6c1fa85530aca 0x1412476c4330862 0x1662494c4c10852 0x172c2e886270656))))))) (q (q (q (q (q (q (w 0x39c099892908a2 0x23b403e818102fe 0x141c46a87810a66 0x1e143c186230ede) (w 0x14ec286877b0a7a 0x77c3bb87870eea 0x24fc1f885969253 0x28942cf868f0a66)) (q (w 0x15941e885bf1182 0x1e242f185b70c0e 0x1dcc3be892907e3 0x188c3b785190a2e) (w 0x1dec29e87850f06 0x1e1c3ba853b0a1a 0x1f4476468f83be 0x159450149298302))) (q (q (w 0x12ec23385011282 0x1e04299892901ce 0x14f43c1877f11aa 0x77c3bb87870eea) (w 0x158c2bf86f288cf 0x289a2bfc3b913b2 0x1a642bf87810a66 0x1e242f184d71182)) (q (w 0x1de434784c308ce 0x146428b87730efa 0x1e143c181df0eee 0x14ec286877b0a7a) (w 0x12b2233c7870eea 0x15741c9839b0eda 0x1dd429e857b1136 0x1a3e1e885528aff)))) (q (q (q (w 0x50432186850792 0x6040bf80f901e6 0x1e0429988ed00fa 0x1cdc3b9877d0afe) (w 0x1e1c3c181df0eee 0x145c3b9877d07e2 0x188c3b781df0a32 0x1dec29e87850f06)) (q (w 0x119c3ba853b0a1a 0x187c29d85270f0e 0x77e29d850d0ef6 0x15821f8c1f31349) (w 0x11ea233c1f3077a 0x32c4dc457f8916 0x25aa379c3b9097e 0x21da39bc0cf018e))) (q (q (w 0x186a3b6c55d07b6 0x29a23b7c5830636 0x80c0fa47758762 0x1df61d984328eef) (w 0x77e29d852b03bd 0x12a229dc4590955 0x24342cb477f88b2 0x39c0c047818aa6)) (q (w 0xa2c33786848f07 0xe6420a85be8cdf 0x24362bd855c8f0b 0x1852494c4950bf5) (w 0x17b4436493f8586 0xcd417245ed8bde 0xb406581ac8bdf 0x266e21e879292f7))))) (q (q (q (q (w 0x1b3a4dfc3bb097d 0x10ec3c949cd889a 0x275e18387a493a7 0x8f418282ad0371) (w 0x266e4cd86ce93fb 0x1e82500c3510c65 0x15cc43649d393a6 0x27343d04a038ae2)) (q (w 0x285604f8430939b 0x190a50ec30706d1 0xda2512c13d0282 0x18c2513c30106a6) (w 0xd4c1b48a29855e 0x4fc0a18640947b 0x44006815c94d3 0x178c2e54a7b8f36))) (q (q (w 0xa412f87769513 0x2a561f0842e9523 0x10d253dc00714f5 0x7e41314a97813e) (w 0xc413141f992de 0x2a6e48982629533 0x271a54ec1e70abd 0x1e6c53d49c78916)) (q (w 0x36c0a5816c8f37 0x5bc061817294f7 0x5b4126807a953f 0x4ec0bf407b82d6) (w 0xeec04d842c9543 0x2a961dd88809547 0x184a553c1cf04ad 0x29644a24a7194e2)))) (q (q (q (w 0x178430c49419282 0x296615c82a08c33 0x2aa625c897b097d 0x6c2555c57f097d) (w 0x169c3174aad8192 0x12ec1ea83c2955f 0x8e44834ab18982 0x2ad60f782ea9567)) (q (w 0x2ade0d781ad04c5 0x10c41dc806503f1 0xbdc1b64ab98866 0x158c10481f49577) (w 0x122c25f41f58aba 0x158a55ec3bb126e 0xee40fa4abf8772 0x81415182e69583))) (q (q (w 0x81652f81f70386 0x241a555caab0981 0xeaa561c1db03a6 0xb4a4c7c371131e) (w 0x27644174ac5850a 0x10ca563c5490a96 0x150448344b18962 0xf842ce490786ee)) (q (w 0xa401585629593 0x2b362f186089597 0x10ca567c21500cd 0x157a568c89b07ae) (w 0x73c1294ad38af6 0x9f41a6832c95ab 0x2b66299859895af 0xffa49cc1cf1271)))))) (q (q (q (q (q (w 0x249c3094adb881e 0x2b761eb88cc924f 0x173256fc5a10c5d 0x16142df4ae18a66) (w 0x2b9621d87c495c7 0x2b9e04880830db1 0x95a574c0910301 0x10ec3e94aeb83b2)) (q (w 0x2bbe4bf87c895db 0x1f4a578c0fb0955 0x6543694af395ca 0x2bde21d884295eb) (w 0xcb257ac19715e9 0x2443e24af98696 0x894320866495f7 0x34003869c95fb))) (q (q (w 0x1c3a04aff9076 0x1a92580c7b5001a 0x2c02581c74d0876 0x18841504b018022) (w 0x443a24b058682 0x8a41168007160f 0x10fc3e24b098f9a 0x345834b0b8da6)) (q (w 0x1f12583c7cd000e 0x2c3e3698b0d887a 0x1f1a1e0ca370781 0x158a588c7cf0746) (w 0x123423b4b138736 0x247621e891c962b 0x1ffc58bc43b104d 0x1cd426d86ec9633)))) (q (q (q (w 0x20ac26d87029637 0x2c7e2388ab0963b 0xbb2590c43b0dcd 0x10f43724b2383da) (w 0x2c9e21e86dc964b 0x10f43754b298ffe 0x146c3934b2b901a 0x178c4054b2d8a1a)) (q (w 0x2cc62f1884a965f 0x2aaa599c5e30dd1 0x3245824aab8c42 0x14cc3ce4b358682) (w 0x2ce622686c4966f 0x2cee1f583e312c1 0x1b6648e8b210db1 0x2c86310853d0abd))) (q (q (w 0x185430b83db1351 0xe3c4d4861a967b 0x2cfe59e85fb092a 0x4a25a0c25b05c9) (w 0x82c30d4b43807a 0x2d1e1f484fa968b 0x11ec50480050785 0x8441ed85909693)) (q (w 0x87c2cc46118c22 0x2d362c1855e9697 0x2aea5a7c06302bd 0x14cc2ac4abb8336) (w 0x2d4e22c84f696a3 0x1c425aac0311551 0x1c025abc4cb099a 0x3441514b5989b6))))) (q (q (q (q (w 0x20722ecc2b90bb2 0xb925abcb5716b2 0x230c4594b598572 0x12e41eb899096b7) (w 0x2d7e266870a96bb 0xa8a5b0c4cd0e1d 0x2d8e17582e50192 0x2d8a55cc09f1571)) (q (w 0x2b7421945ef8bde 0x2b461c68ad095bb 0x2d961c683ff0861 0x1e4a5b3c0df0261) (w 0x2243214b698122 0xc645b34b6b8d0a 0xdfc29e4b6794de 0x25ee1be897a8a7b))) (q (q (w 0x27da4e3c4b3138d 0x15342da49f78932 0x26a62a589a88b6b 0x1b3251cc37b1471) (w 0xd7453d46cd86fa 0x1d1e008874694f7 0x29ca591c10b1645 0x6ac4834a738722)) (q (w 0x22460048890920f 0x26d2492c3751249 0xc55c49b58a8e 0x2bf60d38afc9573) (w 0x25f259ec8e91679 0x72c5b34b6d8332 0x1f9e1c687e696cf 0x280a436c54510d9)))) (q (q (q (w 0x15142f64a038a86 0x2b0e0d28ac28bdb 0x44a3adc5430eb5 0x1d1a088c111000a) (w 0x138c50b4113839a 0x285e3118aaa8e8f 0x24a50ec19b1439 0x2c02555c63b0c92)) (q (w 0x9c4fd4b018f6a 0x2dbe299855493f7 0x2dc6363843d0e45 0x12fa5b9c6ab0a71) (w 0x9c1754b758786 0x2de60f78b3c96ef 0x10c25bdcb651199 0x28dc2c84b7d80ca))) (q (q (w 0xe6c46845918abe 0x10f44064b7f8aca 0x21c643884fc9703 0x2e0e32786710611) (w 0x15da5c2c09d0865 0xe844b04a35946a 0x240a5c4c3a9170f 0xae41734b8b8142)) (q (w 0xd4448c4b8d8c2a 0x21142b3885286a3 0x21042b3884c971f 0x2e4e0088ab69723) (w 0x1c00680110d71 0xf042b14b95907e 0x2e5e1f484fc8783 0x16725ccc5e31035))))))))) (q (q (q (q (q (q (q (q (w 0x106444d4b9b87d2 0x31c0ac44198b7e 0x10e1ee8042973b 0x2c06382310681) (w 0x2e8608382e6973f 0x20ea5d1c4590b95 0x2bfa5d2c83f0bc6 0x3400886b90bc6)) (q (w 0x1a0a5d2cba5000e 0x440d9444b8896 0x15262a48007001a 0x44a5d3c1ef0b21) (w 0x440d64ba98522 0x2eb624785fa9757 0xf925d7c5e3109d 0x69c0288bb18472))) (q (q (w 0x2ece2f187a480a3 0x25025dac5331309 0x97421849418932 0x2ee62b38608976f) (w 0x4d609b81350c85 0xd0209bc0eb0c85 0xbaa5ddc35d0522 0x2ea41734bbd805e)) (q (w 0x24ca5dfc02d03d2 0x12ec26088c507aa 0xa60148b769267 0x2dde14d82910bf5) (w 0x2eea5e0c1ed04c5 0x31c1734bc3829e 0xb9a5e2c2990682 0x7bc1724bc78212)))) (q (q (q (w 0x2df602e8b7c9793 0xb9c17581eb1751 0x1854494861a9797 0x2f3e14282d4979b) (w 0x2f4618883150a91 0x2626504848f1311 0x4400680070d7d 0x1c0d74bd39066)) (q (w 0x1c3a64bd58022 0x200e4018011001a 0x1c9a5ebc29305c9 0x2f660bf88930272) (w 0x16fa52ec57b14b9 0x166a5edc54b0a9a 0x14cc4114bdd843e 0x3ec076870097bf))) (q (q (w 0x2f8e07384ba97c3 0x2f9637b84db0a5d 0x2d56001800916a9 0x1eba5f3c13b0e35) (w 0x1e525f4c6f701de 0x2f865f086f501de 0x1a425f5c00d0029 0x20bc0068011000e)) (q (w 0x2bfe0088afe97db 0x211a5f7c3e10b35 0x225a5f8c7a503b2 0x102433d4bf38106) (w 0x2fde048842697eb 0x3ec16b4bf98746 0x94c0248ab297f7 0x125444f4bfd84ae))))) (q (q (q (q (w 0x227e14182d8892b 0x151c0fe82af0371 0x40408281ae97ff 0x5a403b85209803) (w 0x152c3094c0382da 0x22743e8454f8a9e 0x301e2d08b4a980b 0x3026058820d04e5)) (q (w 0x24ea605c2f906d9 0x141c0b7493b838e 0x303e041817e981b 0x18c2608c5170d05) (w 0xd4c4e14c138a52 0x305602482269387 0x1a1260bc52b1255 0x18ba60cc5190a2e))) (q (q (w 0x305412b4c1b9386 0x14646084c1584a6 0x307608182ea9823 0x14da60fc5c116c5) (w 0x7c44d245378d52 0x30861e88606934b 0x94c12a801b03c5 0x308e00f81e083c7)) (q (w 0x30962af820f0b21 0xbce17d82f30c89 0x5a2613c14b1165 0x18a42dd4c2980d2) (w 0x19640f14c2b8c12 0xfec4c341e38c7a 0x30b604d88ee8cb3 0x14ba617c07d1389)))) (q (q (q (w 0x25ea524c3691492 0x1204231497b87f6 0x30ce0a086349863 0x2d3261ac57b0c29) (w 0x16842cc4b4d83ce 0x9ac1338750986f 0x30ee0cb83689873 0x118261ec59f1375)) (q (w 0x174432885e90d36 0x86c09e81450b9a 0x19461a58af9065e 0x60261fc89d0f8d) (w 0x241c07b82d90036 0x65c111821b027a 0x204457c832f0ca2 0x1946142834b0e9e))) (q (q (w 0x310619782cd02f9 0x203c0a2889d032e 0x1f1c1a587950c3e 0xbc432888169887) (w 0x310c40d8c3f05ea 0x19463d787c70f2a 0x187261fc0f70c69 0xf342bc458b8b16)) (q (w 0x94a2bcc5550ab2 0x5ec16c461d843e 0x4f46194c4384b2 0x744622c63d1867) (w 0x2b5c621834f03ae 0x30fa621c333065a 0x14343184c3f81e2 0x312610f832c988f)))))) (q (q (q (q (q (w 0x6e429a85e70b99 0x22432045e78d52 0x85c1294c4b811a 0x16ec1e88576989b) (w 0x143448c4577847a 0x31460cb8a42989f 0x1a8c26e4c538f5e 0x9bc3a846538ca6)) (q (w 0xbbc1b446a384e2 0x30ea62bc34b18ab 0x30da62cc34b05de 0x20c36d4c378a66) (w 0x314e62987c698b7 0x2cf659e82b9167d 0x22ca62ec5330ba1 0x8444d04c5f81fe))) (q (q (w 0x31860cf816e9343 0xc5c2c084eb0c35 0x1914359857889d7 0xad415d82e498c7) (w 0x319e0f28b6298cb 0x1f1a617cc2f0b35 0x178c3994c69832e 0xa3e3b5828e98d7)) (q (w 0x20aa3b5c50d1055 0xd7c3cd4c6d92fe 0x192c0a4479b86ba 0xdd4257464b8c76) (w 0x2ec1474c6f86e2 0xbd41b6428f8352 0x31ce04f896e98e3 0x212263ac3590e45)))) (q (q (q (w 0xbc431e4c778876 0x22c047864a98f3 0x31f657d818098f7 0x131433d4c7f83be) (w 0x98a640c439086e 0xf740204c838142 0x202c21e86e887bb 0x321e09d817c990b)) (q (w 0x2dda644c5830ac1 0x133437c4c8b8932 0x323e03b8398991b 0x1bd648a89d70de9) (w 0xbf648a82fd0df1 0x2f5248ac0ef15d1 0x185a4ebc1cd001a 0x129427c4bd58632))) (q (q (w 0x440068158894b 0x10140468b6a82b3 0x13ec550845f0902 0x143c29783cf09f2) (w 0x1da439a88530276 0x1dfa5b5c7f9107a 0x12940be4c918736 0x13cc25544a58a5e)) (q (w 0x2bfa649c52f02fa 0x1941fe4aff9076 0x32560d682e487fb 0x1b7264bc50d104d) (w 0x10844b64c998a1a 0x32761ac87309937 0x327e398813b104d 0x2462650caa705d5))))) (q (q (q (q (w 0x5142524ca386b2 0x6040738ca0994b 0x329e338830a9943 0x9525b1c1eb16c5) (w 0x32a60bf83298652 0x32ae2a385430c0d 0xdb40e782ef05d5 0x186a657c257195b)) (q (w 0x3ec3cb4cb18af6 0x4fc33d4cb3901e 0xdfc1bc855c996b 0x15761e583ac86ff) (w 0x142c65bc40509f5 0x32ee03a80b09973 0x2c2613c14f184d 0x2c265ec069012e))) (q (q (w 0x270c60c4cbf80ba 0x1c0088bea9983 0xc002815e97d7 0x33160a2878a9987) (w 0x2d3a663c07702d5 0x5aa54fc41b153e 0x49a28ec51d01c2 0x6c464a4cc981be)) (q (w 0x332e2868ca4992b 0x245c4264ccd9056 0x32a60cb8ca8922f 0x32a2506c3131419) (w 0x10e460c4ca98122 0x26d61e889b4999f 0x5ba668cb770c2d 0x66446b4a9f953e)))) (q (q (q (w 0x334e21d87ba8333 0x275627d89d509f1 0x335618c85f50c2d 0x202266bc3a30ab1) (w 0x1d4266cc8070b42 0xbe44064cdb86ba 0x443534cdd8f26 0x1eb266fc00d000e)) (q (w 0x443524cd399a6 0x1a12670c00d000e 0x2092671c50b0a12 0x9340b54ce58a1a) (w 0x17d461a424d86c2 0x22fe45f830c99cf 0x2652674c4550cf5 0xa6c3d38995843e))) (q (q (w 0x2e1c2564ceb84f6 0x5e44bf4b878956 0x132c0468089170e 0x14bc0bb8cb6970f) (w 0x2e1e2658b870a16 0x14ea65bc18b0e39 0x13f24b9c45912e6 0x1d12676c14307de)) (q (w 0x8fc4eb4cef829e 0x33ce0ec8b6e99e3 0x5fa27ac4f50ba1 0x2c9440341398272) (w 0x33d64be8b70964b 0x1eb267bc0af0835 0x64437c4cf98122 0x3bc6494cfb832e))))))) (q (q (q (q (q (q (w 0x1c3aa44cd899a 0x3382649c011001a 0x136c4064ce1906e 0x217421d8cfd8dfe) (w 0x324e4108c9299ff 0x2faa680c4db0f7d 0x2cb42974beb8dc2 0x340668086f69a07)) (q (w 0x325a682cae70301 0x14ba64bcc99089a 0x6443624cff99fe 0x10ec66c46c5832a) (w 0x33643194d078b76 0x20745cc86309a13 0x5bc24d80e29a17 0x2bdc402449b82d2))) (q (q (w 0x3436207806695ef 0x14ba687cae704ad 0x27240c04c97992e 0x344e0418c989a23) (w 0x12fa68ac0970865 0x1f40c04d178eda 0x1b740a286d09a33 0x346e0c0817d0106)) (q (w 0x3476084810b0365 0x2c7268fcae90e99 0x213a690cd0110be 0x2b1c68b4d2392a6) (w 0x21a43964d178772 0x25ec43a4c6b98d6 0x1db443b89b9149a 0x16442a883b9158e)))) (q (q (q (w 0x25ee2a88d168edb 0x1d8c52f80310409 0x2b1e0e18b62949b 0x20ba5b1cd2310a1) (w 0x2e545d48ba510d2 0x21a25d2c29119c2 0x1bac43586e71666 0x2cce29e8abe90d7)) (q (w 0x213268bc3b9097d 0x2d444264d238a66 0x7340038baa9a4b 0xf542774bab801a) (w 0x1cba1eac4bb0982 0x12d44a644ef92fa 0x1134370494d805e 0x349e56a82e48dc3))) (q (q (w 0x25425c1c2011705 0x176c25d495181fe 0x392694c1071742 0x2e8425d812b0922) (w 0xc40fb40e5820e 0x34b62d08a8c9a57 0x213c4248baf15c1 0x2cc62d08b309a5f)) (q (w 0x201a698c5e315bd 0x217c3934d338876 0x188c4154d3592d2 0x32860418ca09a6f) (w 0x34e60f5820f0abd 0x3252395c72b19bd 0x205a66fc37b07f6 0x92c2d94b5f96be))))) (q (q (q (q (w 0x10e10980429a77 0x1f9a5ffc1a517fd 0xc445c647e78712 0x2e7e0648b9e971b) (w 0xf9251ac5431469 0x69c5d843e5834e 0x6de0db85769763 0x2cfa2bbc1a91209)) (q (w 0x23a459e490591d2 0x2cfe2268014967b 0x20244028b2f10d1 0x214469788429a7b) (w 0x21ae226886a9a5f 0xdc43fa877f0fb9 0x350612289d69a7f 0x1f726a1c623101d))) (q (q (w 0x33343df4d4598de 0xa640d84d47903a 0x1ebe26587ae9a93 0x2e3a3b3c0010ecd) (w 0x21a26a5c60d12a6 0x352c5b14d4d8996 0x353e4be871a9a97 0x35464bf861f104d)) (q (w 0x8e2aa8023131d 0x26ae1bc838b1355 0x112a5b7c56716dd 0x319a222c1b9088a) (w 0x21b42dd444b8386 0x25ec104876c98cf 0x27ca104c9d9157e 0x2d54176476d8986)))) (q (q (q (w 0x1b440418aa092f7 0x26524f9c7b10e36 0x1cc20d4b5584f6 0x1d442658b9480e7) (w 0x214426588189aa7 0x1ebe3d787be9aab 0x14cc0738a310aa5 0x2c6c387870b12d2)) (q (w 0x24e42ac49698986 0x11441cd85d11273 0x2a6a518c4bb097e 0xa645e34d57839e) (w 0x356e1cd89849ab3 0x26aa6aec22913ad 0x28c21c3c38706fa 0x27b43de49ab8a66))) (q (q (w 0x2f1a6afc7bb0f6e 0x159c5664d61853a 0x136c42d885d0e1e 0x42432b4d639a96) (w 0x81e10381f69acb 0x1f3c3e989ed0fa9 0x1c244f6870e9acf 0x35a66b383070e1a)) (q (w 0x35ae3d3819b0ded 0x28726b6c61f0f61 0x2dec2194a1d8696 0x1eec50e870c96f7) (w 0x35a46b14d6f8fa6 0x35c6084894a9ad3 0x2a143854d738532 0x35a430284db10ba)))))) (q (q (q (q (q (w 0x35a63108d639ac6 0x1f2438183071149 0x35bc30f850d1046 0x35a46b18cfb0a5e) (w 0x292c2948a42914b 0x1bbc37d86f90696 0x135c680885d0e0a 0x1c166b488a509b6)) (q (w 0x217634e89ed0d21 0x22964758947083d 0x22dc4a3c06918c1 0x141c4be897f18d6) (w 0xdac43583430a5e 0x3fc45249ed8646 0x21740cb89ec914b 0x27b638288a51ace))) (q (q (w 0x25fc525c623104d 0x359c4f68c61832e 0x31ae4e1836a93db 0xdac6b1c3430681) (w 0x31cc1328ba51ad3 0x21ac21d8d3d10fe 0x352a435c22d1ace 0x21ac42e88eb05de)) (q (w 0x359c0cb870513da 0x252a42ecd6718c2 0x178c08384bb14a6 0x2d6a435c7d50f8e) (w 0x130c43549ed820e 0x34b43e8486b8996 0x2a344224a538f9e 0x205a598c5e31662)))) (q (q (q (w 0x212a5d2c8151a5a 0x2e825c7cb8f150a 0x2e3c2e7827b14c6 0x2e9408384bb08a2) (w 0x2cc626584c31662 0x294a4d5c1071355 0xfb25c7c52d1662 0x41c25d884908a2)) (q (w 0x210c5d7884f1aaa 0x1c1442e84c3171e 0x73c171485d8c42 0x237c2f185cf0c12) (w 0xb8e3e787d50ace 0xd2c3d4873f10d9 0x181418283010b76 0x135c269836d06d6))) (q (q (w 0x359c6288d5e90db 0xd2c3de4b8f90ba 0x180e30185e306d2 0x2e9617680d114bd) (w 0x2cc41a585e31825 0xb8c46f87b7108a 0x73c25f839b08a2 0x41c26184bb174a)) (q (w 0x2e3c38284cb18a6 0x2d4442442e390ba 0x73c1718843109e 0x12ec25f839b174a) (w 0x130c2658c53020e 0xb8e42e8705171e 0x65c521897f1ad9 0x294e42e82e314a6))))) (q (q (q (q (w 0x294c3e981971aa1 0x51c31a4a5385c6 0x237c27c88c103b6 0x1f24022850d0882) (w 0x1d0c3e787a70e8a 0x21b20a3c7c10f96 0x134c0ef81470a5a 0xe6c2288a9309ae)) (q (w 0x41c25d846d097e 0x294c26184cb18a6 0x51e382885d05c6 0x1d241f08a150f89) (w 0x1f243e8850d12aa 0x2cc665688de90db 0x21041a5850d1255 0x2cc25c7c7b71046))) (q (q (w 0x12fc1cd8b8f0a5a 0x132c62981070986 0x2a4c0a388c310da 0x41c25d846d08a2) (w 0x294c26184cb18a6 0x51e382885d05c6 0x180431985930aa5 0x14344248955188e)) (q (w 0x210c3dd88270696 0x11b41cd81470fa6 0x41c25d84bf08a2 0x294c26184cb18a6) (w 0x51e382885d05c6 0xb8e14c8949083d 0x62c38e814b19dd 0x1c160838c5e8b27)))) (q (q (q (w 0x314c37c81070cad 0x195e26184cb09b6 0x217606a819f024d 0x130c26584bb18a5) (w 0x31c38286f090db 0x191e32388c09293 0x294e07381071a41 0x191e22386470125)) (q (w 0x1bc2598c109083d 0x67c0b449ed93da 0x6fc08b8320971f 0xe1c4f68c950376) (w 0x65c65b4c138942 0xadc0c28c2918bf 0x1f12614c2a3056a 0x65c3e74c61832e))) (q (q (w 0x32de0cb8744995b 0x24a2c9c1970b25 0x1a1432484390892 0x6407986430c76) (w 0x348605b863499df 0x113a696c03d0161 0xf845674d3d80fe 0x20344ae8599012e)) (q (w 0x1a42d0843b0a66 0x66439a8885109a 0x2144423862110a6 0xbbc10a8d26910b) (w 0xdac1a1836d0682 0x1e2444286b90532 0x1efc52187d6910b 0x51c3eb8885159f)))))))) (q (q (q (q (q (q (q (w 0x349e0cc87d6910b 0x9945ca4d4b828e 0x1134375809512de 0x352c39a8bc3045a) (w 0x2214116814710a2 0x207408480d29a97 0x36c27b845908a2 0x18845ca83e110a6)) (q (w 0x27413282690862 0x113421d86eb101a 0x214469387350a1a 0x352c69b86b90532) (w 0x13f2442c885028e 0x2e44924d278172 0x257e4e2895e9a6f 0x191a6a5c82b0f7e))) (q (q (w 0x1db427c4647889a 0x15ac2a9476d8a5e 0xd1c1a285c90c8a 0x13f4198833308c6) (w 0x263c02580490d32 0x111c32386851182 0x224c00c876d0a12 0x1fe43b4885f1972)) (q (w 0x128405987d7107a 0xc82323c1450212 0x34c0f282bd024a 0x11c46b08a9305da) (w 0x2b3a092c109053a 0x1db2190c147110a 0x2152442c17d01ce 0x51c190885110fe)))) (q (q (q (w 0xcbc0738872931f 0xd24439c17d1876 0xd263eb87bf0e6a 0x2214252c4a51039) (w 0x55439a882b0a1e 0x263c35c81330296 0xa32567c321028e 0xcc41998459068a)) (q (w 0x190c025804909fa 0x142434186850cda 0x2184252889301f2 0x1da440e8cb9088e) (w 0x2cc099883d0ff2 0x252a252c82b0f7e 0x1ae40638861819a 0x35461908147131e))) (q (q (w 0x191a24ac4950bbd 0x2ac420e8d51049e 0x2144164882b094a 0x33c06387d7108e) (w 0x1efc190898f0d72 0xd22252c147159e 0x1ae456784a5029a 0xc840998147131e)) (q (w 0x51e0a387d7032e 0x2dd2190c49d02e1 0xd2623d838f0916 0x14bc32183a119c5) (w 0x14ec07c80f30efe 0x1f3c3ea87c70996 0x122e3e087cb0e86 0x12960d481ab0ba1))))) (q (q (q (q (w 0x3cc1d086850c86 0x116429d877f01f2 0x117c205866e8c8f 0xd4c4ef862d0b9a) (w 0x20443ee8d0b1732 0x205c299850d1036 0x135c4c7c8151036 0x122c4bf84cb09a6)) (q (w 0x188402283230592 0x15b405f866e8917 0x178c30385cd0b96 0x14bc5198a270a2e) (w 0xc8c16488250a66 0x132c411881f0fc2 0x122c3e48829101e 0x26ac397448b8c42))) (q (q (w 0x4ec376872d0e66 0x14bc44284c309b6 0x1c82567c48b165a 0x2dd62198431075e) (w 0x32861b682ef1941 0x21ae26d886b0df1 0x1c1c03e8b7519f9 0x39c083818115d2)) (q (w 0x338e26185331462 0x1fb467285e31415 0x136c2db8ce31062 0x5c2671c4d709a6) (w 0x11ec248835f091a 0x252c25d8a0d1752 0x33f60348107033e 0x2c41d86e90e1e)))) (q (q (q (w 0x216c67e86e29a17 0x32846858ce3105e 0x25fc26184db10d6 0x122c005814703be) (w 0x26ac37c482f959e 0x21ae3e787d50fa2 0x7944d5c2670019 0x604383807d04c6)) (q (w 0x26aa383c0e7020e 0xe3c1cb83c318e6 0x1c1c25d84bf08f6 0x51c4bf84c309b6) (w 0x8b45e1848b0016 0xe5e3108acf105e 0x39c518857f1561 0x208c41487ff15d2))) (q (q (w 0x20be04b8b748e0f 0x51c41285330e0e 0x1b7441488210016 0xe5c41187c91942) (w 0x2cb465147078916 0x145c23049ab8e4e 0xd0c33689190d16 0x9ec05f83410516)) (q (w 0x178c19185cd0b96 0x2b3c2998824959f 0x1dec11682c9144e 0x122c25088290e0e) (w 0x18841cb88230f92 0x122e22c8c5c872f 0x134c26b898f0f8d 0xc8c383c97f0996)))))) (q (q (q (q (q (w 0x2d443e8477b8592 0xdb44c7c7cf0faa 0x25fc26184bf0736 0xbbc084841f039e) (w 0xe5c3bd8c131ab2 0x15b4337477b8c42 0x289c28b86070b9a 0xb242978a330bc6)) (q (w 0x2cc40f87e10646 0x28c2337c8230a66 0x132c58e880f0e0a 0x2094299866f0986) (w 0xe5c3aa88231052 0xe5e310877b0f92 0x314c337c4cb12fd 0x1e9a519c3970ef7))) (q (q (w 0x51437b4acf90be 0x41c5678963145e 0x2c1028acf81ce 0x2e22102c3971466) (w 0x14ec25684ab0eca 0x2ac258ec53b108a 0x33bc44943498692 0x191c3de876516eb)) (q (w 0x114297850b0a12 0x2dd43db4647849e 0x32ac58e86470eb2 0x14bc284850b1a7e) (w 0x314c265824f008a 0x1ccc5a8872c8c8f 0xa8c15b81710e5e 0xdb41a182ef05ce)))) (q (q (q (w 0x1641cd898f06d6 0x27c0e784310866 0x143c567834914be 0x191c005852f0a0e) (w 0x155c302836c959f 0x1914182836c963b 0x1a141a3834516eb 0x1edc0a28cb910e6)) (q (w 0x2c743ac87e9105a 0x21ac52f839b039e 0x134c26b8a53097e 0x2c56784c309b6) (w 0x81610283970c8e 0x252a323c1450ed9 0x1dec529886d0bb6 0x8164bf8397040a))) (q (q (w 0x1d241f08a150f59 0x41c25d845112aa 0x25fc5f284c30f5e 0x191a439c7b90a1a) (w 0x314c4bf850d14a6 0xe5c10288730cde 0x12fc526886c840b 0x130c2658c5314a6)) (q (w 0x2a4a323c39712fe 0x358414e8763092a 0x25fc2658c531826 0x191c1cb86c1040a) (w 0x1ef45a887b88c8f 0x263a337c39b0f6e 0x130c25f839b14ea 0x73c33782ef0212))))) (q (q (q (q (w 0x12fc0688ba5178e 0x4244bf84c310da 0x8141cb8a331826 0x4960928c128cdf) (w 0x814323866f0ef6 0x290c3e44205872e 0xe5c10286478f62 0xe5e52187b0840b)) (q (w 0x19be3e783ed0fa1 0x1eda3b1c6230409 0xfb43dc477b9486 0x18c41a587b70f7a) (w 0x290c3dc48738c06 0x1ef2519c5cb0a66 0x28cc3bd4a4d9486 0x14123bdc603149a))) (q (q (w 0x1144519c56510b2 0x14cc28385cb0c0e 0x178c3e787d10a5e 0x21b4228866e959f) (w 0x136c62986f9020e 0x1f542f18acf0996 0x30642cf8c1a8cdf 0x15941e883770b7e)) (q (w 0x181c2e583050352 0x32ac2f189531222 0x141c2828451149a 0x86c32245bf8a5e) (w 0x1d944258c190b36 0x178c1e387bd0fea 0x181c39083050c4e 0x21642b2854b0c1a)))) (q (q (q (w 0x289c65585bf07c2 0x3444ce43c78a5e 0x1d8c1e3866e8b7f 0x34021e3c147040a) (w 0x11441a5886d020e 0x132c62988730c62 0x19bc1e385270c06 0xf1e0a382050ec6)) (q (w 0x25a429986010b95 0x340442d870f0e16 0x2c443e2460189b6 0x81430f83c68c07) (w 0x162401f83de840b 0xf1e0a58d02807f 0x340a2c4c9ab1051 0x26aa318c205029e))) (q (q (w 0x1c1c3e48829116e 0xf1c609466f8646 0x81416486310cde 0x1f1c46b8724878f) (w 0x27a437c46318996 0x41c381870f1636 0x8140a786310976 0x18c61e384db0986)) (q (w 0x18c433789490975 0x132c26182050592 0x1f22318c3c709b6 0x22142c4466f910a) (w 0x53c596866f165a 0x18c4067847d13da 0x4cc1e384cb09b6 0x24621e3c625040a))))))) (q (q (q (q (q (q (w 0x1a743a283590a36 0x54c0aa81570d4e 0x18c628d871c8b13 0xd2c198821f09dd) (w 0x13be6a7852f0c62 0x77c136887f19e9 0x13be099815109de 0x1d04337ca430e89)) (q (w 0x14bc52186308e0f 0x13bc383814d1a9e 0x23cc38e44ef8b12 0x1c1e3bd87a70fa2) (w 0x21ac0d08a6301c9 0x180438381df04da 0x4cc517886d08a2 0x132c62984db0986))) (q (q (w 0x316417440e582a2 0x6c40d687410e8a 0xe1c6b280e51292 0x130c26584db18a6) (w 0x51c1e3858909de 0x21fc1a440e5840a 0xf1e31080e4870f 0x132c277c97f0c8d)) (q (w 0x13ba2c4c3c718a6 0x14343b644ef878e 0x8140998a530c03 0x13bc1e386470b12) (w 0xf1e24a8bc6840b 0x396072861f0409 0x1f543e4850d12e5 0x31a4102c4cb032e)))) (q (q (q (w 0x65c583449581ca 0xc3c61482e889df 0x25e401d84ef1786 0x2df404b826f0162) (w 0x61465b834900d2 0x33ec0838c5f15ea 0x1c1e62787c88b13 0x300c0cb83430faa)) (q (w 0x239c62f8af5030a 0x317c24a858901aa 0x1256072814719f6 0x8162c9820518a5) (w 0x33ec0838387196d 0x33ec102810710c2 0xc22102c0e5092a 0x181c2ab82af03a6))) (q (q (w 0x129c4b0856d0c1a 0x14344b684f9080a 0x190433a84cb1956 0x5140c180f301f2) (w 0x1d0c3d387c9170e 0x32ac02282c90f82 0x45c0cb8c530996 0x2ac20e9ccad19f6)) (q (w 0x13e41f08451130e 0x514157c50d12da 0x41c0cb87a70f92 0x2bd467d8cb703a6) (w 0x514438438781ca 0xe6c3d387c90c06 0x314c26584a9032e 0x354069845108e2))))) (q (q (q (q (w 0x18841c3829d01fe 0x3940ef8cfb18be 0xabc3e44205840a 0x32dc0e98197020e) (w 0x164c57a8cfb0266 0x81c09341d381ca 0x31c061875f05d2 0x33ec0ef81d3019a)) (q (w 0x30e0728185040a 0x74e1cd8a7f0c05 0xc2460c834d1231 0x254c30382010ada) (w 0x18e432186710bc6 0x74c2568a6701f2 0x1f040228c530996 0x1e9c3ea87430f96))) (q (q (w 0x74c083894a83a7 0x33ec65681170592 0x2bd465b86231852 0x3940cb80e50186) (w 0x2954057816a83a7 0x254c177885d007a 0x6143e687d50cae 0x35407f801315ea)) (q (w 0x74c3118c5f19f6 0x3940cb80e50186 0x32da057c0c30c3e 0x2bc0e9c151029a) (w 0x2be07280c318be 0x2bd2061c5331735 0x2bc072820584da 0x65c3e640af828e)))) (q (q (q (w 0x81e52187be81cb 0x2032157c45d19d1 0x2ba40c084af111a 0x2c41ec89e28613) (w 0xe1e04b84310866 0x10e41f184c51181 0xe1c4068bf9073e 0xc2407980f90c6a)) (q (w 0x11642668711033e 0x20f43fc8769103a 0x2dac0348853008a 0x39c5744387908e) (w 0xe1c417880d0692 0x20fc0a38ca10dd6 0x1f5c35c81971056 0xe1e0578789015e))) (q (q (w 0x65c24ac623040d 0xe1e1c380af0fae 0x1f5c0cb8621040d 0x358a1c3c0af070e) (w 0x20fc133836b1752 0x65c116826b0fae 0x116452d45898fae 0x195e40e85938862)) (q (w 0x73c260839b16a1 0x195c5188a5f0962 0x2134299885f01ce 0x214c35c8847013e) (w 0x1baa338c7bf028a 0x19c440689bd04da 0x20ac2c487bf028a 0xe1c35c87d7032e)))))) (q (q (q (q (q (w 0x65c24a80af028e 0x352a24ac0af0fae 0x28144264589813e 0x20ac2868589101a) (w 0x188430f80af0f7e 0x2bc35c8387092a 0xc2407382e2870f 0xe1c6b9881d08b2)) (q (w 0x1f5c3c48853032e 0x65c4158207015e 0xb8e31180af0fae 0x10c4184c07d04a9) (w 0x213448b892307c2 0x125642988470f12 0x20342c4cca906d5 0x65c17187bf092a))) (q (q (w 0xb8e05787890fae 0x229440e84cd0e21 0x333440e44959ae6 0x1efc14e8d71032e) (w 0xe1c171882b092a 0x187c05787d7032e 0xea452042e385c6 0xaac145866b0002)) (q (w 0x14cc2e58ced0ba2 0x1da41648323109a 0x195a24ac4590ff2 0x1efc0a2889500fa) (w 0x1f5c423881d092a 0x20ac42983870166 0x9842584495815e 0xe6c1a084c1097e)))) (q (q (q (w 0x73c61d8b510686 0x356420f884d05de 0x12c608487d70532 0x51408481970c01) (w 0x214c24a84b10f7e 0x211c3eb838705c6 0x12ba24ac0af1056 0xe8c2628715148a)) (q (w 0x12c622c839f0872 0x4245588a630b7d 0x125440684b1103a 0x211c41e876910a6) (w 0xe1c05987d7032e 0x351a24ac0af1056 0x65c24a8621024a 0xe1c00580af0fae))) (q (q (w 0x28454d412585c6 0x82c6ae42e383da 0x14f42b1438784c6 0x2af423d8936892b) (w 0x184417444b1800a 0xba655f85dd0ac2 0x16fe1be83790971 0x1776390854b10b1)) (q (w 0x2afa300c3d70785 0xee43798aa90366 0x195e4d08ac68c23 0x19ae55f8a91118d) (w 0x1642338c9411289 0x24aa33ac1ad0376 0x15ec53646f386b2 0x1d7e5ed8a788e43))))) (q (q (q (q (w 0x29742bd82030abd 0x1db611681f88ec7 0x1dee41b87f30731 0x12fa17ec2fd0f19) (w 0xbb23c4c02b004e 0x12ec25f85db0d86 0x1d3450287548d87 0x25ea417c10b0d7e)) (q (w 0x20bc25d8b5b0bb6 0x1b1a2edca930942 0x1f12363c1930312 0x2874385482f9486) (w 0x183242dc7d1109a 0xbf43eb86f909b6 0x514283888490c3 0xc5c361486b8ffe))) (q (q (w 0x2212361c1071a52 0x21ac5938871828a 0x30ea439caf50a0e 0x2186430834b0dea) (w 0x2104446c09115d5 0x223441148a58f3e 0x77c45287490f2e 0x27445ae845104da)) (q (w 0x148c283819f10c2 0x259c2b2886b10e6 0x10c058488d97b6 0x300c661815f00b6) (w 0x105c18e82bd0576 0x12342ea85210c2e 0x27442c38b5d08e2 0x21cc291862110c2)))) (q (q (q (w 0x22345ed89670aca 0x1f2417c889c8087 0xc7643887971056 0xc645e987491925) (w 0x11442ea826f0c2e 0xc744e8858716ba 0x2f6c4b3886b0086 0x1f42021c8730a0e)) (q (w 0x65c3e4431d832e 0x318418e8a050bab 0x10e021850710c3 0x20ac3e48a1d0e05) (w 0x216e361885b140a 0x161c39c826f0019 0x141c2ed882f10b6 0x21cc0218bdb12ce))) (q (q (w 0x2f6c4b386c319f6 0x21c458b40438086 0x65c57645db905e 0x141c2ed8c610d87) (w 0x281458b40438086 0x120409f89248bb7 0x12843a4852f110a 0x9bc580485b8b82)) (q (w 0x10dc21c885a90d7 0x1ec428387a7032e 0x10c3d987b90f5a 0x61c37c40438c42) (w 0x63c37641878e3a 0x1f440cd870a90b7 0x130c430852e90e3 0x14ba430c0430a0e)))))))))) (q (q (q (q (q (w 0x176c63b48738a0e 0x141c0cb852e8bb7 0x21843d380430986 0x63c3e140438c42) (w 0xe2c1c4852090c3 0x17d44d340438086 0x22360ec82588713 0x229617d81d505ad)) (q (w 0x2e82479c88f0fa5 0x153c4a24941862e 0x252621d87fe928b 0x257242dc18910b5) (w 0xedc448496787d2 0x354080812892d3 0x25ee37a836c92e7 0x61a4c3c3590e69))) (q (q (w 0x3364316418790b6 0x1f3c446878c90b7 0x9c4580499d95f6 0x134c49249ab84de) (w 0x1a403a823093c7 0x27b653084ba93d3 0x31da50ec1970f4d 0x79c6444a2f87d2)) (q (w 0xefc0f8856283cf 0x28be5178426877f 0x29060a7814b0e99 0x2642522c22d035d) (w 0x1e82526c48d0926 0x1c72529c84303b2 0x19f435a4a5b9542 0x1ad64e382e68cfb)))) (q (q (q (w 0x10c4c88a4d1691 0x2976597880c938f 0xbb45918109035d 0x29e662a8ab494c3) (w 0x20a253fc0271781 0x1ad42ef4aa98c46 0x24341bc87208d6b 0x2b1e0188bbc8e43)) (q (w 0x2c460148acf8866 0x27ba58bc21f1105 0x63436949ef831a 0x5f442f8be69637) (w 0x2c9e0e78578963b 0x1a12597c06902d5 0x2c825adc4d509b2 0x185a5b5c57b0406))) (q (q (w 0x12525acc31116b2 0x1ef25c3c1f3077a 0xa4c5e34b898c46 0x239608488e48527) (w 0x10c447783fb0d39 0x26fe08589be977b 0x1ca4a1c9430b75 0x12d430d40738b62)) (q (w 0x16c60748642896b 0x2f06001800b021d 0x19ee24180bd0cf5 0x2aca5e1c1fd04a5) (w 0x2d4026801f03fa 0x6040bf825704aa 0x11bc4b54ab3855a 0x2f9e12589ba978f))))) (q (w 0x78a51ac2011469 0x2acc1b54bc39786 0x26a41754ab386da 0xc5c25f861b07ae) (w 0x3d789ce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,17282053281010712182678097677928431687),(18,569517707961641409315949715604),(20,101167351849095),(31,4888595568657619472939853511205009),(33,1094496220117393614),(40,247610677466957843638193053736),(57,8892321548159524642955),(61,544755278406032920444406988938),(81,932353986194964614),(87,1117019163707097209),(97,4243233078744281899050),(114,1876001),(136,117659959230615),(137,1026919683100868776),(146,9150621008333282427014),(154,15089733908563463725062),(155,123615100178949695544115210),(156,32437740740622),(163,1117024664419754118),(172,68916815309192502525001883),(173,119859250954395),(174,819735405792378934),(179,121508719665298),(195,10470228001),(204,532509),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,13282196227155414196269),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(224,16107552912),(230,107214464712872),(233,986374640459890721),(239,1425454),(240,10847144907794660253702),(241,2069053383902744697172133669044258),(243,1121523314097250473),(250,8523413684433464967302),(251,1035923583082487942),(252,8486322025257252274310),(258,16174669857),(259,1116994970222862368),(260,74962330121229603585056975),(274,10994520702001000833034),(275,10994736881380184383498),(279,102266259734699),(280,95669055742090),(281,102266125508746),(282,102266259726474),(294,544750745893543643508466991252),(314,126451555524672),(315,111060204503104),(325,11289668611578937106450),(326,11289920813158069854226),(327,282270278373146871828672757766),(329,968375087236817043),(335,837769598330101906),(336,1089971177462849682),(337,1089973376486105234),(343,19109680895795185690677187267669344262),(369,7637789816663504404615),(372,330794342172799683370721218246018749218966),(377,123617129618052973334986786),(382,1116992773347082297),(388,9596952618),(398,868385),(400,74054823978158554413744268),(404,274752016016957454),(420,599232500292500697545736077446),(424,544998783004925981),(447,15571148995),(450,14794739153262386675778),(451,68915671633582329186009230),(452,9187573055923462799541),(459,981886979388481568),(463,4243215057748501389391),(469,12027664488512367419398),(470,12027736546106405347334),(479,1040455773166362759),(480,8523413693231168536710),(481,1035941177416278150),(482,8486466158039662133442),(483,5030639288877022623496438497558675),(490,9150553451042148909206),(491,75264487744112170787610774),(494,1049431081818857606),(498,247605539200129040543652315146),(502,522480785875066962),(504,1040455772629557383),(505,12175328513094859710474),(510,130305953980587),(511,119860459298954),(512,119860593516682),(524,16175136909),(527,842273746773524627),(535,113813011087375),(546,2292159898610373250297334113517585),(549,8929061902373466005673),(553,13892149319),(560,12470404365078758055954),(561,12470512451469814947858),(562,12470512453668838203410),(563,1044962121035997319),(570,1089990970954121427),(571,981902380739747986),(572,1089988771796639890),(573,1089990970819895442),(574,1089990970954113170),(581,4243233078744281964594),(586,133056410730662),(589,465519862336850895076083253388),(594,7718191139),(600,8929206034605582499975),(602,9187523502031762817175),(614,50033617797145),(623,9187505488733838868674),(629,1121523314298642585),(631,98967590600737),(634,4243192539749491818523),(654,66196547657538609962229900),(657,14832844956),(658,932353984919879819),(666,194620672491619),(667,222109000056931),(668,194621209395299),(669,517963990832963606),(670,1982691),(676,124806650757288),(679,16711983320),(686,12027736552154121953286),(695,544992186337779753),(698,13282160193960348811304),(699,2028404386284037923462673126735878),(700,108807751488354105707266086),(703,1089990971155439762),(708,355820108649979936),(709,9187577545777181294761),(710,1080992019110232232),(711,9150670557827942875336),(712,9150666051479267508390),(713,7637591620890867195930),(727,13429734148749316948012),(728,123615100178949695544049670),(729,16108069036),(730,15906611372),(735,14497276099),(746,14630469665),(747,136354006221005),(748,134704335896755),(749,1080983763511009339),(750,1117025214175731912),(755,67128468243458542767206983551720685602),(758,299616854756740847033538379810),(759,8929075413172348158118),(760,13724918087124272185396),(764,136355885498580),(765,134706416484532),(766,136355885252788),(768,1049465170840576134),(769,1035945575864393792),(773,108807788399861599707005000),(776,69823436044572409723961478),(780,1121523865061097589),(782,58827831894054),(792,10469744704),(794,14351864145614343323654),(795,120410415939723),(796,14499438098204019736582),(797,14647012050793696149510),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,119859250413600),(805,1825580289944514897476308764278790),(806,3350811),(807,14499591230488700059682),(808,117660227911766),(809,2434136767347830231678982132613144),(810,3187015),(811,8929264587446643253417),(812,120410415964299),(815,3350823),(816,3186987),(819,3350827),(820,3186995),(821,1040455773166624950),(823,657601420891480096),(824,616567288431679170618871972040),(826,614090803558139176332473483398),(827,3350845),(828,80273610948675),(829,16617236416925606785221221818539524102),(830,2990435),(831,14647165200672710262850),(832,3318087),(833,14942313105852063088706),(834,15052993570294320398402),(835,3318091),(837,3318099),(839,56631426097222),(840,1035908187906162790),(841,262466865186225991416331452422),(844,3187027),(846,1089951383434608754),(849,1085485170021245014),(850,1080944184179867760),(851,702641815480746012),(858,604188189753717388217981264050),(860,1116972981198831736),(863,80273610948714),(864,1884387),(865,16106774561),(866,10201727009),(867,85771571175457),(869,7896138818633998917771),(870,1026942225236975816),(876,16107815056),(880,15369109617),(888,684627416971264024),(889,508965587939500061),(890,1116992773347090489),(898,6752197464743073595478),(899,981851246938292284),(906,3357699279667998572614),(907,128100017422374),(912,75264524642109967430238414),(917,810742502202245148),(923,1040449725315375251),(924,1121529912375042229),(926,1117010367546572857),(928,837749804301860922),(930,80273610948672),(931,9187568539678377894089),(932,481935743771099215),(934,927821796849270862),(936,963869287847886934),(938,981864992377716826),(941,2454431560583041301546289728946210),(943,1121528812595151042),(945,9187564043226314096814),(947,1338782651207984607975840436797446),(949,136354072559709),(950,69520134529876093897367686),(951,1121523315305160857),(954,1121523315976560841),(955,100067236438150),(957,1080980472493310064),(958,113812943519879),(959,517963990832963654),(960,8891812585319558627398),(961,10133700622),(962,72846340947973834312057026),(964,118761685377159),(973,6973711533059362496566),(983,1117010367815032890),(1011,1035948325181448397),(1013,119860660633798),(1025,927840490828922958),(1047,113254932635680),(1066,136353267253361),(1067,136355549659256),(1068,16175136971),(1069,1080977168051961934),(1070,55616380669045303061651592),(1071,50031738748950),(1072,13086498841),(1073,113813010899089),(1074,118761685901447),(1075,8412692696941886718105),(1076,544999334170386520),(1077,8892168412026016768058),(1078,945858186396508249),(1079,968389932254576791),(1080,10201415713),(1081,14831779872),(1082,127008023109834),(1083,74962256293719262832951494),(1084,9664602218),(1085,113813078196363),(1086,68916594069877852527411339),(1087,13892804747),(1088,113812742217863),(1089,56628540203050),(1090,968324503526703130),(1091,113812742398087),(1092,113813010628679),(1093,13892698183),(1094,463901001343385614),(1095,9664602176),(1096,8412683683694915035271),(1097,50031738748942),(1098,50032141623310),(1099,58827831894030),(1100,544971292731129894),(1101,16175136972),(1102,4362559544),(1103,265742617134940179),(1104,66527701721141),(1105,66528037666857),(1106,544992183451983894),(1107,30238717452302),(1108,3691192334),(1109,113812742193227),(1110,1044962122311065775),(1111,68308736531263476317208622),(1112,1121523864993988761),(1113,963850593868234838),(1114,55314591967526261657600136),(1115,707150362641645626),(1116,1040432131183337622),(1117,1117010367546597430),(1118,1121530462063755417),(1119,2434136759790973803798492227059736),(1120,14315123807345938333762),(1121,7932924192900087103622),(1122,14430003350),(1123,127008023109774),(1124,4243215053349246623782),(1125,9187528005075795230806),(1126,1035945575462789254),(1127,113813211955339),(1128,1044962120432017583),(1129,1040432130981970062),(1130,9187564043226314367183),(1131,4362338333),(1132,102810176348224),(1133,85769021038653),(1134,15503745190),(1135,544997684231585830),(1136,783706608773414958),(1137,66196252509633430609363084),(1138,972895731307700371),(1139,118211795427475),(1140,16711983288),(1141,842274297670213779),(1142,8892317045655381794914),(1143,127007485706375),(1144,481918149437284378),(1145,16107307072),(1146,118211392684167),(1147,113812742463623),(1148,119856432029786),(1149,1695939),(1150,8486484158686758821927),(1151,7969898772231695442056),(1152,15906472108),(1153,113809588076679),(1154,75264561576132708304060583),(1155,29922832695026112912244742),(1156,2170465435547780508135207559380998),(1157,481917598876090382),(1158,1121528813870399686),(1159,136346555850807),(1160,66528171671602),(1161,12483649674),(1162,391856601444909081),(1163,1116994973847191595),(1164,66528171753532),(1165,463924642386993199),(1166,16107814929),(1167,118211393175753),(1168,517946946456313882),(1169,517972787932512298),(1170,282280555275775397087943393298),(1171,9187577545770603921478),(1172,134706416525492),(1173,62129588371516),(1174,131946697457681),(1175,1040449725315760270),(1176,85766202433595),(1177,8412710711340798935190),(1178,131953543413904),(1179,968389382498336903),(1180,6752183927553227538483),(1181,136351858401432),(1182,837728358858350635),(1183,1121523863249158325),(1184,1121514516997619865),(1185,1121515066820010092),(1186,9187577558973267247304),(1187,66497856761726133561598091),(1188,119860592779354),(1189,8486326530506415587462),(1190,119310837670039),(1191,136905573990569),(1192,828762948898070675),(1193,66528171720760),(1194,6107578442),(1195,2028466290842674116885172300431366),(1196,34760565358550211042435099),(1197,73752592532275843088703636),(1198,62129588420682),(1199,932323194366025787),(1200,2028466291749516060052333485178886),(1201,66524815818777),(1202,58829979639837),(1203,508965588342366287),(1204,8412683683695116361863),(1205,1040449725517127830),(1206,6107512858),(1207,96218677321870),(1208,43432856961041),(1209,65289927079803932852248712),(1210,1085494518957400233),(1211,15052993570294521757762),(1212,126455515504774),(1213,1116992773347090464),(1214,5905842205),(1215,6107627552),(1216,55616491349509745386070151),(1217,48384350666807),(1218,544997684231815238),(1219,1116978477548445757),(1220,74055635657431192826331271),(1221,13893189767),(1222,1121530462130856089),(1223,1089997558358999078),(1224,69521204589670402503540930),(1225,8486331036855090659496),(1226,481935191867539503),(1227,47832447057946),(1228,100616656699542),(1229,113261912653878),(1230,8486430115489485545514),(1231,47832447057934),(1232,1040455771153162409),(1233,70126220951341723301773506),(1234,1040455772629491847),(1235,1121530463808970968),(1237,1085469776858456122),(1238,891353100192596835057327996998),(1239,109408387129442),(1240,1121530461929537689),(1241,47832514355250),(1242,297140974715045566830390820916),(1243,128101225758808),(1244,1040450275608510671),(1245,136905372827879),(1246,43432856993809),(1247,972895730905047175),(1248,123615875086320927827410954),(1249,15089887047995372142626),(1250,13892698187),(1251,569519219266561946583702241474),(1252,13893156879),(1253,12507189738243388162054),(1254,131953610326070),(1255,145657470096019569166547312004427082432546),(1256,1121528813870416093),(1257,131955221250102),(1258,2332724720236450689190755142156294),(1259,1026919682631098536),(1260,1044962122311327951),(1261,1040451924875927757),(1262,63779258589276),(1263,4280162597887810429010),(1264,8486466158039527440518),(1265,2454453842597238586166346861051922),(1266,517964540253012019),(1267,63777848959005),(1268,783720353943920781),(1269,98531217830747915955060808),(1270,7969961796231957798986),(1271,47830433669134),(1272,2068998919981883390543564107759622),(1273,65893320060433420574384160),(1274,136903694680181),(1275,134706416558269),(1276,544757697290793403921059741836),(1277,118211594018951),(1278,1000292125770471208420668547106),(1279,10402136086),(1280,59379802398749),(1281,299615645683329272013247643682),(1282,481935743771074619),(1283,35738154893337),(1284,8929206035155875692742),(1285,287235942948317587565823197250),(1286,65288746528717261354746001),(1287,1085494518957547718),(1288,1085494518957662409),(1289,123615579938415747535069194),(1290,113813010899083),(1291,968382784086392978),(1292,34458149440711615975153682),(1293,132506990485703),(1294,12482723873),(1295,14563377184),(1296,972895730301067417),(1297,102158438020457321854566470),(1298,15089733922307694616582),(1299,66524815990816),(1300,50581561876533),(1301,544998784414605404),(1302,7564079388915934544008),(1303,1080913943650156558),(1304,65289927183382873440575586),(1305,8892321555856642752617),(1306,297137347494716231541116469282),(1307,127008761258150),(1308,1026942225639629000),(1309,1040450275608019079),(1310,50581897388064),(1311,63475173277808086433841299),(1312,7600900817820719300686),(1313,4362559520),(1314,7158178969948368552070),(1315,463919145969926223),(1316,544986136809275424),(1317,131953945608282),(1318,69521389057112788866498754),(1319,16175128777),(1320,118761684885527),(1321,8855473083357954695207),(1322,8412710713539151020189),(1323,522480784196984851),(1324,1103514961828012178),(1325,702611573944090638),(1326,1117025762320228430),(1327,8929061901822569136274),(1328,532372856547274895651708911754),(1329,12415672352),(1330,136905574121529),(1331,63227757641747),(1332,14942272563556993163270),(1333,1040450275608289415),(1334,70126220951343373106135234),(1335,9187505488733100589209),(1336,9187568547375831818456),(1337,1121529364297220297),(1338,35738087784480),(1339,70428452361209932601024662),(1340,69822218379288215059660832),(1341,8117409665079062012051),(1342,1121515068766748853),(1343,824254950485975175),(1344,9187564044322335940742),(1345,56825896815999337094086801),(1346,7584178280),(1347,64383048328715367900954771),(1348,66528171802706),(1349,118210788769875),(1350,66528037666919),(1351,2434171435411844410366175868420162),(1352,12215181455),(1353,1094493471136735379),(1354,113812741644303),(1355,932356186829086859),(1356,896312544523829383),(1357,837765749099577482),(1358,1044962122311000233),(1359,4787193425973100968219013121548428),(1360,50029926785038),(1361,968387732895309959),(1362,118211392708743),(1363,11207565326),(1364,133053457252442),(1365,1582191371073917348503010435743750),(1366,873796744135131270),(1367,63778855551021),(1368,8486470663288824971398),(1369,30225580753343275612766222),(1370,1040432681274695830),(1371,7158124910807975280774),(1372,968387731553378443),(1373,4362526745),(1374,968391031765778567),(1375,1040455773166624934),(1376,69823804979453883109982342),(1377,2089335797133173826439968242941962),(1378,517946396499173414),(1379,109413756493959),(1380,111607611670570),(1381,127008760782983),(1382,66528171851832),(1383,932346290217533575),(1384,132505044328590),(1385,1121528813870399654),(1386,11207565354),(1387,32439284441130),(1388,517973337956999210),(1389,121510666264714),(1390,8597218683924583137414),(1391,63779258589244),(1392,522480785875066930),(1393,136905372827849),(1394,13825351744),(1395,113259361722383),(1396,43433863675926),(1397,56628540203022),(1398,16106774592),(1399,119852673531936),(1400,48384350765111),(1401,16107814976),(1402,1179681),(1403,131956832059494),(1404,35738087735338),(1405,113253993013263),(1406,163425616307353245215308726278),(1407,1089970077414260850),(1408,837768498281513018),(1409,1080977170065604742),(1410,56826413423925238221193362),(1411,98967590600768),(1412,6899893027719043416128),(1413,113259362263104),(1414,13824950289),(1415,13825605696),(1416,113811803005063),(1417,127008760971335),(1418,995415378779332754),(1419,481941788937347119),(1420,131956026753114),(1421,79169132437529),(1422,837755298705047574),(1423,73450730012249808406995078),(1424,1044962120163614886),(1425,968374537145409671),(1426,13825605738),(1427,108809485518330779562426408),(1428,119860593033306),(1429,136353267449976),(1430,14631010397),(1431,66496823744058005491163275),(1432,968376736504135827),(1433,1089998117846769830),(1434,56826413423925238221193367),(1435,8486321992267675230262),(1436,83572548313112),(1437,2028466291749516073564784185065478),(1438,75264561576132708304052391),(1439,657604719695413361),(1440,828762948696924331),(1441,65289410570967669760229521),(1442,136904768684201),(1443,481935743771074586),(1444,4908912642396202648349303235002568),(1445,486447590205251631),(1446,1121523315976298665),(1447,981896331680506002),(1448,517972787932479526),(1449,517964540790104138),(1450,806203163278794799),(1451,136353804386393),(1452,1121515066753458342),(1453,15052993573043099418649),(1454,70428415467721786926940354),(1455,117657945587801),(1456,1089954680358510679),(1457,9150675063618673508408),(1458,981898531710288010),(1459,616555801939071663091001532552),(1460,927841582420713487),(1461,9187564043224166654121),(1462,5906112541),(1463,4464630041924447559718),(1464,113260167823388),(1465,224308023345251),(1466,1012671525831125984707963273248),(1467,1103498469489172659),(1468,75264635363083714307678375),(1469,69521278372141444151459974),(1470,13892935819),(1471,1040432130981437511),(1472,136353267253265),(1473,2129900615736198756450881027457048),(1474,113812742463633),(1475,1089998117309702279),(1476,133055604736058),(1477,113811198763143),(1478,1121523862846480534),(1479,56825306493165181198278796),(1480,1117019159009247337),(1481,4624869764775942602002249773301894),(1482,1116991675178483832),(1483,481935193411280922),(1484,1089988765688963158),(1485,481939042305957930),(1486,981870491076845706),(1487,6936818040514165268627),(1488,968375087236792473),(1489,522480785270988887),(1490,8929174493463661822102),(1491,74962256293718160435437736),(1492,8412557571359201657000),(1493,1026919682631073959),(1494,134706416476340),(1495,1090003059340124272),(1496,247606446115881703097323814922),(1497,1116992770998689846),(1498,4464630041924447559750),(1499,113813010899115),(1500,544999334170386488),(1501,6899906541816393212058),(1502,73148535468849246529241202),(1503,68915671629080378624761991),(1504,117657945956491),(1505,2069053384809512871379047926808610),(1506,6936818046012461760659),(1507,8523382168583599734931),(1508,1040432681274720431),(1509,69823878640316744065187990),(1510,1121529363692978356),(1511,517946396499173398),(1512,1121521114201645228),(1513,98967590600810),(1514,1121530462130839705),(1515,828762948898177171),(1516,981870484633419790),(1517,1974501),(1518,486447588594638895),(1519,8486484121854260568154),(1520,117659959230487),(1521,118761685925911),(1522,6862873409089941487648),(1523,136905372786861),(1524,963872585039691799),(1525,810742502202146832),(1526,1035926881885814886),(1527,111607678853162),(1528,9150620988537844391975),(1529,58827831894033),(1530,2028471242602572963435951522136070),(1531,43435675926575),(1533,47832514355238),(1534,16616688737389691984191060295848968198),(1535,1819518574713471015),(1536,7932973744041330139274),(1537,539805937133561809179447034001),(1538,7114022968),(1539,508965588342104111),(1540,72541969418522507976229004),(1541,66524816007200),(1542,6936696433977169379421),(1543,25840670949393),(1544,1824012830908153922),(1546,10994736881380385718310),(1547,62129588109345),(1548,1837523629790265410),(1550,828762947891437703),(1551,6863017558368784269427),(1552,66528238829641),(1553,10847144907794660253719),(1554,1117024664487215270),(1555,7896048723000072126550),(1557,544997684298620984),(1558,127007485730951),(1559,932304503674585103),(1560,12470512453119216607250),(1561,14351864159359312551942),(1562,1121530463808970936),(1563,517976086736068650),(1564,1085485170021490774),(1565,4362567736),(1566,136905372786797),(1567,14351864157160289263626),(1568,2213875032562933694490),(1569,247607957310063222529385119778),(1570,2028404386283927211470834052063238),(1571,7785373756),(1572,481918149437308975),(1573,14942159963120948363279),(1574,32438747504678),(1576,532539),(1577,14362820694),(1579,101709188128800),(1581,963849490866233359),(1583,1277985),(1584,13825064993),(1585,19940691821695221934719340174572306466),(1586,103916131229862),(1587,279805884049183222329493487650),(1588,14362001441),(1589,15089887047993962807328),(1590,1117012562409095200),(1591,5839020054),(1592,35737819226144),(1594,927827290380312637),(1596,960671696029278924051612762146),(1597,1825612478804273427330400673480719),(1598,927776710764789782),(1599,927837185045168150),(1600,2028461339989211299521756143894534),(1601,932341341542989959),(1602,133054732566642),(1603,50029926785046),(1605,1103503417291497651),(1606,83568857112640),(1607,68916594038347704447410317),(1608,896279553872953431),(1609,981883686357368922),(1610,7158165463545855164550),(1611,1080983767000743968),(1612,119856431865872),(1613,50033080877071),(1614,1080949679992610877),(1615,1080983767806246939),(1618,414381199336103968),(1619,118479157797546218477649944),(1621,8121000024),(1622,15435874337),(1623,6752183906659083747342),(1624,1121528813870317752),(1625,981902378725490711),(1626,16617195854582279560451134473835200518),(1627,80273610948641),(1628,6107537434),(1629,6383294111765278867592),(1630,7637672708777528352904),(1631,6309507128873035325576),(1632,247616118039010515035940519970),(1633,119859250946183),(1634,837769592356388891),(1635,66498483964537087903039633),(1636,55617266144289887205113992),(1637,50033618018336),(1639,1837523629790322754),(1640,75263602219316446341030067),(1641,131955221282874),(1642,1121529912375025817),(1643,463924643528040486),(1644,131955220652110),(1645,64684505060910222651138134),(1646,9150512902143969075257),(1647,66196326490279354777616518),(1648,1080962878159519856),(1650,14630600797),(1651,9187573055923462537397),(1653,73448995856122863338127407),(1654,58829979664395),(1656,125356406562984),(1657,4243233079294842822703),(1659,8707854107422428897417),(1660,927843781712404495),(1661,1245217),(1663,9150666037730405482528),(1665,119857237131296),(1666,927820691229900822),(1667,131955220684904),(1668,1080977166441234492),(1670,66800715464475091397607563),(1671,113259361722406),(1672,113812741292054),(1673,981863889845477391),(1674,113812742217867),(1675,1040450275608486038),(1676,9596829718),(1677,8043618164836046995478),(1678,1022435325195247754),(1679,62265066780993344697008150),(1680,117570471157442691138142214),(1681,1116958686003912803),(1682,9150125555744053444646),(1683,409868249765961747),(1685,1035937327380496551),(1686,7416311777693990502540),(1687,9150675063626592550962),(1688,544998784414605372),(1689,13825351786),(1690,981870484633419798),(1691,282280555275775397087943393303),(1692,127008761110697),(1693,1966317),(1694,101553901269623918823596043),(1696,1067478468093370536),(1697,117660294266966),(1698,14361845782),(1700,7158178974346951868550),(1702,544999334170386519),(1705,9150548929847785488473),(1706,1117024663345430617),(1707,837765747488931879),(1709,896282853884354658),(1712,1094492919300546707),(1714,986407080079843475),(1716,6899884017769867911200),(1717,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca4d4c1970fa9 0x27c0d84bf9843e 0x2bc3eb4c139906 0x7b414c81ac9837) (w 0x158a614c2eb05ce 0x116427c4c4f83de 0x316622c84fc98ab 0x2e4e00680071725)) (q (w 0x8c262ec3f700cd 0x2df41ff8bb7976e 0xc644eb4c73847e 0x15ec1bf4c778636) (w 0x8f411d83309913 0xbf637a82fc8663 0x1f7a37ac18f1229 0x2d2423a49158b7e))) (q (q (w 0xdfe1bf89a29693 0x4c00a49a38af6 0x11642574ca1801e 0x34d458e87b09947) (w 0xe861d08552963b 0x109a654ccdd0f89 0x32d2253c183094e 0x144c28884fd19da)) (q (w 0x1c543a483a5073a 0x15042e5439d87d2 0x6ac2ce4cb58a8e 0xdc41ce4ccd834e) (w 0x333422c8715196a 0x2440c1439d87d2 0x60c21284ae996b 0x27a41a04ccd89fa)))) (q (q (q (w 0x27a615e82b302d2 0x2c2541ca83173d 0x40c45a4b9f804e 0x130c4bf4037806e) (w 0x206266ecc69116b 0x1a8e3fe843b0d46 0x58c5cf8a63025d 0x58e613803518d2)) (q (w 0x31a40b18a630261 0x203c66e8c27006a 0x58e3e38c5302a6 0x58a5cfc35f19b5) (w 0xf7c6474c27833e 0x336e2b2860c991f 0x33761a1850702d9 0x1f41348ab30ef1))) (q (q (w 0x31a43ee874f1022 0x1cf41b64ce38f8e 0x1f7c058807714de 0xec0cf8c691026) (w 0x2c2674cce30f8e 0x35408a802f191e 0x33a4098812f01c2 0x204c3ef820b041e)) (q (w 0x204e671803b033e 0x105c5b38c0b1039 0x1d4406f816d02d2 0x31a43ef803504ca) (w 0x204c5cf87c70f2a 0x105e0cf81630ca2 0x22cc14b8a63058d 0x5a460180690932))))) (q (q (q (q (w 0x9943a880df02da 0x2e7c3e38c690c46 0x67c0b186511026 0x32ec3a84417882e) (w 0x1d4224cc19f01be 0x5a4095807513d2 0x22ca4f4cb9f033e 0x2c143a880350456)) (q (w 0x27a406a80df0932 0x130c0b18813173e 0x14340cf84170a5e 0x31a43288623101e) (w 0x45406a8a828933 0x2ba43fe8433005e 0x1de40b1849901ce 0x2e7c0cf8c69082e))) (q (q (w 0x1e0a0b1c6511026 0x105e0b1807d18d2 0x141c0558a1f0251 0x67c634816d02d2) (w 0x58c3288813173e 0x26c3514417882e 0x22cc02e8b048933 0x105c06a80df0932)) (q (w 0x204c5cf8163184e 0xaec49f41638ca2 0x58e0b18700882f 0x58a24cc34306d1) (w 0x235c1b6872505ee 0xa820b1c79518d2 0xaa431f46a381a2 0x205c2d089428c7f)))) (q (q (q (w 0x350a3a8c73d05de 0x19443a884c312fe 0x7c4641475198d2 0x1f1c3a8836c9027) (w 0x1434515475198d2 0x1c0455d87c6927f 0x15ec30a8c390632 0xafc61c4701903a)) (q (w 0x216454884309287 0x250c6588a6d13d3 0x157c3ca87df0e02 0x1d4440c881d0af6) (w 0x31a460587c68e03 0x1cf430449438f2a 0x250c380473d8bfe 0x1acc16585788e03))) (q (q (w 0xdac17a89c30b9a 0x204440b853306da 0x1f1c40a8c690e9e 0x1c043a8881b0f2a) (w 0x1442cc49439286 0xdac17a86290b2e 0x1f1c40b853306da 0x1c0440a89430bd6)) (q (w 0xc8c3ca8c691022 0x14f4127881b0ca2 0x30d44948cb080a3 0x1cf65cc873c8e03) (w 0x58c36d80871565 0x1d3c40887fd0f8e 0x1443bc8c690fba 0xf145488b2082c7)))))) (q (q (q (q (q (w 0x226c42c838d0862 0x20640b187df0ca2 0x159439e41638ea2 0x20640b1857b103a) (w 0x33cc40b473d8ea2 0x159439e88151036 0x1443bc879502c6 0x166a028c6510c42)) (q (w 0x2ec0a4416387d2 0x194622c8b968293 0x1cf63cb87930f3e 0x1a123a8c9850f9d) (w 0x12b23bcc4c50992 0xd2c31947958746 0x250e2f1862c9253 0x2ea467082bb05cd))) (q (q (w 0x34ba536c1e5106e 0xb9c13d8a83967a 0x2d9e1a1836905de 0x18845b381890e61) (w 0x7bc536835f0fa6 0x1344518881894db 0x21445b1870d0986 0xb9c18882ef061e)) (q (w 0x213c41b8ba919c2 0x9ec16d8a829463 0x14cc51882290682 0x794310884f1092) (w 0xb6e53681ef1086 0x13e41cd8a8b1031 0x1a92518cb5118aa 0x235a536c14b029e)))) (q (q (q (w 0x1cc413287d30d8e 0x1b1e0f682db14da 0x14544278a311091 0x210c0ab88270c42) (w 0x2ebc4f34a318266 0xc443e9862110a2 0x209c28a8c290e62 0x338451886a502aa)) (q (w 0x7bc0e787f30d8e 0xb6c536873103ca 0x96c5e242db83da 0x279e16d82ea8d8f) (w 0xaec105824719c1 0x2a0e0c9836c9463 0x98c04a86e70fa6 0xb6c11689e705de))) (q (q (w 0x1b9c0c98a629517 0xa4416d83870132 0xa64352883713ce 0x234a04cc7d31516) (w 0xc4c67049e79596 0x2641764313861e 0x63c1b6409985b6 0xbbc545c7d305b7)) (q (w 0x2e72189c3130e1a 0x29fc1a08a6d00b6 0x20dc31183871462 0x71c04c82dd05be) (w 0x5f2189c3130452 0x29b439887d30312 0x98c17083410266 0xe1e04c8a7f01ce))))) (q (q (q (q (w 0x2024373819312e1 0x1a941c3809f012a 0x29fc18980e7178a 0x24621c3c7d30132) (w 0x33841ae87310a2a 0xcd417281e5048e 0x213c41383870686 0x214418986210c46)) (q (w 0x2a2a536c3371463 0x40c38687d3060e 0x8b442882e5155a 0x28c404c83130fe6) (w 0x7b436386a49517 0xc4c1168a6d1516 0x83c5e646c79462 0x8a41728ba90522))) (q (q (w 0x26441b8a7f005a 0x292a518c6c70626 0x178429985cb08b2 0xb940f78b791086) (w 0x2643f98a31155a 0x188442786c70626 0x42c3524a319092 0x28c440c4a4b8212)) (q (w 0x2de2518c0991496 0x64c0c04a4b8586 0x1f404a86e70fa6 0x264073822d04c6) (w 0x292c67040999462 0x7943638313048e 0x28c411683870132 0xc4e55c81148133)))) (q (q (q (w 0xe1e3bf8cb30959 0x1b1e3df82f90f4d 0x28c63ea8b530f91 0x6ee0de81bb04e5) (w 0x292e41381450f75 0x1fb2199c2850665 0x29b61b983770b2e 0x18763de861d1095)) (q (w 0xbd41a38c4502fd 0xdb41b580f705e2 0xd1431e4a7f8302 0x2a2e0bd8c3f065e) (w 0x5f416a8c3318f1 0x22c04785771516 0xdb453f834705ea 0x16845f7457786d6))) (q (q (w 0x2a2e076885e94ff 0x1c1255cc19f1685 0x2b409547058206 0x52c0b440ad825a) (w 0x2d9e03e87829687 0x33425bcc09515ea 0x2f342c6838f07b6 0x44a1edc2910536)) (q (w 0xa442c6c26b04ce 0x39c65b81809733 0x347a5cec07d0532 0xde40738435196e) (w 0x6c44708b9d06f6 0xcec13148e18532 0x2e7417088e1173f 0x201424587fc91c3))))))) (q (q (q (q (q (q (w 0x2e763ff880b100e 0x14f42b18ae90866 0xa417080e704f6 0xa6c311802f0216) (w 0xb74470810319f6 0x2fbc5cf81de97df 0x238416e802905c2 0x23861d18ca28053)) (q (w 0x2e7e26f8a6f021d 0x2fbe4148ae11049 0x4ec3998ae10e5d 0x4ec4114bef97de) (w 0x2fbe0be8bef0e5a 0x9ec30b85e118be 0xa6c148870101ce 0x2b9a380c62305ba))) (q (q (w 0x9bc039818107ee 0x1c045cf8c5f0a46 0x3c00180e70532 0x77c5e685870226) (w 0x188c01488e91732 0x1ce14882dd0536 0x60403e8c5d15cd 0x185c5cf826f15ea)) (q (w 0x23a4007800301ce 0x322c1908b768e03 0x1cc03787010643 0x8ac0ef833d0bde) (w 0xa6c5e685870226 0x23a45cc82910532 0x1ce170802905ba 0x17be1af806f0641)))) (q (q (q (w 0x205c3e386f30e49 0x1c0625686f39196 0xf6a247c48f08f5 0x2de44698725841e) (w 0xb74148829b179a 0x232e014822d00e6 0x11642ea4ae783be 0x46c30b85e10b9e)) (q (w 0x1a44d4862302d2 0x2bd4083814f18d2 0x9ec0c28cfb18be 0x46e16e80290536) (w 0x185a5bbc09102fd 0x141c6458b79943e 0x38a613c2dd0236 0x5bc30b8121092e))) (q (q (w 0xa4414c832102e2 0x4840348d048243 0x46c57380e7029e 0xc8616e8029184e) (w 0x2cb45bc85e117dd 0x9ec2c183210c46 0xb745e6811b01ce 0x327a190c29b0522)) (q (w 0x2cb442d8b770876 0x253430b86230bc2 0x48242dc53d0ac6 0xf6c42d814f00de) (w 0xa6c61383210226 0x1cc01482e10522 0x46c57382dd11d2 0x1f4c64e836a80df))))) (q (q (q (q (w 0x15fc24786168243 0x1be19a806e8643 0x317c57a814f165d 0xcd408d43db830a) (w 0x2f3242dcb670237 0xa6c14882dd0e4a 0x116436e472580e6 0x316c25780830dd2)) (q (w 0x6d41854ae78302 0xe143bc86730c86 0x16ec22080bd0a8a 0x2341568d45095e) (w 0xdac1b68c9d079e 0x1bcc518818102fa 0x11fc2f78b2d0e02 0xfdc5cf83990c2e))) (q (q (w 0x2b9c035806707c2 0xcec19e839b022e 0x188c2b18113021e 0x15442c185811666) (w 0xb2429e885b0e4a 0xb8407382990bfe 0xa4022800f0006 0x46c474806f00e6)) (q (w 0xb7414d8bcd0aca 0xa646581df0522 0x1ae18a85871799 0x1ac1758bcb1679) (w 0xa4414d8113062a 0x23ec3ed406b8052 0x1ce1e88a3480df 0x1ce2089c31119cd)))) (q (q (q (w 0xc4414a85f50d6a 0x6d664487f28237 0xa461bc837b0869 0xa6e30a855b0865) (w 0xb760fb8d2b110d 0x1302185c02905d5 0x16061dc84710212 0x1f1c3ea848b0f91)) (q (w 0x1f522c1c7d10f9e 0x17be3e887cf15c2 0xb9235ac4cb0a5d 0x7a418a830b8616) (w 0x1c0604d877c8de7 0x28a392c54d1a81 0x7a416e40a39a2a 0x216e18789508fe7))) (q (q (w 0x229a443c38d12d1 0x2f6c2c748a7831e 0x232e2df89908b1f 0x29c21e2c8fb0789) (w 0x16fc5ae48e98a9e 0x25a61c78a4c92a3 0x12ea0e6c1cd1725 0xc051499181a2)) (q (w 0x6460c884cc8147 0x271a01fc38f007d 0xdd433d44cd8b7e 0xe1e25083868b7f) (w 0x25aa157c375055d 0x153c33842e985d2 0x2be2ff80ae8ce3 0x2daa1c8c391110d)))))) (q (q (q (q (q (w 0xe2c4b4467b9912 0x25a60648990910f 0xf5a174c3b905d1 0x113404943d7820e) (w 0x11c4cf40938876 0x2440ef464b8c96 0x271e1d983989323 0x231a518c41107fd)) (q (w 0x231a526cac11596 0xd3c5574a7180fa 0x13dc0998c0c955f 0x73c1854ac189fa) (w 0x7960f281de95cf 0x1e5a52dca5b0f91 0x5ca59ec70301da 0x1560af815b00aa))) (q (q (w 0x1efa0adc24d02d9 0x702126c6f7060e 0x83c54e41c18162 0x1ffc0a287ac953b) (w 0x2d9e0a28b9696bb 0x57a4ccc2031331 0x2c052405b80b6 0x1204492415f800a)) (q (w 0x6140b78c5e96d7 0x2e4e0cb87d696f3 0x2142363c6c70f15 0x2e5e3d087d305f2) (w 0x20ac5cfc2f914e9 0x3036075818097df 0x25ca613c10110b9 0x244404497390ce)))) (q (q (q (w 0x22a603e88a89853 0x1c6a61cc10101a5 0x5c21acc34b06b2 0x2922029c05300b6) (w 0x1540b6471b8696 0x311628687fe80ab 0x23d2609cc1304c5 0xc0c1b64c5b8142)) (q (w 0x194c34181b90607 0x31e607d879c98bb 0x12ea249c4930f09 0x333c297478589ce) (w 0xebc43d891e9917 0x247e06a8b4290f7 0xa746b0860f0bbd 0x160436083c71526))) (q (q (w 0xf1e549829d08e2 0x1606083831714ed 0x4a2307c3a31769 0x1b3a53bc12f057a) (w 0x5f407d8793137a 0x1c0c17b87c89527 0x1f240c986dc976b 0x32766628796991f)) (q (w 0x2441f484a709f9 0x70612481c0894f 0x21d4219805f0c21 0x8c2a9461190ca) (w 0x219630f80428047 0x2ca258fc005163d 0x143e2978b710a1e 0x18f2539c5c114e5))))) (q (q (q (q (w 0x2dc617882f5189a 0x165a44fc0f5113d 0x1552202c4050816 0x35aa626c20103fa) (w 0x1eda651c36d113a 0x1e7a662c7b90a66 0xc3c5834b37966e 0x33460e782d8999f)) (q (w 0x2d42671c56719e5 0x2ea41764ce79116 0x84e10983dc99d3 0x1d121eec3171839) (w 0x188c2c14c1d9102 0xbc52f82ed04f6 0x1d1460e83bd0062 0x33ac30f87c8877b))) (q (q (w 0xbb43108a9b03be 0x26c219802f0fa2 0x30740f687f2983b 0xef43a2809b11de) (w 0x1fce2b289ae877b 0x77a4d7c14509f9 0x2fcc3d34c1d85c6 0x1d1460e86d30fa2)) (q (w 0x30761de862317e7 0x1d9c05d80f30305 0x172c155808319da 0x30742c187c908b2) (w 0x14f41f887cf0a66 0xb240ef86210faa 0x1d1400b87430f82 0xef45f983230da6)))) (q (q (q (w 0x315260ec7d10f8e 0x1d9c2cc80bb0c4e 0xfc43e7892307de 0xb243ea853d0b8a) (w 0x5c3e387430f82 0xaac3e487d10646 0x7b464182150c42 0x14f41f8858299d7)) (q (w 0x1f3a675cceb0c42 0x1f5429e83f107da 0x1f5422c8ceb0fa2 0x188c3e387c90c42) (w 0x1d141de8bf3183a 0xfb60418ab2877b 0x10c25f9c7f50dd2 0x178c2e645dd8bba))) (q (q (w 0x2e1e3108b86983b 0xc002836d0779 0x2bd4677c2ef19d7 0x1d6441683ec99eb) (w 0x204267ec6e30fd2 0x150440f88391746 0x132c25448118a8e 0x1b8c2b38c2a9747)) (q (w 0xdb41b381930dd6 0x33d40508ace9857 0x1f743a783ec9a03 0x141de86db18d2) (w 0x340440881df0006 0x1b9236dc6210c46 0x64c3a7c6e30916 0x1d745594c8f991e)))))))) (q (q (q (q (q (q (q (w 0x1d3c24580830fda 0xfb436e474f99fa 0x323c3a787530fc2 0x141de81df0db6) (w 0x2e1c68088110006 0x2fca36dc6210c46 0x77c36d87651352 0x20440018005077a)) (q (w 0x1b6e31186211a02 0x9ec173802d05c9 0x1b9a36dccf50db6 0x9c48146e78106) (w 0xbb41088ba88e9f 0x20aa2a5c54b05d6 0xef44b1881d0322 0x240e3118003000a))) (q (q (w 0xdb4223868313f9 0x1c34284836b151a 0x1c0c38886ef0df6 0xef429784091206) (w 0x188c4088003000a 0x1c22377cb5719f6 0x33ec377884712c6 0x18840018005077a)) (q (w 0x1df4518858e8ddf 0x26c31180031316 0x1bbe37787118db6 0x167c3bec50d1285) (w 0x175c24b89c69207 0x80c01b8a0d0066 0x40c0e08273038a 0x706004809b006a)))) (q (q (q (w 0xef41b682ef159d 0x61404d8003000a 0x1bbc36d87110382 0x70636d809b11de) (w 0x31cc5c5839519d1 0x9940f682691906 0x7060e086db0c46 0x80e56388810db5)) (q (w 0x80a0e0c1c1062e 0xc00283bd14c6 0x14f20e0c1c119f6 0x70454d42038c42) (w 0x9ce050800303da 0xf740f481f305ba 0xef45318b10872b 0x119a1eec003000a))) (q (q (w 0x1f456744678af6 0xe540e08be90302 0x14f224bcceb05de 0x12c22ebc3f10c3e) (w 0xc68e8a3b05d2 0x125a0f9c3f103e6 0xef41ca8cfb1486 0x175c0f98003000a)) (q (w 0x1d3c17541f388ce 0x262c42c858705ba 0x33ec677827303e6 0x2f644f942e9872a) (w 0x46c66180e302d6 0x77c2bf86c10c42 0x68c1fa841319f6 0x138c366807d0142))))) (q (q (q (q (w 0x2a944c584df09ce 0x42c49b8abd11ea 0x145ed82e9137e 0x95a071c1f30012) (w 0x14bc17581cf1a26 0x130c085893708da 0x1dea0f9c3dd137e 0x12c41fa83990dc2)) (q (w 0x2af4004898b03e6 0xf744df84e30216 0xf720f9ca6301c6 0x9ca0f9c1f3154a) (w 0x77a139c0a111ea 0x223a0f9c27303e6 0x7cc1de87d3154a 0x38e07180050006))) (q (q (w 0x33ec1ca84e7137d 0x28b455140e381c6 0xd404d83bb1122 0x33220f9c18501ca) (w 0xecc2764273861e 0xdc506803301c2 0x9cc65d800703d2 0xd40f98c5f01ca)) (q (w 0x38c0c28af50136 0xc17140338206 0xecc01c83de806f 0xce0198cfa8073) (w 0x40e001809f0ed9 0x19a0f4c1890d4d 0x21fc1fb806d16fa 0x7a43a24067812e)))) (q (q (q (w 0x7a60e1893480db 0x16420f9c1f11849 0x319a171c55f0422 0xba618083050c0a) (w 0x1c721cac5b91285 0x1ca42dc862f1386 0x15c460c82010e26 0x178c38f87290c0e)) (q (w 0xd6438e43b38a4e 0x149c4a9873487bb 0x179a1d9c7350766 0x2ee42b98a030552) (w 0xf7e2d585e30c12 0xab41ee832306b5 0x1a0c33b83df05d2 0x250c2d585a90d0a))) (q (q (w 0x1c7c38987291232 0x134c26b85e313ba 0x181a174c3b30e6a 0x178c1d982e9072a) (w 0x312c29b42e98e6a 0x301c10f88971106 0x2eac2a48ad286b7 0xece2c38b44872b)) (q (w 0x69c0d58b9b0eb9 0xcbc0ba82d487bb 0xd2c178827d14ea 0x17144da85ba84fb) (w 0x122456b859915f2 0x24a4204834b15be 0xf444e743df8b42 0x16ec17a840907be)))))) (q (q (q (q (q (w 0xd2c56f8489113a 0x1da41efc5a11252 0x1efc426883d0ff2 0x1ae213ec7bf04fa) (w 0x6ac2cc43f7813e 0x30bc0c04467834e 0x1f5418382da88db 0x66c52142db8e1e)) (q (w 0xc1e3878b890faa 0x12263878abb0fa9 0x20a43ea819b12fd 0x1ef45738252892f) (w 0x3174276c3470472 0xdac17782ff0882 0x20e43fa876506da 0x13543ea819b0f0e))) (q (q (w 0x135626d885309b2 0x25a415c830b0545 0x32c44c9861703ee 0xbbc1b687d48547) (w 0x135442783b30546 0x136c40d8853137e 0x66c24b84c316c2 0x1e8c18387d50e1e)) (q (w 0x66c53144978912 0x13b43c344d58faa 0x14244bb44d98faa 0x13b621b8b5b0a5e) (w 0x13663ea84d906d5 0x191417f89c3140d 0x1fd441c84ed0eca 0x214c41484d509b2)))) (q (q (q (w 0x1e8c24b880b05b6 0x1c3c0cd83070912 0x1c3c0cd83030faa 0x34845fc419b8faa) (w 0x7f431e8c3302fa 0x1ef41a3884b0c3a 0xdb41b582ad0c46 0x1fd4559808d0112)) (q (w 0x1f5441c87651352 0x349c0be42db8f0e 0x231c1eb814685ff 0x3cc3d1881b0962) (w 0x4fc0be80e701e2 0xc0e414819b1352 0x4c401c80d50375 0xe64297803d0986))) (q (q (w 0x1dc034847f0a12 0x111c2b28c090d0a 0x8f439985bb033e 0x20e43fa823706aa) (w 0x16dc0cd87f71076 0xdb4177844106d6 0x277201cc7d51352 0xf3c3bc8c5d090e)) (q (w 0x25fc628850d182a 0xe40dc81fd060a 0xdb41b582ad0882 0x23404486431052) (w 0xb6c1818c4b0cca 0x16dc03e80911016 0x20e44d487f51566 0xe63b287870faa))))) (q (q (q (q (w 0x214a0ddc13f05fd 0x94265849d0c2e 0x1c0455283991036 0x19641fa8bbd0d3a) (w 0x20ec05981bb1052 0x10c41f084330fee 0x26a41b682ef0336 0x1e8a012c4c30faa)) (q (w 0xee41dd82f9015e 0x45c3ea881b09ba 0x17c431642db8336 0xe0c20582db0d6a) (w 0x26a41e78527089e 0x143451142db883a 0x166a17fc9a90a5e 0x9445618539047a))) (q (q (w 0xee442285570aa6 0xe041e882ff1036 0xb6c2978409089e 0x1aec34a86a10d36) (w 0x312c31a80010d52 0x10c41f0841d014e 0xab401c84330736 0x234044836d06d6)) (q (w 0x1d944d487f51566 0xe63c387d51072 0x2a9440d80f30959 0x9441486590d3a) (w 0x26a401c80b30376 0x10cc1cd843107c2 0xbbc24c8b42804b 0x35409480ad0156)))) (q (q (q (w 0x2a843de8733033e 0x26c34e819b112a 0x1f40c080e7012e 0xe63ea89a9004a) (w 0x2ae40558a5502d5 0x29e0cf80d50252 0x29c39981391711 0x1fdc41d80391052)) (q (w 0x25c04d869d0336 0x5fc099818101ce 0xe64d4802500fa 0x29e4d484c312f9) (w 0x2ac61d82ef10b9 0x3540b6816b0686 0x141c0538733033e 0x4cc01c84c30a5e))) (q (q (w 0x6040bf869d01ce 0x9403e809b012e 0x963ea89a90336 0x20e43b287f51565) (w 0x1e1c012880b0122 0xfb2012c7d51352 0x1e1c41c87f50eca 0x9437487d51352)) (q (w 0xe61f0896c804b 0x3212053c0a111dd 0x2b621d884f04da 0x27fa0cdc80b004a) (w 0xc4c01242db9352 0x1f5217fc0030016 0xbfc17083039ad2 0x8b44d4809f04c6))))))) (q (q (q (q (q (q (w 0x66c07382db004a 0xb455683028337 0x604099807d04c6 0x39c01287f702fa) (w 0xb6e12d8ad2805b 0x25840cf80810dd1 0x1204492816b16c2 0x16944aa840f0826)) (q (w 0x10c423683e107fe 0x1f442588390eca 0x25fc1e78181008e 0x5f4414813b0e66) (w 0x25845b540819352 0x202c04784370e92 0x25fc28683cf0102 0x212c41c87651052))) (q (q (w 0x26a40be8181008e 0x2cc01682150c46 0x66c34e80c1018e 0x202a016c9a901ce) (w 0xb40128b8b015a 0x20618c82c6805b 0xb9a056c07d02fd 0x3cc66640c1862e)) (q (w 0xacc45c419b88b6 0xbfe2d88b5a85c3 0x2ad41758031015d 0xeec4c442eb897e) (w 0x4b43bc82131036 0x2aec17a870f1386 0xae416282e70f46 0x185c30d86230886)))) (q (q (q (w 0x9ac3748c8515fe 0x1fd43b2826d04ce 0xbbc1b580251072 0x290c3de802d06da) (w 0x212a181c4c31352 0x213c2208a8f0b42 0x149c1e788390fea 0x1e8a181c5ff0606)) (q (w 0x132c605881b05d6 0x94261830310a6 0x1ef4016836d05de 0x2aa2012c9a91486) (w 0x290c3de802512fe 0x7bc20f40259352 0x9601287d4805b 0x1f22175c1450305))) (q (q (w 0x27bc3e343038efe 0xc4e12e8770860f 0x1f1c25684c316b1 0x17fc4578ae5157e) (w 0x313c1cd85510592 0x39c3b881ef0a7a 0xe060c6897086ab 0x1f141e081070df2)) (q (w 0x164413686d30862 0x19452f80e706aa 0x2a6c67880030016 0x7bc3e686570626) (w 0xc4e19d87710a7a 0x1be431184d10605 0xc4418787c70fae 0x1f0c1168b0914c2))))) (q (q (q (q (w 0x6f407f893a8607 0xe043e243558466 0xc3c36984310df2 0x194678826d00ba) (w 0x1f343e182e306aa 0xbc4d0830301ce 0xe6c18988b91792 0x7bc012853d189e)) (q (w 0x27458d405d8ee2 0xc4467843038302 0xc4c5e489a10f9a 0x17602e87710a7a) (w 0xf044b881070d89 0x279c469809f0f8a 0x164413686d301ce 0x7bc02e853d153a))) (q (q (w 0x27bc37c43138ee2 0xd5608480ff0f8e 0x1b4c5838313037e 0x1f0c2c8826d04ce) (w 0x14f44f38a9d03de 0x1dc402e88d300fa 0xf0418186f88627 0x1f40f7810901fe)) (q (w 0x254585430381ce 0x22bc1818745013e 0x154416483130bfe 0x174469853d13ce) (w 0x2afc18343038ee2 0xc5c37c843f0f8a 0x9943e982e30da6 0x22e41598b070b1a)))) (q (q (q (w 0x2a7403e8303156a 0x1f3429e805d11a6 0x22e202ec77103de 0x27c3a2829d06aa) (w 0xc0e3b8805d0142 0x1c72183cb7f0959 0x21943e4805312ca 0xaf41878bc10c3e)) (q (w 0x99c310800d18ca 0x1f143e6815f014a 0xacc2c64313804e 0x1f3410883131172) (w 0x17436983030fa2 0x296a108c77103de 0x634432861f00a6 0xc3c45c86f91782))) (q (q (w 0x3414a8c65057a 0x29413582670c42 0x1f3410888d10056 0x1dc40f7805d02be) (w 0x1632015c6d30606 0xac029cbc9052a 0x24b402e87710f9a 0xae36983030f8a)) (q (w 0x2ab421f8b7d0f89 0x82c4688bc9158e 0x1f4c13c8999041e 0x234c11f86d30f86) (w 0x43a0afc7710056 0x1940058003125e 0x14c18786d3161a 0x2c1c14a88b90f9a)))))) (q (q (q (q (q (w 0x234c11f815f04d6 0x43e3b8805d0056 0x43c0afc6211535 0x1743b881ef0056) (w 0x43e03e815e8057 0x9da0afc20b199d 0x1b4c0878065010a 0x1f446981ef00ba)) (q (w 0x1f12015c7710056 0x187c49787c91736 0x254469821500ca 0x14c445c87d11a3a) (w 0x2f2418881ef05c6 0x9a4583805d052a 0xac3b8826d04ca 0x1344183860c80cb))) (q (q (w 0x1be43eb80650f8e 0x39c177815f0622 0x2c1c14a88b91792 0x1743b8826504d2) (w 0x91c1b0402b8056 0x43e325817c80cb 0x920afc61f0049 0x64c521418d8c42)) (q (w 0x8fe29989668423 0x2302171c52b09f5 0x310a181c5090a16 0xa0c1ad4307843e) (w 0x22aa141c307050a 0x176425d43138736 0xd6e189855886ab 0x2a5a175c09105d5)))) (q (q (q (w 0x1cdc1dc86b900c6 0x98c11686b886c3 0xe6c69243819662 0xf5e06784c10707) (w 0x1ae40318383152d 0x941c081cf07ae 0xd861b088470c42 0x23321c0c0ad04c5)) (q (w 0x7e42198b6506c2 0x14099817f00fa 0x15440aa80c70016 0xe0e0c5873486c3) (w 0x1e921b0c14b06c2 0x1cdc45c881d132e 0x52c1c18361108e 0x31e09980c7019a))) (q (q (w 0x336409887f0d71 0x320c018c03111ed 0xf5e1b587d686c3 0x22ac2ce440b8686) (w 0x14cc1cd8c4d1762 0x1ae4022884d16a2 0xdac17782ad178a 0x73c0f6884706da)) (q (w 0xc8c41e826311a6 0x188401287d7049e 0xa641a041ed8816 0x27c05086b9018e) (w 0x98a0f6c40b03da 0x7b43d28d1919a2 0x102e205834104f6 0x97c066803103f1))))) (q (q (q (q (w 0xc620580c703da 0xc464183f704c5 0x1662018c40b018e 0x16841ab853307ca) (w 0x20ac4268143055a 0x188c615838106d6 0x7ec1278323107a 0x1f5c0c98621004a)) (q (w 0x211c4b7809d0dd6 0x83c590826b10a2 0x3364b7825f0ff6 0x8dc0c98c710889) (w 0x214437585e90bd6 0x2742e68b950fae 0x7e413d82970b1a 0x1fe45e283410f4a))) (q (q (w 0x33441f8769107a 0x942998551000a 0x7b642680c70c42 0x274375819306d5) (w 0x23320fdc7d70686 0x10cc5b28b950526 0x7b40fd824703f2 0x2c00280cd0aa2)) (q (w 0x3ec01841ed8c46 0xee41ae881d0706 0x3341238433172a 0xcd45e487a503f6) (w 0xc20fdc1ed108e 0x25ac40e80fb1726 0xd043d28aad01a2 0x7b442381fb178a)))) (q (q (q (w 0x31c00580050ff6 0xa6414b831e8063 0xaec1238b9483db 0x33401881ed0682) (w 0xd8435c4031818e 0x27c6738846818f 0x10c41f08954819b 0x10cc1dc881d08b2)) (q (w 0x27c13181cf019a 0x20ac012884d018e 0xc601886230c42 0x165c3a486270b95) (w 0x1a3c33f40c787d2 0x89457e8663074e 0x25b2066c3e90b3a 0x117c22b80cd009a))) (q (q (w 0x165c2d285a7018e 0x14cc41583e90b3a 0x1884012884d0c46 0xc8c41e87f9108e) (w 0x336018880d049e 0x2034136843b10a1 0x920f6cb810dd6 0x97401841fb963e)) (q (w 0x34c43e941ed83da 0x279427c420f8fa2 0xe241ca4299865e 0x108427d436197ce) (w 0xe0e52187ac8703 0x9a4277438996ee 0x2e4442443f784ca 0x107e22c8a888817))))))))) (q (q (q (q (q (q (q (q (w 0x10fe0a183eb09f9 0x1f4a0cdc13f0335 0x2443ed44458ea2 0xa5614a802488db) (w 0x92244c5f50049 0x17042fc44978bbe 0x12762e085fa8933 0x92268c5c10a79)) (q (w 0x170415044d58ba6 0x11ee2e0847a8543 0x11d2234c4690049 0x170423c44758b82) (w 0x11f62e0847c88f3 0x92239c4730049 0x1704312447188e2 0x13762f9802489b3))) (q (q (w 0x282214ec29d0049 0x1ce401244ef8b82 0x149e2e087468a17 0x23a2295c5c114bd) (w 0x17044fb45378b82 0x14f62e089048a73 0x2d8a2a4c5c1175d 0x170410445718b82)) (q (w 0x15ce2e08d2e8413 0x263a225c5c10895 0x17045d245ab8b82 0x12c62e084b08b63) (w 0x195a1a4c5c10691 0x10c01245b98b82 0x174e2e086708087 0x2d222ebc5c114b9)))) (q (q (q (w 0x170452c45d98b82 0x179e2e08bac8bbf 0x160a089c1130049 0x17045e645838b82) (w 0xc862e083208be7 0x17ba2fac5c11739 0x17042bf45ef8b82 0x17e62e08b328aff)) (q (w 0x92247c5c1091d 0xf1c012411b8236 0x17ee2e08810878f 0x1a8a151c5c10545) (w 0x170402e46058b82 0x14e029802480bb 0x9224ac5c10929 0x3354012436186c2))) (q (q (w 0x17060cf88e2804b 0x250408384e706a9 0x27521aac317117a 0x14545a3461d8872) (w 0x188617b83688c3f 0x189613482650019 0x201a313c1630f25 0x1662325c80515b2)) (q (w 0x20aa32bc16317be 0x167c32b46658996 0x17143174671842a 0x33143e78af90696) (w 0x19c431185990a66 0x85432582150b3e 0x176446545c58b3e 0x188c3be88248ce3))))) (q (q (q (q (w 0x25fc27388708cef 0x19dc42686710986 0x171431188250b3e 0x9144808393071a) (w 0x178463b86168cef 0x3394265862d109a 0x205c1cf84c316be 0x153431188250cee)) (q (w 0x167c10a864b048a 0x11e233bc5c51082 0x16d448085050726 0x1364030800b048a) (w 0x18ba23cc2450466 0x167c2f187d10696 0x1a3e2e286770f72 0x1c2c438808f1819))) (q (q (w 0x1e7c4bb89410c86 0x9ec14282890a2e 0x100c3e88af91252 0x1d743f688311202) (w 0x1ee41228233008a 0x854325867708f2 0x1a3c42683fd0b3e 0x36c0b842898b8a)) (q (w 0x16f412d855e87fb 0xa2426885b308f3 0x1ec22e2c245045e 0x157a33bc7ad02c6) (w 0x3ec16c468f8b7a 0x18ca34ec2850d2b 0x2de463f8943130e 0x1a8e07386a1965a)))) (q (q (q (w 0xa2426887770d1d 0x17142d9822d0006 0x268c350468f848a 0xc3c5e58ba101ce) (w 0x15c030859f0a9a 0x8b419d83370c46 0x1c94480838d0b6a 0xa24268868f12ea)) (q (w 0xc3e12285c50b66 0x153626885bd06fd 0x167c2a686a307a9 0x25345c643d58c46) (w 0x24344d183110546 0xf52151c9750af6 0xcdc02b8061061e 0x188c1c9847b0b6a))) (q (q (w 0x25d439282a30016 0x16cc480838d0d1e 0xc2e2822d048a 0x77a151c4d10512) (w 0x5c415e82e515aa 0x1a3c4ba87250546 0xcec11685b50b66 0x18402b85c5066e)) (q (w 0xa242688245042a 0x134423c823080af 0x91402b85b30512 0xa260b1882a80af) (w 0x2d02151c6770f71 0x8bc1358725052a 0xa5612285b3031a 0x57c3d8889d0f91)))))) (q (q (q (q (q (w 0x1e7a15ec057031a 0x22743e242e58c4e 0xa8e1518c0502c6 0x6340af82150b3e) (w 0x1f4215ec2bd00ae 0xb9417c8ca902c6 0xbbc14a82150b3e 0x1f22172c057057a)) (q (w 0xa54172879705f2 0x15c0af82bd05de 0x2034144884c852b 0x57c10a859f052a) (w 0x1b0408d428980ae 0x299415141138226 0x122410a859f0b7a 0x634117826b0e4a))) (q (q (w 0x57c12285b30512 0x29941b3429580ae 0x1ec43e4834b0b7a 0x9ac3928489052a) (w 0x57c11785b30512 0x15e1228057031a 0x8be07388b91965 0x24042088b7d176d)) (q (w 0x16ea02bc057048a 0x16c425d407380e6 0xa2622c8af0848b 0xa563c682850bdd) (w 0x1f3c3e88cf30f19 0xaf61428bf88547 0x3162172c51b06a1 0x50c0bf830f8096)))) (q (q (q (w 0x14bc1e483030c6a 0xd4629d80f301f2 0x2c21b3c1970f19 0x178c30343d58246) (w 0xc7e15d831e8823 0x13ba23cc74900dd 0x4c65b454d9436 0x283a2d8c009001e)) (q (w 0x16b431945b59436 0xb5461182d28b5b 0x240078cb68b7b 0x189e00989728b8b) (w 0x1e3200ac1950029 0x6563c583671486 0x1ac430546338c46 0xe861e883a08cef))) (q (q (w 0x19da347c45913d5 0x1e3c3cc8c111766 0x18cc3cb46778f4a 0x18ce261836712fe) (w 0x32ba246c48d08e9 0xafc1ca46a181ce 0x9ac1338cb1134e 0x1a8e17c8368857f)) (q (w 0x16ba107c20f0fad 0x29ca33ec5350cfa 0x24c2354c9a30e42 0x145462a46b986b2) (w 0x1b3611d82268d77 0x2c1a258c10b0961 0x7240e287b51486 0x270a36dc0e50396))))) (q (q (q (q (w 0xdac1b685bb0402 0x1f943ab853f1832 0x7240e581c5160e 0x2f6c41b85a1088e) (w 0x121c2208c5c8dc3 0x27742978a3d06ae 0x14fc22386e11256 0x39425087e50eae)) (q (w 0x7240e581c5160e 0x17fc5ed88371066 0x6343708a2a8a7f 0x20dc419853f107e) (w 0x14fe07286db17b6 0x1b6c28686231041 0x130c2a78d528db7 0x14fc0e481c50396))) (q (q (w 0x39607286db0a5e 0x71657a8097196d 0x7260c6862308f9 0x39443d887d0855) (w 0x39c57a81808397 0x39c57a8d108a7f 0x1bc40c78d108a9f 0x26fc06580e70e8a)) (q (w 0x1e9a0c7c1070966 0x34542a746db86da 0x39c688418f831e 0x32c1de81970a9f) (w 0x71421646e1831e 0x5aa374c00307f6 0x71457a80690a4a 0x149662f81850006)))) (q (q (q (w 0x16602c806302d5 0x2c5423b84910a49 0xe3c36540638dd2 0x1b84065818f08ee) (w 0x1640cf8d1a8a4b 0x39c29281df163a 0x124458a8bc100c6 0x63c37081c908ee)) (q (w 0x346c0ef45258196 0x27fc0b546cb952e 0x2c74365819f00d2 0x11dc24881c90a4a) (w 0x2f0403180e7162a 0x11de065818f0dc2 0x18c073842f0301 0x32c370847707f6))) (q (q (w 0x11442574063831e 0x39c0e48c530736 0x18e03184b70196 0x4520c7c19f165d) (w 0x45603180cb0e9e 0x72635c83590f4d 0xd6608a84b70a9d 0x10be280886f0229)) (q (w 0xdf425b84b30c21 0x13bc1c987ea88ef 0x10bc08a84b3096e 0x61402c8c5e885f) (w 0x10bc23481ca80b3 0x72e1be8115096e 0x344400a81050d89 0x72c25b80cb01ce))))))) (q (q (q (q (q (q (w 0x6343a04015822a 0x45425b84328923 0x223410f84908967 0x1f401386bf0d22) (w 0x11dc06581df0966 0xd9c08a842f0396 0x545c2806306b2 0x10a00ac115096e)) (q (w 0x34340b7402788f6 0x161c458406380e2 0xe4c28f80268197 0x4560728398804f) (w 0x21da0e5c0e510cd 0x3944e8435981ca 0x4607280108733 0x1a006c0e50019))) (q (q (w 0x39426f400781ca 0x11de0728a54885f 0x28e2248c0e514dd 0x3945d444b381ca) (w 0x137e0728bbe896f 0x562280c0e51265 0x3944eb415981ca 0x153e0728c768a4b)) (q (w 0x33c20e6c0e50399 0x394035458781ca 0x18460728baa80d7 0x124a35cc0e51731) (w 0x3942c6449381ca 0xe5607283948b1b 0xd82029c0e500a5 0x394312436181ca)))) (q (q (q (w 0x189e07286268c4b 0x5a2072c0e5057d 0x272c23242bf81be 0x1e542578481017a) (w 0x5f4023808f0746 0x137c18544658302 0xdb226fc1c70622 0xdcc4ae46cb859e)) (q (w 0xddc54446e186ee 0x5468b46e986ea 0x26ec3fc46eb9372 0x29b4054859f1816) (w 0x1f041b98371084e 0x2fda054c26d0daa 0x77c377c37306e2 0x2552054c7d90152))) (q (q (w 0x188c3f0837506e6 0x235437487f88de3 0x1c0607d8c6e8dd3 0x276c03e88930fc1) (w 0xdbc0e58433032e 0x229a1b7c6eb0772 0x1f741b786fb00fa 0x2a437887a90e02)) (q (w 0x1f741dc84330f82 0x5b2054c0a90e02 0x26ba1b7c477029a 0x1f62378c37506e6) (w 0xdc43c046ef8dde 0x2a43f4837706e6 0xdc45d140a98fda 0x25743f6470186ea))))) (q (q (q (q (w 0x2a43f8837706e6 0xdce2868a488153 0x1ea40af86f10fc1 0xddc2e846f1831a) (w 0x9ec387c6f106ea 0xbbc18587a88e23 0x65c1b5836d064e 0x15640e7870f0f82)) (q (w 0xdc41bb80a90f1e 0x42c05787f90fd2 0xdc40be84af0fba 0x1e3c3e0819706ea) (w 0x1c3a1bac0e70152 0xdc43f483751272 0xdc6054878f06ee 0x4241dc80a30cf1))) (q (q (w 0x93c0738c6f0fba 0xdc4054878f07e2 0x1fc2051c6f109a2 0xdc43f686e10dd2) (w 0x1fe21bac6f109a2 0x9ec37d87010182 0x1f74637870f01de 0x2a43c780a306ea)) (q (w 0x9b436a40a38dde 0x1dcc21d843d0fe2 0x1c4445c43758146 0x1e3c1b880a30ee6) (w 0x17e43ee43778152 0x1f641bb80e718de 0x28c3b981ef06ea 0xdc4054878f0de2)))) (q (q (q (w 0x137c37985248147 0x22c0a1817e8153 0x28c074813686e3 0x60409f8a1281d3) (w 0x13b41b880e902fa 0x1d0c3e586f919f6 0x9d42ce40e98146 0xe6c22884bc826f)) (q (w 0x26421bac5530ba2 0xdde03e874d156e 0x11c426083af03f5 0x11ae2358a86875f) (w 0x1bf225ec5bf0955 0x260c02844df90c2 0x2f1a276c39b0772 0x2e7c3dd41098212))) (q (q (w 0x15663e987a110a2 0x2aca2fccca906d9 0x95c0d286cb0f32 0x19e60518ae90122) (w 0x1b563d08c0b10a1 0x27c2370cc0b0f41 0x1324023813f003a 0x14ec0c0817d095e)) (q (w 0x181a374c0a308b2 0x15b62b685530796 0x13dc27e804717e9 0x133c2638957084e) (w 0x1d62377c0a308b2 0x1bc60d281ab19ae 0x10e41b88c3f0605 0x307a379c0a30a5e)))))) (q (q (q (q (q (w 0x65c3e946fb97ae 0x1bac27382088e03 0x1c46127894a8e1f 0x12b2389c077171d) (w 0x2e5c2b844238846 0x2ffc0ee86408ae3 0x28c07d89b305b2 0x1eec52187d28e3f)) (q (w 0x2122390c6230e02 0x320421147258a66 0x5f40c08141011e 0xfb40ef44238146) (w 0x37403d47298146 0x3765e787ba80f7 0x1cce07f829d0181 0x30fc34b83711a79))) (q (q (w 0x28c28483030cfe 0x1ce608084ba8a13 0x18ea3a3c0a31211 0x28c000463b8146) (w 0x190605186408003 0x2702321c0a30c85 0x28c33f474f8146 0xe1605183848cff)) (q (w 0x2302341c0a30d05 0x28c34247518146 0x18d605186348d0b 0x2a3a31cc0a30c71) (w 0x28c53447578146 0x17b605185ec8ecb 0x2bf23b6c0a31449 0x28c56147718146)))) (q (q (q (w 0x1d6e051875a8ee7 0x304209ac0a30269 0x28c5fe47778146 0x1e060518c188ef7) (w 0x30fa3c3c0a31895 0x28c619478f8146 0x1ea60518a0a8f47 0x31ea147c0a3051d)) (q (w 0x28c55947b58146 0x1f060518b5a8f7b 0x194a2bbc0a30aed 0x28c3bc46538146) (w 0x1f360518aaa8ef3 0xfb23eac0a31915 0x28c1ef43ed8146 0x1d9e051876687bf))) (q (q (w 0x43a141c0a30505 0x28c660410f8146 0xc0e05183028fb3 0xc1a17fc0a305fd) (w 0x28c1a843078146 0x28e051846486a3 0x1a92232cc5b03bd 0x15fc4b546a5813e)) (q (w 0xca41b547dd8dd6 0x64e0c987a68653 0x1cfc3d987290f4d 0x285432c86d10326) (w 0xc2431b419387f6 0xfec50a81df043e 0x18dc10887d08c6f 0x1f444b42118326))))) (q (q (q (q (w 0x196410886e50862 0x64c1fd8a1503be 0xc4425a41938c46 0x267c4e64211971a) (w 0xa1c16c43fb80fa 0x5f409e8422896b 0x18de31a87508847 0x2e6c2cb823b0ee1)) (q (w 0x2a6c0ef423b87d2 0x21e04382548cb3 0x18f2394c6830d61 0xdac1b68357060a) (w 0x299c3da47e1944e 0x18f23dac8e10746 0x13419747e58f1e 0x231c62947e9865a))) (q (q (w 0x1fc649e87d08fdb 0x1f4a3fac6350c79 0x124409847f784da 0xd9419641318636) (w 0x58a196c285179e 0x17f40da87f98b42 0xa4414f874d092e 0x1afc3aa8261038e)) (q (w 0x57c0fa85630466 0xde41be81b3042a 0x314a0dac1af0716 0xb6407380fb118a) (w 0x158c0e78741050a 0x8ce0d981af06f2 0x1e4411acc4f0469 0x6bc1bc81b30466)))) (q (q (q (w 0x8cc11a81b48467 0x6d60d783790366 0x1d54353851508f1 0x8d60e782588467) (w 0x77c21a856300fa 0x67c36b429f989e 0x1bd40438ac10dfa 0xa7c3ed408787d2)) (q (w 0x1d141bd8459010e 0x6cc1bc8c4f03be 0x1c1426f8180810f 0x24bc4b5807d01ce) (w 0x23720cfc37b06fa 0x22cc0cf846d046a 0x313c35f81df010e 0x1f8a043c1b306f2))) (q (q (w 0x8ca043c0870c46 0x8ce311875508b2 0x11b40c080e71189 0x1b411988b3033e) (w 0x90c12086bf010e 0x77c0da818d042a 0x6cc0d78379189e 0xde40d98c4f0462)) (q (w 0x188c0da406d835e 0x231407382d8810f 0x1d242ce88b30b92 0x1d341f4818d073a) (w 0x1afc0e782610522 0x6cc10a81f50ac6 0x5740da81af06f2 0x21c3aa850d00da)))))))) (q (q (q (q (q (q (q (w 0x21e03781ae80db 0x1c5426484c512ad 0xe8c1cf84590336 0x6be0e78b50833f) (w 0x109a0dac6231225 0x14cc0c642318746 0x1a441f482150b3a 0x1d5435f808700da)) (q (w 0x1434502406d836a 0x1d5403687410d7e 0x2c8c0098087036a 0xb8455a406d94c2) (w 0x6d62238302810f 0x8ce0bf808f13a9 0x109a11ac43b1069 0x2c62120c08f074e))) (q (q (w 0x5143d34243945e 0x142411942e18f92 0x1d421bec17d02fe 0xdc43c786f309a6) (w 0x10e421d837c8717 0x99457a437d886e 0x41401a8a76874f 0x125e48c8b9288f3)) (q (w 0x1cc226fc6390d11 0x1e3c0c142e985d2 0x17f608289808a13 0x75c31e87a30a11) (w 0x95c10e821703a2 0x10a420d421784aa 0x317c1c88476843b 0x27ea1c8c00919f6)))) (q (q (q (w 0x72c03b80b10a06 0xd40c28c5f0012 0x192214caf519f6 0x17040b780df0c46) (w 0x6140e580770852 0x2bd462f83910012 0xedc47f439199f6 0x1dc03a8115000e)) (q (w 0x1e2405843b78012 0x4bc07083b70853 0xd41c884790252 0x33ec62f8af5020a) (w 0xd42144391830a 0x10a667d8af5030a 0x4bc09480e1076d 0x41457a803508f2))) (q (q (w 0x317c0c2842919f6 0x17f418f8172876f 0x9c400380df04e6 0xd4273810504de) (w 0x240e58077030a 0x1e1db8af518be 0x1c2008d3b0835 0x1400189fb004e)) (q (w 0xd4058809b0722 0x240e58077030a 0x33ec1db8af518be 0x98c10585868007) (w 0x5bc1a18d30800f 0x6140348151063a 0x1412013caf518be 0x19204dc46f029a))))) (q (q (q (q (w 0x63c0b7810581be 0x32dc0348151031f 0x33ec00181850136 0x158204dcaf518be) (w 0x2bac656857d076a 0x2c40ef807d1522 0x32dc034818504da 0x33ec01e8c5f0006)) (q (w 0x318436182c915ea 0x41c27f850082a3 0x11dc28f815106ce 0x26c0c98cfb0b8a) (w 0x54662f8003196e 0x35423b81cb1571 0x147c0a880130202 0x2bd462f8cfb0136))) (q (q (w 0x54669681148137 0x5420c7c069031d 0x1a402f83f90a3a 0x2bd462f8cfb030a) (w 0xf4313405f86f6 0x56a0a8c51f08ee 0x30e40a8816d056a 0x17c65b80d508de)) (q (w 0x317c67d8003030a 0x26c0e9837b15ea 0x246202fc00318be 0xd945e7409b8696) (w 0x11a425c41519242 0x5b604e81de82b7 0x2741318b7d1225 0x1c0446f81cf15ea)))) (q (q (q (w 0x274219839b04da 0x74e6568b9315ea 0x252a15ac4710975 0x2c5c1b3810716aa) (w 0xc0e981df063a 0x32b402f85d5143a 0xc7e1a588f083a7 0x74c67d4365863a)) (q (w 0x163c1c7854c83a7 0x1c0429688688723 0x1df42cf85e30722 0x17c2ea8b93195a) (w 0x21a42c787008723 0x167c1c884c309ca 0x175467d85e30efa 0xe4602f8cad1726))) (q (q (w 0x7ea1dbc6450d09 0x2d9c18e41fb8202 0x2c402d818e87f3 0xf6625f83c307b2) (w 0x2874558845107f1 0x74c630805f0baa 0x2bac0ef43f98006 0x464058862500fa)) (q (w 0x60a214c06901be 0x175422884fd0842 0x11a408f88ca88d3 0x4cc02d80b1007a) (w 0x41c1b3842902d6 0x32dc03483f901ce 0x61457a8c61195a 0x17c0218c5f0006)))))) (q (q (q (q (q (w 0x74c67d839103f6 0x1c042f089dc823f 0xf4006826f128a 0x61465e831d0076) (w 0x141c57a8c5f19f6 0x32dc08082b483a7 0xc021802503a6 0x420fdccfb09ce)) (q (w 0x354095826f0632 0x22f215ac4e70202 0x19c3af85f70632 0x9c415a8cb703a6) (w 0x317c00185270ba6 0x33ec27385b115ea 0xd9a0e9c1fb030a 0x39c08382ef179e))) (q (q (w 0x189c30083490c36 0x221c1c6803d09de 0xc0fd81d3099a 0x33ec2738af518be) (w 0x254445841d3830a 0xd9c5e782ef0642 0xc1a480e7020e 0x2ae42ec41fb89ce)) (q (w 0x40406a88e71562 0x2bd462f800303f6 0x331a0fdccfb09ce 0x239c25d8115019e) (w 0x249a067c10101aa 0x12ec25f848f0736 0x1541618064856b 0xad408e8119117a)))) (q (q (q (w 0x32dc65e831d0a66 0xc0fd8527019e 0x32b42d88af518be 0x28740e98cfb09ce) (w 0x46602f811f030a 0x92c0708cf70229 0x63c0068173169e 0x32f401d803d00ca)) (q (w 0x33ec0c28cb700d2 0x4762d88af518be 0x7ee08083af019d 0xd9a15ac06500a9) (w 0xf640c281070852 0x32dc08e8069056a 0x74c08c802503f6 0x2bd462f805f0006))) (q (q (w 0x139c65685b1143a 0x46608f818519f6 0x12ec22887490639 0x318402f85d50202) (w 0x10ec1368700823b 0x2e0a08fc87518c2 0x1d0c57d8607042e 0x151411e834d0696)) (q (w 0x77c4a989431232 0x139c5c985e3023e 0x21d4021811d0986 0x17c08a8a1d081e) (w 0x4644738013022e 0x139455c411d8a0e 0x165c2418a18823f 0x106c2cf84fb09fa))))) (q (q (q (q (w 0x154418e840107d2 0x175409980b30016 0x24841b341d398c2 0x106c1f082e283f7) (w 0x17545c981d31206 0x5ac27381330e6e 0x45408e8077019e 0x17c0c284a1023e)) (q (w 0x46447381010026 0x33e62f8af501aa 0x7ea08ec26d03bd 0x51424b85370b02) (w 0x28741a585070baa 0x46402f86eb0086 0x11445f18182823f 0x1d0c30e84f9011e))) (q (q (w 0x10c08f82e10f96 0x318402f85d50a0e 0x2bca08fc1190dd6 0x77a0e9c1190dd6) (w 0x38423d41fb87ee 0xd0c07381730976 0x5140c2892102a2 0x1a450e836703a6)) (q (w 0x317c00180cf196e 0x17c2ea811f15ea 0x15415d82b483a7 0x12ec23d80e10256) (w 0x317c02f8185020e 0x74c10bc11f019e 0x4cc1a1892083a7 0x3211ec16b00aa)))) (q (q (q (w 0x9bc11e80df04e2 0x1a450e818503a6 0x317c00180cf196e 0xd9c02f811f15ea) (w 0x256c0ad41d3842e 0x85e5ee811c82b7 0x45420d859f1a76 0xb0c15d812b02b6)) (q (w 0x91c18e800d07d2 0x16c058803b007a 0x6140b5805900aa 0x175450e84a1122a) (w 0x4643758c6100be 0xc0678cb700d2 0x74c08f8af518be 0xec105812e80ab))) (q (q (w 0x317c08280548257 0x4541258a9e820b 0x2c401d803d001a 0x3840828b7900b6) (w 0x1a408f805501be 0x245462f8af5196e 0x17c00181850942 0x16c1ea403d819e)) (q (w 0x317c0c28b7902e6 0x10e43d4405595ea 0xfa42a284570876 0x4cc171894309f2) (w 0x141c0c2812302d2 0x178c259887518c2 0x139c5c98c5f09ca 0x187400f825680b7))))))) (q (q (w 0xd2c3a182e1196a 0x77c4a189190a8a 0x16c058807d012a 0x12cc43a8c610086) (w 0x4640c280550a0e 0x17c2ea8a1d09ca 0x32dc03484e71726 0x2bd462f8003019e)) (w 0x1f807a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14429511713),(3,833264898855452814),(6,98967590600843),(8,98967590600851),(10,14161666199),(15,968377286461169697),(17,2109625644654627951987072470450248),(18,1121515066619011186),(19,66499000378775765768871969),(20,1121499123834839191),(21,127005874454574),(22,8523238035801190350995),(24,9150517408498885935224),(25,113811735502881),(27,932347389729431687),(28,13623844890),(30,972895729495515169),(31,596752388456989396940082192529),(33,995415378846400626),(40,14362787926),(41,8892371076209278574706),(43,1941675),(44,990903528384978977),(46,1040432126954569774),(47,120410953170977),(49,507612241893141447603477659787),(50,12685099188),(51,113813211979915),(53,1121499123834839212),(54,64986515114354248252702858),(55,1597518),(57,297139765567851497672801615906),(61,4462657536921223530864991035064458),(64,75264635128894884081246356),(67,1040432131384664214),(73,9961750731850824892422),(76,1080966727188471920),(77,544998783004975163),(81,282281462117727569246540791830),(83,127007485976711),(84,9187320822454533054599),(86,9596829722),(87,126456119214201),(96,1121496924475826326),(97,4243233078744281899050),(99,4243233075995502854223),(101,9187564034427402395801),(102,9150620991290315456632),(103,968376184734900257),(110,72542411883648703992881174),(113,136903090692231),(114,1121528813870317743),(116,83568991264832),(129,8486434621845811880075),(132,8523382168583600005267),(135,14955579665833489807141253473431076870),(136,117659959230615),(137,9187564036076602826866),(138,116561924391106),(140,126458267123745),(141,9187496482082192269426),(142,16174424110),(144,131951865233440),(146,9150621008333282427014),(149,7969754636150751019153),(152,616555801939017619895204610184),(154,1841990941238583302),(155,8486020246692380016682),(156,32437740740622),(163,1117024664419754118),(164,85232590958001442349342730),(168,34759015656392787813941270),(172,8043591158639566749851),(174,819735405792378934),(175,1794162),(177,486447589735653418),(179,121508719665298),(182,113809185431598),(195,10470228001),(198,1532018),(199,544749838239844654613456363659),(200,6107619353),(201,14698537099),(202,12483739702),(204,532509),(205,50033618182163),(207,284757342565251230070105980934),(214,873790146729820294),(215,752164366870962246),(216,873796743799586950),(217,124804368777350),(218,1747458784538370139),(219,13282196227155414196269),(220,14905419600110310195234),(221,50032745381907),(222,873793445264703622),(223,873797843311214726),(224,963884132261617799),(226,932325396812185633),(228,12483526717),(229,977399330331181209),(230,810744151738220686),(239,1425454),(240,10847144907794660253702),(241,2069053383902744697172133669044258),(242,100616656707630),(243,1121523314097250473),(244,16107610256),(246,1116995523670302840),(249,9150666051479267565703),(250,8523413684433464967302),(251,1035923583082487942),(252,8486322025257252274310),(253,98965777661985),(257,1859771),(258,16174669857),(259,1116994970222862368),(260,74962256293718162583183475),(263,1117024656701259836),(264,9187523502031762809013),(265,128102769434758),(267,8891983724854781755451),(270,71334740857013389673750668),(274,10994520702001000833034),(275,10994736881380184383498),(279,69823509827029160740732951),(280,463918595677175822),(281,2332724720236450689190755142205466),(282,16106954831),(285,2170460491344405912926764312641542),(287,4243260102541874782287),(288,56630151036935),(289,8855419053354351378446),(290,65289927196911817687482483),(294,9150422813657874776121),(313,55315034689386229911437448),(314,126451555524672),(315,111060204503104),(318,9150422796068910014519),(321,34156102457737450050936866),(324,517963990832963639),(325,11289668611578937106450),(326,11289920813158069854226),(327,34456525915544701768908806),(328,13893132430),(329,968375087236817043),(330,8486321992817967628347),(332,4243165518150721036314),(333,75264635322563962112106638),(334,100617327632498),(335,69823804943422338385764394),(336,819754100241612915),(337,8486321992267473616943),(343,2332724718724998253256490438705158),(350,4243233054552609906714),(351,56826191963904516446953612),(365,9187564043226314039467),(366,1035941725427007655),(368,119859250200603),(370,66528171483165),(372,1117024659453141020),(373,409871000759820310),(377,123617129618052973334986786),(382,136351656902713),(383,247614909260620715815583432710),(385,1747451637243011144),(387,32342455289248690274164770),(388,9596952618),(389,1121499123901980838),(391,4243161012349788348427),(393,113808983547975),(398,868385),(399,481920898216353818),(400,9187460449436949430387),(404,2398342467800927526926),(406,34759015656392788417978390),(408,59927343505434),(409,517946396431958042),(424,284756435538831614972034039840),(426,1121514517198987417),(428,9150666051479267770566),(429,7637591614294267093030),(432,9187564043225642893426),(434,292766414526488602),(435,12214255649),(439,542278190656160757165270925459),(440,50033080926219),(441,544985587053461536),(442,534855082268629758326092873778),(443,7600932336969656090639),(446,284756435538791064980718616602),(447,8560329705974331457736),(448,414381198798962703),(449,927843783054729248),(450,1805998431794724936),(451,8043600134497370824774),(452,7600896263636308459546),(453,20106601902536183983818464085584117783),(458,9187564043223227007144),(459,981886979388481568),(460,136905372786909),(462,517972787127312463),(463,4243215057748501389391),(464,56631426211913),(467,11745468449),(469,12027664488512367419398),(470,12027736546106405347334),(473,136905372663977),(475,247613398103517349159771635746),(478,7896138809285666750528),(479,1040455773166362759),(480,8523413693231168536710),(481,1035941177416278150),(482,1035945575932575944),(483,968387731620257906),(491,136347495399456),(493,990894732291956769),(494,6107553827),(495,2434168959229534263088284753625122),(498,247605539200129040543652315146),(502,3689641574558494621713),(504,1040455772629557383),(505,12175328513094859710474),(509,8855256889687200686112),(510,66497856869814173953056908),(511,119860459298954),(514,7181451341),(517,1117024664419123305),(520,66528171851864),(523,136904768463029),(524,16175136909),(527,544998783407841367),(529,30226355579651363266887702),(532,3245574296003587065323773148061751),(535,1121515618656944322),(543,50033282637835),(546,8855473049821910712384),(549,6863017558368448749683),(553,13892149319),(560,12470404365078758055954),(561,12470512451469814947858),(562,118211392626734),(563,7248633891),(565,64987621918987124745617555),(566,113262784274447),(569,120410684416114),(570,981902380739747955),(571,995415927595483293),(574,981902380672106611),(580,136905640812658),(581,4243233078744281964594),(582,995415378779332723),(584,1121515617918664857),(585,8892375600152152965314),(586,127006881923187),(587,1116955935680987169),(588,136355885252723),(589,465519862336850895076083253388),(590,134704402956403),(594,7718191139),(595,3948013107173992554522),(600,8043748803868984664179),(602,517944196267687955),(603,842273747646120104),(606,136128400828893854692802060166774313271302),(616,1859699),(618,16443531378),(620,14631256179),(622,136905641074802),(623,1472695771055865862),(629,1121523314298642585),(630,8523328116590300037175),(634,4243192539749491818523),(645,1121515066753458290),(647,8043708243432174190624),(657,14832844956),(658,98967590625448),(659,9187460451637516640371),(661,6863013045421294633075),(666,194620672491619),(668,134705007009907),(669,517963990832963606),(670,75264487744095128156168307),(671,10134618126),(676,1080930438875078768),(677,8597025012095827361942),(679,1121498023584948377),(684,9150666026737302634528),(686,12027736552154121953286),(694,544999333499256905),(695,544992186337779753),(696,9150666024533783085144),(697,9150666050922062151730),(698,13282160193960348811304),(699,30226060368695790540177440),(700,108807751488354105707266086),(703,981904029939548275),(705,8486484176280622727218),(708,355820108649979936),(709,9187577545777181294761),(710,132503232209071),(712,9150666051479267508390),(713,7637591620890867195930),(725,1035891140911956006),(726,50582702751789),(727,13429734148749316948012),(728,1597473),(729,16108069036),(730,1085497268072366281),(732,8523413677836462268531),(734,88859811129698100147765288),(735,2028471242300489109506482273075206),(746,14630469665),(747,1117005965138223182),(748,569518312498392242719450267763),(749,1080983763511009339),(750,9150670554527864258702),(751,1103481976277581939),(755,134704335847539),(758,36574323090422466678685730),(759,1035891693687668786),(760,13724918087124272185396),(761,1121523862913581171),(762,69521278372140892583215154),(764,9150512902143969075232),(765,119861129666661),(769,1035945575864393792),(770,950359589014364275),(773,108807788399861599707005000),(775,36574249303445074409611343),(776,98967590600871),(780,1121523865061097589),(783,481935193209544730),(784,292766964819165209),(786,98967791739019),(787,64987289796530653948436616),(792,10469744704),(793,14564114486),(794,1751918947952836614),(795,247613398103517339262421909510),(796,1769933346462318598),(797,1787947744971800582),(798,14315123789751604543522),(799,2312442301262406305528384630046738),(800,1823976541990764550),(801,1841990940500246534),(802,15089887040847405711394),(803,119859250413600),(805,8486430078658799058986),(806,3350811),(807,14499591230488700059682),(808,4243233072146943696922),(809,297135835857889432578000748568),(810,3187015),(811,69521277926230652866912298),(812,837760799686606894),(815,3350823),(816,3186987),(818,1117012560395837527),(819,3350827),(820,3186995),(821,1040455773166624950),(823,657601420891480096),(824,569518312498405754068088193139),(826,614090803558139176332473483398),(827,5030488226640663987570376501166134),(828,819698567253188640),(829,1121528813870080169),(830,33853944816855327812714540),(831,1787984033285242952),(832,3318087),(833,1824012830304206920),(834,1837523629186318408),(835,3318091),(837,3318099),(839,807171665994927526810191773768),(840,1035908187906162790),(841,262466865186225991416331452422),(842,47832447205414),(844,3187027),(846,517961789863288870),(848,6751801090794145898510),(849,544971293066715168),(850,72543186917134474973069424),(852,75264524642109967228846195),(858,66526628208672),(860,1085470326815875247),(861,517963990765379610),(863,80273610948714),(864,1884387),(866,10201727009),(867,1116994974383554617),(869,292764214966353943),(870,10994750418568285085706),(874,9150666024533581373472),(876,16107815056),(877,102258474156064),(880,8855256877040736411680),(883,1080943082922696719),(884,284757040001736913736708653078),(885,127008090284239),(887,164715775270639916836072859545404463792134),(888,126449676312611),(889,247615514166455059375844491287),(893,6863017558367844589683),(896,16107044897),(899,981851246938292284),(903,72544072590571531473723507),(904,8486326530504804843567),(905,61964384938171274156474513),(906,3357699279667998572614),(907,128100017422374),(909,544986136809267232),(911,2373296965571504171608923126775818),(912,16107921520),(914,1080927140004552803),(916,1625854446699905096),(917,810742502202245148),(921,1121496922798055538),(923,1040449725315375251),(924,972895731106128019),(926,65894058047274018295693338),(928,837749804301860922),(930,80273610948672),(931,264949393471234821048244518918),(932,481935743771099215),(935,15089828484155839725578),(936,1747451636638908488),(938,981864992377716826),(939,297140067799297413374777327688),(941,299613227610234533879222730786),(943,1121528812595151042),(945,9187564043226314096814),(946,1824007879146037254),(947,143617366974359995321851920390),(949,136354072559709),(950,1842004685469474822),(951,1121523315305160857),(952,17531121683048928624328710),(953,255045873156951779398740230154),(954,1121523315976560841),(955,222657816272968),(956,1837523629521952844),(957,2028392004767729687886248888385542),(958,66528171884635),(959,517963990832963654),(960,224307083714632),(961,10133700622),(962,1121514518809354390),(963,1823983689890152463),(967,1751930493898776586),(970,463919145969901590),(973,6973711533059362496566),(977,1751932692922064902),(980,35062981316933299263406152),(983,1117010367815032890),(986,19109741743022787055614900149673967631),(990,3689641574558494621710),(992,1837523629521862681),(998,193132550029904561722414415878),(1002,1837523629454778400),(1004,30226576909058350736801826),(1006,69823509831548701609443443),(1008,14315218391733467627552),(1010,247604632505755320172889169930),(1011,1035948325181448397),(1012,32989308665867),(1013,119860660633798),(1014,1040445325859471446),(1016,102258876735531),(1017,128106460143714),(1018,247603725516224686323537100806),(1019,96216999133248),(1020,508965587872505898),(1025,927840490828922958),(1033,1040445325121503367),(1047,113254932635680),(1066,136353267253361),(1067,136355549659256),(1068,16175136971),(1069,100617461899411),(1070,55616380669045303061651592),(1071,50031738748950),(1073,113813010899089),(1077,8892168412026016768058),(1078,945858186396508249),(1081,14831779872),(1084,9664602218),(1087,13892804747),(1089,56628540203050),(1090,968324503526703130),(1092,113813010628679),(1093,13892698183),(1094,463901001343385614),(1095,9664602176),(1097,50031738748942),(1099,58827831894030),(1100,544971292731129894),(1101,16175136972),(1102,4362559544),(1103,391845606865551379),(1104,66527701721141),(1105,66528037666857),(1106,544992183451983894),(1108,9597018137),(1110,1044962122311065775),(1114,14563368992),(1115,707150362641645626),(1116,1040432131183337622),(1117,1117010367546597430),(1118,1121530462063755417),(1119,2434136759790973803798492227059736),(1121,7932924192900087103622),(1122,14430003350),(1123,127008023109774),(1124,4243215053349246623782),(1125,8486475169637500305608),(1127,113813211955339),(1129,1040432130981970062),(1131,4362338333),(1132,102810176348224),(1133,85769021038653),(1134,15503745190),(1136,4243215057748434214934),(1138,972895731307700371),(1141,842274297670213779),(1142,8892317045655381794914),(1144,481918149437284378),(1145,16107307072),(1148,119856432029786),(1149,1695939),(1150,8486484158686758821927),(1153,130300249006171),(1155,29922832695026112912244742),(1157,481917598876090382),(1158,1121528813870399686),(1159,136346555850807),(1160,66528171671602),(1163,1116994973847191595),(1164,66528171753532),(1165,463924642386993199),(1166,16107814929),(1167,56826413324833400894414988),(1168,517946946456313882),(1169,517972787932512298),(1173,62129588371516),(1183,544998784414605403),(1185,66528171884636),(1186,9187577558973267247304),(1187,66497856761726133561598091),(1188,119860592779354),(1191,136905573990569),(1193,66528171720760),(1194,6107578442),(1195,2028466290842674116885172300431366),(1196,34760565358550211042435099),(1198,62129588420682),(1199,932323194366025787),(1200,2028466291749516060052333485178886),(1202,58829979639837),(1205,1040449725517127830),(1206,6107512858),(1207,96218677321870),(1210,1085494518957400233),(1212,126455515504774),(1213,1116992773347090464),(1215,6107627552),(1217,48384350666807),(1218,544997684231815238),(1222,1121530462130856089),(1224,11677589519),(1226,481935191867539503),(1227,47832447057946),(1228,12282306710),(1229,113261912653878),(1230,8486430115489485545514),(1231,47832447057934),(1233,75264524642109967228846280),(1234,1040455772629491847),(1237,1085469776858456122),(1238,891353100192596835057327996998),(1240,1121530461929537689),(1241,47832514355250),(1243,128101225758808),(1245,136905372827879),(1246,43432856993809),(1247,972895730905047175),(1249,15089887047995372142626),(1250,13892698187),(1252,13893156879),(1257,131955221250102),(1260,1044962122311327951),(1261,1040451924875927757),(1262,63779258589276),(1263,4280162597887810429010),(1264,8486466158039527440518),(1265,2454453842597238586166346861051922),(1268,1085495067438137511),(1270,7969961796231957798986),(1274,136903694680181),(1276,544757697290793403921059741836),(1280,59379802398749),(1286,65288746528717261354746001),(1288,1085494518957662409),(1291,968382784086392978),(1294,12482723873),(1295,14563377184),(1296,972895730301067417),(1299,66524815990816),(1300,50581561876533),(1301,544998784414605404),(1305,8892321555856642752617),(1306,297137347494716231541116469282),(1307,127008761258150),(1310,50581897388064),(1311,63475173277808086433841299),(1312,7600900817820719300686),(1313,4362559520),(1314,7158178969948368552070),(1315,463919145969926223),(1317,1080983769819512859),(1318,8523413693780991590574),(1319,16175128777),(1320,118761684885527),(1321,8855473083357954695207),(1323,522480784196984851),(1329,12415672352),(1331,63227757641747),(1333,1040450275608289415),(1336,127008023109647),(1337,1121528812863561843),(1338,35738087784480),(1339,7969808679346279465096),(1340,69822218379288215059660832),(1341,8117409665079062012051),(1342,1121515068766748853),(1343,111608014397482),(1344,9187564044322335940742),(1345,4362534929),(1346,7584178280),(1349,409860005374984217),(1352,12215181455),(1353,7600878292671192629274),(1354,113812741644303),(1356,896312544523829383),(1357,837765749099577482),(1358,127008761045161),(1362,118211392708743),(1363,11207565326),(1367,63778855542829),(1370,1040432681274695830),(1371,7158124910807975280774),(1372,65289410557456870878118033),(1373,4362526745),(1375,1040455773166624934),(1378,517946396499173414),(1380,111607611670570),(1381,127008760782983),(1382,66528171851832),(1384,132505044328590),(1385,1121528813870399654),(1388,517973337956999210),(1389,121510666264714),(1390,8597218683924583137414),(1391,63779258589244),(1392,522480785875066930),(1393,136905372827849),(1394,13825351744),(1396,43433863675926),(1397,56628540203022),(1398,16106774592),(1399,119852673531936),(1400,48384350765111),(1401,16107814976),(1402,1179681),(1403,131956832059494),(1404,35738087735338),(1405,113253993013263),(1408,837768498281513018),(1409,1080977170065604742),(1410,56826413423925238221193362),(1411,98967590600768),(1415,13825605696),(1417,127008760971335),(1419,481941788937347119),(1420,131956026753114),(1424,1044962120163614886),(1425,968374537145409671),(1426,13825605738),(1427,108809485518330779562426408),(1428,119860593033306),(1429,136353267449976),(1430,14631010397),(1434,56826413423925238221193367),(1435,1035927977571672118),(1436,83572548313112),(1437,2028466291749516073564784185065478),(1438,981884784526180375),(1439,657604719695413361),(1443,481935743771074586),(1445,486447590205251631),(1446,1121523315976298665),(1448,517972787932479526),(1449,517964540790104138),(1452,1121515066753458342),(1454,981897980947316763),(1455,117657945587801),(1459,481935193411280955),(1460,927841582420713487),(1462,5906112541),(1463,4464630041924447559718),(1464,7869822533871926741820353624195106),(1465,224308023345251),(1466,1012671525831125984707963273248),(1467,43433863675930),(1469,69521278372141444151459974),(1470,13892935819),(1474,113812742463633),(1481,16643981345),(1483,1117024661197946937),(1487,544971292999606304),(1491,74962256293718160435437736),(1496,247606446115881703097323814922),(1497,1116992770998689846),(1498,981868287690743863),(1501,6899906541816393212058),(1504,117657945956491),(1505,2069053384809512871379047926808610),(1507,8523382168583599734931),(1508,1040432681274720431),(1511,517946396499173398),(1512,1121521114201645228),(1513,98967590600810),(1514,1121530462130839705),(1520,117659959230487),(1522,6862873409089941487648),(1523,136905372786861),(1524,963872585039691799),(1525,810742502202146832),(1526,1035926881885814886),(1527,74961444001882850747408416),(1528,9150620988537844391975),(1532,481917599077490714),(1533,47832514355238),(1536,7932973744041330139274),(1537,539805937133561809179447034001),(1541,66524816007200),(1543,25840670949393),(1545,62569069307998211073687698),(1547,62129588109345),(1549,1117019163707097152),(1550,66528171802674),(1551,6863017558368784269427),(1552,66528238829641),(1555,64986551913254707258335368),(1556,1080977167783157775),(1558,127007485730951),(1560,12470512453119216607250),(1562,1121530463808970936),(1563,517976086736068650),(1564,64987511238522682488291475),(1566,136905372786797),(1568,2213875032562933694490),(1570,119860592615502),(1571,7785373756),(1572,481918149437308975),(1574,56631425966121),(1577,14362820694),(1578,517964540790104090),(1579,101709188128800),(1580,517963990765748250),(1583,1277985),(1584,13825064993),(1585,19940691821695221934719340174572306466),(1586,103916131229862),(1588,14362001441),(1589,15089887047993962807328),(1590,1117012562409095200),(1592,35737819226144),(1594,927827290380312637),(1596,1035927976699158551),(1598,927776710764789782),(1603,50029926785046),(1604,136905372786883),(1606,83568857112640),(1608,896279553872953431),(1609,981883686357368922),(1610,7158165463545855164550),(1611,1080983767000743968),(1612,119856431865872),(1613,50033080877071),(1614,981886985562406939),(1615,1080983767806246939),(1616,107212048482320),(1617,102264782463032),(1618,414381199336103968),(1619,118479157797546218477649944),(1621,8121000024),(1622,15435874337),(1623,6752183906659083747342),(1624,1121528813870317752),(1625,981902378725490711),(1626,43433863626774),(1627,80273610948641),(1628,6107537434),(1631,6309507128873035325576),(1634,1035930176594927674),(1637,50033618018336),(1641,131955221282874),(1644,131955220652110),(1645,128101225529400),(1646,5903665253400881897533),(1647,66196326490279354777616518),(1648,1080962878159519856),(1649,36574249303445074409349167),(1650,14630600797),(1654,58829979664395),(1657,4243233079294842822703),(1660,927843781712404495),(1661,1245217),(1663,9150666037730405482528),(1665,119857237131296),(1667,131955220684904),(1668,1080977166441234492),(1671,113259361722406),(1672,113812741292054),(1676,9596829718),(1681,1116958686003912803),(1688,544998784414605372),(1689,13825351786),(1691,282280555275775397087943393303),(1692,127008761110697),(1700,7158178974346951868550),(1702,544999334170386519),(1706,1117024663345430617),(1707,837765747488931879),(1709,896282853884354658),(1714,986407080079843475),(1717,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6140c785071231 0xc7202acaf518be 0x2540ef805b912e 0x33c65b8a1d00fa) (w 0x16ca04acaf50006 0x106c1f4859f042e 0x17540218059063a 0x318457a8c5f00d2)) (q (w 0x1a402c841a8087 0x15202ccaf518be 0x10c481805902ca 0x231c0588123048e) (w 0x1a400f8343012a 0x16c465b81151726 0x317c57a8a1d0baa 0xf427084e509ce))) (q (q (w 0x17c0018185019e 0x63400fccfb0232 0x32b4214812a807b 0x37c1ae81688087) (w 0x1f41f4842680ab 0x19c031839b18c2 0x17542908a17063a 0x3845828623020e)) (q (w 0x53c115816f02d2 0x1d41af891f196e 0x7c0018185038e 0x16657a8c5f19f6) (w 0x15458281071331 0xc7202fc185003e 0x9c438080639a62 0x3401e84e71726)))) (q (q (q (w 0xd0c57a8cfb00b2 0x18c4a78b9280eb 0x341388701007a 0x2832031caf500b2) (w 0x12740314095820e 0xf6a031c03d0726 0x33ec29c849d01c2 0x141c24b40b198be)) (q (w 0x16c40c283db0262 0x33e57a8cfb0076 0x4541b383b50085 0x18c04a80cf01c2) (w 0x3402f834300ea 0x2bd401e800b00b2 0x33ec62f814f00aa 0x10e2d88185003e))) (q (q (w 0x9c48c850d0ba9 0x162a013c701007a 0xfc0138b930636 0x3840b381150086) (w 0x1d403180b1019e 0x16c457a805f0686 0x154006800b007a 0x7c67d8c5f029e)) (q (w 0xec65f8059030a 0x6140a78055001a 0x2bd462f8cfb003e 0x82c613402780b2) (w 0x52c02a80110076 0xc0c28027196e 0x2bd462f8cfb003e 0xa5c235402780b2))))) (q (q (q (q (w 0x2ae401d81150022 0x189c0a5810101aa 0x1a403b8cb70396 0x2bd42d88059004e) (w 0xc0c28cfb18be 0x17b42dd4003803e 0x183417d8607088e 0x294427c401f8996)) (q (w 0x10dc1c5402782fa 0x16b41c2403b90be 0xc3445f8673069e 0xf41568a28807b) (w 0x115426284aa807b 0x1de41e484ac807f 0xeb2021c5190f02 0xb6202cc7510caa))) (q (q (w 0x17e0c0807d1aae 0x18e34186b10ae9 0x2d4203ac13f02f9 0x167204ac01b003a) (w 0x1f22026c04d009e 0x77a058c72716da 0x8a40ef40cf84ce 0x41613581de8203)) (q (w 0x1f2208cc1e703bd 0x208a08fc2e118aa 0x1882051c7530146 0xd1c5e141238696) (w 0x4be0f981de8257 0x20ac426839d1019 0x190c5b983a08263 0xd443bf415b9676)))) (q (q (q (w 0x59e026817e82cb 0x7402384090979 0x5f40c0852f0792 0x14ec3a9881f095a) (w 0x207c321804282df 0x11c29784f30ea6 0x740be84ab017a 0x1f32021c181095a)) (q (w 0x1954181418f803a 0x14bc3bf83c90d1e 0x5fc027823083a7 0x10e452382af0116) (w 0x1e5429780f90812 0x784320865c809f 0x22c0a0818283cf 0xbec0f0865b0c72))) (q (q (w 0x7861428bcf05b2 0x25fa0f9c5b9174d 0x8a63d882178f5e 0x190a115c44d0f99) (w 0x1de4079823d81f2 0xad60e986e91972 0x31e437442e399da 0x355217dc7591046)) (q (w 0xaba186c4cb10aa 0x18d435643498882 0x1e7c1ce8796869b 0x69c0d2825886a3) (w 0xad4187889284b3 0x1164252878b193a 0xc3c07d86e8861f 0x14422c85fb094a)))))) (q (q (q (q (q (w 0xe164cb873c861f 0x7a1c5c0071569 0x290c3c5401f8ace 0x53451f438d8f1a) (w 0xe46239829d01fe 0xe8621d86b51019 0xe2a1d7ccab1079 0x1f4043c1ef010e)) (q (w 0xe2e0be817f01ce 0x2f9426181070489 0x1efc114850d12fe 0xe5c1c581ef028a) (w 0xdb2122c24f00ba 0xb840a283c98d8e 0xf6664d817e87ab 0x1e5a1eac24507aa))) (q (q (w 0x1f241edc82b1816 0x19f2122c24507aa 0xf8c3be841f0662 0x11640a28b6709fa) (w 0x31a42ea8a1d1726 0x16dc2a882450006 0xb843d987bc848b 0x24412c8b771126)) (q (w 0x107a198c24503be 0x3e432186ab0a6a 0x66c1758b67087e 0x31a450e8b9308b2) (w 0x9642a883310006 0xbae12281df0122 0x1ec43e4832916ed 0x77c04882eb0baa)))) (q (q (q (w 0x278c3a44245848a 0x1efc3dc86b50872 0x10dc286897f0f66 0xf64175c145027e) (w 0x129c18e4245848a 0x28740a2820503be 0x816122800318d2 0x81610285d50c8d)) (q (w 0x2482122c24d06d9 0x39c53c424d8696 0x314a194c34b10be 0x224c03e88c70b26) (w 0x2e7c3c94331828a 0xf563e287ad101a 0xf663df86c712a5 0x10aa1f1ca711125))) (q (q (w 0x1f43f643f79922 0xa343c3866c87f3 0x10060d68abe851b 0x106e102882f0f59) (w 0xca612783290055 0x1baa214cccb18a5 0x85a20dc41b116a 0x242a10bc41b0852)) (q (w 0x158c21981cf00fa 0x85e10b86468837 0x1bac4ec84c319b5 0x9b41b281de887f) (w 0x2bd42ea8a1d028a 0xe42184365842e 0x1e9c3e8889700fa 0x9b40ef836505c2))))) (q (q (q (q (w 0x85c6308af50baa 0x1f40c14039840a 0x81662c83e10862 0x85e27689c90305) (w 0x6ea1b2c38b03bd 0xd921f9c21f07e6 0x5141c4436596ee 0xe2419481de8713)) (q (w 0xca601c8cd31632 0x1da41c4c5770f49 0x135c3794455907a 0x2e5c06e803b8076) (w 0x11543d08761106a 0x1e4a06ec43b0072 0x334c0a280dd049a 0xe458c80390652))) (q (q (w 0x9360a2836481bb 0x15440c086e907f1 0x21a194c73f083a 0x5ec3de81df013a) (w 0x1cfc3d9832901ce 0x314a194c44d0da2 0x1f404488c7056a 0xe2c0bf83f983be)) (q (w 0x1ecc20e85510652 0x1bac3d743298e7e 0xca43dd44558986 0x7bc0f48c1e8653) (w 0xfb454181df05de 0x11a639f87b30da2 0x37401c83290f61 0x224c1c583f88653)))) (q (q (q (w 0xfe60a2841d0aa2 0xf22194ca430651 0x10742a8830f07c6 0xca41ed832901ba) (w 0x131c02c40dd832e 0x14ec0c183cb003a 0x13f42038cb5095e 0x1e3202ccc5508b2)) (q (w 0x1f1442f83650076 0xb843e487cb0e86 0xcc43d3430f8f4e 0x1f407d87ec8653) (w 0xc3a198c89310be 0xfda194c7c90652 0xc63487d70996 0x31a41708c5907c2))) (q (q (w 0x2b943e483290006 0x3743eb80390fa6 0x1e8401d885e81bb 0x1d843dd880906ca) (w 0x292c4288827106a 0x9343df403b8072 0xfcc3c3424d901a 0xd1c0dc81e30d0e)) (q (w 0xdac0448301060a 0xe2c65c81df06da 0x1d2c3d68b5d1126 0x1544126843b1002) (w 0xea0f1cb190592 0xec0f185f90876 0x11544bf403b8072 0x16ea01dc03b1486))))))) (q (q (q (q (q (q (w 0xe5a0f1c5430a8a 0x302c3c5403b8076 0x28605086a4849b 0xc3e01d830f0fad) (w 0x18d43e581b51949 0x217c046808901e6 0xac1f18c531126 0x1f4c3d387c90e86)) (q (w 0x6d618780390076 0xc3c0da83310f19 0xee01d87c90f4e 0x1a45e08c65057d) (w 0x234c043862500c2 0xea030c1ef1536 0x2740304087832e 0x21c01c8af280c3))) (q (q (w 0x27627689c88073 0xaa4255845b0519 0x225c5fc88f102f2 0xc63482c90056) (w 0xd9c07d8216836b 0x1f243a184cb036a 0xe40018c690fa2 0x21c17087a70fae)) (q (w 0x1f5201cc0dd0076 0x35943d7403b85fe 0x179452b40878986 0x18d4342817d0172) (w 0xd1c31e86450f46 0x1104223808d0112 0x1ef41b58301060a 0x7241b540dd86da)))) (q (q (q (w 0x72635a87be836b 0x203442680911215 0x73c0ef81c90d6a 0x15f451b8c53115a) (w 0x1fea10bc4d11422 0xf6215fc7ab0e36 0x3ec21142ff8f5e 0x1ad441e87690f4a)) (q (w 0x85c62982ff07aa 0x288210bc4d11422 0xbfe1da8cff09ca 0x314c35a83a110a1) (w 0x10ec2ac42ff85fe 0x11dc10b82ff07aa 0x141c01c81b5057e 0x287404d8b92842f))) (q (q (w 0x1d0204dc507042e 0x1b441a18a6b128e 0x10f448c84c3010e 0x1efc1b281330a5e) (w 0x1140a48910842f 0x21b4535874108a2 0x1ac430584c3010e 0x85c3c087770c9a)) (q (w 0x5842788551020e 0x1efc1b285e30f66 0x1ebc4db837e808b 0x178c21c8245008a) (w 0x13442db87ad0f7e 0x21e0488896808b 0x26c0da8a430089 0x1efa022ca4f0072))))) (q (q (q (q (w 0xf5441e87690712 0x290c126409b808a 0x2022022c0450136 0x1624400874b01ba) (w 0x7cc0ef885719a6 0x1b8204dc04509a2 0x37642b85f90876 0x1160cb80450136)) (q (w 0x26e02e8afb112d 0x284423b82e50e39 0x1f0c28386b518a6 0x134c3ea41078f4e) (w 0x52621b84390d0a 0x182456281ff0b79 0xc1c0a4865f05e6 0x1e3414285e3155e))) (q (q (w 0x1f5c3e887c50136 0x15443a187cb0f4e 0x26c3d34161808a 0xc1c0f041b58fa2) (w 0x2bc44c1845d074a 0xc634828501f6 0x7840da836683c3 0x5840018c690996)) (q (w 0x1e9c3eb87d10f8a 0x154402287430f96 0xc141e88062808b 0x178c4a985170c0e) (w 0x1ecc22a852f0812 0x6b2031c5b70aa2 0xfc40c98abf0212 0x81c52180628213)))) (q (q (q (w 0x308433b4063808a 0x1efc48b812a82c3 0xab40ef883d0ed2 0x6d622387d88257) (w 0x314c3d9873f0392 0xb241b5812b060a 0xe4390836d0aa2 0x18c0f980450412)) (q (w 0xf22031ca4309a2 0x3252031c0631486 0x18a095c1ef0df6 0x28cc3034063832e) (w 0x114431885e3029a 0x41c20d839b0952 0x1d1462984cb0a5e 0x134402e83f10212))) (q (q (w 0x1f443d387c30326 0xbf44ed81ca820f 0x267a0e4c6eb087e 0x72462984cb013a) (w 0x1f0c02284d10072 0x41c031878d0fae 0x18c3eb8039008a 0x5d41a188f0813b)) (q (w 0xe6c1d884ad06de 0x614268805d0836 0x77a083c00318d2 0xd9c142826d060e) (w 0x30b465b80d5020e 0x33ec62f8af50996 0x64c04e800318d2 0x1d0c3e18039008a)))))) (q (q (q (q (q (w 0x1f443eb87a70f96 0x5040bf409d80c6 0x12a407c82af0112 0x110420d839b095a) (w 0x132c3e58743088e 0x41a02ec05d0fae 0x17467d8c5f01aa 0x8243e18193077a)) (q (w 0x1f4c3eb84cb09a2 0x73c24a405d8fa2 0x1743c684ed0d3a 0x2741048c530996) (w 0x11403187a70fae 0xe2022c03909a2 0x60201cc04502be 0x694129404581ee))) (q (q (w 0x18e1c88cb680bb 0x1ef204ec32b05b1 0x195c32541078122 0x1e8c40f863c82eb) (w 0x1e8c31e41c9828a 0x78633487e08397 0xd5c26984050eb5 0x1a8c1ec81f38c12)) (q (w 0x78414582c905f2 0x172c51385cd017e 0x1ee43db8cc50bc6 0x7863d9873f0f7e) (w 0x7fe10d85a70b31 0x78601c8a4303c1 0x1e342ab839b1441 0x1be40dc82f303fa)))) (q (q (q (w 0x136c62987770f02 0x181c26184cb09ae 0x145c1a7875b0c12 0x250c31788a10a32) (w 0x178c3d387cb0e86 0xc9c2df8918840f 0x145c3ad42178282 0x39c436852f0c0e)) (q (w 0x169400b821702fa 0x1f2c3a18207015e 0xa042f18aaf0f9e 0x1f4414a84510f4e) (w 0x9d42e587cf0ada 0x1e9c3eb85e30bde 0x1ea20f0c03903c2 0x2ba103c52f079e))) (q (q (w 0x75444c4217937e 0x86e220877883ab 0x1a7a085c10b015d 0x77a122c4630c86) (w 0x7840af4037806e 0x85e45a8216849b 0x26cc0a181dd051d 0x1e2c363899717f6)) (q (w 0x78401c87b70f62 0xabe17587b08503 0x1efc157821716b9 0x144412242af8f62) (w 0xfa45a381bb09fa 0x5f40bf80190116 0x6410b87ac8033 0x1efc3d887b9055e))))) (q (q (q (q (w 0x12840f080390e7e 0x2b442ee40199486 0x645218228842f 0x229431f82d48033) (w 0xa3c0ea863c8453 0x4fc11480f70f1e 0x143444241d58286 0x1a8c1ab81d50453)) (q (w 0x1ec43c586c7144e 0x1ecc39f87bf0f6e 0x7560f080190072 0x91664e814517dd) (w 0xa020eaca4303a9 0x1e5a140c7bf144e 0xa0412289971996 0x6600c81d518a6))) (q (q (w 0x75604486350fc1 0x224a00cc24d0031 0x257a122c7c50702 0x34dc27c42818a1a) (w 0x143466584d709a6 0x32e442f87cb15de 0xb843eb81e10f92 0x6612680190f4e)) (q (w 0x66c47080f90ddd 0x25820f0c39f0746 0x23c0458795099e 0x31a427e823102f2) (w 0xfa4204808b8006 0x65c00c4179968e 0xfac07c815a8463 0x116c37881790f2a)))) (q (q (q (w 0x291c045800318d2 0x31a426581e1086e 0xcc60d408b8006 0x9cc1388b0682b7) (w 0x306c579803504de 0x1e544c180e706ce 0x2bd467d87cf030a 0x1f1463487d70996)) (q (w 0xe462f80030c06 0x242a0bcc0190462 0x1f440ef807d03b2 0x260c1cd8b850866) (w 0x132c57a87cf0f4e 0x1e340018c690fae 0xe400c817902b6 0xecc1b040198462))) (q (q (w 0x18541778ca282b7 0x27e468141798912 0xe640d1817900ca 0x15ec44d83930832) (w 0x1852032c15b0986 0x268a0bcc4890632 0xe5418d8c3509aa 0x56c03284e702f2)) (q (w 0x642bd8be7149e 0x298c30a406589b2 0x2f9c13883950912 0x19400c84d90af6) (w 0x56e12c87bc80cb 0x334a0f0c9911125 0x23c02242319486 0x1960328230808b)))))))) (q (q (q (q (q (q (q (w 0x1084465845112a9 0x130c470818118a6 0x5c4ab408f92fe 0x27b42ec83c308fe) (w 0x67a126c8cb097e 0x39c1268c5301f2 0x8cc539813f011e 0x14344bf84390986)) (q (w 0x1ecc39f87b70f5a 0x67e1888292811f 0x5141a5850d0531 0x26aa119c019011e) (w 0x10f426186d10a16 0x2faa126c7ad12fe 0x44c136826b04ce 0x78621e81e104e7))) (q (q (w 0x99e13582671005 0x201c13388f103bd 0x44c1a5814503c2 0x640328233049a) (w 0x6421e827283c3 0xee3b6803a8467 0x1ffc119808703bd 0x78426c88250f62)) (q (w 0x7860a28228810f 0x14342ed423399a6 0xd2c495424d99a6 0x9344038809188a) (w 0x21c58c808719a6 0x23e04787b0810f 0x62051ccb30145 0x8a4629408f811e)))) (q (q (q (w 0x23c126c145070a 0x1ffc2bb879684cf 0x23c1338753103e 0x334c1268b18811f) (w 0x23e0438065011e 0x12844bf8c3112a9 0x3ec3bc84ac849b 0x1a6c1268c530746)) (q (w 0xdc402280010c86 0x1ee41f481bb086e 0x1cfc3db87ad0f16 0x10a40f0824d8f66) (w 0x8dc64941e1849a 0x139c01280cb0392 0xbbc62082f505e2 0xd2c0918a750e06))) (q (q (w 0x48e3ff80450ea6 0x1e5c09180a318a5 0x28e0f087b10ffe 0x28c66984290466) (w 0x6404780a31632 0x1ef2032c08700ca 0x1b4413681df19f2 0x21e39f87b3087a)) (q (w 0x21a047c4e314e5 0x1de402740879486 0x72618a844a8247 0x21e1c180870461) (w 0x329a0f0c21f15f1 0x15da118c64f0f82 0x334c21d8761046a 0x79a119c38313a6))))) (q (q (q (q (w 0x2c620f3c1fd034a 0x25fc59e423592fe 0xb62126c4c309ce 0xa145e7813d03ce) (w 0x99e209817083cf 0x3442135c1b30801 0xe6c688426d89da 0xa4e26e89b084e7)) (q (w 0x64c5e388c504d5 0xa661cd838684d7 0xabe21a8a9903f1 0x2e4158856b0fe9) (w 0xcbc2e885cd06ea 0x9c62942bf81ce 0x25fc665850d0986 0x17342428460804f))) (q (q (w 0x11043ab42e58ba2 0xbce114882285d7 0x130c126856f18d9 0x151c15882bf0c7a) (w 0x8e411185cd0f1e 0x248414283330a66 0x24a111c17d01ee 0x2232049c63b0c92)) (q (w 0x3ec0bb81d9013a 0x31a204ec00318d2 0x5fa00fc003003e 0x5f405b82a9051a) (w 0xeaa126cbf911e2 0x3ec07b80f109be 0xa1c13f8746851b 0x60416c808d057f)))) (q (q (q (w 0xbfe0bd8aea85fb 0xb6416b82a7051d 0x60402381d9011a 0x11bc39c428f82fa) (w 0x20342f18ae08603 0x2802183c43b100a 0x232a187c5a10a36 0x2f9c1ca431b88a2)) (q (w 0xca60998c54864f 0x77a0d9c1b30ce9 0x98c0ef41f183e2 0x8b611681de84c7) (w 0x77a0f7c1ef03bd 0x97c0ef426184c2 0x27e04f81de84bf 0x77a12ec25d03bd))) (q (q (w 0x9940ef426984d2 0x96e12d81de84cb 0x77a0fbc24f03ed 0x7e40ef432b92de) (w 0xcbe55b81de83f3 0x77a0fac24f03e9 0x218c0ef43319646 0xd861278a808667)) (q (w 0x77a1b2c8d303bd 0x2e9c0ef4375915a 0xe0e12789788703 0x77a1c4c24f0ec5) (w 0xefc0ef438b969a 0x1b603681de8723 0x77a0e6c1cd03bd 0x2640ef43979172)))))) (q (q (q (q (q (w 0xe6640981de8133 0x77a1cfcbc903bd 0x93c52643a18d72 0x93e12782dc874b) (w 0x77a16ecc1303bd 0x2a740ef43b38b1a 0x29e05381de876b 0x77a081c10303bd)) (q (w 0x3340ef402d805a 0x7b60f681de819b 0x77a018c03103bd 0x29140ef405380a6) (w 0x8be11781de877f 0x77a072c0e503bd 0xb6c0ef43c9934a 0x1e00381de85b7))) (q (q (w 0x77a02fc05f03bd 0x1fdc0ef43a7874e 0x28605081de87a3 0x77a0e4c1c903bd) (w 0xabc0ef412b8256 0x18603081de855f 0x4520efc00318d1 0x145449543d58b0a)) (q (w 0xf6e267863687b3 0x1dea1f1c1cf04c5 0xb6444f81a701fa 0xc9619281d91106) (w 0xfae2a385410b99 0x265c00d81a50395 0x18620e5c99f0d3a 0x11442ab85cf0aca)))) (q (q (q (w 0x39c25f84bb0736 0x18d21f8c4e705b2 0xb6444f80fd0fd2 0xb8411443f396e2) (w 0xbd419243f78f92 0xdac1b68883055a 0xa4c1ea861a864b 0x21c3d343d58922)) (q (w 0x13240fe803c8803 0x1a744d9803f0a52 0x45c0ef80fb1306 0xf614283eb19f6) (w 0x1f24170850d0489 0x1f2426581d2807f 0x75c16c41d38fae 0x10ec40041d781fa))) (q (q (w 0x101e50e8400848b 0x47a204c49117a9 0xe6c257411f8a1a 0x1dbc18c83948833) (w 0xc6664484911962 0xa04226816d0da5 0x1b42140c7d30f92 0x257422683e10666)) (q (w 0x106e66287b90f76 0x17a180c4e70601 0xc0452186f901da 0x119420d82850cde) (w 0xf92180c1930032 0x165c2d1836d05e2 0x11c21883e10b3a 0x31c44cf899700fa))))) (q (q (q (q (w 0x33143dc87a70f76 0xb2418080510f66 0x17ac0fe863c8847 0x265c34e89b30f46) (w 0x1f4413a829503fe 0xa141f582c90e86 0x3f402f42959486 0x1442118285052a)) (q (w 0x17e16481930602 0x17c57982c90465 0x1f44111858280bf 0x1d0c3e787d305c2) (w 0x17c52182850592 0x19401f40fd8836 0x17e02f80fd080e 0x1c7c45f814102a1))) (q (q (w 0x1a744d981a503fa 0xa141f581df01f6 0x17342f181ff0bd6 0x14cc032c5d108ba) (w 0x33ec08b81df050a 0x17c18e8cad143a 0x3f61a98bb080bf 0x1d2a0a8c7251085)) (q (w 0x6960d387530186 0x1f143e4823f0fa1 0x1f420fec7cf0fa6 0x17c3d387cf162e) (w 0x1f421687ac8447 0x95c1cd83e1084a 0x1eec0ec891b12ba 0x17c3db8cc50f72)))) (q (q (q (w 0x8cc52182228467 0x78614281e0852b 0xd2c0ec83f303bd 0x1d744208295113a) (w 0x8cc14283eb03c2 0x23ca02fc05f0446 0x79a111c8c702da 0x267c4cb81410036)) (q (w 0x79e028869d01f6 0x2bcc2a882c90446 0x1bda111c7a700be 0x100438788c71152) (w 0x2ce2119c05f09a2 0x1c3c463870d02da 0x27743ec8ade852b 0x7416c84af0b8e))) (q (q (w 0x1d0405987cd0036 0x11c3d884c90326 0x267c4cb86e904da 0xf24119805101f6) (w 0xb24203844d083a 0x1ecc39f855109a2 0x1e9c3dd8c710f72 0xa540f3401b80be)) (q (w 0xbdc26882c9010e 0x6c111855106da 0x2c4c01e401b80be 0x6434e85ff039e) (w 0x760ef84d10e86 0xc743808d3104f9 0xf600d8a1d0696 0xfac56f85eb07bd))))))) (q (q (q (q (q (q (w 0xa1457c81a70696 0x7401e85ff0e02 0x6c50e805f063a 0x1f4c14187d08037) (w 0x763d387430f96 0x111c51a403d8036 0xdac2dd82f106ae 0x1eec2d081e786da)) (q (w 0xf42a8873f0f72 0x290c02f80390bfe 0x69c02e4039807a 0x16841ab807280bb) (w 0x88e50e803880bf 0xd1c07a81d10fe9 0x11c1968253068a 0x16c10f82bd1892))) (q (q (w 0xa140eb83eb063a 0xf402e822303be 0x17c200dc0390036 0x6d44ee852f090e) (w 0xdac1a989c30d7a 0x1ecc39f80190bfe 0x31c43dc801b0f4e 0x79a01cc7bb0f4e)) (q (w 0x287401c403d9816 0x3d60af83f68073 0xe4579815f0501 0x290c00dc01d0036) (w 0xd2c60b401d8072 0x6c01c831d0e02 0x57c3e4401b803a 0xe61d88114803b)))) (q (q (q (w 0x1420dac2191105 0x2c5c38583f1064a 0xa141f582c903b2 0x17ba0ebc2f705de) (w 0x59a0f3c7d70bc6 0xa1c16a407f80fe 0x15e40ee86410f1e 0x270c0dc863d0d66)) (q (w 0x59e1b4835306ae 0x117404a88d7021d 0x14424580fb133e 0x17342e885e1117a) (w 0x2541a6410f8592 0xb3416581810af2 0xbdc37b810f050e 0x31c403f816705de))) (q (q (w 0x17fc2db811d0da2 0x1ecc39f801b0032 0x1edc66287a70f72 0x1443c286f882cf) (w 0x2f3c4d980e701da 0x1182111c2850592 0x2a2c345817d027a 0x22fc0e581b901da)) (q (w 0x17442288223189a 0x9d42f485eb03fe 0x1d0c3e885ef0f9e 0x290c14283eb0bfe) (w 0x318a09ec01902ce 0xdb4178816785ea 0x33143db81d9036a 0x1cfc3d987b90f4e))))) (q (q (q (q (w 0x2d2a0e5c01b0b6e 0x17bc13a8c490c52 0x22720ffc2850fa2 0x7fc0f0884103ae) (w 0x642ff813d0396 0x1920e5ca1d027b 0x32b467d8533022e 0xa1409e831d03be)) (q (w 0x3ec02140658396 0x22f426180510fce 0x33c5808489004a 0x1bdc1ea82c9020a) (w 0xbbc3d587a705ee 0x6400d80650db6 0x10c0af80a28087 0x19400d82c90032))) (q (q (w 0x9443540438f4e 0x9c402886f709ce 0xa3c36880fb01da 0x6c164801907da) (w 0x1e9c3d9873f00ca 0x2162012c0430f6e 0x10cc218839b0e2e 0x144665801c8087)) (q (w 0x9403282c901ea 0x745218024803b 0x963f3875e803b 0x74032c11d15e9) (w 0x10c4ce40a38036 0x223403e81d90592 0x1e9c051821f0f9e 0x3d600e831d0036)))) (q (q (q (w 0x23c208bca1d0039 0x28c656834b013a 0x7418e80f5022e 0x2765648430803b) (w 0x1b4c21e885904ed 0x1344569811d1522 0x2bba051c57b0592 0x28c07284c302be)) (q (w 0x19400d801d0032 0x30f45a540a38036 0x28c1c4853101eb 0x6c16487a70fa2) (w 0xdb4051c019003a 0x1b4422487d8822f 0x130c08e852f06d6 0x45c17782f51962))) (q (q (w 0x6c051873f0f66 0x10c209ec01d0032 0x290c09e41cb87ea 0x4f600d80650146) (w 0x45c17784d51869 0x6c09e838909a2 0x45e00c82c9003a 0x5e40ebc9ab0da1)) (q (w 0x28c2bd8d6b033a 0x6c09e838909a2 0x45c00c82c9003a 0x14c408b831d01ea) (w 0x6c164813d0712 0x27a200dc019003a 0x6c1c6401d8af6 0xd945be86588147)))))) (q (q (q (q (q (w 0x45e19986ce81eb 0x1e9c3e482e1004d 0x11644ac8c58804f 0x1f4413a895c827b) (w 0x13643908a4302f3 0x67620d843107c2 0x209a0f0ca43111d 0x5b444981e10e42)) (q (w 0x67620d819d00fa 0xbaa0bcc1790fa5 0x1684286897f088e 0x1ecc3dc87bb0f62) (w 0x784521802683c3 0x640ce85ff02be 0x5b459f80a0833b 0x7bc07a40a1813e))) (q (q (w 0x11a462b812a81eb 0x237407a816d013e 0x28c07181ef0056 0x28a095c019033a) (w 0xe7a07ac19d01ea 0x3d4050829d14c6 0x64095802b01c6 0x1842050c19d0146)) (q (w 0x337c131885b074e 0x4f449185d5042a 0xc5c299843107c2 0x2bd467d8cad02da) (w 0x73207ac1df0066 0x3d40af811b074e 0x1b0457a816d04d2 0xd9c50e831d0032)))) (q (q (q (w 0x317a08dc01b0142 0xc0c28af500c2 0x28408d801b06ce 0x10bc53e811480c3) (w 0x239408a40a1811e 0x1d5208dc08f085e 0x364096412b9126 0x3fc2f9849d0426)) (q (w 0xc5c248898d10b6 0x2b4408d89e081b3 0x6426c8193065e 0x72c051803700c2) (w 0x1e0c295412d89b2 0x13640c98037035a 0x1ea09ec07d0146 0x1ee1c7814d08ee))) (q (q (w 0x1bb20cecbe90301 0x6740c080ef0272 0x46c0d18c5300f6 0x1ee0c9875f01b2) (w 0x366067819f0021 0x4f403d8393004a 0xdc096807d02da 0x18400c84d90392)) (q (w 0x9620e806f0146 0x18408280cf0019 0x2dec1e3832e806f 0x414008406f8522) (w 0x1ee0af8113019e 0x1f403d812b0e81 0x57c089803700de 0x184012801901c6))))) (q (q (q (q (w 0x134456940258146 0x7bc030801900df 0x2f42077c0a3004a 0x14c00c8ad317ce) (w 0x28c01281ef01de 0x3d418e402580c2 0xd9c00c81c9143a 0x1ba029c01b004a)) (q (w 0x18400c805303de 0x14e00d802506ce 0x44c01b807b196d 0x14c00c80e302be) (w 0x6c030802506ce 0xde00d8194804b 0x1f22029c4d10711 0x1e9c3a187cb07f2))) (q (q (w 0x1fc461b4061806e 0x1c8401287cf0fa2 0x2cc046874680df 0x1d043de8c4d186e) (w 0x1ecc3dc87b7198a 0x941b6836b055a 0x1bc012805d1486 0xdc00c80e30e42)) (q (w 0x17a4341406f8326 0x18b422384410372 0xab4626850d0432 0x1ec461b85a106d6) (w 0x1eec3db8cc50db6 0x290c02e87b30f72 0x1be0378027004a 0x1d0c3e882e10499)))) (q (q (q (w 0x1ee012801b0f4e 0x290c00c85ff03c1 0x94a051c15f00f6 0x1bc05140ef8ee6) (w 0x12a40608c8c80df 0xe6c228801501a2 0x11dc0a6829f0a0a 0xc3c2cd871d07c2)) (q (w 0x64c62983bd0b42 0x134403087750212 0x1f0c3d3806f006e 0x943f887d10fa6) (w 0x57c03d40158032 0xab402f4015802a 0x1860bd86e880bf 0x17c1b640a3856a))) (q (q (w 0x1ee43dd80d186d6 0x9402e85510bfe 0x1bc00a8a430032 0x10cc0338038802b) (w 0x30dc3804039801e 0x9450e831d043e 0x2ac218406f802a 0x3540a6885d02d6)) (q (w 0x64c23b8cb701fe 0x2bd42d8818501c6 0xc7a055ccfb062e 0x942ea811f028a) (w 0x540ef831d143a 0x2ac53f872081eb 0x1bc656877501ea 0xdc62f801909a2))))))))) (q (q (q (q (q (q (q (q (w 0x2874012831d043e 0x116c077406f802a 0x25b428683ef09f2 0xaa41a5834f0f96) (w 0x17540a2899511e2 0x87c0ef8cad02be 0x64c03140ab863a 0x1ccc65b406399f6)) (q (w 0x64071801519f6 0xa4c01c40ef806e 0xc5c57a80ef012e 0xdc00c801519f6) (w 0x9450e806f0156 0x1f40ad4015802a 0x1edc66288ed00df 0x9400a87b30f4e))) (q (q (w 0x9c40fb86fa812f 0xfb453a86e505de 0x1f44418875d0d7e 0x64c00a803701c6) (w 0x23b2055c019004a 0x290c3e782750612 0x5404b80ab043e 0x17a44ef4097804a)) (q (w 0x113c34b867f0902 0x25fc28683cf080a 0x1ee466287b107da 0x9420e873f0f66) (w 0x9c00a85b71486 0x1bc2184027812e 0x943d987a710b2 0x943f8825280df)))) (q (q (q (w 0x134456981cf1486 0x9c00c857b00de 0xfb40eb4027802a 0x1e9c3d9873f0226) (w 0xdc00a802502be 0x1ea037c0270032 0x1bc013815f1486 0x1be42c8430804f)) (q (w 0x167c1f08ae30789 0x32da03dcad91246 0x44c033826f0022 0x87c03d806307aa) (w 0x23ec0718cad063a 0x33ec18b8c5f0006 0x5ca031caf504e2 0xe541628077082e))) (q (q (w 0x32c461a84930632 0x18c2bd8be709d6 0x2bd450e831704e2 0x23ec01b8cfb18be) (w 0x61400c8015004a 0x130c5774015804e 0x2bca012c6eb04d6 0x540434027802a)) (q (w 0x1f22013c027006f 0x543d38afb1126 0x5421d8c6080c7 0x9e0138701004e) (w 0x155c0e78b59183d 0x13c261861b0aca 0x1ec0af803e80f7 0xc5c1aa8c530c06))))) (q (q (q (q (w 0x1f2c3e2878d0f9e 0x5400d87a70e86 0x1b4a00cc019006e 0x543e2843d023a) (w 0xea01fc037004e 0x2ddc21b80eb0282 0x1f2c3a187a718fa 0x6437c80150f8a)) (q (w 0x1e3200cc03f006e 0x1f4201dc01b0056 0x5400d878d0136 0xdc00a8019080e) (w 0xee01b803a8037 0xec01b815f00c5 0x9a00cc0190036 0x287200dc01900ca))) (q (q (w 0x64630809100b6 0xc8c00ac0150036 0x4dc22984448033 0x6e3e887d704ea) (w 0x2b32013cc37108d 0x1e7c426840b121e 0x9e0138850806f 0x5201dc6230029)) (q (w 0xd7400a403f852e 0x18e19e801480b7 0x5203dc1570029 0x54c00a408782aa) (w 0x26e19c8014812f 0x52055c14f0029 0x52c00a40eb867e 0x3d61a0801481df)))) (q (q (q (w 0xa2a07fc019044d 0x6411241138032 0x47e0c680148237 0x52095c3370029) (w 0x8b400a41018202 0x4de19d8014825b 0x5209cc3350029 0x6445b413d86be)) (q (w 0x51647580148283 0x520a5c8d90029 0x643b8414d94f6 0x54e50b8014829f) (w 0x520aacb350029 0x2c8400a4157960a 0x57e25b801482b7 0xf920b5cbbb0029))) (q (q (w 0x80c00a41738032 0x64e5208014831b 0x520cac67b0029 0x26400a419d8f36) (w 0x1ae03580148133 0x520cfc30b0029 0xe8400a40298052 0x72e2a580148393)) (q (w 0x1d9a081c1030029 0x70400a41d78032 0xb601680148383 0x52066c0cd0029) (w 0xc400a41e183da 0x7b61df80148063 0x520ffc0190d99 0x2a400a42039a92)))))) (q (q (q (q (q (w 0x84e00c823a8153 0x5202ac0550029 0x643da4015923e 0x3f600c80fc843f) (w 0x73200cc019021d 0x2cdc2e8410f8656 0x88e07880b70172 0x67a112c4650381)) (q (w 0x172a0f2c31503ca 0x211a113cb371766 0x2b4087422d9a46 0x34c435187a08467) (w 0x2dbc44c879c8477 0x9ae64c8a2a849b 0x15c40a8827f03e5 0x1e842a48b970ae6))) (q (q (w 0xdc11d87611086 0x9b661b879c83e7 0x6c01381f31816 0x10ca13bc215006e) (w 0x132c1c3839b04ba 0x9dc0ef831d004e 0x7ca13bc2150076 0x5d401381fd0b42)) (q (w 0x7f40cb8175806e 0x9de01d821504ee 0x9ec0b683e30499 0xd0c22680f504d6) (w 0xdc066823b03e6 0x5e42ca877c849b 0x334126801b0f92 0x178c6a6401b806e)))) (q (q (q (w 0x77c3808cad049b 0xc1a00dc0cd0036 0x7cc1a180f504f6 0xdc0fe80cd0476) (w 0x9dc00d81fd032e 0x10ca00dc11f0076 0xbcc03e85331ab6 0xa6211dc05102fe)) (q (w 0x1f411d84330996 0x3ac00d423b82fe 0x8ec0f987d284d7 0x6c099803b006e) (w 0x7ce08f826b0062 0xd9c0ef82890ba9 0x47c01881df0996 0x7ce01d826b03e6))) (q (q (w 0x1e743cb80c30f25 0x209c06188088477 0x8e41b5426b9086 0x3dc0248223029e) (w 0x5d40fe817d02fe 0x6c099803b13a6 0x20120bac11f03e6 0x119c00f88231936)) (q (w 0x77c07d81830b42 0x209c0458808803f 0xebc00f87611086 0x4cc18e88570996) (w 0x7cc0ba836703be 0x29da00dc01b0076 0x3164659401f8986 0x209a045c05102fa))))) (q (q (q (q (w 0x12bc22c87530692 0x2dec21980170736 0x5bc03e80470992 0x11e2fd80fb133e) (w 0x3e439d822b0f41 0x265c0bf804b01e6 0x22e028808b02fa 0xf84157816d11f1)) (q (w 0x14cc61b895d042a 0x5d64138823104a 0x30dc4958239029d 0x11444aa84a50d26) (w 0x143422084c30976 0x60407380f712fe 0x53e0a1813f083a 0x7744aa88c905b1))) (q (q (w 0x1d74218809307c2 0xeec0fc8215186e 0x1f40bd84330736 0x5d40a1813f029e) (w 0x130c2f089448127 0x16844bf850d0c5a 0xf8408b414f9082 0x1e7c59b895d089a)) (q (w 0x149c0ba814f0126 0x45e35689ac8127 0x45a0a7c78f051a 0x25421986350736) (w 0xf3c0a7818100fa 0x1e840a8884912fe 0x24c3b088351086 0x10742ff813f0286)))) (q (q (q (w 0x24e0ba822902ea 0x44c1f386690ea1 0x172c26484c50556 0x2cdc4bf848b12ba) (w 0x11c09f87a10f3e 0x17ec04582fb08b2 0x10740ba809300a2 0x47c00d803b0206)) (q (w 0x11e66c864a8037 0x11c21d826b1091 0x8e2b580228117 0x8e415885e902e6) (w 0x201c684862d0a66 0x10ec220880519b2 0x24e0a1850d048a 0x202442480450425))) (q (q (w 0x4fc0a1809302a2 0x63a089c4a10452 0x50c27b84af0842 0x116407d899f027e) (w 0x69c0898051070a 0x143448e83cf0116 0x47c4e982351632 0x260a00dc03b0036)) (q (w 0xe6c01781fb003e 0x5b45bd8433006a 0x2bd45768c610206 0x77c1b3819719f6) (w 0xec00d81850006 0x7e09982288037 0xbe4158c0b0f91 0x134c2d385a5076d))))))) (q (q (q (q (q (q (w 0x2b642b7827f09ae 0x1f4413a81e715de 0xd63e587430f9e 0x1fc045c5a702e5) (w 0xd42b7827f0efa 0x1f4413a81e70da6 0x302c01787cb0f9e 0x85404e402f823a)) (q (w 0x784018822d109a 0xbe01d801b005e 0x134c3428a2716e9 0x110c3c685a709ae) (w 0x1e5c367877d12fe 0x1cec3cc879f0f4a 0xec00d811d005e 0x1fcc037402f823e))) (q (q (w 0x60403e80358866 0x2bbc03f83cf029e 0x1f3c3e882750da6 0x10742db87cb0e86) (w 0x2761398b5080ff 0x2ed400c82cb059a 0x2094299836d05de 0x17fc03f87531046)) (q (w 0x15143164019823a 0x115c32941138a8e 0xffc4aa840308b2 0x27d42e6411787c2) (w 0x3dc1668143120e 0x1f40c0817f0446 0xbd408981170862 0xdb455d835705de)))) (q (q (q (w 0x130c51e83cf06d6 0x17fc081897f0a1a 0xec08e807f0032 0x6600d802f0bfe) (w 0xdac1ab89c30461 0x14342218c4d147a 0x1b3c3c6836d12fe 0x1e643ce8797166e)) (q (w 0xec08e80190e76 0x47c00d802f0bfe 0x6600d811d15ea 0x1141b882870c85) (w 0x1f243a181e70292 0x1f5c3c687c50f96 0x5242b789c2805f 0x208c41286a30a66))) (q (q (w 0x1ffc4158753103e 0x117c109407f8f2e 0x1d2402283710207 0x1dac406884d045a) (w 0x46a08bc07f1816 0x52462382390cce 0x1e4c5d9823b06e2 0x45c3cc879f0f4a)) (q (w 0x6401d802f00fe 0x4d4359402f823e 0x14cc21c821f135a 0x32cc4cf80450746) (w 0x1ffc3a98823104a 0x1441c285fb0f2e 0x19c42fb8c9280ff 0x23c27380cb117a))))) (q (q (q (q (w 0x1fc1b682ef176a 0x17fc2db87970f92 0x31a03fc0cf023e 0x1f441b880450206) (w 0x19c2063c7c504ea 0x144329808f08fe 0x130c400811f0bfe 0x4fc04a86428197)) (q (w 0xe144cf8779009a 0xf3c20282f70196 0x201c299897f06da 0x31c402874b1002) (w 0x16ba065c11f00fe 0x115c1ab862d0e92 0x1adc342836b0bd2 0xdf409f87650c86))) (q (q (w 0x11428681130872 0x32c1ee8371086e 0x1fc08f85b7018e 0x165c51e808a818f) (w 0xfa41b8850d189a 0x1e4c3c6823b06da 0x1e643ce879f166e 0xbc08f807f018e)) (q (w 0x6e00c801b0076 0x318407d88e1023d 0x77c1b38cad0baa 0x6601d80190036) (w 0x6e11280af0061 0x1b4017c39b035d 0x213404d843316f6 0x49409681e1108e)))) (q (q (q (w 0xec112801b015e 0x252404c401b8032 0x12fc2bf84c080db 0xc340b2407f8216) (w 0xe6c03f843b0ffa 0x91429981a5130a 0x2bdc0a380050132 0x34cc036809910aa)) (q (w 0x183c5c940058132 0x77c18e8cad18c2 0x592002c099000a 0x1d2c3fe806d8996) (w 0xc0c22b874880ff 0x6ec32186350d0a 0xf7421b83710872 0x2c94594807f07d2))) (q (q (w 0x4140af407f8bf6 0x1fc045c0cf0662 0x5e057811d002e 0x1fe05580ef037d) (w 0x213406182150199 0x26e423882b101a 0x26c08e8af5002d 0x6c00c803b000a)) (q (w 0xbc1314005823e 0x5b41f08215086a 0x14cc47c895d186e 0x31aa00bc823104a) (w 0x115c2ab86850ad6 0xe6c0cf8955039e 0x10c4219831107c2 0x9942208447039a)))))) (q (q (q (q (q (w 0x20c43e8887902da 0x5c0f2875d1082 0x39c04e401b8132 0xc440cf82e7039e) (w 0x5b413281cd02be 0x17a4011402f83ca 0xf9c22386d301fa 0x30dc49589dd07de)) (q (w 0x14cc286895d089a 0x8c22686de8047 0xbe20e84a1005e 0x21fc07a8add082d) (w 0x7345bd815f025a 0x38c0f2816d04ca 0xd0c09980f48137 0x9ec27c809d842a))) (q (q (w 0x11642868c371256 0x17ec04d80230916 0x26400b841d005e 0x1cc1b640238036) (w 0x16844958a3d06ae 0x8c3ac87cf0a1a 0x2642ff80170036 0xc04d8af4802f)) (q (w 0x115c2e182068037 0xf841cd84f70aa6 0x1bc21884330aca 0x362011c8310b6e) (w 0x3045af402f83ca 0x1afc10180e7005e 0x8c03e809f0302 0x282011c0e30a5e)))) (q (q (q (w 0x33c3088311119e 0x26e04f81e504c6 0x9842928311033d 0x8a060c1e50202) (w 0x5c420882519ca 0xec00c80050036 0x39c01788c28047 0x38c04f807d0302)) (q (w 0x31e29980348187 0xbc0f6809b0d21 0x5c07180c3018e 0x39c12f82ec8137) (w 0x80c061c07d0302 0x5c07180c7013e 0x33b40bd874e8197 0x1ba4066cc550ef2))) (q (q (w 0x14344bf844308b2 0x1d6441186e3102a 0x47420e85fb0196 0x6c011809b002e) (w 0x5e01d8019000a 0x6e08080a903d9 0x11c11484470125 0x8e58c843b0942)) (q (w 0x9ec684809d18a9 0x1ff42fa8c45008e 0x2640118b190876 0x8e00c80170076) (w 0x1ffc21e811d0db9 0x30c16f8006808f 0x6c014832102d6 0x1c8c01784bf1196))))) (q (q (q (q (w 0x25fc099813b0986 0x22c04783c30452 0x474372401b808e 0x14cc12082128053) (w 0x130c18d402f87d2 0xa41f4897f12aa 0x23c023801b087a 0x132439489ac8037)) (q (w 0x10dc1d1804f098a 0x208c412880f0a66 0xa62fd87ff0ea6 0x172c26185e11319) (w 0x64422c897f0dfe 0x201440387fd0a66 0x66c11e8122808f 0xdc4420881711c2))) (q (q (w 0xbc1ce8814809f 0x10dc02783e90376 0xa402383dd06e2 0x16dc2ff801b0bf6) (w 0x64002803b0046 0xfa438a4005802e 0x175463083a308b2 0x140ef831d195a)) (q (w 0x1608f803b002e 0xfc163846b0931 0x300406b82ef0686 0x25ec1b6836b0a4a) (w 0x5e0968101020a 0x663cf826d0f41 0x1cba00dc99700a1 0x1c72011cc9f13ba)))) (q (q (q (w 0x1f443e287c90c3e 0x9a4132815e8053 0x21c03d8690805f 0x116407d84ae808f) (w 0x1441c386651176 0x10cc1308562809f 0x1344104804f0736 0x22e08f80050076)) (q (w 0x1344002812f03d9 0x24e06e8af2811f 0x1fe43e4408b8116 0x28aa04cc7d10f8a) (w 0x3543808d3119ba 0xc7467d8c5f1726 0x47c047808b030a 0x4f402d86108117))) (q (q (w 0x23c0c482e8811f 0xed42c8820f06d6 0x3d40c6811f0686 0x1b1204dc0050116) (w 0x132c64b409d824e 0x2a601f801104ca 0x13a061c13b0f91 0xe41c783590736)) (q (w 0x6cc150809f03d2 0x2a426880050412 0x824028803b076a 0x26c00283990062) (w 0x22e04984d10116 0x13442c881cf0d29 0x77c04d827b000a 0x272049c08b06ce)))))))) (q (q (q (q (q (q (w 0xa8413480c50192 0x24c0e1820b041a 0x47c04d808b030a 0x2afc13084328117) (w 0x199405840938772 0xff40288b2d16a6 0xf841ff8413081e 0x4ac049825d0862)) (q (w 0x414292812d0076 0x134405381ed0202 0x1e4a049c0050116 0x1a8c383409b86a2) (w 0x2741b98796813b 0x114461c409d8e0e 0x1f141f480e912aa 0x7b2053c7d10f92))) (q (q (w 0x1400bc391002e 0x149406d80a709a2 0xe440f68101020a 0x1404584d10076) (w 0x30c01440a78126 0x29c00b80a98e3a 0x1404584d10076 0x259438c40178126)) (q (w 0x29e3cf87930f2e 0x1f443e4839d0f89 0x2c417c8acc8163 0x159409880510136) (w 0x16d400b805106fe 0x22c002803b00ae 0x5e09b809309a2 0x5a02bc39d0ba9)))) (q (q (q (w 0x27200bc08b00ca 0x24e1a183d70686 0x23c07d8d1904c5 0x321c3e4409d833a) (w 0x24a061c03b0e3a 0x24e00b80f50076 0x266a064c66b0009 0x2cac08e8b0f1816)) (q (w 0x22c26880c9023a 0x1cec03680508193 0x1a54036c7970f32 0xecc01f82dd039e) (w 0x32e018805104f6 0x30e3c680fb0185 0x26c07d82f905a9 0x14406581310162))) (q (q (w 0x24c13d803b0192 0x22c03280170116 0x22e0758017823e 0x3ec11786bb0e31) (w 0x1e92049c05102fa 0x1b6028899700da 0xe64104801b02b9 0x4cc07780ab09a2)) (q (w 0x168428a89428037 0x265c3d0879f0f2e 0x824028801b05d2 0x5c09980050062) (w 0x6e01d84d10116 0x1407780ab0365 0xba40cc80288063 0xe1402883910062))))) (q (q (q (q (w 0x134400b8133000a 0xcba00dc01b0076 0x6f411940a5814a 0x4cc043807b037e) (w 0x1b2064c0050732 0x5c09980c90cd6 0x1b626880050116 0x2941c88a9300a1)) (q (w 0x4cc043807b023a 0x1344002801b002e 0x187c39a407b80da 0x302c426882b101a) (w 0x98a014c0a70052 0x2ac05281f1015a 0x1ec08e802901de 0x4cc002801b00da))) (q (q (w 0xba200dc08b002e 0x4bc01840298316 0x6c2688029000a 0x194435f4017802e) (w 0x3bc05581410326 0x19400b40298266 0xe0200bc11f0036 0x1400b818d1a72)) (q (w 0x47457a836c8037 0x25d40af839f05de 0x6c015810109a2 0xe5a015c005002e) (w 0x72403e811d0a7e 0x5c00d802b06ca 0xe1a00bc11f000a 0x11d200dc61b0986)))) (q (q (q (w 0xfc16380d30bee 0x45438981e88057 0xac16381110bee 0xffa015c0db007e) (w 0x34c218848d04ce 0x36c015854f0222 0xae095803b007e 0x8c09d89dd1049)) (q (w 0xe1c26186170bc2 0x2cb40288093193e 0xdb406140238076 0xac028802305de) (w 0x14940f6803f025a 0xe6c51b81010716 0x231c268825b0ac6 0x8e002825d002e))) (q (q (w 0x5ec16a82f507a1 0x1d242e486d90372 0x90c1be850d0eca 0x16740b185a7008a) (w 0x2124404882707d2 0x274c6838761106a 0xe6c011803b042a 0x96c2af85630aca)) (q (w 0x13441c58525054a 0x8e0808005002e 0x11644128a85104d 0xe6c04d80fb095e) (w 0x158c01d80510aca 0x7c41e483910abe 0x202015c4d1000a 0x16c1b78c030bee)))))) (q (q (q (q (w 0x317c67d8af501b6 0xfc00280170eea 0x65c04c4031830a 0x8c38080310076) (w 0x149410a802b03da 0x1400b84d10716 0x432011c0eb0202 0x1caa015c7dd0e1e)) (q (w 0x33845e98c9307b2 0x55c1a1809d048e 0x6340158051076a 0x116002803b0046) (w 0x3d42ef82b30535 0x98c0c683b5013a 0x287c24f4065813e 0x130c0b7406d8582))) (q (q (w 0x1b407a82b7093e 0x17dc0288523165a 0xe4c2fb840917c2 0x27c03282790072) (w 0x11f402281c7037e 0x6341da802b00a2 0xec0118005002e 0x554302896a808b)) (q (w 0x464008813d01ea 0xfec21840658772 0x994124817115b6 0x14426883b5013a) (w 0x4404e80f5018a 0x19402884d1076a 0xec0118005002e 0x287a005c0450016)))) (q (q (q (w 0x143758065965a 0xdb4177801a80db 0x98c219839b0ab6 0x2f8427481288037) (w 0x158c10e8181022a 0x31400d807d04be 0x68407a81550186 0x1dd412382490496)) (q (w 0x44036805104ca 0x148c01184d1076a 0x9940208005002e 0x13441da87750022) (w 0xec00280170016 0x19430b400b808a 0x16c15d82c30037 0x114005803f01ea))) (w 0x2e01d8023002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,15436628014),(3,833264898251276334),(5,4868290870692282608961511408123936),(6,98967590600843),(8,98967590600851),(10,6936696433977102327948),(11,16644587566),(12,8855473083358156079146),(13,9187577546875551842336),(14,9187564043225039028391),(15,118207902605344),(17,8855310953775329337390),(18,69823399115024125177364512),(19,74962256289156282127835178),(20,7600765708730977116247),(21,39881525669780711870175322051213049971),(22,1040432129304059950),(23,100617327616046),(24,559611466826308878118315999265),(25,113811735502881),(26,1085481319180066914),(27,9150666050926558470250),(28,8523350638984000815243),(29,219),(30,34156139360236095259557920),(31,12148170899),(33,1085481319180066854),(35,1035948321221427302),(38,58830448975883),(39,9150566962938663297094),(40,14362787926),(41,9187564043223360757807),(42,6678442016945235763340),(43,8043298388924223316001),(44,2454456319082185917624028070363158),(45,12685058205),(46,385059),(47,297139765530958013924033110050),(48,2332729671694228797331117286055951),(49,1466523),(51,113813211979915),(53,136901480046764),(55,132506722099342),(57,297139765567851497672801615906),(58,50029926727699),(63,873797844049551494),(71,103915124482205),(73,38385880473476391400928587658125639706),(74,517972787932028935),(75,14698127515),(77,8043708257723879186486),(80,616566985277769950991608094835),(81,19109721492803252272932525194952695818),(83,981897980679520310),(84,119860593131584),(85,10537361547),(86,9596829722),(87,126456119214201),(88,981897976182661184),(96,1121496924005982254),(99,8892262966723913539687),(102,1282438506385769146627639449514294293418999831),(103,16174653486),(104,36271944034540773183864864),(113,136903090692231),(114,1121528813870317614),(116,83568991264832),(119,10537361555),(122,103366039781530),(127,1342130966025822218),(131,3689704634849754890272),(132,69823804997472681343860919),(135,810742502336348206),(142,16174424110),(143,114),(144,131951865233440),(145,8275507875632446766181751873355808),(146,9150621008333282427014),(156,1548467),(158,12684992669),(160,86322065752154),(162,101167351931027),(165,5839151168),(166,990891434562527379),(167,163354147403327258090180191510964866310154),(168,1080990362124550243),(169,118210788769938),(170,6936795525814429106327),(171,6936795525814429106322),(172,8043591158639566749851),(173,127558852559014),(174,819735405792378934),(176,41209759567496809263121624232876507190),(179,1338197175528056898270826566541764325722603554),(182,113809185431598),(183,8043298378478862467094),(188,1080990362124238912),(195,10470228001),(198,227),(201,927827845304074318),(202,136905372786857),(207,136901547188390),(214,873790146729820294),(216,873796743799586950),(218,481941788668846125),(219,13282196227155414196269),(220,14905419600110310195234),(223,873797843311214726),(224,117661637206151),(226,932325396812185633),(229,1049439330035351702),(233,5030577358323123591058196586299424),(234,2454419169696487913173230742003718),(235,16322417255883433553510406),(239,704545),(241,925797),(242,136901479964718),(247,127005875298350),(248,127004801294382),(250,8523413684433464639535),(251,1035920284480225327),(255,1342132619454013450),(258,7637470010506519724054),(264,9187523502031762809013),(267,1117025214175764622),(269,1837530777085747287),(273,1035927977571049491),(275,9150620988537509134390),(276,118203607154714),(278,1117019159479083107),(287,4243260102541874782287),(294,544998784414572631),(295,1035941725024346159),(300,3154403342),(305,93469629595694),(306,11611021358),(314,126451555524672),(326,23576710133417695477161994),(337,8486321992267473616943),(346,19109721492803252272932525194952785930),(351,2332742053813524032056022133964806),(365,9187564043226314006574),(366,62569069307995462026018862),(369,156547669277128711529552366175335949271066),(370,102158474949975365736874002),(377,8486484176829505863706),(382,19109822904840388723010964683852349462),(383,463901001343262743),(393,113808983547975),(396,9187564043224837619865),(398,868385),(403,1121528813870022824),(404,698121170335785047),(407,7157994304219489812526),(429,7637591614294267093030),(432,9187564044321865908271),(435,12214255649),(442,1044962122311065646),(443,7600932336969656090639),(449,126455045472303),(452,9187564043226314096687),(458,9187564043223227007144),(462,517972787127312463),(466,8523413693780991590447),(469,12027664488512367419398),(470,12027736546106405347334),(474,127008760995886),(480,8523413693231168536710),(493,20106601897586841973482080276253327366),(520,66528171851864),(523,136904768463029),(524,109407246106646),(527,544998783407841367),(535,1121515618656944322),(560,12470404365078758055954),(566,113262784274447),(589,465519862336850895076083253388),(594,7718191139),(600,8043748803868984664179),(602,517944196267687955),(616,1859699),(623,1472695771055865862),(634,4243192539749491818523),(647,8043708243432174190624),(670,75264487744095128156168307),(686,12027736552154121953286),(694,544999333499256905),(698,13282160193960348811304),(700,108807751488354105707266086),(725,1035891140911956006),(735,2028471242300489109506482273075206),(746,14630469665),(747,1117005965138223182),(755,134704335847539),(759,1035891693687668786),(765,119861129666661),(770,950359589014364275),(793,14564114486),(797,1787947744971800582),(798,14315123789751604543522),(801,1841990940500246534),(807,14499591230488700059682),(816,3186987),(818,1117012560395837527),(819,3350827),(828,819698567253188640),(832,3318087),(834,1837523629186318408),(842,47832447205414),(844,3187027),(848,6751801090794145898510),(852,75264524642109967228846195),(858,66526628208672),(863,80273610948714),(869,292764214966353943),(874,9150666024533581373472),(876,16107815056),(883,1080943082922696719),(884,284757040001736913736708653078),(885,127008090284239),(896,16107044897),(904,8486326530504804843567),(905,61964384938171274156474513),(912,16107921520),(923,1040449725315375251),(930,80273610948672),(931,264949393471234821048244518918),(935,15089828484155839725578),(946,1824007879146037254),(949,136354072559709),(953,255045873156951779398740230154),(956,1837523629521952844),(957,2028392004767729687886248888385542),(961,10133700622),(963,1823983689890152463),(990,3689641574558494621710),(1004,30226576909058350736801826),(1010,247604632505755320172889169930),(1013,119860660633798),(1018,247603725516224686323537100806),(1081,14831779872),(1089,56628540203050),(1092,113813010628679),(1093,13892698183),(1094,463901001343385614),(1105,66528037666857),(1117,1117010367546597430),(1123,127008023109774),(1131,4362338333),(1133,85769021038653),(1150,8486484158686758821927),(1158,1121528813870399686),(1160,66528171671602),(1164,66528171753532),(1165,463924642386993199),(1183,544998784414605403),(1193,66528171720760),(1198,62129588420682),(1215,6107627552),(1227,47832447057946),(1231,47832447057934),(1245,136905372827879),(1246,43432856993809),(1249,15089887047995372142626),(1250,13892698187),(1260,1044962122311327951),(1262,63779258589276),(1263,4280162597887810429010),(1270,7969961796231957798986),(1295,14563377184),(1321,8855473083357954695207),(1329,12415672352),(1331,63227757641747),(1354,113812741644303),(1362,118211392708743),(1363,11207565326),(1381,127008760782983),(1385,1121528813870399654),(1388,517973337956999210),(1396,43433863675926),(1397,56628540203022),(1398,16106774592),(1399,119852673531936),(1400,48384350765111),(1401,16107814976),(1402,1179681),(1405,113253993013263),(1409,1080977170065604742),(1417,127008760971335),(1420,131956026753114),(1427,108809485518330779562426408),(1430,14631010397),(1435,1035927977571672118),(1448,517972787932479526),(1460,927841582420713487),(1467,43433863675930),(1481,16643981345),(1483,1117024661197946937),(1497,1116992770998689846),(1505,2069053384809512871379047926808610),(1523,136905372786861),(1526,1035926881885814886),(1528,9150620988537844391975),(1533,47832514355238),(1541,66524816007200),(1543,25840670949393),(1550,66528171802674),(1556,1080977167783157775),(1558,127007485730951),(1562,1121530463808970936),(1563,517976086736068650),(1574,56631425966121),(1583,1277985),(1584,13825064993),(1590,1117012562409095200),(1592,35737819226144),(1594,927827290380312637),(1596,1035927976699158551),(1616,107212048482320),(1622,15435874337),(1623,6752183906659083747342),(1627,80273610948641),(1644,131955220652110),(1649,36574249303445074409349167),(1654,58829979664395),(1657,4243233079294842822703),(1661,1245217),(1671,113259361722406),(1676,9596829718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4f4006836b0e89 0x5c2006c1570686 0x130c03c804190e6 0x4f400b84bb085e) (w 0x19634a809a808b 0x1b602883c1039e 0x9ec30280c5008a 0x4409e80f502aa)) (q (w 0x1426883b5001a 0x36005803b0046 0x12ea008c24706c5 0x3d40aa8605143e) (w 0x8c0068b2d0022 0x4407a40458076 0x192006c023001a 0x73c006801184f6))) (q (q (w 0x134402280510782 0x36005803b000a 0x6c421780710081 0x5c30b84c301ea) (w 0xadc15c82b300da 0x16c07a827b007e 0x340c6803b000a 0x14201fc00b0046)) (q (w 0xdac0544041933e 0xacc00d40458686 0xfc02280f50572 0x5c01d800b001a) (w 0x3ec68c400b8046 0xac0ae832f00a2 0x134400280ef0156 0xaa006c00b0076)))) (q (q (q (w 0x18c049401b8e6e 0x134401d800d0036 0x360058133000a 0xddc1f48b13084d) (w 0x5040c981ad0d7e 0x6e00280ef0156 0x26f42d086c900e5 0xdb463a88db05e2)) (q (w 0x99409080a906d6 0x6c0ac80a7046e 0x17fc2a884d1076a 0xec0068133000a) (w 0x2c6200dc0170016 0x265c02881330452 0x6c03f8133014e 0x2e005800d0076))) (q (q (w 0x7c4131818d1595 0x9940b6810e801b 0x4407a401b95ea 0x77c0e7808f0023) (w 0xec00d83c118be 0x2c00184d1076a 0xae0028023001a 0xac00d802918bd)) (q (w 0x8c006800b03be 0x1a402a401b800a 0x317c65b8cfb15ea 0x42014c1850062) (w 0x73c01d81df00b6 0x134400180290782 0x2c00d8c5f000a 0x460028023001a))))) (q (q (q (q (w 0x6c008807f18bd 0x14011800d0016 0x654193400b823e 0xacc61a400d800a) (w 0x2bd428740118572 0x4407a807f003a 0x105c072811d0986 0x56c16d81f1001a)) (q (w 0x47c2bd84d10076 0x2e00280170016 0x4e412481a30935 0xb417681cb005e) (w 0x47c2688375062e 0x5c0f7819f0622 0x602006c00b000a 0xc5c00680e719f6))) (q (q (w 0x67c188800700fa 0x2c002801703de 0xbc16e86d8801b 0x604073802d05da) (w 0x1f418b800d030e 0x67c18880070182 0x2c00281ef002e 0xc5c67d80ac801b)) (q (w 0xc44003800d0266 0x2c0f78017033e 0x33c1ca4007800a 0x7940cf8311000e) (w 0x1400b800b03de 0x1e36a87d2800b 0x2e5298b9717f5 0x360c2816918bd)))) (q (q (q (w 0x23f463c817700b1 0x94c12a888317e2 0xc2fd836703be 0x30dc3e74011800a) (w 0x9c00c80071816 0xec0084017806e 0x5fa008c215002e 0x1f4200dc18105fe)) (q (w 0x1f3c3eb878d19c6 0x8e10085ba803b 0x1d1a013c01d0009 0xdc00b85a10046) (w 0x1ef40ab808d0166 0x1741a182ad03c6 0x14013836b06da 0x2a008c0070022))) (q (q (w 0x77c1b38197003a 0x3fa005c0050022 0x1a7c17240118cc2 0x1d1c321823f04fe) (w 0x88c07b80fb051a 0x15a42b5822105fa 0x9d40ec8c3716a2 0x1d0c3e587d10546)) (q (w 0x17c420401d8f9e 0x8540598156804f 0x9c0ec88830ef6 0x1ef41a182f1011a) (w 0xdb402e8c7103c6 0x2da2014c01d06d6 0x9445a8807d0626 0x643cf87bd12ba)))))) (q (q (q (q (q (w 0x1e74015c78d166e 0x17fc014873b0f32 0x9fc17882d28053 0x6d40b3836c805b) (w 0xb4017c1511092 0x1e844218a530fa6 0x140148761106a 0xafa005c00b0bfe)) (q (w 0x2d442b582d90752 0x1f4415181d9186e 0x3ec0cb87cf0f96 0xa61b381df000a) (w 0x1b8a005c00b0e02 0x302c57d403184e2 0x1a643b28460807f 0xf4c2ba86ad0d62))) (q (q (w 0x254c30485cf0902 0x178c0e882cf05a2 0xa32022c25701ee 0x15613a85ab0ada) (w 0xbe40ea85430c11 0x178c0ec822300aa 0x6c0448091011a 0xbe444585aa80ab)) (q (w 0xb4c0d4805480b3 0x1f401f805905ae 0x203202ac1d90036 0xe6c03e80910866) (w 0x154116891b15d6 0x211c60587ce80ab 0x1fd202cc00500aa 0x167404a85a70096)))) (q (q (q (w 0x16fa025c88d15b2 0xaa448c862f081a 0x2d4202dc0bf03ae 0x13402d81db0042) (w 0x15b42e6818102fe 0x1f410b8b688043 0x1e945d9879f0042 0x1e643ce8227166e)) (q (w 0x2c00280590e76 0xeac1008bfa8043 0x246c2aa8579079a 0x20c018405b83b2) (w 0x1f40ec80428063 0x1d1c0254043800a 0xb6405d82a7189a 0xf340a7817d05ae))) (q (q (w 0x1d2c2998cf316a2 0x22402188071002 0x76400d808d0122 0x6e00285ff0b6e) (w 0x1594177836d0545 0x12ec2f386130c2e 0x3b4028870909ce 0x140c0899f01ce)) (q (w 0x9bc5f6404b8036 0x12c04180310dc6 0x2c01080050036 0x1cec3de878c8043) (w 0x31c5b440318f32 0x1e7c018804b80fa 0x2c00280210f3a 0x2440218c608043))))) (q (q (q (q (w 0x32b4002836715d6 0x18f2005c0210016 0xf3414640118022 0x41c14682fc8043) (w 0x8840d3801d0ad6 0x2d4467983cd0a86 0x5c003803183b2 0x2240084007806e)) (q (w 0x2bac0f182390062 0xdb402e82f504a6 0x460ec801d06d6 0x1d8441a802f0fa5) (w 0x76400385ff0022 0xbe40134007854a 0x210c3e7836b06da 0x1e82003c0070eb2))) (q (q (w 0x1cec3cc879d0056 0x1e0058005000e 0x12d200bc0a100a1 0x7443f2402781e2) (w 0x95c0c082190442 0x299c00b402b84aa 0x6e406f87870e26 0x1cb41a183570e12)) (q (w 0xdac17782f705ea 0xe6c3e7836d11ae 0x20c40286e30866 0x14015807d0122) (w 0x1644168759054a 0x5e42080070016 0x3fc11c836b0fa1 0x1a34359805b0a66)))) (q (q (q (w 0x24431d86430cc6 0x7642db8027011a 0x2bac02481a70bfe 0x16400280171106) (w 0x31c3e84017800e 0x1dca015c07d15f6 0x60411082190446 0x1e7a017c25504ae)) (q (w 0x1e64152802f0096 0x1c00b879f0f3a 0xc72003c00b000a 0x23401582f50e8e) (w 0x220c5758bfb004e 0x17ec0ef8cad03b2 0xa9401d8003000a 0xe00383670016))) (q (q (w 0xc3808029000d 0xb3c3bd4007800e 0xbca005cc7105e2 0x842aa4017808e) (w 0x7643b081511236 0x1b8c55280168043 0x146078b77100a 0x6c02a40178266)) (q (w 0x4cc4cb8051002e 0x4200dc007000a 0x6c010801d005a 0x224028801703b2) (w 0x2ddc0be817f132e 0x4600280070266 0x644ae825106b5 0x1e7c3ce8b370f42))))))) (q (q (q (q (q (q (w 0x1e4c03e803500fa 0x2cdc3ce8b7702fe 0x1400381330022 0xdb4005836a8023) (w 0x14446388010f8a 0x1f40be899701e2 0x2e02e8091011a 0x5e35881b70371)) (q (w 0x66048803f1019 0x95a00dc3a50009 0x1574578401d8d96 0x1a043c3845d14ce) (w 0xbc402e81e3002e 0x2341b6836b05ea 0x2bb2010cc0b002f 0x9e0028181003a))) (q (q (w 0x9c40087bd0f89 0x2bea013c00504b2 0x30a43a58cd9007a 0x442a880270122) (w 0x1143eb4027800a 0x602014c0f104b2 0x27b200ec005003a 0x74014402d8986)) (q (w 0x5fc1c485b70aa2 0x13444cf8181000a 0x4401383890032 0x10200cc00509a2) (w 0xb5a00ec4d10036 0x166c12882fd0046 0x1f443e583e10b42 0x10742ff80170862)))) (q (q (q (w 0xbf200bc00500fa 0x1684451859b04a2 0x27143e887d70f96 0x1f420e80170042) (w 0x116420c4017800a 0x1c84616882703ea 0x1440bd80170dce 0x74268801b0016)) (q (w 0x4400c8551000a 0xeb425284de8017 0x19941e584a300ea 0x1074028816f009e) (w 0x234044805101f6 0xe242a881810076 0xe9402880fb0016 0x14008801909a2))) (q (q (w 0x1e4c33c878c8017 0x33200bc00b000a 0x143422c86e90882 0x154401d879712fe) (w 0x1e8420e87990e76 0x1e7c31986eb00a2 0x660058011002e 0x14445d81610d69)) (q (w 0x16dc0298bb30f4a 0x18cc00b86eb0032 0x1400885510016 0xc540f5819e8017) (w 0x2443508ae88023 0x201a00ccaf3002f 0x643a587c501a2 0x17fc002800b0aa2))))) (q (q (q (q (w 0x27742f486848033 0x111c62687d91386 0xdb41b585330882 0x2014400874b100e) (w 0x2c00c8af3002e 0xc143ec4019800a 0xdb41b5844713ba 0x1d2c40685d7100e)) (q (w 0x6457980171002 0x1f4a00cc0050016 0x20d43b08c290f7a 0x32ba00cc0050032) (w 0x9bc687401b8f06 0x1aa40e78211072a 0x15ec5698011121a 0x1400c800b09a2))) (q (q (w 0x48c07482e4803b 0x190c18b827b0d36 0x76c0cf82ed0002 0x2d40268257039e) (w 0x2ba45bb843701ce 0x1f2c3e887cf04ea 0x63e28afb0e86 0x193c0cf86af164d)) (q (w 0xd5c1a982ef189a 0x14cc2ff836b06da 0x2014400874b100e 0x742db8001002e) (w 0x600c800b000a 0x2bbc1f4850d0059 0x2ba4073803b0f92 0xec05840198fa2)))) (q (q (q (w 0x2c00b80190f8e 0x2ec4884017800a 0x60404681d5017a 0x2e42e7401982fa) (w 0x2340ea401d816e 0x1400c801d0f7a 0x178c3e2874b1002 0x600b8001101a)) (q (w 0x20d200bc0a3104d 0x862a185450b76 0x50c3a7821b15dd 0x1f2c3a1803b0f92) (w 0x39c01287c702fe 0xb8a011c0e30302 0xec0a587c900c2 0x15443e58743083a))) (q (q (w 0x9603e88c70f8e 0x1f22011c7d10046 0x1c4401d827b09ea 0x9e0c0817f01ce) (w 0x1f412888890b55 0x9d41f08c37004e 0x1f4c01181790f9e 0x8e3e880e3000a)) (q (w 0x145698025154d 0x8dc2f58772804b 0x95c13d806b0bde 0x39c05a81430e22) (w 0x1f3c3e5818102fe 0x1f2401287cf0056 0x143e880230076 0x2c00084d101c6)))))) (q (q (q (q (q (w 0x9600d80048047 0x7fc29786670ef1 0x1cc5e185a90c56 0xab402f8357102e) (w 0x842ff836d06d6 0x5c40c4027800a 0x224463803b004e 0x174010802500fa)) (q (w 0x154420e82c9000a 0x6c03e806e802f 0x400280170af6 0x14f200bc0230016) (w 0xbbc0cf81f70386 0x6e071800506da 0x1bc1b08a63033d 0x5c00d802500fa))) (q (q (w 0x407180050046 0x740ea40178016 0x23440e85e30032 0x3e40ea87bc8037) (w 0x104200cc01901e6 0x159463686eb0986 0x1bac08489d90986 0xec0e9401d89a2)) (q (w 0x154420e87cb0f8e 0x5ec3de4021803a 0x33b43b486e9056a 0x213440e882b08b2) (w 0x8e2fd8551000a 0x6600c801b0f79 0x6e0d481ab1839 0x8c00d85fb0031)))) (q (q (q (w 0x1400e80210076 0x400b800b083a 0x20ac00f81248033 0x6401d84b1015e) (w 0x6e0058001002e 0x1dac41583290249 0xec0e080af103a 0x400580190036)) (q (w 0x15c6304001802e 0xec00081df063a 0x5e18b819e8017 0x660c18a9509f9) (w 0xe6c2688c2d03e9 0x2c1b380fb095e 0x142ea845915ea 0x6e01d800103be))) (q (q (w 0x1a405580e10019 0x23c0e28cb70072 0x4418b8017028a 0x2bd4005801b0066) (w 0x360008cfb18be 0x2e4c380893f0639 0xec00085d5001a 0x12bc1cd8018801b)) (q (w 0xd9c00380fb0266 0x175422c800d0016 0x1e00081df0076 0x1c0198383002d) (w 0x33ec006800b000a 0x9345c940078002 0x346568701000e 0x6fa003c00103be))))) (q (q (q (q (w 0xe540338415029a 0x9c44dd8be70632 0x3e41ed400d985a 0x462578a670952) (w 0x23c0e280770029 0xe6c2b184330fd6 0x277c28885130022 0x14c40d5854119da)) (q (w 0x33ec62f8185083e 0x178c0ef8459185a 0xec2ea8271063a 0x2bd40c2800d1726) (w 0x33ec62f80070016 0x8142ea400d8002 0xc07d8133012e 0x317c00581df06ce))) (q (q (w 0xe0038001001a 0x46138824f002d 0xcc00880af1725 0x1467d800d0006) (w 0x40038af50016 0xe0048001823e 0x2002c3790001 0x4c0004007801e)) (q (w 0x2e1bd80008013 0xc00380091605 0x3608e8ca0800f 0x77c0c080e702a5) (w 0x400280090fbe 0x1f6c042800c8013 0xe0018001000e 0x1e000846d0011)))) (q (q (w 0x1f6c006c39d023d 0xec3f180010fde 0x22003c001000e 0x1f8a001c0070006) (w 0x1fbc001803b001a 0x2c21580010fb6 0xa 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h15 h31 h40 h48 h55 h59 h61 h62 h79 h88 h95 h96 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4106,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R Z1904 u117 117),Z3085⟩,⟨(R u15 Z305 15),Z1242,(R u34 Z2119 34),Z3637⟩,⟨Z542,Z1407,(R u125 Z2319 125),Z3929⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u34 Z1720 34),Z2681,Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u40 Z1962 40),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z345,Z1285,Z2170,Z3725⟩,⟨Z604,(R Z1446 u96 96),(R (R Z2376 u112 112) u126 126),Z3948⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1754,(R u62 Z2755 62),Z4046⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4153 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R u48 (R u40 Z2025 40) 48),Z3325⟩,⟨(R u65 Z434 65),(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3866⟩,⟨(R u15 Z632 15),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3986⟩,⟨(R u82 Z906 82),Z1794,Z2912,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1167,Z2086,Z3517⟩,⟨Z498,Z1381,Z2253,Z3911⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z4009⟩,⟨Z940,Z1852,Z2965,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4110,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z314 15),Z1254,(R u34 Z2134 34),Z3644⟩,⟨Z554,Z1415,(R u48 Z2330 48),Z3934⟩,⟨(R u15 Z780 15),(R u98 Z1731 98),Z2692,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z1997,(R u62 Z3195 62)⟩,⟨(R u40 Z362 40),(R u18 Z1293 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3773⟩,⟨Z613,Z1455,(R u48 Z2448 48),Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,(R u62 Z2767 62),Z4051⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4158 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 (R u82 Z1114 82) 88),(R u48 (R u40 Z2029 40) 48),Z3385⟩,⟨(R u65 Z446 65),Z1341,(R u48 Z2228 48),Z3898⟩,⟨Z643,Z1503,(R u98 (R u82 Z2577 82) 98),Z3992⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1800 34) 40),Z2932,(R Z4069 u96 96)⟩⟩,⟨⟨Z275,(R u88 Z1214 88),Z2093,Z3553⟩,⟨(R u15 Z513 15),(R Z1391 u123 123),Z2265,Z3915⟩,⟨Z718,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2653,Z4013⟩,⟨Z951,Z1866,(R u62 Z2971 62),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z3117⟩,⟨(R u15 Z320 15),Z1262,(R u98 Z2152 98),Z3668⟩,⟨(R Z561 u79 79),Z1424,(R u62 Z2335 62),Z3938⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1737 98),Z2699,Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4143 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u117 117),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z401 u104 104),(R u18 Z1306 18),Z2198,Z3799⟩,⟨Z617,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,Z2795,Z4055⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1141,Z2064,Z3489⟩,⟨(R u65 Z452 65),Z1355,Z2233,Z3902⟩,⟨Z653,(R u62 Z1510 62),Z2594,Z3996⟩,⟨Z922,(R u40 (R u34 Z1811 34) 40),(R (R (R Z2938 u59 59) u61 61) u185 185),(R (R Z4074 u96 96) u117 117)⟩⟩,⟨⟨Z282,(R u88 Z1227 88),Z2106,Z3582⟩,⟨(R u15 Z524 15),Z1395,Z2276,Z3921⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2664,(R Z4019 u96 96)⟩,⟨Z962,Z1874,Z2989,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,(R u98 Z1950 98),(R Z3121 u123 123)⟩,⟨Z332,Z1273,(R u98 Z2160 98),Z3697⟩,⟨Z593,Z1436,(R u62 (R u48 Z2343 48) 62),Z3944⟩,⟨(R u48 Z793 48),(R u98 (R Z1745 u66 66) 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4042⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,(R u18 Z1081 18),(R u48 (R u40 Z2016 40) 48),Z3319⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3823⟩,⟨(R u15 Z621 15),Z1490,Z2513,Z3982⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R u40 Z2871 40),(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2076,Z3498⟩,⟨Z489,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2241 48),Z3906⟩,⟨(R Z666 u79 79),(R u62 Z1516 62),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4005⟩,⟨Z935,(R u98 Z1829 98),Z2948,Z4079⟩⟩,⟨⟨Z293,(R (R u88 Z1234 88) u96 96),Z2114,Z3613⟩,⟨(R u15 Z530 15),Z1401,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3925 u96 96)⟩,⟨(R u15 Z729 15),(R u98 (R u65 Z1689 65) 98),Z2673,Z4023⟩,⟨Z967,Z1887,(R Z3012 u126 126),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z997 82) 88),Z1905,Z3087⟩,⟨(R u15 Z308 15),Z1247,(R u34 Z2122 34),Z3639⟩,⟨Z546,Z1411,(R u125 Z2321 125),Z3930⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1723 34),Z2682,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,(R u40 Z1965 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z347 u79 79),Z1286,Z2172,Z3726⟩,⟨Z606,Z1447,(R (R Z2378 u112 112) u126 126),Z3949⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1763,Z2757,Z4047⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4154,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R u48 (R u40 Z2026 40) 48),Z3327⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),Z2223,Z3868⟩,⟨(R u15 Z633 15),Z1500,(R u34 (R u18 Z2557 18) 34),(R Z3987 u96 96)⟩,⟨(R u82 Z907 82),Z1795,Z2920,(R Z4066 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1181 u95 95) u119 119),Z2088,Z3521⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),Z2257,Z3912⟩,⟨Z702,(R (R Z1552 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z4010⟩,⟨Z941,Z1854,(R u62 Z2966 62),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 (R u82 Z1007 82) 88),(R u40 (R u34 Z1917 34) 40),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z315 15),Z1256,(R u98 Z2145 98),Z3649⟩,⟨Z558,Z1418,(R u48 Z2331 48),(R Z3935 u117 117)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1732 98),Z2693,Z4034⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u62 Z3197 62)⟩,⟨Z380,(R u18 Z1297 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3774⟩,⟨Z614,Z1464,(R u48 (R u40 Z2450 40) 48),Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,(R u62 Z2768 62),Z4052⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4159 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u82 Z1115 82) 88),(R u40 Z2030 40),Z3445⟩,⟨(R u65 Z447 65),Z1343,(R u48 Z2229 48),Z3899⟩,⟨Z650,(R u62 Z1504 62),(R u98 (R u82 Z2583 82) 98),Z3993⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4071 u96 96)⟩⟩,⟨⟨Z276,(R u88 Z1215 88),Z2094,Z3559⟩,⟨(R u15 Z517 15),(R (R Z1392 u95 95) u123 123),Z2269,Z3916⟩,⟨Z719,(R (R (R (R Z1630 u24 24) u31 31) u64 64) u160 160),Z2654,Z4014⟩,⟨Z952,Z1867,(R u62 Z2972 62),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z323,Z1264,(R u98 Z2154 98),Z3670⟩,⟨(R Z563 u79 79),Z1428,(R u62 Z2337 62),Z3941⟩,⟨(R u15 Z785 15),(R u98 Z1739 98),Z2706,Z4038⟩⟩,⟨⟨⟨Z139,(R Z4144 u117 117),Z139,Z139⟩,(R Z1074 u117 117),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z406,(R u82 Z1316 82),Z2200,Z3800⟩,⟨Z618,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R (R Z2801 u117 117) u126 126),Z4057⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4165,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),Z2065,Z3493⟩,⟨Z455,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2235 48),(R Z3903 u96 96)⟩,⟨Z654,(R u62 Z1513 62),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3997⟩,⟨Z924,(R u34 Z1813 34),(R u125 Z2943 125),(R Z4075 u96 96)⟩⟩,⟨⟨Z283,(R (R u88 Z1230 88) u96 96),Z2109,Z3585⟩,⟨(R u15 Z525 15),Z1398,Z2283,Z3922⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2665,Z4020⟩,⟨Z963,Z1875,Z2994,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R Z1955 u104 104),(R (R Z3122 u123 123) u128 128)⟩,⟨Z333,Z1274,(R u98 Z2161 98),Z3703⟩,⟨Z595,Z1440,(R u62 (R u48 Z2345 48) 62),Z3945⟩,⟨(R u48 Z796 48),Z1746,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4043⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R u18 Z1083 18),(R u48 (R u40 Z2019 40) 48),Z3321⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3848⟩,⟨(R u15 Z622 15),(R u125 Z1491 125),(R Z2537 u117 117),Z3983⟩,⟨(R u82 Z901 82),Z1790,(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1156 88),Z2077,Z3500⟩,⟨Z491,Z1369,(R u48 Z2242 48),Z3907⟩,⟨(R Z667 u79 79),Z1521,Z2630,Z4006⟩,⟨Z936,(R u98 Z1839 98),(R u125 Z2957 125),Z4080⟩⟩,⟨⟨(R Z296 u66 66),Z1235,Z2115,Z3632⟩,⟨(R u15 Z531 15),Z1403,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3926⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1692 65) 98),Z2678,Z4024⟩,⟨Z970,Z1893,(R Z3016 u126 126),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u40 (R u34 Z1906 34) 40),Z3091⟩,⟨(R u15 Z309 15),Z1248,(R u34 Z2125 34),Z3641⟩,⟨Z547,Z1412,(R Z2324 u111 111),Z3932⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2690,Z4030⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,Z1971,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R Z348 u79 79),Z1288,Z2174,Z3756⟩,⟨Z607,Z1452,(R (R Z2379 u112 112) u126 126),Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R u62 Z2761 62),Z4048⟩⟩,⟨⟨⟨Z194,Z4155,Z194,Z194⟩,(R u82 Z1109 82),(R u40 Z2027 40),Z3328⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R u48 Z2224 48),Z3895⟩,⟨(R u15 Z634 15),Z1501,(R u34 (R u18 Z2560 18) 34),(R Z3988 u96 96)⟩,⟨(R u82 Z909 82),Z1796,Z2921,(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u88 Z1211 88),Z2089,Z3524⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2258,(R Z3913 u117 117)⟩,⟨Z707,Z1618,Z2647,Z4011⟩,⟨Z948,Z1855,Z2968,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 (R u82 Z1008 82) 88),(R u34 Z1922 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z317 15),Z1259,(R u98 Z2148 98),Z3651⟩,⟨(R Z559 u79 79),Z1420,(R u62 (R u48 Z2332 48) 62),Z3936⟩,⟨(R u15 Z782 15),(R u98 Z1735 98),Z2696,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R (R Z2006 u104 104) u111 111),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z384,(R u18 Z1299 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3793⟩,⟨Z615,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 (R u40 Z2453 40) 48),Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,(R u62 Z2773 62),Z4053⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4160 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R u48 (R u40 Z2031 40) 48),Z3449⟩,⟨(R u65 Z449 65),Z1344,(R u48 Z2230 48),Z3900⟩,⟨Z651,(R u62 Z1507 62),(R u98 (R u82 Z2586 82) 98),Z3994⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4072 u96 96)⟩⟩,⟨⟨Z277,(R u88 Z1218 88),Z2102,Z3560⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),(R Z2270 u112 112),Z3918⟩,⟨Z720,(R (R (R (R Z1631 u24 24) u31 31) u64 64) u160 160),Z2655,Z4017⟩,⟨Z960,Z1868,(R u62 Z2977 62),(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4118,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1023,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z329,Z1265,(R u98 Z2157 98),Z3689⟩,⟨(R Z564 u79 79),Z1429,(R u62 Z2339 62),Z3942⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1740 98),Z2710,Z4039⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,(R Z1075 u117 117),(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),Z2205,Z3813⟩,⟨(R u15 Z619 15),(R u125 Z1480 125),Z2511,Z3959⟩,⟨(R u18 Z885 18),Z1780,(R (R Z2804 u117 117) u126 126),Z4058⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),Z2067,Z3495⟩,⟨Z486,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3904⟩,⟨Z663,Z1514,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3998⟩,⟨Z926,(R u98 Z1827 98),(R u125 Z2944 125),(R Z4076 u96 96)⟩⟩,⟨⟨Z287,(R (R u88 Z1232 88) u96 96),Z2111,Z3586⟩,⟨Z528,Z1399,Z2294,Z3923⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1668 1) 34),Z2670,Z4021⟩,⟨Z964,Z1880,Z2995,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,Z1958,(R Z3123 u128 128)⟩,⟨Z336,Z1277,(R u98 Z2163 98),Z3704⟩,⟨Z599,(R Z1441 u96 96),Z2362,(R Z3946 u96 96)⟩,⟨(R u48 Z797 48),Z1751,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4044⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,(R u18 Z1094 18),(R u48 (R u40 Z2020 40) 48),Z3323⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),(R Z2220 u123 123),Z3849⟩,⟨(R u15 Z630 15),(R u125 Z1492 125),(R Z2539 u117 117),Z3984⟩,⟨(R u82 Z902 82),Z1791,(R u88 Z2898 88),Z4062⟩⟩,⟨⟨(R u65 Z232 65),(R u88 Z1158 88),Z2080,Z3505⟩,⟨Z492,Z1370,Z2247,Z3908⟩,⟨(R Z668 u79 79),Z1532,(R (R Z2641 u119 119) u123 123),(R Z4007 u117 117)⟩,⟨Z937,(R u98 Z1841 98),Z2958,Z4081⟩⟩,⟨⟨Z300,Z1236,Z2116,Z3633⟩,⟨Z532,Z1404,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3927⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 (R u65 Z1694 65) 98),Z2679,Z4026⟩,⟨(R u18 Z972 18),(R Z1901 u117 117),(R Z3017 u126 126),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4109 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z310,Z1251,(R u34 Z2131 34),Z3642⟩,⟨Z548,Z1413,Z2329,Z3933⟩,⟨(R u15 Z778 15),(R u98 Z1730 98),Z2691,Z4031⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u62 Z3194 62)⟩,⟨Z353,(R u18 Z1290 18),Z2185,Z3769⟩,⟨Z612,Z1453,(R u48 (R u40 Z2446 40) 48),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R u62 Z2762 62),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 (R u82 Z1113 82) 88),(R u48 (R u40 Z2028 40) 48),Z3382⟩,⟨(R u65 Z443 65),Z1337,Z2226,Z3896⟩,⟨Z637,Z1502,(R u34 (R u18 Z2561 18) 34),Z3991⟩,⟨(R u82 Z910 82),Z1799,Z2922,(R Z4068 u96 96)⟩⟩,⟨⟨Z244,(R u88 Z1212 88),Z2091,Z3525⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2259,Z3914⟩,⟨Z716,(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),Z2652,Z4012⟩,⟨Z950,Z1860,Z2969,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1936 98),Z3113⟩,⟨(R u15 Z318 15),Z1260,(R u98 Z2151 98),Z3661⟩,⟨(R Z560 u79 79),Z1423,(R u48 Z2333 48),Z3937⟩,⟨(R u15 Z783 15),(R u98 Z1736 98),Z2697,Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u117 117),(R (R Z2007 u104 104) u119 119),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R u88 Z391 88),(R u18 Z1303 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3794⟩,⟨Z616,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R Z3956 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,Z2776,Z4054⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u40 Z2034 40),Z3488⟩,⟨(R u65 Z450 65),Z1349,Z2231,Z3901⟩,⟨Z652,(R u62 Z1509 62),(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨Z917,(R u40 (R u34 Z1810 34) 40),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4073 u96 96)⟩⟩,⟨⟨Z281,(R u88 Z1224 88),Z2103,Z3561⟩,⟨(R u15 Z519 15),Z1394,(R Z2275 u112 112),Z3920⟩,⟨Z721,Z1659,Z2656,Z4018⟩,⟨Z961,Z1872,(R u62 Z2978 62),(R Z4094 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4119 u117 117),Z88,Z88⟩,Z1025,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z330,Z1267,(R u98 Z2158 98),Z3691⟩,⟨Z565,Z1430,(R u62 (R u48 Z2341 48) 62),Z3943⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1742 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4040⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,Z1076,(R u48 (R u40 Z2013 40) 48),Z3318⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2211,Z3816⟩,⟨(R u15 Z620 15),(R u125 Z1482 125),Z2512,Z3981⟩,⟨(R u18 Z890 18),Z1781,Z2859,Z4059⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),Z2070,Z3496⟩,⟨Z488,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2240 48),Z3905⟩,⟨Z664,(R u62 Z1515 62),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4002⟩,⟨Z934,(R u98 Z1828 98),Z2946,(R Z4077 u96 96)⟩⟩,⟨⟨Z288,(R (R u88 Z1233 88) u96 96),Z2112,Z3604⟩,⟨(R u15 Z529 15),Z1400,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3924⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1669 1) 34),Z2671,Z4022⟩,⟨Z966,Z1882,Z3007,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u40 Z1959 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z342,Z1282,Z2166,Z3706⟩,⟨Z600,(R Z1442 u96 96),Z2364,Z3947⟩,⟨Z814,Z1752,Z2753,(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,(R u88 (R u82 Z1103 82) 88),(R u40 Z2021 40),Z3324⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3854⟩,⟨(R u15 Z631 15),(R u125 Z1493 125),Z2541,Z3985⟩,⟨(R u82 Z903 82),Z1792,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z233 65),(R u88 Z1161 88),Z2083,Z3506⟩,⟨Z497,Z1375,Z2252,Z3910⟩,⟨(R Z670 u79 79),Z1534,(R (R Z2642 u119 119) u123 123),(R Z4008 u117 117)⟩,⟨Z938,(R Z1850 u104 104),(R Z2962 u123 123),Z4082⟩⟩,⟨⟨(R u15 Z302 15),Z1239,Z2117,Z3635⟩,⟨Z541,Z1406,(R u125 Z2308 125),Z3928⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 (R u65 Z1695 65) 98),Z2680,Z4027⟩,⟨(R u18 Z974 18),(R Z1903 u117 117),Z3071,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
