import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369453626) (lf 90119) (lf 90119)) (lf 1466419) (lf 12617996333166656798742) (lf 3178789)) (node (node (lf 11745222791) (lf 16644874360) (lf 11745222791) (lf 11745222791)) (lf 8120639513) (lf 1802456) (lf 3490135)) (node (lf 10478164998020038606868) (lf 1679555) (lf 68726792478765) (lf 3383707)) (node (lf 12416524425) (lf 15906480331) (lf 9150688575524852891828) (lf 11678277678))) (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 133602810945683) (lf 66526426882073) (lf 3457327)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 102816351084699) (lf 1892455) (lf 3424615)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 1892527) (lf 14362001424)) (node (lf 783720904639398026) (lf 5302231057) (lf 136905574121688) (lf 1876131))) (node (node (node (lf 40133852274697) (lf 126457662455886) (lf 40133852274697) (lf 40133852274697)) (lf 93091568025198314593337364) (lf 12765570287955625000986) (lf 3506491)) (node (lf 47832446984211) (lf 68723570860061) (lf 62129454243913) (lf 3244397)) (node (lf 56628540153895) (lf 5973286983) (lf 1666395641519816754) (lf 548888)) (node (lf 15906349229) (lf 133605092925651) (lf 139104060407996) (lf 13087653934))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 828762948696850582) (lf 68725718605853) (lf 3162439)) (node (lf 1269787) (lf 175930450870320) (lf 9150666052579048063176) (lf 3342709)) (node (lf 8486285992611741450374) (lf 99739700883462732043010058) (lf 68727329415253) (lf 12214255644)) (node (lf 1450033) (lf 14564368595) (lf 3326211) (lf 117659958689846)))) (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 119311441649815) (lf 3309861)) (node (node (lf 9346855575561) (lf 131956831289446) (lf 9346855575561) (lf 9346855575561)) (lf 136351858458792) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 1269903) (lf 1876169) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 32438747504683) (lf 5302214727) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 133603213598867) (lf 136903762043093) (lf 3195187)) (node (lf 14161240211) (lf 103366643761306) (lf 1612345848116297766) (lf 3178857)) (node (lf 1417379) (lf 127008023060679) (lf 7584194665) (lf 15435874320)) (node (lf 3288703019) (lf 7583932433) (lf 2072701) (lf 1335402))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 12685090997) (lf 121510733439179) (lf 3375425)) (node (lf 12282159239) (lf 8389107741) (lf 57731273269289) (lf 3408241)) (node (lf 56628540137479) (lf 14564270279) (lf 134706483716275) (lf 14630469656)) (node (lf 26941189349391) (lf 120410953375891) (lf 8658067577) (lf 11677769774))) (node (node (node (lf 42333143965709) (lf 133055537627226) (lf 42333143965709) (lf 42333143965709)) (lf 100617260679318) (lf 14832853197) (lf 3244363)) (node (lf 50029725442059) (lf 581699) (lf 9150666052578913616040) (lf 3424633)) (node (lf 3825541159) (lf 120410416439435) (lf 66528305913909) (lf 13825064988)) (node (lf 7583703087) (lf 16443449557) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (lf 63225610002451) (lf 972895731106496662) (lf 3309863)) (node (node (lf 10035244958226898321416) (lf 16107044970) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 32439015923739) (lf 827491) (lf 3244383)) (node (lf 1335331) (lf 1026937276964864194) (lf 1135039063399366860) (lf 286736)) (node (lf 58827831894059) (lf 52232104534031) (lf 13872528070710125199416) (lf 1597603))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 3825639475) (lf 16711885013) (lf 3359031)) (node (lf 29139004497941) (lf 4094124085) (lf 128108608643271) (lf 3342697)) (node (lf 1876137) (lf 127008023044231) (lf 16175177905) (lf 16643981328)) (node (lf 7315267629) (lf 63227757764691) (lf 14020102025498824769596) (lf 16241680498))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 31339772796967) (lf 120960977617098) (lf 3506497)) (node (lf 963870385950048390) (lf 103916332548268) (lf 108807751456828358694338600) (lf 3359091)) (node (lf 100617059377319) (lf 1044953874296258696) (lf 134156727894194) (lf 868376)) (node (lf 1360113478899384334) (lf 8043744303020015894674) (lf 1056889) (lf 131953073193006))) (node (node (node (lf 25839664226315) (lf 15436914790) (lf 25839664226315) (lf 25839664226315)) (lf 3825655849) (lf 16980353237) (lf 3457359)) (node (lf 12550627467) (lf 1630403) (lf 1630362445917470794) (lf 3187075)) (node (lf 7046897705) (lf 1679437) (lf 139104933028083) (lf 1875996)) (node (lf 3288670225) (lf 52232775721031) (lf 3162383) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 14631329882) (lf 1335443) (lf 1335443)) (lf 102816619602099) (lf 66526426882133) (lf 3391789)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 1414162721943142426) (lf 1876195) (lf 3309923)) (node (lf 811043) (lf 56630687948871) (lf 1974503) (lf 12482723856)) (node (lf 90068884478223274941366282) (lf 13893197967) (lf 136905641238745) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 4094107701) (lf 52233044189259) (lf 3522871)) (node (lf 47830433718291) (lf 33539064504349) (lf 15503777959) (lf 3457387)) (node (lf 1026919682631073954) (lf 8486466154191170060422) (lf 64329148555347) (lf 1335320)) (node (lf 12684992683) (lf 50033618214931) (lf 139104664395965) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3195205)) (node (lf 10330428896601853558792) (lf 4094107697) (lf 136904835915945) (lf 3506547)) (node (lf 100617059360903) (lf 58829979639883) (lf 2007157) (lf 16912449560)) (node (lf 11745452199) (lf 7852433491) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 43433863536647) (lf 16108003440) (lf 43433863536647) (lf 43433863536647)) (lf 3825639449) (lf 6376087631) (lf 3359063)) (node (lf 120409073868939) (lf 598083) (lf 1941613) (lf 3416479)) (node (lf 15637749927) (lf 761933) (lf 139104664576181) (lf 16241279004)) (node (lf 97318457409704) (lf 52232641372183) (lf 3522841) (lf 113262180548666))))) (node (node (node (node (node (lf 548871) (lf 126456320278586) (lf 548871) (lf 548871)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3195173)) (node (node (lf 13892706439) (lf 16912449637) (lf 13892706439) (lf 13892706439)) (lf 136901614297269) (lf 1859683) (lf 3539287)) (node (lf 10478164998020038606860) (lf 1745091) (lf 59930564993069) (lf 3408255)) (node (lf 15637881001) (lf 15906611405) (lf 9298262528114529304756) (lf 12214255651))) (node (node (node (lf 2617368583) (lf 15436636262) (lf 2617368583) (lf 2617368583)) (lf 102816619585683) (lf 66526426865689) (lf 3506479)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 846779546229620890) (lf 57731273482279) (lf 3457383)) (node (lf 434217) (lf 118211393167559) (lf 1695919) (lf 14630469648)) (node (lf 837764100167843978) (lf 7583948873) (lf 136905574121656) (lf 15435874339))) (node (node (node (lf 11275411590) (lf 13825294414) (lf 11275411590) (lf 11275411590)) (lf 12416622771) (lf 12765570287955624935450) (lf 3522875)) (node (lf 12282159251) (lf 4094074909) (lf 62129454243881) (lf 3342701)) (node (lf 30239724199943) (lf 7047028807) (lf 1666395641519685682) (lf 1597464)) (node (lf 8707709976289488486540) (lf 118211795902611) (lf 1139544861982818492) (lf 113261375242286))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 101167352135846) (lf 68725718556701) (lf 3211591)) (node (lf 32437539397651) (lf 175930450837552) (lf 9150666052579048063144) (lf 3252619)) (node (lf 8486322021408760414342) (lf 120410416455883) (lf 68727329415221) (lf 12482723868)) (node (lf 3288719405) (lf 14832804051) (lf 3350935) (lf 119858981978166)))) (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 63225475784723) (lf 118211661586583) (lf 3326245)) (node (node (lf 1140973581) (lf 133056342933606) (lf 1140973581) (lf 1140973581)) (lf 1531963) (lf 1035953273856082082) (lf 3473755)) (node (lf 1237135) (lf 1745101) (lf 139104396091597) (lf 3539327)) (node (lf 58827026571307) (lf 5302214671) (lf 66528306077753) (lf 548899))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 6863008549520194945170) (lf 14564384969) (lf 3277107)) (node (lf 14161436819) (lf 846779546229620890) (lf 1612345848116068390) (lf 3211625)) (node (lf 1482915) (lf 118210990497927) (lf 62129722695729) (lf 868368)) (node (lf 4094009387) (lf 7583899665) (lf 68727329366109) (lf 16107044899))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 16443187381) (lf 121510733439131) (lf 3408193)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 66528037642313) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 134706483585203) (lf 827416)) (node (lf 25841409253391) (lf 133605092909203) (lf 8658067569) (lf 15369355310))) (node (node (node (lf 11543879818) (lf 136354072559706) (lf 11543879818) (lf 11543879818)) (lf 1515577) (lf 16980353243) (lf 3342667)) (node (lf 50031738724379) (lf 614467) (lf 59930565173291) (lf 3449251)) (node (lf 7046766631) (lf 927853687049044106) (lf 112434528969722038816768052) (lf 14362001436)) (node (lf 62125695688721) (lf 16443482325) (lf 3514795) (lf 12214681654)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3424553)) (node (node (lf 1204243) (lf 16241279082) (lf 1204243) (lf 1204243)) (lf 1414163272303001642) (lf 860261) (lf 3318163)) (node (lf 319523) (lf 1630279) (lf 1135039063399366828) (lf 1335312)) (node (lf 58827026554891) (lf 52232104501263) (lf 13872528070710125068344) (lf 13825064995))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 4094074931) (lf 16711885001) (lf 3408183)) (node (lf 46731190542357) (lf 4094124077) (lf 15638257863) (lf 3359083)) (node (lf 1482925) (lf 8486466157489772093634) (lf 16175145137) (lf 16912449552)) (node (lf 7315365933) (lf 63228026200147) (lf 14020102025498287898684) (lf 16643981347))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 1396146674501828646) (lf 990912328639266970) (lf 3522881)) (node (lf 31337759301653) (lf 138551150198964) (lf 108807751488355205353373736) (lf 3391859)) (node (lf 96218610196615) (lf 1663051) (lf 134156727763122) (lf 16107044888)) (node (lf 1360112928808026126) (lf 8929188018558074372242) (lf 1056881) (lf 133052584837166))) (node (node (node (lf 25839664226311) (lf 868453) (lf 25839664226311) (lf 25839664226311)) (lf 3825655833) (lf 16980353229) (lf 3490127)) (node (lf 14698111115) (lf 1663171) (lf 1630362445917470762) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 630859) (lf 136905641320661) (lf 15435874332)) (node (lf 7583703081) (lf 52232641470535) (lf 3375377) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 827459) (lf 1597587) (lf 1597587)) (lf 100617462112403) (lf 48934106603545) (lf 3359023)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 103916399648939) (lf 1908965) (lf 3342691)) (node (lf 1368227) (lf 47834057990151) (lf 1974479) (lf 548880)) (node (lf 102816082665643) (lf 13893165199) (lf 136905641238713) (lf 14630469667))) (node (node (node (lf 7305658333200028598407) (lf 119860592590926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7852204085) (lf 51133398278219) (lf 3359035)) (node (lf 30238247673863) (lf 68723570860085) (lf 1044962122311188646) (lf 3506539)) (node (lf 1368103) (lf 8486466157489704943750) (lf 64329148555315) (lf 11677319192)) (node (lf 15906218155) (lf 63227757748243) (lf 139104597410012) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 101717107957927) (lf 120410617757850) (lf 3227973)) (node (lf 10330573028832560988180) (lf 175925887434800) (lf 136905372803273) (lf 3539315)) (node (lf 127005875364007) (lf 50033081278475) (lf 68727597867123) (lf 286748)) (node (lf 11745452175) (lf 7852466261) (lf 3260675) (lf 12214362166))) (node (node (node (lf 9961593089371192508422) (lf 16241279077) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8120639541) (lf 6376054863) (lf 3408215)) (node (lf 981886983751221386) (lf 630851) (lf 68727060930667) (lf 3441021)) (node (lf 12416589993) (lf 893005) (lf 139104933028053) (lf 16643981340)) (node (lf 131953275027628) (lf 12617996333166656897094) (lf 3375389) (lf 117660227125306))))) (node (node (node (node (node (lf 548875) (lf 12483117114) (lf 548875) (lf 548875)) (lf 63225610018867) (lf 119311441748167) (lf 3227941)) (node (node (lf 13892968591) (lf 16913309820) (lf 13892968591) (lf 13892968591)) (lf 136901614297257) (lf 63229100089443) (lf 3359067)) (node (lf 10478164998020038557708) (lf 1679561) (lf 68727060930637) (lf 3441023)) (node (lf 8560118009301034123400) (lf 1062970472097464460) (lf 9298276040562678857908) (lf 12215148598))) (node (node (node (lf 4764852231) (lf 868419) (lf 4764852231) (lf 4764852231)) (lf 133603213631667) (lf 66526426767385) (lf 3522863)) (node (lf 14161207443) (lf 103366643826858) (lf 56631493189671) (lf 3506535)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 131956832059566) (lf 827408)) (node (lf 837765199679471754) (lf 5302198289) (lf 136905573990584) (lf 15436374118))) (node (node (node (lf 13423149193) (lf 131955220676686) (lf 13423149193) (lf 13423149193)) (lf 12685058227) (lf 12765561280206010400794) (lf 3277117)) (node (lf 14429642899) (lf 8389107765) (lf 66527500755017) (lf 3285391)) (node (lf 56628540203047) (lf 729161) (lf 1666395090623021106) (lf 13825064984)) (node (lf 1433647) (lf 133605361361107) (lf 1056863) (lf 117659421818926))) (node (node (node (lf 15944059559947) (lf 14630600794) (lf 15944059559947) (lf 15944059559947)) (lf 101167352135830) (lf 68725718491165) (lf 3342663)) (node (lf 50029725442067) (lf 1441222253529727024) (lf 8855486620552901755048) (lf 3375481)) (node (lf 1384489) (lf 113813212455051) (lf 68727597867093) (lf 548892)) (node (lf 3288719401) (lf 16443416787) (lf 3416479) (lf 12214640694)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 32439284424723) (lf 118761685926086) (lf 3162407)) (node (node (lf 3288473615) (lf 136354877866086) (lf 3288473615) (lf 3288473615)) (lf 33539064487979) (lf 1089996469384528034) (lf 3490139)) (node (lf 10403111055) (lf 1876173) (lf 139104396091565) (lf 196624)) (node (lf 58827831877675) (lf 52232104534087) (lf 66527500640313) (lf 1597475))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 8929043885775664726162) (lf 16711885015) (lf 3309875)) (node (lf 15944596496403) (lf 102816283967642) (lf 1612345298024710182) (lf 3228009)) (node (lf 1417385) (lf 127008023109831) (lf 8657969261) (lf 16107044880)) (node (lf 7315234859) (lf 1728595) (lf 14020102025498824900700) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 121510733373595) (lf 3440961)) (node (lf 14429905047) (lf 139100906021045) (lf 66528037642281) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 133605898215603) (lf 1875992)) (node (lf 1360113478899417126) (lf 133605361344659) (lf 1056893) (lf 126455514972206))) (node (node (node (lf 13691363466) (lf 138553095848026) (lf 13691363466) (lf 13691363466)) (lf 3825655861) (lf 139103053766869) (lf 3408207)) (node (lf 12550627475) (lf 680003) (lf 59930564976683) (lf 3506553)) (node (lf 3825606697) (lf 981896882577490058) (lf 112434676543674628493180980) (lf 14630469660)) (node (lf 3288702993) (lf 1761367) (lf 3547567) (lf 131953610063926)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3244331)) (node (node (lf 3422740499) (lf 16643981418) (lf 3422740499) (lf 3422740499)) (lf 1414163272303001626) (lf 893029) (lf 3514795)) (node (lf 352291) (lf 47834058006599) (lf 1080994217999302828) (lf 11677319184)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 13872496542763149099064) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 3557187605) (lf 1117012018962530504) (lf 3424567)) (node (lf 1237015) (lf 4094124061) (lf 15504007367) (lf 3391851)) (node (lf 1876141) (lf 7896134315035445444742) (lf 132506990739632) (lf 229400)) (node (lf 90673421238059478307651596) (lf 63227623530515) (lf 139104664527069) (lf 16644333688))) (node (node (node (lf 11476770955) (lf 14362165334) (lf 11476770955) (lf 11476770955)) (lf 1396146674501828630) (lf 120960977617050) (lf 3547567)) (node (lf 31337759301641) (lf 138551150198956) (lf 136905372803303) (lf 3424627)) (node (lf 100616656707719) (lf 50033081294923) (lf 1099011914909499570) (lf 16241279000)) (node (lf 11879702695) (lf 8929206032956583854226) (lf 3162371) (lf 136351119769646))) (node (node (node (lf 43433863553039) (lf 1876074) (lf 43433863553039) (lf 43433863553039)) (lf 8120639543) (lf 1135028616763703500) (lf 3539279)) (node (lf 14698373275) (lf 1728707) (lf 1630362445917274154) (lf 3375485)) (node (lf 11879653543) (lf 6241755211) (lf 136905641320629) (lf 868380)) (node (lf 7583703057) (lf 52232641470487) (lf 3522835) (lf 12482797626)))) (node (node (node (node (lf 873787397950750854) (lf 1597541) (lf 873787397950750854) (lf 873787397950750854)) (lf 133602945179827) (lf 66526426882121) (lf 3408175)) (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 103916399648923) (lf 1941733) (lf 3359079)) (node (lf 1400995) (lf 56630151012359) (lf 1974447) (lf 1597456)) (node (lf 102815948431499) (lf 113813011087502) (lf 136905641107641) (lf 14631067738))) (node (node (node (lf 13745036271623) (lf 13825253454) (lf 13745036271623) (lf 13745036271623)) (lf 7852236853) (lf 52232909840411) (lf 3391803)) (node (lf 47830433718279) (lf 33539064438813) (lf 1908841) (lf 3539307)) (node (lf 30239724216359) (lf 1646665) (lf 63228563054643) (lf 12214255640)) (node (lf 12685025453) (lf 63228026183699) (lf 139104597409980) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 101717107957911) (lf 1810525) (lf 3293509)) (node (lf 10330573028832560988168) (lf 1441222253529727024) (lf 136905372803241) (lf 3277173)) (node (lf 127005875298439) (lf 58829174300683) (lf 66528306159701) (lf 1335324)) (node (lf 11745419407) (lf 7852499029) (lf 3285391) (lf 13087719478))) (node (node (node (lf 11745222795) (lf 16242221170) (lf 11745222795) (lf 11745222795)) (lf 3825541145) (lf 1576312102422495310) (lf 3424599)) (node (lf 51129237069845) (lf 11953940565911115726914) (lf 62129722712141) (lf 3539325)) (node (lf 11879653513) (lf 7315628109) (lf 139104933028021) (lf 16912449564)) (node (lf 131953275027624) (lf 12617996333166656897046) (lf 3391773) (lf 119859250413626))))) (node (node (node (node (node (lf 548883) (lf 131953878499386) (lf 548883) (lf 548883)) (lf 32439150206995) (lf 119311441748119) (lf 3260709)) (node (node (lf 927837190347636870) (lf 15435907174) (lf 927837190347636870) (lf 927837190347636870)) (lf 101717040857256) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1269911) (lf 1745097) (lf 68727060930605) (lf 3473791)) (node (lf 1400875) (lf 1695823) (lf 2039929) (lf 12482723875))) (node (node (node (lf 2617434119) (lf 1597546) (lf 2617434119) (lf 2617434119)) (lf 133602945163411) (lf 14564384981) (lf 3162419)) (node (lf 12013756563) (lf 103366643826842) (lf 1612345848116297798) (lf 3539303)) (node (lf 1384611) (lf 113812943986823) (lf 1974385) (lf 1875984)) (node (lf 1417261) (lf 7583948817) (lf 136904768684216) (lf 868387))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 16443154611) (lf 12765570287405265141786) (lf 3350935)) (node (lf 118209782145171) (lf 4094009373) (lf 66527500754985) (lf 3375473)) (node (lf 56628003266567) (lf 860233) (lf 134706483716307) (lf 14362001432)) (node (lf 26941189349415) (lf 133605361377491) (lf 25636634718) (lf 119858445107246))) (node (node (node (lf 24740957921293) (lf 131956025983066) (lf 24740957921293) (lf 24740957921293)) (lf 101167352037526) (lf 14832853205) (lf 3162443)) (node (lf 32437539397643) (lf 1597507) (lf 9150634525732254580904) (lf 3408249)) (node (lf 3288670247) (lf 120410282221707) (lf 68727597867061) (lf 1597468)) (node (lf 3288719377) (lf 14832836821) (lf 3449251) (lf 15369420854)))) (node (node (node (node (lf 1335431) (lf 13825065027) (lf 1335431) (lf 1335431)) (lf 63225878470707) (lf 118761685926038) (lf 3211559)) (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 33539064422427) (lf 1876069) (lf 3539291)) (node (lf 10335993998) (lf 1876181) (lf 139104127393965) (lf 229392)) (node (lf 32438747488267) (lf 43435743043599) (lf 13872528070710125199448) (lf 1335363))) (node (node (node (lf 10134610055) (lf 16241942642) (lf 10134610055) (lf 10134610055)) (lf 8929061900174174208146) (lf 136903762043081) (lf 3391797)) (node (lf 46732801122323) (lf 1548349) (lf 15638257891) (lf 3309929)) (node (lf 1482921) (lf 118211393151111) (lf 13577380161132188991536) (lf 16241278992)) (node (lf 4094042157) (lf 50033618231379) (lf 14020102025498824900668) (lf 16241279011))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 1499191) (lf 120410684874907) (lf 3473729)) (node (lf 118209782145159) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 134156727894226) (lf 15435874328)) (node (lf 1360113478899417102) (lf 8929206034056162730178) (lf 8658034801) (lf 11677810734))) (node (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 31339772813337) (lf 139103053766861) (lf 3440975)) (node (lf 14698111123) (lf 811075) (lf 58830516477995) (lf 3539321)) (node (lf 7046832169) (lf 981897982089117834) (lf 112434676557187076642734132) (lf 827420)) (node (lf 7583703085) (lf 52232775721043) (lf 3383707) (lf 133053121708086)))) (node (node (node (node (lf 1597579) (lf 14630469699) (lf 1597579) (lf 1597579)) (lf 92487031319405306755432466) (lf 1777753) (lf 3309867)) (node (node (lf 5570224147) (lf 16912449642) (lf 5570224147) (lf 5570224147)) (lf 1414163272302936090) (lf 958565) (lf 3162467)) (node (lf 417827) (lf 56630687899719) (lf 1135037413527748780) (lf 12214255632)) (node (lf 90067113590792198824411146) (lf 113813078204559) (lf 13872528070709319761976) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 1794139) (lf 3473719)) (node (lf 30238247673875) (lf 8389107771) (lf 15504007335) (lf 3441003)) (node (lf 1876149) (lf 8486430125394151096454) (lf 1990771) (lf 286744)) (node (lf 11879686315) (lf 63228026216531) (lf 139104664527037) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 1396146674501730326) (lf 120960977551514) (lf 3178821)) (node (lf 48932092846103) (lf 138551150149804) (lf 136904835915977) (lf 3473779)) (node (lf 127005875314855) (lf 58829979623499) (lf 133605831098546) (lf 16643981336)) (node (lf 96218744414351) (lf 6241820755) (lf 3187075) (lf 138550143057966))) (node (node (node (lf 43433863536651) (lf 16107044965) (lf 43433863536651) (lf 43433863536651)) (lf 66524279136281) (lf 6376087639) (lf 3391829)) (node (lf 120409073868947) (lf 1859779) (lf 1630361895557480490) (lf 3391869)) (node (lf 12416524455) (lf 7315497035) (lf 139104664576213) (lf 16107044892)) (node (lf 132503030849709) (lf 47834326425623) (lf 3424537) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 1876163) (lf 1105927) (lf 1105927)) (lf 133603213615283) (lf 48934106505241) (lf 3440943)) (node (node (lf 82814444134824463330082835) (lf 136355683172466) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916399583387) (lf 2007269) (lf 3408231)) (node (lf 1466531) (lf 56630687883271) (lf 1892559) (lf 13825064976)) (node (lf 102816082649227) (lf 7583948877) (lf 136904835801273) (lf 1335397))) (node (node (node (lf 22541666230281) (lf 15369617486) (lf 22541666230281) (lf 22541666230281)) (lf 7852171285) (lf 12765570287955625001034) (lf 3473723)) (node (lf 47832447000599) (lf 68723570860077) (lf 66528037642343) (lf 3178861)) (node (lf 56628003282983) (lf 598087) (lf 1666395641519816786) (lf 12482723864)) (node (lf 15906250925) (lf 120410953392339) (lf 139104597278908) (lf 11677491246))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 100617327796375) (lf 51133398294557) (lf 3342661)) (node (lf 10330573028832560971784) (lf 175930450870328) (lf 136904835670185) (lf 3309941)) (node (lf 6715398561535624495238) (lf 58829979607051) (lf 66528306159669) (lf 11677319196)) (node (lf 792729753094504590) (lf 102762974726248130400632852) (lf 3293443) (lf 113261912113206))) (node (node (node (lf 13892706443) (lf 16643981413) (lf 13892706443) (lf 13892706443)) (lf 8120639529) (lf 1810649) (lf 3473751)) (node (lf 10478020865789331144716) (lf 1646787) (lf 62129722712109) (lf 3359103)) (node (lf 15637815465) (lf 14832738507) (lf 9298276040563618513076) (lf 11677319203)) (node (lf 131953275011240) (lf 12617969311018801217558) (lf 3522845) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c52452c3c70819 0x129a453c1f503d2 0x12a2454c2e905de 0x1cc2455c1130232) (w 0x1c0434e48ad83ea 0x187a457c6490d3b 0x1c0432448b18dd6 0x194e2f686529167)) (q (w 0x1ba245ac0e1054d 0x22e632688b78dd6 0x1b2e37486eb0d95 0x186a45dc1f505c5) (w 0x12fc2c748bd8e02 0x17bc37f85c6917f 0x230e38086fe9183 0x18ea462c69d0dc9))) (q (q (w 0x1a4c30448c78e02 0x232617e81250cba 0x12b4465c5e90d45 0x233e0bb8264919b) (w 0x171c461c8c30dc9 0x186a469c8bf11a3 0x9ac132461b9166 0x235e0a281cc91ab)) (q (w 0x236607081870551 0x171a46dc1e905c5 0xad43bd48dd8e12 0x238615a877691bf) (w 0x73a471c13b04d1 0x8a400e48e58322 0xcb443148e7823e 0x1bc431348e9909a)))) (q (q (q (w 0x189e09282150c02 0x94a475c0cd021d 0xadc16e48ed84ea 0x23c6125858491df) (w 0x23ce2cb86cb0a5d 0x23d62e484fb097e 0x22d225cc4b90825 0x90c11548b5855e)) (q (w 0x6e40dd85bc91ef 0x23ee463864891f3 0x154a47ec2df0526 0x1e6400e48ff8ae2) (w 0x17bc37a4901902a 0x19c636786709207 0x18d2339c6950ce5 0x1be432549058bce))) (q (q (w 0x242617089078dee 0x1902485c7010d09 0x1be431e45eb8bd6 0x17ae2f5868c921b) (w 0x1e7640c879d0039 0x243e436847710b9 0x24463dc88370039 0x1e263fb87890039)) (q (w 0xc42382c7050b8d 0x115a489c47308e2 0x213248ac46f06c6 0x20ea48bc47908f6) (w 0x188248cc79d00fe 0x193c0e8891b8bd2 0x127c16885bc923b 0x247e09a8137093a))))) (q (q (q (q (w 0x24863f084770fc5 0x248e428847710c1 0x11423d0c7a10039 0x18c2492c2f305ea) (w 0x22e42c949278e02 0x24ae49386489253 0x127c2dd492d84ae 0x1bac33e492f893a)) (q (w 0x24c638086788cfb 0x1e163ee87850039 0x171c31086cf0e0d 0x1892499c1d10c43) (w 0x1a0c0e886258bda 0x19be33e866e926b 0x1f8449bc27510b5 0x24ee23783109273))) (q (q (w 0x4e249ec6f90ded 0x22cc33c493f82f2 0x2506042810e8cf3 0x181c10b85dd0c55) (w 0x21443cc81388bbb 0x250e32b82fc8f33 0x251624e849f0b79 0x1ee644287b90271)) (q (w 0x178e09285e30c15 0x24fa305c5710b49 0x16942d3849f0aea 0x127c2a8493f8236) (w 0xa9c02f82a4928f 0x252e02d82ac9293 0x103a4a6c0f5021d 0x47c134494f8792)))) (q (q (q (w 0x3b43ce49518236 0x43a4a9c0f501e2 0x255e078895580fa 0x256617882f50829) (w 0x256e07880ed0039 0x15424aec90d0c65 0x2474170495f8ae2 0x258e37c868692c3)) (q (w 0x244c24049658cf6 0x25a62d384db12cf 0x16824b5c5d110b5 0x232c33f496d8ae2) (w 0x22c431a496f8956 0xce617883389163 0x218a4b8c36908a1 0x1df24b9c88b076e))) (q (q (w 0x1bfa4bac2b7056a 0x25de2e382e11166 0xad43b949798592 0xad4404497b9006) (w 0xb243eb497d8ef2 0xb2444b497f8ebe 0x12fc25549818eea 0x1e043e0801c9307)) (q (w 0x25644a8801c930b 0x20443ca801c92a3 0x126424f854e8f2b 0x26261e1840e930f) (w 0x1c220b0c11b02c1 0x127c2d147098d2a 0x88c132498b8936 0x263e2f486cc931b)))))) (q (q (q (q (q (w 0x1b94359c7010d65 0x17bc31d82969323 0x26560c882969327 0x79c17149978582) (w 0x79c48e82e29333 0x1bac36a499b8b8a 0x267e38086d0933b 0x5ec0fc49a18c92)) (q (w 0x269648382de9347 0x5144cd49a78b62 0x13c435986f49337 0x26ae37c86329353) (w 0x61c4d6c2010549 0x1b4648186d0935f 0x1bea481c6e50b2d 0x1ba637485b10bce))) (q (q (w 0x1bee1218249054d 0x16b4373c93d0dcd 0x23ec14a49b18b22 0x17524dac2df1367) (w 0x2430089b78de2 0x62c0c989b9824a 0x26f62ae85929377 0x1b924dfc6f90da5)) (q (w 0x6440e949c1933e 0x1b4c37c869e9387 0x271613a88948da7 0x271e0e7861b05c1) (w 0x27262e281e7056e 0x17562eb85d50011 0x150a2ebc93d0d91 0x1be430e46c98ab6)))) (q (q (q (w 0x1d5a4e6c63d1397 0xa5a4e7c27304ea 0xadc4e8c2df11f6 0x6443ea49d38b8a) (w 0x9d43dd49d59016 0x276607a845493af 0x190a4edc14504ad 0x156c2d845ed8bda)) (q (w 0x277605a810e8c87 0x18da4efc1450959 0x9d417149e18bd2 0x240e25f890293c7) (w 0x193a4f2c4bf0b2d 0x15642dd49e78bd2 0x171415a89b493d3 0xb8c4f386cc936b))) (q (q (w 0x279e15785be8d9b 0x257412949eb8ab2 0x27be10789b493db 0x24ea4f8c2751065) (w 0xfa42c0493b88da 0x27d6495825493e7 0x3dc22a49f785be 0x27ee36786b893f3)) (q (w 0x27f62e0824d0b75 0x16024f0c9e10d45 0x27fe2e085bb049a 0x16ea500c20f0529) (w 0x1be435a4a0389f2 0xf4a503c633140b 0x1bac35b4a0987ca 0x1ade29f84f10daa))))) (q (q (q (q (w 0x1ad236ac5ed0525 0x51412949cb9396 0x28361f585c09417 0x283e17982f508b5) (w 0x129a508c5590b25 0x1bc43334a13897a 0x199e17e83610cae 0x120250ac55b1095)) (q (w 0x2144c24a1788d6 0x171445d4a198106 0x1f440f3872c9177 0x287621085969437) (w 0x287e0e281e91435 0x279250dc8a71435 0x13ec2d94a218b8a 0x28961f084809447))) (q (q (w 0x289e0418035021d 0x103c19184270621 0xc8c2094a29882a 0xf8c2404a2b8856) (w 0xe342564a2d87c2 0x179c35a86a109ee 0x74c30e861f0bca 0x116a1c6c4850322)) (q (w 0x1bac35046b5878e 0x233e46781608d43 0xc44517c4690901 0x28ce23483109463) (w 0x28d601a80390829 0xe7251bc3e70621 0x104a51cc0310072 0xd242074a3b8072)))) (q (q (q (w 0x28fe077810e947b 0x14ba0ffc13303fd 0x13ae0e684a909d6 0xd3e1f4834f0621) (w 0x2906213842b0621 0xc42521c32f0829 0x26ac3434a458866 0x291e09682889357)) (q (w 0x1202524c37f08a9 0x27042a14a4b9482 0x160a4e0c55b0b26 0x29362d085a70496) (w 0x14bc0e684a309e5 0x17a4363861d0d72 0x18f431f85ef0bca 0xb0427d82970c76))) (q (q (w 0xb422f2c1910b8a 0x119c519463b848a 0x18fe21085928c7b 0x4b40fd4a4f8ab6) (w 0x5ec14341fb83fa 0x2946203848083fb 0x278625589e104ad 0x294e25e85590b41)) (q (w 0x295613584bd0b4d 0x1b1c30f86a309d5 0x18dc2f785e70bd2 0x12fc12b86310c6a) (w 0x13ae0a285c504ee 0x13922f3c243050d 0x17a62d085a50306 0x16ca31ac1eb09d5))))))) (q (q (q (q (q (q (w 0x13d2351c5c51352 0x128c29749a993f6 0x116c086839c94af 0x18d44194a5985e2) (w 0x33421687dd0e86 0x10344118827016a 0x20ac178851f12b2 0x1c7429189850a36)) (q (w 0x6c40c8477102a 0x240231ac011002e 0x9a252dc79d08ee 0x1ce400e4a5d919e) (w 0xbd431a47398e86 0x20fc23c88608c6b 0x17bc37a85b294bf 0x22c6458825694c3))) (q (q (w 0xbf400489b70cad 0x2b4020803d0caf 0xf606d80dd0166 0x26e24dbc5210915) (w 0x1612531c203041a 0x21aa532c5b9049a 0x72533c84908f2 0x11e43ca4127824e)) (q (w 0x127c5264a698f3a 0x11e43ef4a6b8b42 0x11e43a44a6d8fc6 0x120c2a84a6f8e8a) (w 0x1c8c1d3886694e3 0x29d6112826894e7 0x245c41d84771071 0xfa428a85ba94ef)))) (q (q (q (w 0x11ec41f4a798622 0x11ec4804a7b90a2 0xea401e4a7d8f2a 0x2a0611282ac94ff) (w 0x16ea541c1e10a69 0xf842284a8587d2 0x205423d8810950f 0x210c23d88549513)) (q (w 0x1c8423d871e9517 0x1f0c23d87c4951b 0x215c23d8844951f 0x1fec23b87fc9523) (w 0x2134075876a9527 0x222c0a287d2952b 0x18c412a8257041e 0x171417186490bde))) (q (q (w 0x2a340f38a8e8bdf 0x1f0a318ca1b0a36 0x286c28d871f03ce 0xbd452c8634952f) (w 0x11dc431463585e6 0x11dc3e34a5990a6 0x11dc3a44a998f8a 0x10f40814a9b8e8e)) (q (w 0x2a7627a808b0872 0x2a7e3dd82730e75 0x9cc550c1450e9d 0x2a7e12a8259153e) (w 0x171427d84610b65 0x2a9626f85a09547 0x2a9e42b847710cd 0x2aa62dc824d05ad))))) (q (q (q (q (w 0x342245c4990915 0xd2419a4aab814a 0x2ab61e3840e866b 0x1154557c3eb0a9d) (w 0x26cc1704ab1878a 0x1ef43af82b51367 0x3843c087c112b6 0x256e23585be8f03)) (q (w 0x2ace2d081830b49 0xb8a51eca3d0829 0x492495c2551256 0x292422d45dd8bba) (w 0x2ad611285569493 0x230e2e388c30b25 0x258c3814ab78ab6 0x2aee2e3843f1573))) (q (q (w 0xd561aa835b0cad 0xdaa55ec42d081d 0x2afe22a845100c2 0x2b062e682c905bd) (w 0x2b0e123854b0b01 0x24a62e8892905bd 0xa9a28bc3830a2d 0xa442a24ac581ea)) (q (w 0x2984342429189ee 0x13ec2784a61887e 0xee41d78656958f 0x29162188a449593) (w 0x1ae635c86cf0d15 0xd64367c4f7087e 0x91c12682a49597 0x2b3e1968414959b)))) (q (q (q (w 0x1a3429f86950db1 0x2b4e140859695a3 0x8942a84ad58e76 0x2b6615782a895af) (w 0x1a0256dc17502c1 0x171a384c5c70e12 0x1bdc37c8add8e06 0x1c0a570c5ad15bf)) (q (w 0xbf237bc6f70df2 0x1fc087465f8cbe 0x2b9648385b295c7 0x16ca340c6950d01) (w 0x120237bc5c70dee 0x1c2a573c3e907d6 0x171c14c8ae98bda 0x2bae210873a8533))) (q (q (w 0x18e2576c6531581 0x95438586398caa 0xb043af4aef8b8e 0x103401b840e95e3) (w 0x2bd6160829495e7 0x103257bc4170901 0x17a257ccaf3066e 0x10b42404afb885a)) (q (w 0x2bfe01a816095fb 0x2bfa580c26304ca 0x2bfe1318265025e 0x1202581c4350901) (w 0x10b41888b058706 0x1b945694b078782 0x2b4e2e386ff0e02 0x2c2636388a70a5d)))))) (q (q (q (q (q (w 0x992585c4bf094d 0x8742a84b0d814a 0x196c17e4b0f8aea 0x2c4612682a68cb7) (w 0x16ea589c4d50b41 0xe9c38a4b158ae2 0x2c663e187d1162f 0x1d7a58dc17909c9)) (q (w 0x197417e4b1d88c2 0x2c7e140873a8cbb 0x153c2ab82470b09 0x1c1e38385c69643) (w 0x129c256816b09a5 0x2c962168af89647 0x116a346c6950d19 0x2ba42e3469581f2))) (q (q (w 0x1a16459868495d3 0x22ce3e688d30fa1 0xa52593c42715f1 0x2c2c3e84ae995d2) (w 0x11c42dd4b298f9a 0x171c55c84409657 0x2cb648985ba9573 0x104a597c32d0819)) (q (w 0xa044944b318196 0x8944eb82de9667 0x110407587bd12fe 0x1c0437c86490d0e) (w 0x11742e386ff0e06 0xb8a343c4730ebe 0xd413146ff84e6 0x484245470184ca)))) (q (q (q (w 0x8be08f822e8917 0xf420afc11b02bd 0x127c2c043d185ea 0x160e24f85828b03) (w 0xcea246c1210919 0xbc4199433b85e2 0x8b608f822c8667 0x68a1eac2f507a9)) (q (w 0x4740d041a3823a 0xf3e17a83ce8343 0x58a1e9c2f507a5 0xbc419b41638236) (w 0x15fe24f857e866f 0x23c2115c11f0455 0x127c2c24703893e 0x69608e81a48b0b))) (q (q (w 0x14521b6c2f306d9 0xbcc1b54515893a 0xdbe179836e86d7 0x1382271c49b09c5) (w 0x126c27244e18936 0x13a624d84e889cb 0x144a288c49d0a21 0x126c2734513893a)) (q (w 0x23c608f88f689cf 0xd3a47bc07f1431 0xbd4504434f893e 0x27ce24f89f29413) (w 0xcd24dbc121136d 0x127c561433585e2 0x29961f58a649433 0x22fa0ccc1150331))))) (q (q (q (q (w 0x124c26748bf8b9e 0x15b624b856c899f 0x13421b0c2eb06c1 0x124c26944d18926) (w 0x15be24b856e89a7 0x85a2b5c4970ad5 0x45c10a4217822e 0x84e08b8212842b)) (q (w 0x14220a5c1130295 0x4540cb4509892a 0x53e089814e832f 0xc820a6c1130299) (w 0x464244432185d2 0x121e08c84868913 0x28a2313c1170c4d 0x4544dd4a2992b2))) (q (q (w 0xd5617583549377 0x25a2561c2ed1591 0x17344bc49699316 0x177e2ef800892f3) (w 0x222f0c5e10011 0x176c00445d98bb2 0x27e2fa809e8013 0x4922edc6010249)) (q (w 0x181409245f58c06 0x180e30381248c03 0x5ca092c6090249 0x18640da41738c26) (w 0x9063178240836b 0xf7a17ec65905f9 0x1a4423e43df8cee 0x171e38585c688fb)))) (q (q (q (w 0x6d22fec6f90bf9 0x1be412041b58df2 0xf7e37c83de8483 0x5ca2fbc6eb0bed) (w 0x19542fc41738dd6 0x17fe32a85fe8bf3 0x1a5a04fc655013d 0x1bc433046058de2)) (q (w 0x17c637885f08c0f 0x18a2304c6f10c19 0x1bcc2ec460d8de6 0x17d637985f48bb3) (w 0x1ab217ec6f305f9 0x1b8c30046138dc6 0x1866371865a8c03 0x180a004c6c50011))) (q (q (w 0x1a4c2ef46038d8a 0x18a6349865c8bbf 0x722f0c6470bc1 0x4ac00e411b8236) (w 0x486090801c8257 0x72088c1110039 0x47c00e411d823a 0x4a6094801c823f)) (q (w 0x72317c78f0039 0x1e9400e46478f3e 0x19663d8801c8cab 0x7232dc7ad0039) (w 0x1ed400e465d8eba 0x19de3d4801c8cc3 0x4e200ec7130039 0x5409c400f801e)))))))) (q (q (q (q (q (q (q (w 0x6600c8138802b 0x122209cc7910271 0xbbc243448985de 0x12262488488890f) (w 0x1e82243c491090d 0xbdc2454691903e 0x123624c848c8d27 0x286234bc499136d)) (q (w 0x127c53246ad87ca 0x48617b81208d8b 0x18ba088c78d0221 0x207432342e785ce) (w 0x4e640f81388c5f 0x1962323c8230ca9 0x20ac32d4655905e 0x196e3b3865c8cb3))) (q (q (w 0x19da32ec8330cc1 0x1c7400e4661904e 0x19de2e688ee803b 0x106620e84190c51) (w 0x2b5220ec37f0901 0x3ac57a46e3882e 0x1f04245854e8dd7 0x1f2c1888ae70de3)) (q (w 0x1f2c1888a2d0f82 0xc413446f38f82 0x54007811e8df3 0x2434375875e8e17) (w 0x3ac4da471395ba 0x1a1e34384808e3b 0x23dc54b8781021d 0xe74205832f0f86)))) (q (q (q (w 0x1f0c47b848106fe 0x8041d6868708f2 0x279c3eb46878156 0x275c3af8ac105be) (w 0xb7a3aec5c70ca6 0x1d7c1408781856a 0x194c3ae82250f7a 0x23d43eb475d8b8e)) (q (w 0x146c59682810fa2 0x23dc1ce8381152e 0x1cec3ae84790f86 0x1a1c20b840508fe) (w 0x1f2c2a880ab07a2 0xc2c3e787c10916 0x1bc43e687c70de6 0x1104075875e8d0f))) (q (q (w 0x1a1c3ea475d88ba 0x1e3e4b18adc8d0f 0x1f0c3c8c3591575 0x1e7e240845d0a36) (w 0x11e43d0c51b0f85 0x17a41d6879f0f4b 0x1eea3cfc7cf0f96 0x1a041fe80bf14ba)) (q (w 0x3405280ab11ba 0x1f1454c83d10e76 0xeb43cf8417085a 0x1bcc18586870de2) (w 0x17343eb46878f8e 0x1f442858b2c8de3 0x17242e7879f8fae 0x1bc23d4c7cb0f82))))) (q (q (q (q (w 0x2ac1e88b07165a 0x1f5418587cb0f82 0x122c2a785510f52 0x1a1e37986870f82) (w 0x1ea61e880ab0aa1 0x1f2c59084730901 0xd1446447ad8616 0x1f0424587ac8f63)) (q (w 0xa0417147ad8de6 0x1bbc329873b114e 0x105c3e687d1117e 0x14d40f082e08f6b) (w 0x1b942c784bd11df 0x11e42e388c10ca6 0x1704157851b0f86 0x2c8423987b50a16))) (q (q (w 0xc2c3e0848b0f96 0x105c3ea85590de6 0x1eb63e386870f5a 0x2322373c6e7117d) (w 0x2a7a262c4c5098e 0x230454c840f016a 0x1bac3de82250f76 0x1bf437a86390bda)) (q (w 0x8042b887d70f8e 0x1eb43e0848b0aae 0xb242d846eb8d0e 0x156422e875f0dd6) (w 0x1a1c3d685710fae 0x140427846eb8902 0x18a4561812506be 0x9bc0a484a5062e)))) (q (q (q (w 0x96420083af02d2 0x1eec05f83fd15de 0x28143408639044a 0x2b7446e85c70f7a) (w 0x1f1454c873b0e26 0x8043758417085a 0x1dfc3df87c90aae 0xdc43e687c10916)) (q (w 0x1f5c3e787c70de6 0x9be34387ad0ae2 0x99413180c915b5 0x117457885b08dd7) (w 0x4cc02f81a08e27 0x1b142c282a7054a 0x29452e47ad9226 0x6e416b49b7801a))) (q (q (w 0xa9c0dc81a09433 0x2a454fc2ad14cb 0x23043244abb8026 0x1f043e587ac9593) (w 0x2ca4189839c8f5b 0x1f0c1e5851b11ee 0x111423c8a9909de 0x242c34e88c1052e)) (q (w 0xb0437e86f50bda 0x1eb43de871301d6 0xdfc489875f0fae 0xc2c3e587c108ba) (w 0xeb42ac87cf0f8e 0x9bc24087d50a96 0x11023d6c6f30d0e 0x1bd44b185b1116a)))))) (q (q (q (q (q (w 0xeb43e388c115ba 0xb8245ac45d0fae 0x16c437e8a970ca6 0x1f1c45a847912fe) (w 0xb8245ac45d0fae 0x1d7423c8ad5952e 0x1bf437a86531216 0x22d43de87130582)) (q (w 0x1f5c1d687c70ebe 0x15643d685710902 0x1c4e343826f0a96 0x9ac4eb840704c9) (w 0x23043728593086a 0x1ed43d287d5082e 0x1f1c379830b0faa 0x1a1c137854b0ab2))) (q (q (w 0x26dc3dd475d8e26 0x237434083fd017e 0x1f1454c83d10e76 0x1c4c20b875d085a) (w 0xc2c13783ad0a96 0x1f52137c6870de6 0x15c437847138ba2 0x1a1c13787130ebb)) (q (w 0xabc599873a84df 0x1f2c3ea8b210b82 0xa52343c54f0ab2 0x243407a87bd056e) (w 0x2bf43eb8a8f15ba 0x120420b86870ae2 0x38410083630702 0x29242a7855708a2)))) (q (q (q (w 0x11a418587c10916 0x1e961b384568d0f 0xd8c3d6c8f70739 0xfec18983190f86) (w 0x9a43dd47b58e12 0xa541ff8201017e 0xb8432488c71262 0x1d7c3de82b51472)) (q (w 0x41c31883130672 0x115c1ce80e101ea 0x1ed4547836311ee 0x1f1451784170e76) (w 0x1a1c1d683c7079a 0x1bcc13784690f9a 0x1e7a343c71304df 0x1f2c3e085d30b9a))) (q (q (w 0x1bcc13786870eba 0x19be337839484df 0x155a343c3e3155d 0x111a379c55107ca) (w 0x2cbc3e1475d92ca 0x1c1a3cfc4791532 0x1f3c3e88ac713f6 0x22d60e085148f6b)) (q (w 0x4824ebcb2b0b7e 0x2c62517c0c90186 0x9be137851f0a32 0x10d2557c0a507a1) (w 0x178434d4adb8616 0x175c2d7469b8912 0x2b9e56482e28baf 0x2bc617188b90b2d))))) (q (q (q (q (w 0x3ea57ac3ad0aa5 0x6344644b07801a 0x29c61008a709633 0x1f3c3e884fb0ded) (w 0x89c06182648def 0x235610088d49653 0x24a259aca1b12ed 0x2cde2e08559055e)) (q (w 0x2ce6279804f06c1 0x1d7a1c4c38909e1 0x2cd259dc2811582 0x29945404b3d92fe) (w 0xcc420a4a65844a 0x2d0649e85b0967f 0xb7a1aac3bd06a9 0x2c7c16f4b438ca6))) (q (q (w 0x25fc2d886fd0ca6 0x1f5c13787d30ab6 0xc443ea845d08e2 0x1f1a58fc7c10f96) (w 0xf9c2f4479f8f3e 0x1f043e5831107d6 0xd645304b45963e 0x1f3c3e18a6189f6)) (q (w 0x1f5c1db897f0a3e 0x1f14259840c968f 0x11745a285a1168e 0xfac1f1847107ce) (w 0x1f2c18884670f8e 0x2c7c13787d30f82 0x1e7c57d4b458fa2 0x119c1f38b451532)))) (q (q (q (w 0x1f2c18883eb07c6 0x1a923cfcb1f0f82 0x129c21f86a58d1a 0x12145a2c3590632) (w 0xedc28d87cf0f86 0x2d265648ac0968f 0x1f145a5c51b1649 0x1f4c2d084bd168e)) (q (w 0x1f1c1f1845d04de 0x1e7c58987cd08ce 0x1f2c18883eb07ce 0xb7a5a3cb1f0f82) (w 0x2d2c54c4b4d9592 0x2c7c3cf8b13168e 0x119c1f583e307ce 0x1e7e3e087cb0622))) (q (q (w 0xe5258fcb4115b9 0x194c1724b418ce2 0x1e7c24042e58dfa 0xb2448485b0968f) (w 0x164a5a5c55b08c2 0x156c23082c90dd2 0x16fc45a85ba8dd3 0xa0437487d7116b)) (q (w 0xabc5a64b4f8ebe 0x1cea5a9c5bf16a3 0x2d1c20b83e9169e 0x1e7c3e087cb0622) (w 0x2d3e13787d30faa 0x1ac2357c6290d5d 0x26fc29f4b558bc2 0x2d4e5a987d696af))))))) (q (q (q (q (q (q (w 0x108414086e90ebd 0xa0455b4b598e76 0x17d435584ce96b7 0x13c44fd867e899f) (w 0xd6418c848507f6 0x1f343d08b5d876e 0x16ec27c87cf0a32 0x1f4c3cf8b590fae)) (q (w 0x1f141f4841704de 0x1f2c1888b47084e 0x2d6c5a947a18f82 0x1e845a74b538502) (w 0x264456347a18faa 0x26462ad8485117e 0x256a564cac91675 0xa0456487d716a2))) (q (q (w 0x1f1c5a383e90e76 0x1f043e583110f42 0x280c27847a18faa 0x19242ad86b30fae) (w 0x26d416f89290a76 0x1f4c3ea8281056a 0x1ef43af835304de 0x1cec07080f50f9e)) (q (w 0xfa454c845108aa 0x120420b842707c2 0x1f043e583110f42 0x156c3eb479f8f3e) (w 0x141c28288c88f43 0x2b261648b329407 0x1f2c1888431168d 0x12023cfc79f0f82)))) (q (q (q (w 0x15ec45a4b338862 0xd4c07084569677 0x2d3e2bd85ba968f 0x2d4613585590b49) (w 0x2d6616489091545 0x16024dbc0ab136d 0x8041534b5b849a 0x26743444b5f81c2)) (q (w 0x2b46568843e96c3 0x17025b1c0330829 0x14fa5adc5bb16b6 0x178c361443b8876) (w 0x2d6c1f38a8496cb 0x2d9e27d85ac950b 0x2da618983ad0819 0x104c20680a507a9))) (q (q (w 0xe525b6c32916d7 0x8618d84010042 0x2dbe2bb83c10a9d 0x2cfa5b8c5790aa1) (w 0xc4c2094b3f819e 0xdf41ba84f096e7 0x184e30986c086fb 0x10325bac5e30d61)) (q (w 0x156c5b34b778652 0xab416781a096f3 0x16fc2a582a696f7 0x16143818afe96fb) (w 0x2dfe198841295ff 0xab415482450459 0x2e0e19583109703 0x8943dd827704a9))))) (q (q (q (q (w 0x19241714b858402 0x115c05483d2970f 0x2e2e05382649713 0xfea5c6c2b712ed) (w 0x25fc16f4b8f8632 0x194c3ea873b0502 0x2ac55d4b918b8e 0x12225c9c3d31577)) (q (w 0x7bc0924b958c0a 0x2db61838b6c972f 0x2e66182830708e9 0x2e5a5cdc3ad0a85) (w 0x230c17186290abe 0xa0426684cb137a 0x1dfc3df87c91612 0x194c38288b71182))) (q (q (w 0x142c4ff4b098b8e 0x1b8c29582e2972f 0x1cec20b8b090502 0x171c3298705116e) (w 0x2c261b584568dc7 0x2afc1e980130152 0x1564157895a973b 0x194c14088c305be)) (q (w 0x15644614b9f8b8e 0x105c39d8b530502 0x2d4e3e987d50902 0xa040c38ad905bd) (w 0x1ef4242873b09ee 0x2db407080eb0f9a 0x281432987c50886 0x2b742e383b70d1a)))) (q (q (q (w 0x1f541ac879111ba 0x1f043e5891308ba 0x11ac3e3875f08fe 0x1f3c3e98b9116a6) (w 0x2e86112826296a7 0x27ae46189eb05bd 0x1f542e386530502 0x120439d84171722)) (q (w 0x1e441d7856c9747 0x8f430187cf0dba 0xb8c16f816f03da 0x108414088c30b2e) (w 0x1dfc3e4873b0e2a 0x22dc22e85370b52 0x1f542e386530e0a 0x2e8c23587c716a6))) (q (q (w 0x2d45c243af9722 0x1e441d6840f0aae 0x1ef428c87cf0916 0xb8c16f8a1b056a) (w 0x1f543e0873b0502 0x1f1c3af847f08ba 0x24141d787c508d6 0x2e8c2e386530e0a)) (q (w 0x6621d7cb9116a6 0x2dfa0ccc6010c2a 0xd2c52646018196 0x2d4e19584128c2b) (w 0x2b045a8cb510b61 0x2e4628585ba970b 0x9a41338243045d 0x2e9620b85a49747)))))) (q (q (q (q (q (w 0xc425d3c26b0b45 0x2dfa214c42f0852 0xfac5264b7f819e 0x2eae26a8b131753) (w 0x2eb618384db1499 0xb7a5c4cb8908a1 0xadc1704baf856e 0x15f414185a29763)) (q (w 0x15f416685be9767 0xaa4053822c976b 0x229c4bc4bb7854a 0x1f2c5d687d10ebe) (w 0x1204234879f0fae 0x14fa5dcc3af0f8e 0x2ee25ddc705133a 0x284a5dcc7c7142e))) (q (q (w 0x1f3429a8319090a 0x2cf44bc851903c2 0x1f3c38286a10ebe 0xeb45244b3d8fae) (w 0x2e241c08b3c977b 0x1f2c52284690862 0x10b43e287c70f82 0x2cf63e983af1772)) (q (w 0x166415788ef1669 0x2e241c085bb0b82 0x11a44608649167a 0x2ee45228431085a) (w 0xebc3e587c10f8e 0x2cf6111826891df 0x160a5dcc2830b49 0xa142d34bbf849a)))) (q (q (q (w 0x7e25e1c4d91783 0x11742404bc5836e 0xc1c185879e978f 0x139409785829793) (w 0x2f364898afc9797 0x16b25e7cb6d12cd 0x1bd458e87910a72 0xd643e988c10f6a)) (q (w 0x1f3c3e884fb11de 0xebc3e58a4d09aa 0x1f1229cc7d71792 0x2c76189831916d6) (w 0x2c7425384bd14d5 0x1f3424287050d42 0x1f3c3e984370a72 0x14e65e483af11de))) (q (q (w 0x1f4c1db8bc70f21 0x2f325e8c7cf11de 0x1f2c5e887c516da 0x14e447787c1086e) (w 0x184c2844bcd875e 0xdec29481ad1646 0x129c27884f7068e 0x1c1456e86a1140a)) (q (w 0x2f343e68485163a 0xd645e485390b52 0xebc2c387c90f9e 0x14e63e988ef086e) (w 0xcd21aac3b306a9 0xedc5c74613806e 0x195a384c709163b 0x1d7c22fc0e908be))))) (q (q (q (q (w 0xfec22380b9062a 0x1a04346802107fa 0xd643c888dd0ce6 0x1f1439d83b70f9e) (w 0x105c522842d06e2 0x1f043e988ef0a72 0x1dfc3df87c90f96 0x15d45dc4539875e)) (q (w 0x2e3e49d8b1491df 0x11425dcc1c10b7d 0x2c525e6c3830702 0x2f342144bd188de) (w 0x8941534bd3878e 0x10a45e98bd097ab 0x97457787ba97a3 0x14342de4bd38402))) (q (q (w 0x2f6623a848097af 0x1d7a3d4c7a90a9d 0x8945804b499692 0x2f4e05a8bd297b7) (w 0x136c2d3826b1691 0x9bc2198b170fa2 0x2c5e3eb83af0a72 0x16841a580cd0825)) (q (w 0x136c1c385249693 0x2c5c2b885a109ae 0xebc29c826f0866 0x14e62ac85a2875f) (w 0x13cc2b0804f0ccd 0xe042dd404f8b5a 0x2c5e1b18b888ccf 0x17a25eec1671191)))) (q (q (q (w 0x5825efc3070af6 0xc425f0c4dd09aa 0xc2c58b4b3b9676 0x1ed427d804e97c7) (w 0x1bd41d787bf0f92 0x1f3c56e8a051182 0x2d3c188404f8fa2 0xdcc0274b4f9276)) (q (w 0x158c1028540809f 0xc1c1918b6a97cb 0x198e17e866297cf 0x2fa60f781f30bc5) (w 0x2fae26381410951 0x99a118c2310c4d 0x1b7c2b54bed82c2 0xdfc51b4bef8c52))) (q (q (w 0x2fce2ac87a897e3 0x103a59ccb39158d 0x153a5fac3cb018e 0xf2c20745738ae6) (w 0x2fe6468859697ef 0x114a5fdc2010aa1 0x13da5fec415072e 0xf841ea4195832a)) (q (w 0x104c0528b2e97ff 0x2845674c01865a 0x1a0436c4acf8152 0xc2c2858b5a9807) (w 0x23de07788f6980b 0x15642b888b30fa9 0x30261858514980f 0xfea605c3b707f9))))))))) (q (q (q (q (q (q (q (q (w 0x156c4594c0d876e 0x30462ad8928981f 0x304e19183cb0819 0x100a481c8c11205) (w 0xa5a60ac43f12ca 0x2e432b45eb8bd6 0xff401483170ac2 0x1cec1db8c0d0a7e)) (q (w 0x1f2420b842d0f8a 0x2f7218bc77f0f7e 0x8f40d58561067e 0x16b425384a90a5e) (w 0x29ac22e84bd0dee 0xd5c27983170902 0x281449e898f06be 0x1ed434086a1133a))) (q (q (w 0x23743828add0e0e 0x1efc3e487d3090a 0x147c3e68bc90efe 0x146c3e887cf09f6) (w 0x8f63eb83af0f86 0x9bc182843317b1 0x8f63e38bc9047a 0x156c5bc843b0f69)) (q (w 0x1f1c28d87d1090a 0x2b7449e8705133a 0x147c3e6823d0faa 0x1f5c1d787c30f9e) (w 0x10ac5f988b2862f 0x122c28d8bc9082e 0xebc3e187c10a3e 0x1f4c137823d0faa)))) (q (q (q (w 0x9bc1828bd9062e 0x8f65e483170fa6 0x291421684691711 0xc5c60787d4862f) (w 0x2f243e587c1082e 0x12143da8353047a 0x1f3c28f87cd0fa6 0xebc3e1851b0fae)) (q (w 0x1e7c19e804e8877 0x10ec240845d08d2 0x1f343e984850f6a 0x1f0c28d87cf0a3e) (w 0x8f421b87d7075e 0x1cec25f8ad2809f 0x1f3420b84330faa 0x1f0c28d87d10a3e))) (q (q (w 0x13e027826f075e 0x8f61e383230819 0x120422e897f0ded 0x1f0c3eb851b009e) (w 0xabc59a404f875e 0x14fc2ac85bf0877 0x1f3c3e6899d090a 0x1f141db851f0e0a)) (q (w 0x1f0c219842d1226 0x13c3e087cb075e 0xdc437187d48ac3 0x98a371c7d30f3e) (w 0x15143dd86f78402 0x1f1439d83b704ee 0x4ec13586e30856 0x121425f84a90b2e))))) (q (q (q (q (w 0x1f34350899d116e 0x1f5428f87050f9e 0xebc3e187d10ac2 0x146c20b87c70fa6) (w 0xa9a13bc3af0f86 0x3ac10087bd0876 0xedc220854501c2 0x1f14346899d090a)) (q (w 0x237438287cf0f9a 0x11743e3851f17ce 0x12043af87d31226 0x1f0c3e087cb04ee) (w 0x168213bc04f075e 0x146c13b443b8b6a 0x1ea213bc3af0f86 0x10ac28f848b180e))) (q (q (w 0xebc3e187c1082e 0x9dc137804f1792 0x9ac5e98a2a8ac3 0x15c42d287a90aa2) (w 0x9dc137804f1792 0x1f0428f848b0ac2 0x1eb2371c3af0f86 0x10341d6843f06a6)) (q (w 0x301a3d6c3231826 0x1eb43e287a915d6 0x1b8c3ea88dd0d1a 0x120422e851f0916) (w 0xebc3e18bc90ac2 0x9bc02787c70f82 0xebc3e1851b04ee 0x7042c0895a84ef)))) (q (q (q (w 0x29145ad85150266 0x23dc1ce448b88d6 0x24545c48451080a 0x11ac240848b06c6) (w 0x1f2c5e4804f04ee 0x146c1d787c30f82 0x2e7a1d7c3af0f86 0x1cec21987d5082e)) (q (w 0x11ac24083af04de 0x1692027c04f04ee 0x173402742778afa 0x122e2e9804e875f) (w 0x19ea2b0c713009d 0x12142ac86e396ae 0x1f343e785bb163a 0x174c3e885190a16))) (q (q (w 0x9bc3e287d3076e 0x10cc522842d08fe 0x1f5c02787cb0f82 0x1f0c2b08417075e) (w 0x33414345618f8e 0xeb41db87c5081e 0x14d4242817b15a2 0x15c42be85b50fa6)) (q (w 0x1f3c2d083590ab2 0x14644b484db0f9a 0x244c22e848b0fa2 0x158424087c10f96) (w 0x1f1c3e183af0fae 0xa5a1d7c04f0e26 0x146c3e8448b8bda 0xebe1d7804f0ba6)))))) (q (q (q (q (q (w 0x115415680ab07a5 0x6f40d082d101ea 0x16642e987d10a6a 0xd9c2e085bb0afa) (w 0x10c41378b890702 0x1f042198a45085a 0x17343eb846b0f96 0x13c389804f075e)) (q (w 0x120423586f08ac3 0x13e2b083af009e 0x8ba1d7c3e90b05 0x1bc613182670186) (w 0x46a389c0eb0881 0x104a3d6c035014a 0x67c15447b5865e 0x23de0c381ce9167))) (q (q (w 0x24563ef83a70e2d 0xf2420a839708b5 0x2b4e14087f0872f 0x472575c1f50fd9) (w 0xb243f94b3580be 0x2d6e16085b296af 0x2de626584cd1405 0x2e7e0f181e50bb5)) (q (w 0xb7a5e4c37b0a11 0x4925e9c2b104f2 0x116a5ecc1e303ca 0x9141564bdd81ea) (w 0x543c24bf38552 0x1d82603c7e70032 0x301a607c47316ae 0xf842a74c07801e)))) (q (q (q (w 0xf841e84c1387d2 0x306612285be982f 0x28ca04ec09d0c4d 0x2a42284a3387ce) (w 0xf845574c1b88ae 0xc643378b1c955f 0xedc3ae8b1c8cdf 0x111c4b283fa8ebb)) (q (w 0x3c40768784983b 0x308645784a8983f 0x2bc2603c7e7180d 0x12aa578c1e9097e) (w 0x1542462c597118a 0x682611c21f0aea 0xa92612c2a501e2 0x265a613c2a9014e))) (q (q (w 0x24ec22a4c2981d6 0x30b627c83849857 0x17a25d4cba90b41 0x13ca5e5ca4d1796) (w 0x1b4c29f4c2f89f2 0x30ce123822c9863 0x1eb620687ad0825 0x150261ac3e708a9)) (q (w 0x71c27946d38da6 0x232c4fd852f0952 0x73a61bc5c5131e 0x30d41884c398c4a) (w 0x30ee0628a3e986b 0x27de2e2827313ed 0x6f461ec24505ad 0x310615a89f6987f))))) (q (q (q (q (w 0x24aa621c25f0559 0x24b4171492b84e6 0x311e5ff8412988b 0x47a624c32f1486) (w 0x91c1154c4b8146 0x16ba626c5570a9e 0x24b416f4c4f8a02 0x31461a48336925b)) (q (w 0xf24629c415081e 0x315e1e3855698ab 0xf1c2a782470aad 0x3164115855698b3) (w 0x67c5c04c5b878e 0x24ae2e2892a98bb 0x24b261aca491869 0x3112496c5c5139e))) (q (q (w 0x273414b4c5f84e6 0x318e15a82e098c3 0xa4a4f6c9ed0529 0x13d2632c1cf139a) (w 0x31439c49cb9396 0xc4c2564c678e8e 0x31ae194831098d3 0x992636c3ad0a89)) (q (w 0x5840978177045e 0x7a40e64c6f9746 0x51c09f89b898e3 0xb244848a2298e7) (w 0x31de242853e98eb 0xe7263cc1eb0e31 0x1cc4dd4c7b889e 0x14ba63ec1cd03a2)))) (q (q (q (w 0x169425e85590bae 0x262c44045d78b4e 0xba4331832098ff 0x32064df85428cc7) (w 0x94a641c6250399 0x147c4384c85841e 0x1bfe0f486fe990f 0x104a644c61b0399)) (q (w 0x1a4a645c34d0696 0x9241434c8d896a 0x2efa647c5a51566 0xcc6284c918b72) (w 0x2e8a628c415081e 0x2dca649cc6f0062 0xca461a4b73882e 0x32564ac8415081e))) (q (q (w 0x271a64bc5990b75 0x272264cc187055e 0x79c5d849c98322 0x22444e4889c9937) (w 0x3276403872d0fa2 0x327e07780a5021d 0x2402650c5710a9d 0xa9a651c0c90186)) (q (w 0x23dc1564b7b96f6 0x24ac3248201117a 0x23de0f485c50dfe 0x32661538c990559) (w 0x115a652c51f0d25 0x1a54653c3d307c6 0x2c00980d08d2b 0x32ae651810e9953))))))) (q (q (q (q (q (q (w 0x734149813b0ded 0x312a37bc6250bda 0x32b613382630192 0xa4a657c39908b5) (w 0x317a101c2030576 0x79c15dc5c5017e 0x32c623b87231536 0x2964659c51f14ed)) (q (w 0x32c66588145196b 0x1db415a81e712c1 0x2a4c087806f0e46 0x30c1328223014e) (w 0x143c2e04cb78b8a 0x10c452285831973 0x21ac2d385a308fe 0x32ee40c84bd097e))) (q (q (w 0x9f413c83bb18f9 0x18944df88bb0a8a 0x12a4353869f0ca6 0x219455384851976) (w 0x864434800f0a36 0x2a6c0f38bdb053a 0x99410080fb0e46 0xd4513815514b2)) (q (w 0x4ec65b879d02ba 0x248c65887e3195a 0x206440b885f14ee 0x296a34fc1c508ee) (w 0x21b2353c0c90186 0x3102513c8690ab6 0xdfc1b64a5b841e 0x64454989531472)))) (q (q (q (w 0x734037810f10ca 0x120453b813b03a2 0xfcc50985a09883 0x12142a085450ab2) (w 0x147c53a8a5910d2 0x11dc53b80a701f6 0xfce35382690402 0x73c11181911525)) (q (w 0x43c03780831232 0x1a7453b891707e6 0x22f46208269133e 0x9ac2e282e30c92) (w 0x1a9c39181e70d3e 0x219423b8cb10fc6 0x88c54943f388ee 0x1f8c0c886a704d2))) (q (q (w 0x32cc52c814510ca 0x22f40e881cf0276 0x1c8c0f382e30c92 0x11dc34f826b0b8a) (w 0x9a428f81609233 0x1f8c142810f014e 0x1c401e80b5017e 0x29dc006891900de)) (q (w 0x71440b879b10be 0x19342fb8a9b0eda 0x171439181e705c6 0xdc420b869f04d6) (w 0x206449183f3148a 0x8dc109491988ee 0x21a424285450a7e 0x43c07d828b156a))))) (q (q (q (q (w 0x2e43f185df0c5a 0xf405a83f5017e 0x1db440b879b10be 0x2a4e23b879d003e) (w 0x2a4c0388193039d 0x147c52c869310ca 0x24643ce8c170106 0xfcc20b8a4506e2)) (q (w 0x2a6c40c8a771246 0x17dc324899f117a 0x1c8c0f382e30c9a 0x1a7c13585c508ee) (w 0x2a9c5788cb487e7 0xfcc43584210a36 0x171434f826b1536 0x6d21f9c47714ee))) (q (q (w 0xb1c0c5806709fe 0xe7234fc1e7036b 0x291421983650672 0x1fc00589231233) (w 0x9c06c4a9394ee 0x22c04785e103a2 0x90408281010132 0x22f42f180b10586)) (q (w 0x17dc32585fd0c92 0x79c2e282e30c9a 0xf7c1fa8a7e8117 0x22c32f80b30836) (w 0x1684240855908ba 0x1e6c42f83a91526 0x2a6c0238819102e 0x219434f864d0bee)))) (q (q (q (w 0x1714171864b07e6 0x11dc3b6872303ce 0x15c459587a88117 0x1304045886a8167) (w 0x32cc52c84bf0986 0x146c553847704d6 0xfc401e408b94ee 0x121443240d987f2)) (q (w 0x21aa1fac4a707bf 0x13ec48780b3143a 0xfd4432869310d2 0xea406c8cb314b2) (w 0x2a9c045852f09f2 0x205c3cd885f0a36 0x1db453b83f3008e 0x22dc324869d1536))) (q (q (w 0x193c4c7864d0bee 0x79c2e2826b05c6 0x21a2045c4770e46 0x36448783f50166) (w 0x36627c84fd09f6 0x217c293852f09c6 0x1db402388170f36 0x17dc324869d1536)) (q (w 0xb8c327898f0c9a 0x1c8c0f385c504d6 0x21940458183097a 0x12841f9869308ee) (w 0xfd628d8aa68117 0x2872045ca770116 0x22c65a43f98b8a 0x171406c852e8117)))))) (q (q (q (q (q (w 0x11dc40b879b10be 0x219434983f5008e 0xfe44358cb314b2 0x1a7445b85f7131e) (w 0xb8c324864d0c9e 0x1db453b83f30b8a 0x11dc39181e71536 0xd2c19c40d9897a)) (q (w 0x15f40e180148d3f 0x11d426f85b50b72 0xd9403180570622 0x12042d283eb073a) (w 0x29dc03f89231526 0x16ba1b2c00b0d3e 0x7ec1b24a1d89f6 0x147c53b88190a36))) (q (q (w 0x71406c828110d6 0x11dc54d8a7707e6 0x147c54940d98116 0xfcc23b88190b4e) (w 0x22e06c808b14ee 0x147c52c84bf07e9 0x193445b83f914ee 0x1c8c0f385c505c6)) (q (w 0x11dc045886b0502 0xd2419c408b9536 0x22c2918a9881b3 0x22e4510408b94ee) (w 0x1714140842105c6 0x19403389b886cb 0x394056810080cb 0xfce242854080cf)))) (q (q (q (w 0x1c624dcc57115ad 0x74a53fc7f9074e 0x51449946218c42 0x158650585609267) (w 0xe52505c5d31139 0x2a4e42288890632 0x171a595c0f50551 0x310615b86d58daa)) (q (w 0x65e0cb85df0c2d 0x21f400a800f0ca9 0x31f607a82ac8c2f 0x58e0ef852102c5) (w 0xf52658c0f10551 0x288a65ac44b07c6 0xb96164846105ca 0x32de2a886f30e05))) (q (q (w 0xa9265dc0ab08b5 0xb3c5db4cbd8492 0x33061f183d0997f 0x116c524808506d5) (w 0x283650685809987 0x6841c1851d0a29 0x331647c85bf0b7a 0x6ec28a851d0341)) (q (w 0x331418583eb0b82 0x331e04081de998b 0x226a5dccbb90b75 0x2040874cc9874e) (w 0x32f61218cbc9997 0x33360bd817703bd 0xa222bfca0d0afd 0x56c0434a0d885a))))) (q (q (q (q (w 0x334634b8550999f 0x334e57e896d08e9 0x201a66ac52318a5 0x148466a4cd794fe) (w 0xf605d803c99ab 0x3366040807d0039 0x336e51a8039188d 0x337622d8a4906d5)) (q (w 0x30ea665c0cb1995 0x332c08e83c91986 0x30ee0cf80f5141e 0x1a2a661cab3050d) (w 0x2d0621f83131682 0x9a266fc0cd12a1 0x2ac1564ce182b2 0xf0e1e1831099c7))) (q (q (w 0x43a672c3811481 0x8b41534ce78066 0x33ae625810e99d3 0x33a2673c0cb19cd) (w 0x28544234ce98df6 0x1ccc2ad872e942b 0x33be28c869299db 0x1fa2678c5710b79)) (q (w 0xe9c3a24cf3890a 0x33de1c1851499eb 0x1d4a67cc2cd0549 0x156457a4cfb874e) (w 0x1cac1d3889095eb 0x1c3c1d3877699fb 0x20ea680c76919ff 0x33dc2df4d03874e)))) (q (q (q (w 0xd3458d4cf78b7a 0x169a682c5a30b4a 0x160c1f483071636 0xde43d84b1b9a0a) (w 0x16b40d7816d0472 0x1ec62e5852f0b5e 0x7a4683c4bf0a5d 0x342e26d85349a13)) (q (w 0x343629a851909cd 0x15f42e182490b45 0x34461ac84429a1f 0xcda618cc31094d) (w 0x344e1ea8b6b001a 0x167c0c1834d09d1 0x53c09182149a2b 0x2642ef86110c5a))) (q (q (w 0x73c14982970046 0x192445e88c7039a 0xa5a091c19105ba 0x22f446381cf0092) (w 0xb740918649042b 0x64410a41238322 0x18b60c884f2842b 0x106020803f1191)) (q (w 0xb4e169813305a9 0xb5628d851f09c9 0x233624288cd0e0d 0x345e3f884210e79) (w 0x346639c84210cb9 0x20406481590075 0x347608d8cac9a37 0x120268fc0ab045d)))))))) (q (q (q (q (q (q (q (w 0x3cc08d4d219752 0x25444804d2381de 0x1b4636885ae9a4b 0x349e234836708a5) (w 0x34a6206834b15f1 0x1512695c6930aad 0x34b61db8c0b1806 0x23ac07880ed1a49)) (q (w 0xd2c2d34d2f819a 0x30c4c64d31881a 0xaa40cf8c4a931b 0x10ac5194d33854e) (w 0x123617b848c9a6b 0x22a34bc2f70d2d 0x101c557408b87da 0x32461f58c90955f))) (q (q (w 0x145a65ac0a91969 0x3346514517893a 0x2fc61798bf09947 0x1c2a5d8c5cd1761) (w 0x1724321470b8032 0x288e2e58a228c87 0x3382605c4771815 0x11e458e4ce1819e)) (q (w 0x2eb61848bac963b 0x3422655c8eb1955 0x10bc6984d098b9e 0x34de4928abe9a63) (w 0x1ba2590c9871641 0xc3c5ef46e98b92 0x2fbe24b8bee97bf 0x65a384c4790e11)))) (q (q (q (w 0x262c6824197822a 0x234e2e788d29a0b 0x2b2a55bc5c9156d 0x11ec0104acb88f2) (w 0x2d2e2e48b4a8043 0x269a5acc5cb16b1 0x125450149a78b9a 0x1d7623c875c9407)) (q (w 0x305260ec4771839 0x124c5bc4c1588ee 0x31ce0898c7296f3 0xb92262c4930989) (w 0x24945ce42e58ba6 0xc5e2188316973b 0x2d1261aca0f1869 0x172c2eb4b4588f6))) (q (q (w 0x1c2e09c870a8baf 0x2f9a606c4771819 0x173464d442f885e 0x31760098c5c9937) (w 0x1e4237fc5d30dfd 0x11ec337479188f2 0x2e362e68b8c8cdf 0xb92620c5cd1881)) (q (w 0x11ec5ae42e583ea 0x2bc62e98af096bb 0x25da669c42d19a5 0x6ec28a4d39856a) (w 0x184226836c9a77 0x1bcc2c285509a7b 0x2d8e0178b629a7f 0x269a6a0c1591745))))) (q (q (q (q (w 0x35164068d438592 0x12a24eec06f13b9 0x2c5834d47890a 0x12aa6a4c10f160f) (w 0x29c1174d4b8632 0x8bc00681609a9b 0x212c18c888e845f 0x354612282649a9f)) (q (w 0x99a6a9c3370825 0x24f45114d55805e 0x35660ad8d049aaf 0x356e061822704d1) (w 0x43c13282471a99 0x3576061811c9a9b 0x357e39483a71081 0x358642483a70e61))) (q (q (w 0x228a6b1c0810cb1 0x13426b2c88f097e 0x12dc2a844d196ea 0x35a626a85a29acf) (w 0x35ae65681590235 0x35b644584bf113d 0x19726b7c2d10b7d 0x220400780150032)) (q (w 0x2e2e0618b8a9ae3 0x25626b9c0c3021d 0x35d600889011946 0x35de42c855b10b9) (w 0xa9a6bcc35909ed 0x89465b4d7b8142 0x35fe28685c09afb 0x2e8469f81570d25)))) (q (q (q (w 0xedc29f4d81844a 0x14342bf8bd69b07 0x361e25e85349b0b 0x2e82331c4230cc5) (w 0x22126c4cbdb02ea 0x362e440887d0ab6 0x14446c6c06d0385 0x77c12d82a48a23)) (q (w 0x1cbc1d388469b1f 0x18a26c9c8991b23 0xe9c4254d958756 0x5400c81209b2f) (w 0x1c2a6ccc499001e 0x6408d4d9b8432 0x367e1f285829b3b 0x22626cbcd970e65))) (q (q (w 0x1c3a6d0c89d0ab6 0x180c3224da3874e 0x369652284808c8b 0x156c3f84da786c6) (w 0x345c3f04da98fde 0x36ae2428b0a9a2f 0x16426d6c3eb1795 0x32ec1534daf897e)) (q (w 0x2c40324cbb81ee 0x40e0818101015a 0x2bca6d8c3c70a9d 0x8941524db3878e) (w 0x2e8401a82649b6b 0x366c1324db7844a 0x16f201ac03502aa 0x32d42df457f8afe)))))) (q (q (q (q (q (w 0xd2451b4db98d5a 0x28de207841512b2 0x302a1cfc39f0cbd 0x112c1e84dbb8842) (w 0x15fc60485809b7b 0xc46aa4c0999ee 0xc9e193839c9aab 0x160a601cc030a85)) (q (w 0x12a26dfc2250432 0x26fc2a046d38da6 0x30240df857e9b83 0x37161db8b449b87) (w 0x366a6e3c0c704c9 0x3726132826702ae 0x372e2e48adf0c85 0x1bd42208af50b61))) (q (q (w 0x2bd646e88c10d1a 0x99a6e6cbc70b61 0x159c0924dcf819e 0x2c7e2ac8b1e9ba3) (w 0x374e2d183af0b4d 0x15026eac20f04a9 0xa146cc46d18da2 0xf945794dd78506)) (q (w 0xa9a2c1c3af0b06 0x2c4456b4dd9859a 0x17c03186b49623 0x1d444538c749bb7) (w 0x117428d85230ea6 0x1d646eec7350b8a 0x42c1ce4ddf88d6 0x10346f1c4491bc3)))) (q (q (q (w 0x31126f2c3231456 0x182c4e74c458b8a 0x1cf40a28c4504d6 0x28ac39d80b5019a) (w 0xe1c2918a9717ce 0x1d644898a9b0856 0x1d0c3a68ddf1bba 0x269a6eec51f0e9e)) (q (w 0x190a6efc2c9139e 0x79c3ab82e1120e 0x1c3439d8ba90592 0x102c39c810f00fa) (w 0x171422e832b0696 0x290423383110e6a 0x1d643a1874d08d2 0x1d541e4844b08d6))) (q (q (w 0x11ec3a38a6f078e 0x377a6f3cddd0e8a 0x33ea6f4c7570ab6 0x1cf43868de9175a) (w 0x1d546f38413019a 0x119c1888735078e 0x11a4520846b0eb2 0x1d1c3a1874d14de)) (q (w 0x11746ee874508f6 0x37a61358d429bcf 0x37ae2d085a70ab2 0x5146d886970e75) (w 0x156c164892d0eaa 0x37ac3ab8ddf0ab2 0x2d4066874f0e7a 0x103420783290696))))) (q (q (q (q (w 0xc4452087591bce 0x11a423587470e6a 0x1d14537847b08ce 0x11743a1874d1bba) (w 0xfb40658c66925b 0x30c064873898cf 0x377e48e82dc9bbb 0x1d3400a80190e71)) (q (w 0x154a6f3c74d001e 0x186c16e4deb9576 0x3c08e461b839e 0x3c3ca4ded8032) (w 0x37be41f8019002a 0x37c642081450fbd 0x23926f9c4851b89 0x14d24e5c1911396))) (q (q (w 0x15c42d14df58b6e 0x37e62da84809bef 0x281c1294dfb8b42 0x83c24281450c5a) (w 0xddc1ec86ae940f 0x15041a1816f09a6 0x12a425684f70a8a 0x12140c88a07039a)) (q (w 0x18dc4fd88cb1236 0x83c1298633137e 0x6946c64633828a 0x281e03a88468d5f) (w 0x724f0c14513c1 0x3c3234d8d802a 0x37f643880150032 0x26ea30bc0190c2d)))) (q (q (q (w 0x171a6ffc147027e 0x5144464c839906 0x38c6394e018fe2 0x292451b84549c07) (w 0xd344524e05878e 0xda46944e078696 0x154c25880a3023e 0xfac3438db3114a)) (q (w 0x1ad4703831117e2 0x11545248a0f1c0a 0x172c38346b5878e 0x7a43668d089c0f) (w 0x382664482dc8d9b 0x23b4254855914e1 0x22dc48286a10b22 0x382e10f8b7094e3))) (q (q (w 0x962706c1e905c1 0x8ec0924e0f841a 0x35aa708c49702d2 0x15645d24e138186) (w 0x127c24d85a0974b 0x19dc2e68ae49c2b 0x174c2e8889a95cb 0x386627d862c9c2f)) (q (w 0x2c82573c27515cd 0xc0e17b82f50606 0x1bfa70dc2250aa5 0x6824fac27313ea) (w 0x4cc5234e1d8d2e 0x17ae2f58442948f 0x8ec2b58be90dc1 0x387e29b86f08477))))))) (q (q (q (q (q (q (w 0x7340e78023029d 0x536013814c9c43 0x38862ed86091c41 0x13da711c9fb09e5) (w 0x231c3598297168e 0x122e24585c6968f 0x2502712c417178d 0xa5405a8e2781c2)) (q (w 0x83c49388c71baa 0x38ae070810e9c53 0x24f442b85591439 0xb7c325851d19a2) (w 0x1fec15b85cd102a 0x9cc3a34a1d90aa 0x28763f08a1d1c5b 0x38be2ab86f307a1))) (q (q (w 0x215466e848518d9 0x384087807d18db 0x375414a8a77016a 0x231c4cf88c11c52) (w 0x173416f8649124e 0x1f8442c820f056e 0x1fec3f08e2d10a6 0x110a50eca1d0a42)) (q (w 0x215a276c5b309da 0x11a458b4e318a3a 0xe9c41c4b178616 0x24040558cdc9c67) (w 0x43c4a0808100fa 0x80454a8255016a 0x249c463829501c2 0x1d1c13982df0c92)))) (q (q (q (w 0x173450e82010fc2 0x291250ec7fb056e 0xf642b74e358a16 0x15be30485da87b3) (w 0x2e6a31dc1c10c75 0x256c22a8b9b8ab2 0x38e62b88cd09c6f 0x12fc27c89e90b21)) (q (w 0x18ec58a49e99a0e 0x7d44f4885b1c72 0x214c28e88570e42 0x287442e88150a42) (w 0x193c4c7864d116e 0x1f843a3827305be 0x18ee3fd876b056a 0x1f42908c6d10a5))) (q (q (w 0x2d40708a95021e 0x83c7148dd51402 0x231c4cf863b10b2 0x9cc16f8649124e) (w 0x1dac15a87e10e8e 0x2bdc494463b8ff6 0x15642b8885b1272 0xad450e885d0b7e)) (q (w 0x27a631d87fb0ed6 0x280453b80e11c6d 0x231c4cf88c11c52 0x38b410782df0c92) (w 0x1f8431d89e910b2 0x1dac15a8a1d10ba 0x15c42df463b8ff6 0x31b62e98e3093d3))))) (q (q (q (q (w 0x83c574463b8c76 0x34e60fa8d389c53 0x1474291885714ee 0x1fec3b5846b0e42) (w 0x18ee31d8a1d10ba 0x287632488c71401 0x176a31dcc6d0c75 0x7a45c642bd857a)) (q (w 0x12b41a184d298db 0x79c3904e378952 0x38ee64486769c73 0x1a6428084890c59) (w 0x8342ea85df0bb6 0x8541498203041e 0x50c09e88c70d66 0xadc33b8e3b0c92))) (q (q (w 0xe4c1904e3d8322 0x38ee7168e3a8727 0x38ec0a28e2d1c79 0x204c42a81911c72) (w 0x1f143f08797109e 0x38ee3fd885d0c76 0x298a71ec19110a9 0x6240c78143027a)) (q (w 0x1b560c886d49c7f 0x39060f4851910ad 0x390e42a8191039a 0xf662a083d90a89) (w 0x178c30286e1090e 0x157c2a046058bb6 0x121e34c8125090e 0x8aa722c1890399)))) (q (q (q (w 0x38e47044e478156 0x5142e888550322 0x392e15a876a9c93 0x39047044e499c92) (w 0x214c2e888550322 0x1f1442d89391c92 0x39363fd87e10c76 0x140c21e839106c1)) (q (w 0x19ac244862d09ee 0x298c2ef85e10d32 0x1acc10a88c1052e 0xb7430d8649118e) (w 0x390410ac20d041e 0x50c09e8e3f10aa 0x1e5c42788131c9a 0x24e472488530ba2))) (q (q (w 0x1f8431d87c510b6 0x64447e43618ff6 0x24e42e8836110aa 0x1fec31d87c510b6) (w 0x1f821b0c7fb1c96 0x85442a43919c5a 0x38240a28143027a 0x1f843cb884f1026)) (q (w 0x13243328392842b 0x298c2f084a9095a 0x95c72180bb10a6 0x63c0c48e3f1bbe) (w 0x8344af8483042a 0x1e5c42788130402 0x1a7449388bd0fc2 0x83616e86491182)))))) (q (q (q (q (q (w 0x83410ace3d0525 0x83616e8649118e 0x215c1008cef12bd 0xb6c32488c7042a) (w 0xe443a3820d0ba6 0x38e471d87fb1c96 0x83631d87c506c2 0xb6c32488c70429)) (q (w 0x1f8410787c51c72 0x83442c8e2d1c96 0x83631d87e10ff6 0x99210ac48d0975) (w 0xa143cc4361996e 0x64414943938506 0xa4c04c82308993 0x91c58d4231852e))) (q (q (w 0x12142a245039a0a 0xa345e484f28c37 0x13941a685a48c77 0x2dc2332cbb30afa) (w 0xf6c2b6466b843a 0x142247ec5910b2e 0x7a44bb4a6396ca 0x377e725897696cb)) (q (w 0x121456e8a0509ed 0x38b625e8df69c13 0x38ee2f186b11c6d 0x38f6122824904c5) (w 0x215a71fc1f50e41 0x294c2d74e4198da 0x390e71f885694a7 0x39267258a95052d)))) (q (q (q (w 0x1434522839312d1 0xe4e40a88510a16 0x1bc2059ccef0165 0x2a544c94e4d82a2) (w 0x17144c9c2e10c92 0x27cc2404a958322 0x1b3414087469c9f 0x394e58b8da49ca3)) (q (w 0x11ac40a8851162a 0x146c72087c49cab 0x7a454a4e418a46 0x395e3e2885710aa) (w 0x271c72cc0750e41 0x18c472dc2b70b9a 0x1f1441c88550322 0x397642e851d0a36))) (q (q (w 0x397e41c83a70e41 0x21540c88e391cb5 0x146c3e288391cc3 0x39843e24e638a3a) (w 0x217472088390a3a 0x2e343fd4e418ff6 0x390442b8e3f10ba 0x398c2918e569c83)) (q (w 0x397a72bc2b714ee 0x186423e4e618a46 0xf741a383791cb6 0x288c0c885af0a5e) (w 0x39843e2885509f6 0x192c327893d131e 0x173442788131762 0x38fc72b8437056e))))) (q (q (q (q (w 0x21747208e5d10ae 0x377c3fd447d8ff6 0x377a720c85b0ba2 0x147442b8ddf8ba6) (w 0x1af42f68e489caf 0x64442c848509ee 0x214c42a80b306b2 0x146c28c83931072)) (q (w 0x1fec426847d041a 0x64472589928167 0x2cc42b85d310aa 0x1fec7208e570f8a) (w 0x147442b8e3f0167 0x38fe71c87c49327 0x390a059c0b31326 0x264e7208e3f0a3a))) (q (q (w 0xd4c37b86bd09ed 0x12142408b890b3a 0x64415788590af6 0x21542e08b150b76) (w 0x14641c987c510a6 0x11ac10687fb0a3a 0x38b6716852e8def 0x1bdc42b8ddf0ff5)) (q (w 0x1bde23e80b31326 0x377e72c8e4b138d 0x16642404e3f9072 0x390c1c985350b76) (w 0x11ac4c986f703c2 0x2ce23e820d0166 0x20e442a81911bbd 0x171428e851b0f8a)))) (q (q (q (w 0x21547258a948727 0x1bde53b85230f8a 0x12142c8813f0461 0x231c5a388b7039a) (w 0xb84324864d117a 0x17042dd82af0ab2 0x12fc72884f909fe 0x93c427851f10a6)) (q (w 0x1f140c885c5041a 0x215c37b846b1cc2 0x11f405988550726 0x1f140c88e3f0ff6) (w 0x215c2e288551cc2 0x264e3fd80b30726 0x2d1c4c78a570399 0xb84324864f117a))) (q (q (w 0x215427c8e4b0322 0x147c72a87c510a6 0x216c72f846b0a46 0xe4c42b86f71326) (w 0x2cc2e2847d0ff6 0x390c28e86308727 0x2392059c0b30726 0x1df21c9c19118c2)) (q (w 0x73a23ec7790ab6 0x6f416b46f780ea 0x264e0f389e28ff7 0x278e1538a190559) (w 0x100a50cc5df17b1 0xb8a52bc2e905da 0x31861388a9583e2 0x1da2165c6450595)))))))))) (q (q (q (q (w 0xc644ef46458592 0x38fe26f85a69bbf 0x36fa5d2cba50a85 0x32442d24e4187d6) (w 0x230432489989c87 0x1c5c139870c9c93 0x273c569873c9c97 0x4e400a8dec95a7)) (q (w 0x39462b887a89bdb 0x9fc13d82c70249 0x39560f488db05c2 0x185a72bc3131819) (w 0x1d44e3461790fa 0x1e4272dc1e7138f 0xb3c6bf4e5d876e 0x1cc413a87169aff))) (q (q (w 0x1ddc164889c9cc3 0x205c3c888249cc7 0x26c2ea4e6585da 0x1dc1c58443087e) (w 0x804574438b80f2 0x20ec07587689ccf 0x125c249858e9cd3 0x325e2858c969cd7)) (q (w 0x4ec736c26b04cd 0x169a737c1d105c6 0x4847174e7189aa 0xb7c46d8e629ce7) (w 0x546cd8dd89ceb 0x3c00c8d8c9bb3 0x1dec16488a29b1b 0x27564ea88949cef)))) (q (q (q (w 0x2fba73cc2b50e1d 0x7a45734e7b868e 0x174c5b24e7d8ba2 0x39fe342843e96cb) (w 0x3a06349815d0241 0x191a741c3190959 0x169a742c0170036 0x13ec4224a139426)) (q (w 0x9d44244e879086 0x35c2745c7df1d13 0x196a746cc0704ea 0x3a3e00a800f0032) (w 0x5400780190cb1 0x1e6c40b88c89d23 0x20a44644e9390be 0x35a274ac7ab10ee))) (q (q (w 0x13746fb4e978aea 0x3a66037839c9bef 0x168a74dc3b10cad 0x6dc6f645498a92) (w 0x3a7e0a28d469d3b 0x225444f86331015 0x2252750c83110fe 0x3a8e44388911b5e)) (w 0x200c4038daf1015 0x1d4b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(16,103375480398456633684475911),(26,68915671629080378624761991),(30,25577393810342749760629556947743772732714110763015),(32,16617053857904990317674203731435069449),(39,11677712430),(50,16616688715103144019930474951534026758),(51,85837127803408787347546131),(69,14630510679),(78,282280555164959807612756787240),(79,130869245464505973024653331),(89,14362820694),(108,1035947225669755014),(129,3166841946425577600608726120151796729356886022),(136,80273610948643),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,1427402879245769241826668788674593764768342050),(146,14905419600110310195234),(147,873791246241448070),(148,873793445264703622),(149,873797843311214726),(156,107214464712872),(165,10846928735012546469894),(166,10847144907794660253719),(167,10847144912192706764806),(175,819750800968704134),(176,1035923583082487942),(177,55012618834602977764950150),(185,127243279689435022388150280),(202,13355924648406880313355),(203,163425616307353245215308726278),(204,2150183021712667094620374800023562),(208,95669055742090),(209,102266125508746),(210,102266259726474),(218,1032476148866230692937556271121),(253,16107577518),(254,101717040857265),(255,131953543487656),(257,11585118260682304167978),(262,117660227911766),(265,11289668611578937106450),(266,1089998668676251814),(267,11289920815357093109778),(277,837769598330101906),(278,1089971177462849682),(279,599232499111751435999570624679),(280,52174511276858908223245567086349860904),(285,2434178864865948503441732438204450),(286,8966104026902922125513),(288,126034796609696959604080660),(311,133604085973038),(315,1139547609419415733),(328,7505387856700126030729720984199195),(332,4722789853673566847002),(349,3505273217412187340825),(350,960671695881713977011655163933),(357,2515266397298923014271456770277404),(361,16912982202),(362,128106997809320),(370,37783101309053011734274065),(371,80273610948675),(382,14499591248083033849922),(385,138555110088899),(395,75264561522083467676434626),(400,12027664488512367419398),(403,932356187030143111),(409,1035945575865450695),(410,977398780709625990),(411,1035941177416278150),(412,1035945575462789254),(413,1035945575865442438),(423,1103501219409182857),(426,2332724719933924086383570313297926),(432,76171477315281164491440278),(434,36574175471426185153871897),(437,113263389532298),(438,119860459298954),(439,119860593516682),(446,1630361895557636173),(452,13355929156955920785479),(453,64640729241524933835080174279869087759),(454,2332742054721694262400277683683342),(456,117659958689849),(457,32340979549718945017839630),(459,66196621656182437750923407),(463,123314603015258981706301506),(471,1135041812513890484),(481,68916704768357243050016915),(487,1089990970954121427),(488,981902380739747986),(489,1089988771796639890),(490,1089990970819895442),(492,921139219441970303187357696050),(495,981847947598389338),(505,13651113095330943262770),(506,981902380403392607),(508,113643491624267574021652505),(524,122408203798455938494070850),(526,14497194187),(532,9187505488733838868674),(535,9187568539678377894089),(541,9335174027911947329752),(559,136128400889713847613745612530154444308486),(574,1135040155125456924),(579,549957784193497929607120731413282958934050),(580,194621209362531),(581,4722789854223926640666),(582,1982691),(604,1040450275608158358),(610,2454431560583041301546289728946210),(612,11585037196439035723823),(615,2271889873848535090615370251567138),(616,2434149150677748454006948261855266),(617,13282196226605859799080),(624,1117024664621465800),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,1117024664621220008),(629,20106865613482366968483541731550371862),(630,517286689427102108695301729244003095109658),(641,5111783787408652626005323712716967),(644,13429788193594314162220),(648,623994322876126891871718162570),(649,138554573168812),(650,131957301805228),(651,138554371711148),(668,136904768422005),(676,9187573050975391776947),(688,767588415002580724163533004850),(693,13724918087124272185396),(694,13724936101522781667380),(695,10884029392041627942946),(697,1121529913046376658),(703,9335169527061367193780),(704,1117027414004367540),(705,9298262528113656627335),(706,1135043461982617780),(739,28992077918),(746,14351864145614343323654),(747,616559428347343398083389521968),(748,14499438098204019736582),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,20771479611374824904953459660200058906),(755,101717040849064),(756,75264635363109006095352008),(757,232760536037143348928926007322),(758,3547451),(759,4908912629093553817875230354702358),(760,3186959),(762,14499591230488700059682),(763,3449113),(764,3547417),(766,3416349),(767,3547421),(768,127008090284167),(769,14794739135668052885538),(770,4125806661722910743014263376384913609589063714),(771,3187015),(772,3186983),(773,1139547611231617208),(774,3219763),(777,977398780709626007),(778,623997044361353740367232049351),(779,1089970077414260850),(780,14647165200672710262850),(781,13651108587333000773682),(784,4722789847075960176654),(786,3547439),(787,282280554095039643588122443794),(788,14942313105852063088706),(790,13355929156955920621615),(791,80273610948709),(792,117659421892657),(793,163354646046384696539016463816118745096239),(794,113812540940383),(796,3547447),(797,60487216347533177735584826015986638892),(798,1026942225773822146),(799,113643749955257344492765209),(801,14020088512500852293692),(802,113258086907965),(803,1035908187906162790),(809,3547457),(810,1089951383434608754),(811,2028448957264014187361744988487686),(812,1080944184179867760),(813,80273610948636),(814,1116972981198831736),(815,15052993570294320398402),(816,80273610948714),(817,20106601897586539520666268628722851846),(818,626472924366146514227314466984),(819,1139544860908953803),(821,1139544311555612853),(823,284757342233196325944452268046),(824,3481935),(825,3514703),(827,1441220604195176496),(828,2810177),(830,3449175),(832,3514711),(834,2842945),(835,133605831188693),(838,3514715),(840,125903880405126),(841,1884387),(842,599229175598864247485581377675),(843,1859759),(845,282281160218219458583758716934),(846,3383655),(847,1049465171377447046),(848,3449191),(849,309517654766519300482801418300),(850,2941275),(851,8043744287073070301279),(854,136355885244595),(855,584369360696313373854480572554),(857,3383659),(858,8966167083895043580058),(859,35063092006408789468790858),(860,2974043),(866,136355885326525),(868,13651153631026661179442),(869,3088753),(870,38690090848700109735526447),(871,264948790558054204299589271594),(872,316950433269082905973854011442),(873,35063091988392191935791142),(874,38689574254271261716135983),(881,1544798451580813394),(883,14056963983500848717912),(884,37783396492986990253768733),(885,8486331036855090684078),(888,8929061902373466046630),(889,133605831123122),(891,11142189231282564972561),(892,824256598411174023),(893,102816753819802),(895,1441214006856900633),(896,101167352135815),(897,1135043461982617785),(898,28186771550),(899,28455207006),(900,38689869442725882091987023),(901,1026919683100868776),(905,104575551798932480008347677),(910,3505291234010257047581),(924,80273610948632),(942,284757342233196325944452268058),(960,1441222253462618141),(962,819735405792378934),(964,837749804301860922),(967,23287824478),(968,4722848418613416312911),(970,927821796849270862),(972,963869287847886934),(974,981864992377716826),(975,918844286824349742),(976,9297942706013082640430),(978,990912328303329419),(980,9003105606939157643476),(982,7969961822627082592394),(984,34714767393885933500583382057903757640672481845282),(986,972895730904776839),(988,1135006073687965820),(1021,138551150149809),(1106,1094495120471548102),(1107,11677868081),(1108,196819561537603),(1109,196819561537571),(1110,136347495833649),(1111,2941249),(1112,1364621477110136854),(1113,846779546028163211),(1114,1139544862251253964),(1115,3449209),(1116,3088705),(1117,1441214009541328913),(1118,3383599),(1119,13872496542763753201752),(1120,27717009502),(1121,4722911482202540408888),(1122,316949223900487379383126261798),(1123,3383611),(1124,2028448957264014187371642338213922),(1125,3481959),(1126,38689869460746878073749542),(1127,69519986937908557633470598),(1128,25301090398),(1129,4464634545523806421080),(1130,100615380738099),(1131,11142297321521979711530),(1132,103366642720795),(1133,1441222257086496815),(1134,28723642462),(1135,136347495407675),(1136,131948912025659),(1137,100617260548135),(1138,11142315338119512449038),(1139,8965991420966902775942),(1140,8043712770668483002454),(1141,118209782169742),(1142,1396182408629731366),(1143,1121529912375042229),(1144,837771247731761298),(1145,316949224232551299505336025136),(1146,309521583996834513706558095408),(1147,3793191915570621799613903627534350),(1148,139104596893867),(1149,2629947),(1150,7627107077052457967525339045756980),(1151,1139547611231568050),(1152,963850593868234838),(1153,38690090848697360352739384),(1154,3449143),(1155,3121473),(1156,209465555517488),(1157,3383643),(1158,3416379),(1159,1135026967227105375),(1160,1134987379708313724),(1161,1139536064882999490),(1162,113261912399926),(1163,119861129502799),(1164,41376886887580596464314816938462240902),(1165,3481903),(1166,1445681871819423758),(1167,16980418746),(1168,981902378725531702),(1169,125908712865887),(1170,14765744323),(1171,3383607),(1172,544999332492312632),(1173,3505129099475332309014),(1174,14831837208),(1175,16980418780),(1176,3383639),(1177,38689426680315922522431502),(1178,1544761063621574670),(1179,1117010361103884343),(1180,1117010367546572857),(1181,9335079443522806939842),(1182,3416445),(1183,9187573042176412975271),(1184,113811198787734),(1185,14315123807345938333762),(1186,16980418748),(1187,133606032556210),(1188,103366643826827),(1189,842270997189091467),(1190,120409073827982),(1191,986407080079573139),(1192,7932924192900087103622),(1193,102814740168794),(1194,96217603424395),(1195,102816082477195),(1196,14430003350),(1197,139104597270716),(1198,2580791),(1199,1139547611231699122),(1200,4722636725238720937998),(1201,3416411),(1202,2842967),(1203,1139536064547455170),(1204,9335174030109896622264),(1205,136353804197974),(1206,1139547611231748312),(1207,1544791853705510950),(1208,990912328639307915),(1209,8929260079443331440723),(1210,16911933499),(1211,70375052902448),(1212,68725785362461),(1213,126456320278589),(1214,133053390143549),(1215,138550142541870),(1216,16912302141),(1217,13208413754460270542886),(1218,783706608773414958),(1219,16309330130),(1220,972895731307430035),(1221,16711983288),(1222,102816686727315),(1223,3481969),(1224,309521584070648513799190675530),(1225,11806492734450561310737),(1226,11585037196439035699226),(1227,94905289007684416478355482),(1228,1441222253261217809),(1229,31133344988682524920258574),(1230,3449203),(1231,3383667),(1232,3039553),(1233,101716705263788),(1234,209465555517496),(1235,563013731270230072),(1236,1914089222441615402),(1237,2842935),(1238,103366643761203),(1239,103366642786347),(1240,316950433453554850310979813432),(1241,4722636731286236299290),(1242,3505147117172510924826),(1243,1035943925054292115),(1244,9335174031210079281335),(1245,2170465435547780508135207559380998),(1246,113643749955256794804297784),(1247,3416435),(1248,316950433453550335714759475250),(1249,11142315338119445266446),(1250,136346555850807),(1251,38688541083474148775510033),(1252,37782879894063338901086222),(1253,32644945066125572801159182),(1254,2580783),(1255,16643465271),(1256,4722636731286638903322),(1257,4612113892831339560986),(1258,1116994973847191595),(1259,9335151511562272547020),(1260,120960977617083),(1261,11437445227251558113302),(1262,10334953487),(1263,13208332681418425950255),(1264,31435871654542306642878486),(1265,1135009922515615898),(1266,113643749955255696299327544),(1267,139104597278781),(1268,1139547611231649980),(1269,792358097817877920942008238136),(1270,18136064262251954405949466),(1271,34760122461037761619271706),(1272,136352528539703),(1273,1117027414004408500),(1274,4169211886128809058326),(1275,3505151620222382448662),(1276,990912328639144083),(1277,3481963),(1278,139104060407989),(1279,76473708765686722736128212),(1280,11585073225236054728730),(1281,2535581007851665260734022372622370),(1282,3416427),(1283,8929151935873978343439),(1284,1103514963975757970),(1285,138554572284028),(1286,977399329055998120),(1287,14698438810),(1288,13873054995715153657912),(1289,108208048306936699987705926),(1290,9298248997517256466510),(1291,16980336856),(1292,2028404384168196360188290012364806),(1293,16107552817),(1294,11843327642267988451354),(1295,16106528815),(1296,113643491664804369251631160),(1297,14020088508102268911676),(1298,14765695187),(1299,9298249004114326233178),(1300,8412683686994054316182),(1301,118211393167510),(1302,1745107),(1303,124806851911818),(1304,8412701704691434193090),(1305,8412710713540291920066),(1306,118211594215559),(1307,8412710711340798935190),(1308,113813010833543),(1309,972895728220422279),(1310,118211594494102),(1311,120406590775438),(1312,1026940026482163906),(1313,968389382498336903),(1314,1121521666105114818),(1315,16644513965),(1316,120410617782426),(1317,1026941675749605570),(1318,76171514204269013838266580),(1319,930969599781064652067789275161),(1320,120960709189783),(1321,940909693458729988911014944828),(1322,136903694032953),(1323,1540282755446235158),(1324,1035947775424774239),(1325,34760122461037210118594582),(1326,8486326530506415587462),(1327,125908712800351),(1328,21270183513565901537836806884918157372),(1329,2515296122368525333366585419956258),(1330,8965959893570152513674),(1331,1117012568180719711),(1332,8043708237934213775455),(1333,9298280542513307254996),(1334,981897980679020598),(1335,119860592631832),(1336,8539496120686536751460354921783334),(1337,131956025802831),(1338,1094477526070509718),(1339,119861130412127),(1340,5132043909859618862610184064745644),(1341,125908444364895),(1342,7896134285344537362527),(1343,113262180835386),(1344,1094477526070542490),(1345,132506990739505),(1346,9335169527061367455961),(1347,990912329109119178),(1348,117661570195551),(1349,117661569466463),(1350,117661569376272),(1351,963883581632667694),(1352,1080981572138434655),(1353,6774919088359350094984720541106190),(1354,1441222253261168657),(1355,11677581361),(1356,981902378188660782),(1357,119861129502744),(1358,492776057086134444686587787384899244269583),(1359,842270998531358858),(1360,1035858154019414040),(1361,940872212958198064136441004061),(1362,1121530462131003561),(1363,1080983771698561119),(1364,134705007009964),(1365,963886330949066886),(1366,1094495120471548054),(1367,119861331779735),(1368,1094498968963555482),(1369,136905573990569),(1370,1094498968359362743),(1371,4612231017210527285304),(1372,4722789871818260496410),(1373,116011027513491),(1374,136903627784342),(1375,8117553796213143863490),(1376,175930249510941),(1377,2028466291749516060052333485178886),(1378,120409141239986),(1379,13356005721448725102666),(1380,4612231017759879962649),(1381,32342381650910976496230442),(1382,134702725243050),(1383,1040449725315375251),(1384,287236849347507371761057022026),(1385,16644489273),(1386,1441247546860748860),(1387,1099011914909311159),(1388,102815746965565),(1389,1117012018962473160),(1390,27918336094),(1391,25569525854),(1392,4722929496601989464156),(1393,113809789468811),(1394,37782916774041237999517744),(1395,576527279065587760),(1396,4722789854223926706202),(1397,1080963969751326737),(1398,238052656480285),(1399,4722789852024635015190),(1400,4464621029226359226415),(1401,118761685926023),(1402,4929066279031579845472555744329754),(1403,1802329),(1404,69521204589670402503540930),(1405,75264635363109006095343816),(1406,16711909591),(1407,623996742240588306150480822446),(1408,8486331036855090659496),(1409,1117013668229972168),(1410,15906570445),(1411,119859250946183),(1412,8117553794013985980554),(1413,13208413754460270772294),(1414,950360688727310483),(1415,1121529913046130869),(1416,73450582312183786861117594),(1417,1121530463808970968),(1418,1139547611231781084),(1419,1089991520709894349),(1420,145657470096019569166547312004427082432546),(1421,5111783787408652626005323712725159),(1422,103367400792108542938767439),(1423,9039481125595769438268),(1424,9298276039463033012434),(1425,7302553858654636807934968194465862),(1426,75264118741673954950840514),(1427,69521167687175055829696706),(1428,133603012305043),(1429,120409141239978),(1430,9335151509363786055874),(1431,1040450275608510671),(1432,118761685827719),(1433,16711909589),(1434,873792346357121158),(1435,76473598058191879439843384),(1436,60154260313955814260865013033078472780),(1437,626472924366137526820678467778),(1438,842273746773524627),(1439,1040449725516931207),(1440,492728548786953075409384194062),(1441,238052857839672),(1442,2170475350252355925755882562535503),(1443,1022604971449958754996294475818),(1444,9187577545778120958135),(1445,4612231017210325631005),(1446,70375052902456),(1447,626472924218563573681246240962),(1448,940909693458729988909940834361),(1449,972895730502123655),(1450,13318846477486608433158),(1451,1135007165749575709),(1452,37783101309055213106495517),(1453,114852675792881974466011165),(1454,284758853980834210783664201807),(1455,103366642786331),(1456,3039579),(1457,118211594018951),(1458,62128715694127),(1459,114852675792886373922201692),(1460,118761684885575),(1461,8929206035155875692742),(1462,8929264583050610270409),(1463,1139544311555875029),(1464,1139544311555596466),(1465,118207567044679),(1466,13318999609771288756258),(1467,1040450275608510665),(1468,2535600816102142132265419658395682),(1469,9334894772295564476554),(1470,76473524199153047258488986),(1471,1040450275608289415),(1472,8929066404872709161106),(1473,68916704772860842610278535),(1474,7708108006276379245455877534613533),(1475,226507985715248),(1476,8929215044004330766538),(1477,101167351947411),(1478,68725785452592),(1479,626472924476854024459007885506),(1480,1139544862318362829),(1481,8929188018558074314926),(1482,213862662848611),(1483,626472622208528150652499165389),(1484,138553297944777),(1485,1666466566462398514),(1486,73148129640483477639512268),(1487,14315123789751940145186),(1488,1094477526137757862),(1489,8929061901822569136274),(1490,111834825621627465345155122),(1491,136905574121529),(1492,76171514204269013838307544),(1493,623997044361412295409798979800),(1494,9298280542513911234761),(1495,1441222257891827768),(1496,175930249535536),(1497,1139547610493149365),(1498,1139547609687875765),(1499,8929070911221921120426),(1500,139104597278893),(1501,4722888963654916227154),(1502,120410281820243),(1503,1135041812513849533),(1504,1121523865061089449),(1505,1121523315305275561),(1506,97318457401512),(1507,1769565),(1508,1639378441600868396),(1509,5111783787408652626005325860470984),(1510,130306826453197),(1511,626470808413911806794144604354),(1512,626472924476817990714052501698),(1513,1441222253462593561),(1514,1094478076094898330),(1515,1139544862318100653),(1516,14905419600110645796898),(1517,73450729886136926427529384),(1518,120410617757883),(1519,9335174029561080512725),(1520,9187564044322335940742),(1521,8929215044004330725581),(1522,13651153627726985224245),(1523,8929206035155875651785),(1524,15089945614031377539106),(1525,13208413748962376736809),(1526,69520023853914703256535174),(1527,297140974714950986839901093940),(1528,1026942225639629000),(1529,102816485294234),(1530,1094493471136735379),(1531,1094493471136465043),(1532,4722911475605470642232),(1533,134156727894067),(1534,544759813907237043329574289551),(1535,1089990971155439762),(1536,1040450275608486035),(1537,1544798451580682290),(1538,9335169527061703000269),(1539,819754099772031030),(1540,76473708765688919074701484),(1541,12618090910408166268950),(1542,12618090910408166268998),(1543,995408229805039670),(1544,4612231017210124402744),(1545,133605831155925),(1546,27808651550416138681237526),(1547,981904030141407378),(1548,1139544860908757171),(1549,120960977551507),(1550,27506309415048039130251290),(1551,842273196279382070),(1552,1445712661903589414),(1553,1121529913046163637),(1554,6936818042713322913947),(1555,103366643761299),(1556,94905289007702009469853725),(1557,76472970792326687394119834),(1558,990904631520493677),(1559,1630433364417462314),(1560,35063091988392191936053318),(1561,1103514961828012178),(1562,8412701705241055789210),(1563,8620303888645783627377463232553007),(1564,1950085030084952078),(1565,986406528444915883),(1566,138551150141612),(1567,138551150141617),(1568,563001634427650090),(1569,6899906535768877908119),(1570,3505133605823738855446),(1571,73148055835491134084399250),(1572,73148055835488931839885447),(1573,873796744135131270),(1574,8966135548799832473746),(1575,114852675792886373519163437),(1576,8486470663288824971407),(1577,8486470663288824971398),(1578,69521315270132641979064454),(1579,1094498968963571890),(1580,1094498968963571893),(1581,73450582456316567458594962),(1582,8929066404873044705419),(1583,4722614207239979999254),(1584,1441222253194059793),(1585,1441222253462552605),(1586,18136064235226508149735438),(1587,118207634554904),(1588,1612398074918617126),(1589,69823878766432928203858114),(1590,563012082136997935),(1591,599232499111764944048062873734),(1592,1360149213027319846),(1593,2089335797133173826439968242941962),(1594,38690238422652148917862429),(1595,13651113095330943262802),(1596,837731656990597167),(1597,8080624277618901082254),(1598,120409074057386),(1599,15369437304),(1600,1878064824006098994),(1601,4722789847626051567654),(1602,11437499272096421175334),(1603,15369625702),(1604,1445681871819456550),(1605,128107534688406),(1606,1859783),(1607,1121530462130905270),(1608,134706416558269),(1609,599232499111764944048062873743),(1610,69823878784448976383066262),(1611,76473745654669620723523789),(1612,56523849801498869098733582),(1613,1441220604195102737),(1614,76171181910642214310764558),(1615,120410684416142),(1616,1139547611231699154),(1617,100615448510550),(1618,1859791),(1619,73148092724475682144600210),(1620,117659959222411),(1621,824243403734728790),(1622,873799495061913738),(1623,986403781007851663),(1624,103366643761291),(1625,127008224493663),(1626,133055739748507),(1627,9298276039463032791218),(1628,1139531665762648237),(1629,986399381686542483),(1630,102816753819818),(1631,76473487157030168680571050),(1632,995415378779332754),(1633,9187577545776107536564),(1634,1139527816330961034),(1635,792729753094504583),(1636,1117024657036926993),(1637,118209245298823),(1638,833262149740863630),(1639,69823066965553753801965702),(1640,1099011912761753775),(1641,75264598433585463715070156),(1642,968389380350853254),(1643,131955221282874),(1644,96217066496016),(1645,73148055835466941607329927),(1646,986403780940742794),(1647,968374534997622918),(1648,968374537145409671),(1649,950362337122140307),(1650,8744783630964809621698),(1651,118210855911559),(1652,73146948904731627220058258),(1653,7158142929604531273862),(1654,1135040155125456912),(1655,1974499),(1656,1139547611231781052),(1657,8486321992267675230262),(1658,113257281159185),(1659,1139544862250991788),(1660,1139513522210095274),(1661,131946697130001),(1662,16106995791),(1663,16106774556),(1664,16107814940),(1665,981897976048467985),(1666,9187577558973266985127),(1667,111225898316026438285582384),(1668,13577348635934797389871),(1669,1121528814205739184),(1670,9150670557825929183400),(1671,9335174027362191507637),(1672,104576031423286146071388186),(1673,4908912642396202648349303235002568),(1674,131957033476281),(1675,1117010367546597430),(1676,9150242661980829327447),(1677,891813343278465159),(1678,7158165463545855164550),(1679,1089987120784113843),(1680,9298280542513307353304),(1681,986394982230483078),(1682,6752183951195412414550),(1683,986403780873633931),(1684,70428415467721786926940354),(1685,133606099534002),(1686,284755831186615783449415794710),(1687,7932942225440269975638),(1688,1121514518809747640),(1689,58639839069350577686372486),(1690,8412710713540292042946),(1691,990912328639299788),(1692,4722875441308544245777),(1693,131957301805227),(1694,121509726740635),(1695,9298276039463032750258),(1696,73146875099735434166681735),(1697,563013731270197277),(1698,76169189346985196162318365),(1699,13208386729564038815782),(1700,981886983415644295),(1701,13208337187767973437478),(1702,74055635513298410416554126),(1703,9298194954321929101383),(1704,851281496925184150),(1705,69521204589668203077222534),(1706,101167351849095),(1707,15385147569556775731260),(1708,75264635363083714307678375),(1709,133602945056915),(1710,7158160953349493571718),(1711,126457662546022),(1712,136353267253361),(1713,8855225365589321138288),(1714,9298276032309361516649),(1715,1099011915244781735),(1716,1121530463808970936),(1717,7158165463547801387146),(1718,9150675058121249792105),(1719,9335151500564874297516),(1720,1116991675178483832),(1721,100615649910926),(1722,878302542450212950),(1723,9298249001915302977622),(1724,13355924648408021327914),(1725,846779546229465235),(1726,76171477315281164759933111),(1727,1139543211641364653),(1728,623996742166607659678502912169),(1729,13651113095330339184727),(1730,76473708765689468830515373),(1731,132506990280809),(1732,73450729886136926427553966),(1733,1135043461781430389),(1734,1026919682631073808),(1735,465521978879489530049099808910),(1736,133054732320881),(1737,133057014775922),(1738,122407908650548009623896081),(1739,138552290541681),(1740,124806650757288),(1741,8412557571359201657000),(1742,564559297457987292910505246854),(1743,1135041812513841332),(1744,9298249016208954138736),(1745,7583948828),(1746,1121521666306441410),(1747,75264044977220606118944962),(1748,9150675031733708955702),(1749,108203325485551235583762502),(1750,41875732793879927379801613684080050376),(1751,113643749955257346237980728),(1752,1099011914909573335),(1753,1094495120471548039),(1754,1094478076094898346),(1755,1094477526137757831),(1756,76473708765672976156090523),(1757,103367622207080622914215958),(1758,8154424767462272884882),(1759,9298262511619103187123),(1760,1878064824006230066),(1761,76473708765688919074701489),(1762,2332742055024220950795652145274959),(1763,968375087236792467),(1764,69823878640316744065187990),(1765,4612231017210527318076),(1766,14020498343915904991292),(1767,968375087236694151),(1768,1000293335139089261252850286626),(1769,9298280542513306992820),(1770,11437499272096421175318),(1771,1121521114201645228),(1772,626466575550026989830371754123),(1773,1094495120404078731),(1774,100615448510488),(1775,108202661326189092844003375),(1776,113813011087511),(1777,8154447284910385840279),(1778,8154447287659701854409),(1779,98967590600728),(1780,833234658325659677),(1781,9003105585495996219539),(1782,1026919682631098536),(1783,927840490828922958),(1784,8486430115490425069607),(1785,284758551638698843234070356047),(1786,9335156015712460841136),(1787,9335174031211085889705),(1788,139104664527064),(1789,1139547610829095128),(1790,1035926881885814886),(1791,2170472873464402218495466168180754),(1792,9150620988537844391975),(1793,140212951860159084878737405816032685416458),(1794,8966144560948835467414),(1795,233104854622302),(1796,38689869460746878073782314),(1797,1139544311555645621),(1798,1441222257086529583),(1799,11437247068317056942099),(1800,14905496164052754554914),(1801,7158165463547801428106),(1802,16711983320),(1803,16644964481),(1804,109412398870107956040917039),(1805,1099011913835569335),(1806,124806113878154),(1807,6863017558368784269427),(1808,411078048925814595148352666896638757109794),(1809,1914089222441812010),(1810,761945),(1811,113811198754843),(1812,38689869402176441069002778),(1813,10067492891),(1814,7464553207068291335794884162191408),(1815,8966135553199758000274),(1816,117659489140822),(1817,963883577538953233),(1818,76473745654671820283650242),(1819,891425031574052344718489354278),(1820,117653515935791),(1821,487304290122605574901487157182466651111458),(1822,103916131229862),(1823,1121515067961442473),(1824,9298262516566905512115),(1825,9187568541327712297144),(1826,11142099159290017587238),(1827,950361788171845811),(1828,576512433108410385),(1829,12214280208),(1830,73146875104243433854066857),(1831,1117027414004433076),(1832,76473745663672971553325268),(1833,616567287988912271905296867522),(1834,8194885800190508343346332889792541),(1835,12618469225971206258775),(1836,963817604559265807),(1837,4722722300228710776849),(1838,38689869460740830558609487),(1839,117661569523798),(1840,136351656124432),(1841,138554572144701),(1842,981855093685608515),(1843,6604510890821396422682),(1844,981897973699403803),(1845,1693423836756484184),(1846,100616455241785),(1847,792372905794208221731897073678),(1848,1121528813870317752),(1849,73450287285873046319087750),(1850,11807051246230196125743),(1851,138555109081149),(1852,4094124048),(1853,297140974715045566830390820916),(1854,544997683627483183),(1855,11843233084270147420234),(1856,1022417731935420554),(1857,13208332681419566997542),(1858,126456924520550),(1859,1080977168656080974),(1860,1117005962520502327),(1861,1117005969499996217),(1862,9150404814659709632569),(1863,1026919682631073820),(1864,8855464075063215849584),(1865,539769061058762446553242501160),(1866,594245071879327059109264850984),(1867,9187573055923462537397),(1868,113813011087375),(1869,156546505898354161178027518096747805097990),(1870,1026919682966642856),(1871,108203104088588605979025455),(1872,5030636800904106724309703284154415),(1873,931005871798895127404382863416),(1874,7626800101776549144912080545464376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a9e40581911129 0x210a754c24d0aa1 0x2242755c7f911ca 0x1042756c8070322) (w 0x31e44034eaf882e 0x22741d3873298f3 0x3c3ce4eb19096 0x3a42759c019002a)) (q (w 0xc644444e9190f2 0x3ace4308eb29d6b 0x363275bc28304ed 0xdb41934d8d8e4e) (w 0x1d43914eb9860a 0x7ac0e84ebb9076 0x3af643387231d76 0x16ca75fce3d0de1))) (q (q (w 0x16c2760c84b1d0e 0x3b0e42e885b1aee 0x29d2762c70b12bd 0xe46294ec7805e) (w 0x1522764c267082a 0x304c5904549895e 0x3b361c085349d97 0x3b3e44e8ab71131)) (q (w 0x3b464068191112d 0x104a767cecf1135 0x3c52e4ed3865a 0x3c6ce4ed58e16) (w 0x153a09cc0150272 0x36762b8860b155e 0x3b5e133803902c1 0x8be580822f0de1)))) (q (q (q (w 0x22644488da107e5 0x3b6627d8ae08de3 0x3472747c7711d1d 0x219a76dc2f306d2) (w 0x5746564edd9446 0x261c7024edf9a3a 0x12ea770c3c701e6 0x2b3c4a8454d8a9a)) (q (w 0x21a02cc059010e 0x1d44244acf80ba 0x281c3974ee38e62 0x34f61bf8d3c940f) (w 0x384235ac49b0d69 0x5c6ba4e118226 0x34be1f68d2e9aeb 0x2c426bdc0a31af5))) (q (q (w 0x174c46d4b118432 0x341e2e78d0691b7 0x35424ebc47113ad 0x124c2684d518492) (w 0x36160998d8489a3 0x298a6f5c2291bd5 0x174c3664a63892a 0x2c6e4c58b1a8d9b)) (q (w 0x140a6c0c12f1b01 0x11e41c545039316 0x39562e98e548717 0x34426bac01b1ae9) (w 0x15dc4eb4d1188f2 0x2b9615b8ae493af 0x34b24c9c5d11325 0x1744573447788ee))))) (q (q (q (q (w 0x34b602e869495cf 0x22226aec0c91ab9 0x2c22378c89b0de2 0x33741e983e30616) (w 0x20b460688129613 0x368431f4ee585d2 0x18fe3a9889b10ae 0x42407a8cdb1a5d)) (q (w 0xcc6234cdb819a 0x4ec1304b6396c6 0x99468f8ec8988f 0x3b9e0098d2c9a3f) (w 0x215a774c1e11b0d 0x33d43a94eeb9c66 0x3bac3904eed8e1a 0x3bbe17a854e9dd7))) (q (q (w 0x64475681eb0e55 0x3bce24284769de3 0x359277ac0eb0ef9 0x218a77bcbf9156e) (w 0x3be62008c0b0632 0x218a52bca571025 0x22fa77dc77301d6 0x47a365cd070d96)) (q (w 0x10843a94efd8446 0x2fe477b8d6c9dff 0x214c210874e9def 0x3b3e77b8ece9e03) (w 0x1caa77bcd611135 0x12143684f03874e 0x33413246d18ab6 0x3c1e29188489e0b)))) (q (q (q (w 0xdf41ee85631191 0xdf61608b5b0b5e 0x39322b1c3a91b29 0x280c3d84d95825e) (w 0x39361e384508f63 0x153668a854d04d1 0x20ea5bbcb770621 0x29442284f0988c2)) (q (w 0x3c2e6af888894a3 0x253a786c46b08a1 0xa04578494f818e 0x191c32c87391e1f) (w 0xda407984569e23 0x2e840ec8acc9e27 0x1a5c6688d7d1a7e 0x34fa0ecc303044a))) (q (q (w 0x2c4611286931622 0x3c5611288cf14e9 0x149278bc0f11621 0x31c52e4f1986d2) (w 0x255c32c4f1b8446 0x20945014f1d931a 0x35f468e47a78f4e 0x2e8a78fc3030242)) (q (w 0x2cf2790c2690156 0x115a467c223119e 0x18c56b8e2f0b72 0x3c8e15382ad0d26) (w 0x3c9615482cf1bb1 0x3762791c2251e45 0x3c8a6eccf25033a 0x88c08e4f238026)))))) (q (q (q (q (q (w 0x38ba792c2a9054e 0x3b432d4f27844a 0x32241704f2981e2 0x3c407686589913) (w 0x3bc65189509e57 0x3cbe03e88ea9e5b 0x155a798c0c31281 0x1972799c227079a)) (q (w 0x211a79ac0ed01e2 0xf846a94f378632 0x186a6a9c3d5060e 0x3cdc445461b876e) (w 0x314a79bcc0b0802 0x9fc54a4d539aa6 0x89c4db8556952b 0x230432489ea9e73))) (q (q (w 0x18c009869493d7 0x3cee5078b2b1e4a 0x23aa459c8b31e49 0x2dea792c2a900b6) (w 0x2ac5864f3d823e 0x30661238c18961b 0x3c8a79fc0cd081d 0x8945408b7b1bb6)) (q (w 0x3cb60798f2c9e83 0x2972634c69d18d1 0xfb47964f438a3a 0x29c05485569e5b) (w 0x3d1e2428d789e8b 0x3cea623c26b188d 0x3d045884f259e4a 0xeee1dd8e9a9623)))) (q (q (q (w 0x190416f88d50529 0x10b45bf4e9b8ca2 0x1fe2659ccb31e83 0x3d2623d8769136a) (w 0x9ac13480b30402 0x147c76f80c91e97 0x5747a08cb301ea 0x384008800d0016)) (q (w 0x3d066a685a49967 0x3c50b82d30a21 0x445228f410506 0x2e8c0aa800b034a) (w 0x32404181fb001a 0x179440042d38a46 0x21d416885bd110a 0x1f2c43c88710ee2))) (q (q (w 0x4dc24f8135093a 0x146c54b8b1705a6 0x148c1c38cb301c2 0x9a42278a3885a7) (w 0x113e65986930aae 0x27a2288c5c51365 0x1444157897508d6 0x37c04780fe8bcb)) (q (w 0x2fbc1358417047e 0x12f426085a30b42 0x14bc1bc83dd0ab2 0x17dc4c78a230b5e) (w 0x193432785fd127a 0xb2427d82e10c96 0x35ba047c5870b8a 0x15c4235823f9772))))) (q (q (q (q (w 0x1c64047880c8f97 0x200c40287630e7e 0x8042f288070fea 0x146c54b87cb089e) (w 0x1a4c1698537161e 0xe1c65980e10192 0x644545408f8a46 0x318c32488c7052e)) (q (w 0x1da43fc82b5152e 0x171454780b308f6 0x1fe2169c08f01c2 0x2cc0fa847b0bca) (w 0x9a428e82011522 0xb4c54681591746 0x384006808f0192 0x24f45298c36811f))) (q (q (w 0x13ec170864b0c9e 0xb4e0f485c50592 0x3d4047444f890a 0x103c2258afc811f) (w 0x23e04780cf085a 0x12044898d3d064d 0x199c51c45e58022 0x199e13282690b3a)) (q (w 0x167428780351959 0x199c14e85bf0b82 0x21742f2847f148a 0x146c3188aa716b2) (w 0x213449180110a46 0x20c05988550ed6 0x22c53b800b0d4e 0x32d457e45e5811e)))) (q (q (q (w 0x104c01c8b0714ea 0x1794067842d081e 0x22f4755408f811e 0x11ec0f389990c92) (w 0x2cc1358a8f151a 0x1bc6aa80810106 0x23c2e280c9021e 0x231c10084c88bcb)) (q (w 0xb8409d864904d2 0x1a9e0c885c51912 0x115a4d9c3631489 0x2c5844a539b4e) (w 0xc40418a75001a 0x179404780c9021e 0xefc1958a308bcb 0x10b420784131c2a))) (q (q (w 0x179600885e5019e 0x2c53b80831955 0x28c62f2808b011e 0x10b420980331955) (w 0x17940458a31019e 0x1d12047c00b011e 0x2a440fa85e586ca 0x1a9a518c47b1082)) (q (w 0x28c428e8a8f0c62 0x1da43fc82b51516 0x23c059847b1092 0x2ca518ca8d0192) (w 0x3d2c76f4c379e92 0x2c0708a3102ba 0x28c60648011001a 0x256c2ef8dd11095))))))) (q (q (q (q (q (q (w 0x134071818902ca 0x319414482d10ab2 0x8740f38929186e 0x2a3c21082b50402) (w 0x1da413582691746 0xc40408745148e 0x28c4087806f1aaa 0x20f440787f90f26)) (q (w 0x34059847b1092 0x2a34064808f003e 0x28c615a86a68313 0x115461bca2d07a5) (w 0x2cac16b846b18cb 0x192445e81cf030e 0x29d4547899903ce 0x20413586fb148e))) (q (q (w 0x43c0378d550062 0x342e2818901ea 0x62654680c9011e 0x25d41b082010a21) (w 0x1d441b2889086c3 0x1cd2659c895110e 0xad43bd877706ca 0x1cfa6b7c6a712f6)) (q (w 0x202c403880306ca 0x18c428d8cb31ade 0x35be08780f50166 0x146c50d83650fa1) (w 0x35bc3ea87cd0e76 0x43c07a80b3011e 0x147c06481890106 0x1d620c4c1890a46)))) (q (q (q (w 0x19226b7c8a306ca 0xad46318485168e 0x369e2e2877b113e 0xfbe1f783f11861) (w 0xb421f8cd7d1b6d 0x2f342e08cad148e 0x10ac5208a330b0a 0x2ad44c38a35084e)) (q (w 0xf1c6d98c591b62 0x62404780110016 0x104c1df8b8298b3 0x35f60088a4115e6) (w 0x290c0418c7b11d5 0x290e0c480cf065e 0x2045d180f511d5 0x1494067800d02b2))) (q (q (w 0x1a4c62c81891486 0x37461648c109487 0x1b4268fc2891a3d 0x1d543a8875912ea) (w 0x1de2368c5c50e7e 0x1df27a0c809136a 0x27044dac80d136a 0x1d3a4e0c5c51e82)) (q (w 0x1b464e082810da2 0x27543ea81e71b4d 0x1cc4405888d112a 0x281c4e4872e9383) (w 0x369e40488931142 0x212c39980750719 0x1d8a1c6c80d112e 0x304415b8f418592))))) (q (q (q (q (w 0x30421c6cda7071a 0x3d263e987d712fe 0x221c447819113a5 0x9ac7a4838d1006) (w 0x2704368820104ca 0x35f46868c0509f2 0x347c099813703f2 0x38422584170856)) (q (w 0xe447583ad0826 0x324c09d8155146a 0x33c047800d1746 0x147428d869318b2) (w 0xdaa368c1891486 0xa2422b81831d9a 0x291c4d186fb08fe 0x43c6738d550826))) (q (q (w 0x146c28e86d101ea 0x33c047800b1486 0x345413346d18312 0xf1c24684bb0a32) (w 0x57459f8b7f0662 0x6260c480cf0da2 0x165a288c9750a21 0x1a7445b84a70cc6)) (q (w 0xea41d586490c9a 0xa042e284bf1176 0x216424283f50cc7 0x343498a591e4e) (w 0x23c42d8917003e 0x215454d8721109e 0x29dc0418cab160e 0x147c0c4808b0016)))) (q (q (q (w 0x2e0a368c18914ee 0x290457984130782 0x55476a49178022 0xfc453a8a4716e2) (w 0x23ac5838db7044a 0x62404780830a46 0x23aa521c6d1019e 0x1b440c48b83960e)) (q (w 0x218c23c884098b3 0x20453a8b8299cf 0x624521852502b2 0x290e34986d1019e) (w 0x14945c1c00d1891 0x31260c486d1019e 0x3a5b1c00d16c5 0x291c10c82a1199a))) (q (q (w 0x31646248d6b19c2 0x2c5218b6311d6 0x6240478011001a 0x3162521c6d1019e) (w 0x297c0418b8315ae 0x6243498a43093e 0x2112521c6d1019e 0x3a624c86708f2)) (q (w 0xfc452381550af2 0x31646db8a7515ae 0xfc636880cf011e 0x128c432862d0ff9) (w 0x3aac0e8859708f2 0x193445e86b3116e 0x128e2e282e30c92 0x2a5c2bcc4790e45)))))) (q (q (q (q (q (w 0x128c68ac1e70c5b 0x268c0c1853509f2 0x299c182826f1daa 0x29d4135806f19ce) (w 0x105c6aa8a47043a 0xc413480330826 0x245c28d869307e2 0x1b440c4808f019e)) (q (w 0x1a4c1f880811486 0x347e28d8a5e87e3 0x289e50a8479144d 0x21a44cc89a10d91) (w 0x1b262e2872310da 0x212c3b48a971695 0x36e43648479108e 0x29043cf8af3075a))) (q (q (w 0x80453380110b8a 0xb8c4cc862c8d93 0x3d242c986ef0ca6 0x2bcc2858417144e) (w 0x1b2418583d50a6a 0x5ec28e803b0656 0xa7438581830302 0x9a4523826b0432)) (q (w 0x23ac62c8cdb195a 0xfc45c18b6314ce 0x3400585c51a3e 0x33c0c4808f0022) (w 0x3b7a047ca430da2 0x33c008800b0a9a 0x109c1ea833102ba 0x2cfc006818916fe)))) (q (q (q (w 0x23c28c86d1011e 0xda403f839c811f 0x10d409383490313 0xd26125859d0512) (w 0x19644888b670cc1 0x25d426443f18b8a 0x18b66a287628a9b 0x8d432f80690209)) (q (w 0x4fc07186270bc2 0x15340e6829700e6 0x225c4ba8ed111ca 0x1df444188350f6e) (w 0x269c44787330fae 0xffc20d862d12ea 0x24c446388bd0166 0xb8c32585fd0c92))) (q (q (w 0x67454040698b8a 0x11c00a81a700d2 0xcf4325893d07e2 0xc4418982e3050a) (w 0x24b41ce8a1b0e06 0x117423584690892 0xd2424081070216 0x93c2e2826b0496)) (q (w 0x30c05a8537011e 0x15442ac86350de6 0x1a63498557075a 0x11ac23f893f0b09) (w 0x348c097812d08ae 0x1a41318edb1602 0x1bcc0618635011e 0x1532034c6930aa2))))) (q (q (q (q (w 0x228c4058c9b11f6 0x19e41ff41058e62 0x1714140842105c6 0x8d408287d4846b) (w 0xe742d283131966 0x152c235892d08fe 0x116c22b8a1b075a 0x2cc079836900fe)) (q (w 0x804112811f04ba 0x18d405a808f00d2 0xce40c440698186 0x1a2082c3090d22) (w 0x23c06181050a46 0x384235851080d3 0x47c0f48a0f124a 0x8044c287890cb2))) (q (q (w 0x6260798ae2820b 0x23c78a810514b9 0x3ccc03485230312 0x11ec3ca40698d26) (w 0x16ba082c08f1946 0x1f2c49e884b1d0e 0x318c424864b161e 0x1da43fc8365056a)) (q (w 0x2cc23d88410e8a 0x1a4c54681f50b8a 0xab219cc0691522 0x156419c8349833e) (w 0x41407985250aa2 0xfc603486931e66 0x169423f87a51489 0x21043a283651092)))) (q (q (q (w 0x2cc19c847b0ab2 0x7d41f8822504ba 0x41400b80f3151a 0x2a4453d86931e66) (w 0x1a4292410580d2 0x29f407989548673 0x3ccc03481050672 0x25c2034c08f0d26)) (q (w 0x2564514811f08d2 0x3ccc4c3808f019a 0x314a082c3c70aae 0xf1c0478105019a) (w 0x18b44ba89a6820b 0x1a434981048673 0x30c79380b280d3 0x2ca082c08b0d26))) (q (q (w 0x41404785231e2a 0x2f02082c08b14ee 0x33408243f189be 0x109c381458580d2) (w 0x89c1e585568bc3 0x4d41688cf68c4f 0x2d6440646799226 0x201c3fe8763100a)) (q (w 0x152c24086790a22 0x286c2028201043a 0x2564291839d14ba 0x1840708d2f1456) (w 0x189c692807f11d6 0x23c034808b020a 0x28c43bd45118b0a 0x48a33cc80b112a)))))))) (q (q (q (q (q (q (q (w 0x221c401897b0502 0x1b263d188210e9e 0x201c4488a310eed 0x13e433c86c90d96) (w 0x105c216847f070a 0x153c2078a290ab2 0x14441378a1b130e 0x34bc03080530a46)) (q (w 0x189c692807f11d6 0x14dc047824f0b8a 0x4142c28a2b0116 0x17842a9451180d2) (w 0x89c1e58bf51652 0x144634985108bc3 0xb7c45d8e790e31 0x171429289570cf3))) (q (q (w 0x288437786530d93 0x10b45338a6f0502 0x34946248ce7082e 0x22c0828c530796) (w 0x1a4288808f0b0a 0x99c66682888d97 0x192434e89830276 0x19ac53382810d92)) (q (w 0x25545cc8cd300be 0x1204292892d00fa 0x34941e08c4919ce 0xc4c0458c530796) (w 0x104c19b8c8b060a 0x41404785110d96 0x1a6349858500d2 0x22d2082c22316f5)))) (q (q (q (w 0x3e434a43c19412 0x148c63745118026 0x1a56653845a8b0b 0x28ac00d83c31451) (w 0x1b2629189b68787 0x294422b80f90b09 0x11ac009808f06d2 0x1b4602183508d97)) (q (w 0x10b470a44e389c6 0x1c0e1b384508ddf 0x2f9a19cc2810671 0xbc4206479f8856) (w 0x27cc4ad47b785ea 0x11ac54281330382 0x11ac542851511f7 0xe5c4a8493f962e))) (q (q (w 0x33479686cb1956 0xe5e034808f07da 0xe5c034893f0901 0xe5c58b8da508d6) (w 0x11ac497892500d2 0xc2c1c08b88872f 0x1a540798a7c8d97 0x1b2c28a49719836)) (q (w 0x1a42358a8511f6 0x212247dc46b0902 0x268642d898388f6 0x115c1e4805d12a1) (w 0x3347968c53021e 0x3bc5868cdc9453 0xd9c2dd8a7d0b3a 0x24bc4928a450702))))) (q (q (q (q (w 0x25c6047846b12e2 0x29f404380c3147d 0x23ec4b884809463 0x23c23583971452) (w 0xa2468e439780d2 0x23c47dc12b024e 0x3bc364845492e3 0x25c6789892512e2)) (q (w 0x12fc24283ef0dcd 0x19542ad84fb0b5a 0x240432e86610c8e 0xfbe2e289110cb2) (w 0x3cc408789b7195d 0x1a52373c0c301de 0xfbc51fc0f306d2 0x1a41cb808f0dce))) (q (q (w 0x2ff21f7c97108ba 0x34944db894f08fe 0x3cb40c48941021e 0x23c1f783ed019a) (w 0x25c61828b0287df 0x11ec42085e51091 0x2a4454681f51c66 0x291c5f645e587de)) (q (w 0x29747928c3d025a 0xf2447d8f2f18de 0x3347968d7518a6 0x23c1f785e507da) (w 0x3a3a1f7c39700d2 0x4ac093898505a6 0x24942918a450252 0x19542428691162e)))) (q (q (q (w 0x244432c86470cc2 0xfbc1cb8069011e 0x3d43c4412b9e26 0xd4c35986951c32) (w 0xb2451186a30dea 0x198427d8523130a 0x191c32a865b090a 0x117448886590cc2)) (q (w 0x23c0958a3f05a7 0x4ae373839700d2 0x10b40c4894f1a49 0x23c09583ed019a) (w 0xb24351412b87de 0x212c3b484851d0e 0x2a2c1d38841108e 0x115434a845d06a6))) (q (q (w 0x2a3461b80f31522 0x2cf479045e594fa 0x43c04381dd19ba 0x179400980c301de) (w 0x4ac1cb8069011e 0xefc30a83368bcb 0x10b46298e150826 0xfbc09585e5019a)) (q (w 0x4ae034808f072e 0x148c54c8af71e1d 0x51c0398960872f 0x33dc33182af028f) (w 0x4bc09687210b02 0x11c40788dd903d2 0x148c1cb80b31532 0x2a9c49183870b8a)))))) (q (q (q (q (q (w 0x216442a8485109e 0x2a6c42d8a5900d2 0x2d2a1cbc12b0116 0x243c3b5872103ea) (w 0x2a9c426885b072e 0x4ac045806910b2 0x24641f88966872f 0x1dac5ac885d1bb2)) (q (w 0x2cc54c80f11c72 0x2134491808f0a46 0x1fc42a8815154e 0xe5e1cb812b0116) (w 0x2cc0768f31119d 0xe5c651808f1202 0x23aa1cbc12b0116 0x105452e839b014e))) (q (q (w 0x33404786c90a46 0x222c4bd8c108737 0xe6c4a843bf911e 0xe6e1cb80cd011e) (w 0x4c03f8d2f0b09 0x23c1cb80cd0736 0x171433c439780d2 0x12ac5b98a208737)) (q (w 0x22dc324869d097e 0x77447543ef8c9a 0x2ac4db80a904d2 0x29dc0668c531aa6) (w 0x23c034812b072e 0x2d1a095c51b00d3 0x6443248c89094a 0x1fe411a82b518c6)))) (q (q (q (w 0x210442487450ed2 0x2cc087847b016a 0x3cc22b8b1100ba 0xf844db8b9d14fa) (w 0x23c2e28abf075a 0x2a2c3188a77124a 0x4ac034851d151e 0x8d41828ada846b)) (q (w 0xe5e07987a4846b 0x8d452283f19462 0x23c28e847f124a 0x4ac53d8a7700d2) (w 0x12ae1648928846b 0x1d143b4855b1591 0x11ec423884b1092 0x380c64445858166))) (q (q (w 0x6442b3850113a6 0xa0419c82c915ca 0x212c42487690ff2 0x11ec41e880f1082) (w 0x29f40238f170166 0x117404785c51e66 0x12044968a7708d6 0x2a2c11a863119de)) (q (w 0x4ac034851d151e 0x2cc21089828673 0x190c42445858b0a 0x3b0c23d88471096) (w 0xabc170864b127a 0xce42c280f51e76 0x11ac22e808f0b8a 0x18c4240892d14ee))))) (q (q (q (q (w 0x4ac03482350a3a 0xd445e080428673 0x6c53e458589b6 0x161419c45e5802e) (w 0x120423484670622 0xcec53b8069046a 0x23c09585e514f6 0xce60638c54846b)) (q (w 0x14d42c2c34b066d 0x30f461f84130382 0x2974514846b08fe 0x16c03e8c931656) (w 0xce41e388eb1a4a 0x314c1f680691e5a 0x4ac11a808f019a 0x14461684a28c2b))) (q (q (w 0x1ff2251c06f00ba 0xd8433cc7f908f2 0x345425188eb01c2 0x354c56b826f1722) (w 0x3d0c4db86ad14d2 0x334629851d19de 0x10ac20b8ce7011e 0xfb46ba8a5f1482)) (q (w 0x299c2408a6f0502 0x4ac30a823515fa 0x11e4425436180d2 0x11845ad44a390da) (w 0x1a4641d87690ff2 0x20ec3b4871d0ff1 0x345415a89c68d2b 0x1f1c391876d0322)))) (q (q (q (w 0x1a5423c88650ffa 0xd2c2d08a670502 0x11fc5378413066e 0x8046a98f150a96) (w 0x171428e8f43136e 0x23c0668c5300d2 0xd8430a812b046a 0x4ae17989b280d3)) (q (w 0x319211ac51f00d1 0x48c06181070a6e 0x1fe414082b50d4e 0x1e4c3a287691092) (w 0x1714059847b101e 0x7d453b84a1049e 0x14845478a91151a 0x30da19bc0691516))) (q (q (w 0x25c41b580631502 0x115422b8a2d1576 0x1a4290833701ea 0x14841f8433794ee) (w 0x291453b8069011e 0x179453d8481066e 0x2b9219bc235011e 0x1fe442582811d0e)) (q (w 0xd86059847b1092 0xb5c5548d671c79 0x299454082a7033a 0xfc607a8521044a) (w 0x1714761847b1d81 0x242453b846b08ba 0x3d41f88f3b055e 0x148454781e906c2))))))) (q (q (q (q (q (q (w 0x2a44034808f0b8a 0x24b453b846b08ba 0x48a1b0c337046a 0x203c3c98769056a) (w 0x2a2c547847b0c5a 0x2cc2ac826b0c62 0x169c29b852107e2 0x10cc26b8a4d0b42)) (q (w 0x11a4233831106c2 0x171419b845d08d6 0x29dc03484a1049e 0x23c11a85e514f6) (w 0x19a42448b388247 0x11942b186190d32 0x1594359893d1d82 0x24a4324864b0996))) (q (q (w 0x7d445d8c1111e6 0x2a3414084210592 0x10dc2e287450ed2 0x203c41e8a9114ee) (w 0x11ec4258e871516 0x1a428c8122866f 0xd861e489f88247 0xb821f8c7031a6d)) (q (w 0x115a244cbb11e82 0x23ac2f2c521159e 0x1a411a81231e5a 0x4c41444615811e) (w 0x12e41888267026e 0x119c23f84130652 0x3346ba861508d2 0x185609183ed00d2)))) (q (q (q (w 0xca426b88a51751 0x11ac23484670622 0x10b470a8afd0f6e 0x185609180690c2a) (w 0x89403780591931 0x1a404785c51a5e 0x35441684059819a 0x18b62dd85bf0a1e)) (q (w 0x11e428981a71d25 0x1740288eab070a 0x3a4a334c37100de 0x144c34881a708f2) (w 0x184029838509f2 0x159c534866911d6 0x18b425185e10aca 0x334047826f00b2))) (q (q (w 0x35d452083710856 0x192445e8a5f07da 0x164c2ac864b127a 0x22dc2cb84cb099a) (w 0x148450d82e30c9a 0xa0420b85c500d2 0x299c624848114de 0x8d430a812315fa)) (q (w 0x18a40c5812480b3 0x1c8a2f0c80f1086 0x73a334c479074e 0x19a43c987c30bc2) (w 0x1bc6c889bd0abe 0x164513862d1a5e 0x39ac2ac84cd0996 0x22f445b85930b2e))))) (q (q (q (q (w 0x286c17186490c9a 0x312404785c50a42 0x29041b88417019a 0x297c03483ed1aea) (w 0x299c2408a6f0502 0x8d430a812315fa 0x26f42af85e080b3 0x3af4503811508f2)) (q (w 0x39ac2c981d1039a 0x17142cb84cb099a 0x11e43e3462d9892 0x15e438f46958f86) (w 0xe9c74386908af3 0x1a6666782688d23 0x34bc11280f11295 0x31242e286908d47))) (q (q (w 0x4c05586988d23 0x32d41f183d511d6 0x1a4047847f081e 0x48c11a8615019a) (w 0x194c1cd469980b2 0x99c348826b0dfa 0x15e462484b90d46 0x23c34c8bf514d2)) (q (w 0x104c19489130946 0xfb46ba80cd08fe 0x16452f80690246 0x1db202cc2350c2a) (w 0x1c3a047c76908f2 0x146403441239582 0x26942d7405980b2 0xd8c52040698b8a)))) (q (q (q (w 0x514622423585e6 0xda428844b984ea 0x220441983108c2b 0x1eea348c42d0856) (w 0x1d843f487eb089e 0x1fb43f987ef0fe2 0x8f4188444f80b2 0x8f61e389871482)) (q (w 0xe7234cc42d0f6d 0xc8c48946a78892 0x1b262e289b08d5b 0x1f62373cdad0bd1) (w 0xefc44647039392 0x3a840a2838c877f 0x1c767a487d4871b 0x1fac38b87030f75))) (q (q (w 0x1eec03a80590fe6 0x1c0e02c87df0e2e 0x273c1df838d1e91 0x2b221c6c9c10e06) (w 0x1fc43b0873d1b52 0x223a3d2c0590fe6 0x23ce44587731ba2 0x33b439984ab0e1d)) (q (w 0x1cc2484c8f31336 0x1c74484888d1336 0x43c03787a5139e 0xe3407a8a49080e) (w 0x2904602851d0a32 0x114a1c6c527082e 0xbd41798959020e 0x343428e81f888a7)))))) (q (q (q (q (q (w 0xe340988135093a 0x264432341f988a6 0x197433086551222 0xe361a983670cb2) (w 0x24a238ec9150fd9 0x2032484cda11cc6 0x164c6d3855b041e 0x245638185c51e92)) (q (w 0x24546d3855b1369 0x22dc77b8f490b26 0x1c0c4e782e30c9a 0x286c2e280e101ea) (w 0x22dc2cb8ef68e07 0x12f44e782e30c9a 0x179401884bb0f4a 0x1c0c524810f080a))) (q (q (w 0x105c2e285251436 0x22e41cd45e5891a 0x202a381c9091442 0x1e9644f877b13de) (w 0x1c744e783bf0e06 0x22e602c80e101ea 0x115c1e480810719 0x148445c8a49021e)) (q (w 0x30d21c6c4170bca 0xe4a2f2c407020e 0x1eec3ec8075056a 0x1f7c3b087eb0e2e) (w 0x3ab46428a7e9173 0x24560e881cd140e 0x24543e98c850f79 0x165c297889a8f7b)))) (q (q (q (w 0x1ef409d84bb097a 0x22f449388b7131e 0xb8c324864d0c9e 0x149450d88b9139e) (w 0x1ef624680590b8a 0x201a45cc0590e39 0x245644c877713de 0x222c3b989ef1005)) (q (w 0x246451087a49233 0x24541cd864d116e 0x1ef429088b9139e 0x115c20280e101ea) (w 0x27fc27c8381179a 0x105c52085e5071a 0x362a1c6c453084e 0x193445b8593125e))) (q (q (w 0x22043938e8d1176 0x4dc098813510f2 0x1642e281f9071a 0x323462641f9882e) (w 0x179407a80ef082a 0x7e41e38987186a 0x289c25541f980b2 0x6c534438d8946)) (q (w 0x73a229c011002e 0x20ec42185e1153a 0x19a408989bd0abe 0x1a54157862d1b22) (w 0x27fc29085bf09f2 0x339c26684cb0ab2 0x28842cb85931cd6 0x22f435985fd116e))))) (q (q (q (q (w 0x22ec324864b0c9a 0xe345cb8c4903ea 0x299c21384170b8a 0x29b44e78579011e) (w 0x114c520837100b2 0x23b21c6c1f914be 0x179610085e1828a 0x33bc2a8826f19ce)) (q (w 0x1564493851d0a32 0xb2456089290c92 0x23c02c8a6d0946 0x142c59b8b908c5b) (w 0x19a4784462d8c5a 0x1e9a3d2c5c50b66 0x15942b387a509f6 0x2e5427847a58592))) (q (q (w 0x10e61ee84391286 0x13c2000c0010079 0x40c21e80e90d36 0x210c21c80670002) (w 0x19a440787931076 0x2cb42df84f9055e 0x132c2ac87a50946 0x165c2c98e6b099a)) (q (w 0x24f445b85f71442 0x192c32686b30bfa 0x18b462488bb0c92 0x29041b8838d0a6e) (w 0x29bc2bc89cf08a6 0x29b452f8a67011e 0x105c02c85c503f2 0x362c2558770807b)))) (q (q (q (w 0x11e443241f9910a 0x312474384fb071b 0x1714732880e8873 0xf623f803c8957) (w 0x2b4a1c6c38d1085 0x814476462d80b2 0x1e9601e84808d37 0x1e9e1648d8b134d)) (q (w 0x127c44287711b62 0x11a423383110932 0x1edc31687a508ba 0x24bc4b347bd807a) (w 0xf43db87bd08d6 0x339c2f285508f7b 0x147428c8cef0d2a 0x16cc21c805914da))) (q (q (w 0x15645138927127a 0x2b044d386490c96 0x9d42e2808f0592 0x128c533805914da) (w 0x297c01e845312ce 0xf63d2845d0f7a 0x29dc544863d1605 0xd922f2c03d14f6)) (q (w 0x1d14546836583ea 0x1e9623d8a91066e 0x34da3dec47b1095 0x12042f2830b07c2) (w 0x29ec53b8a890c7a 0x10843a2403d807a 0x221c17287288bcb 0x104c44488e90ee6))))))))) (q (q (q (q (q (q (q (q (w 0x95447680b5028a 0x13ec73148b987da 0x17142d88ea30b5a 0x1fb22d6c05915a6) (w 0x1fac3b0871705ca 0x154410088b90fc6 0x24f445b85ad0ab2 0x1924325864d124e)) (q (w 0x1a4c1378a1b05c6 0x171428d851f0a46 0x2b4c23f845d007a 0x2d41f748b980b2) (w 0x223c3eb81450972 0x9d445d851f0a46 0x1ccc0fa80590fe6 0xf445c851b113a))) (q (q (w 0x249c2f0826e87df 0x22ec10086490a46 0x321c39388790aa2 0x244c28d849f0fce) (w 0x16423f8ad30f6e 0x18d44ac48b98d26 0x1645698ac08c6b 0x288c37e865311d3)) (q (w 0x146c44d877b0592 0xf41f788a3112a 0x22e444043ef88ba 0x18d41f789130a3e) (w 0x146c01e43ef807a 0x1fb42f088889173 0x1dcc1648aa2922b 0x24545788863110e)))) (q (q (q (w 0x164c2ac85510402 0x1934493893d116e 0x286c17186490c96 0x147c349852304de) (w 0x105c01e85c51172 0x1641f7848115a6 0x165c28f8d649233 0x227445d864d116e)) (q (w 0x171448c87330a36 0x12045698417007a 0x21e248cc05907de 0x146c44d494b8a36) (w 0x1dec398894f85ca 0x246443588a3112a 0x246602c8ad3007a 0xa74041807f1e79))) (q (q (w 0xf2c202822b073a 0x153c2a88381048a 0x290402c8b2d0b7e 0x24bc28f86930c6a) (w 0x3fa115c5230902 0x38405880df0112 0x18ac08782af042e 0x27540c88009054a)) (q (w 0x2d404a8201030e 0x94c0e6806f00e2 0x3804000899b188a 0x1dec3ab8731111a) (w 0x1fc43d9883110fe 0x8ac2ac85931d46 0x249c2fe88b70bee 0x1924325864d117a))))) (q (q (q (q (w 0x148c1378a1b05c6 0x147c28d8a4106e2 0x105c5698919125e 0x14dc31a83ef0902) (w 0x2601e80590b8a 0x368444982e510d1 0x22623e855b19da 0x1dcc27d84bf0d91)) (q (w 0x269c1648e630eea 0x52425440898112 0x121432486630d3a 0x227444788bb1aca) (w 0x220c3f988970e66 0x24b428f80891142 0xfb41c3845d0a36 0x3d22044c05915a6))) (q (q (w 0x22e44848af10a46 0x120420b851f11e6 0xf402c8ad30112 0x273c4a740898012) (w 0x21ac01e877b0e62 0x225445180590fe2 0x31a41ce40898112 0x266c4cc806f0c92)) (q (w 0x171429187d1028a 0x2a1206fc0590fda 0x222424280df0702 0x37e44c88910e5a) (w 0x157c31481b50249 0x1f3426584cd137a 0x20843d187291116 0x288473585970ee6)))) (q (q (q (w 0x192c32688b70b26 0x6d62e28a1b05c6 0x1d444438f0f0f9d 0x130c4dd41b5836a) (w 0x12a405b8217840a 0x121462f81cd04a6 0x1cc44468e010002 0x225444f87570ef6)) (q (w 0x1fc43d9883110fe 0x22f4493869d0bee 0x192432681b50faa 0x37c2918a1b05c6) (w 0x147c1b8851b15a6 0x244c4b384171482 0xf431a80590b8a 0x317a000c0890012))) (q (q (w 0x7d433181490176 0x123c2e2874d0e4e 0x1214044c0590fce 0x147c28d887110f2) (w 0x4440887510fa 0xf41f683870012 0x260628bf68003 0x1d443ac88f50e9d)) (q (w 0x1ccc6a1870e81bf 0x3141e141b599da 0x22144e787a68457 0x18f411e87710fce) (w 0x120422e846908ce 0xf431a8059142e 0x4241ce43c38002 0x28cc2288457080a)))))) (q (q (q (q (q (w 0x401e8635046a 0x2244a542358786 0xfb41c38875090a 0x36c443e851f10e2) (w 0x8d424c849f1102 0x5ca000c001007a 0x1094501803f0282 0x2a9c51084bf03ea)) (q (w 0x16cc28f8a590a36 0x24f445b85670aca 0xb24325864d134e 0x1c844b3885d11d2) (w 0x204c3b5881510b6 0x22c49089230f2e 0x1174000803d0b8a 0x1204496805915a6))) (q (q (w 0x346428f8f10807f 0x148c41987c10a36 0x4400b801b102a 0x7e2044c001007a) (w 0x108416489f717f6 0x1f9c4428771017e 0x126424f88511102 0xfc50b80890c7a)) (q (w 0x1642408ad3125a 0x28841fa403f8002 0x23a4044c64d116e 0x105c01e89370ed6) (w 0x216c02c8921007e 0x243c0008a590116 0x50601e80010a3e 0x16fc157808905bd)))) (q (q (q (w 0x244c21a89370aee 0x171428f8a590282 0x248401f8417007a 0x22c42d88151246) (w 0x1daa044c0590002 0x105c42d89370dd2 0x1644268921007e 0x4045808910b2)) (q (w 0xb3c28d8a788113 0x10d418583e90b7e 0x2054044890f1226 0x1640458923041a) (w 0x22601f8001007a 0xfc0008c130869 0x50601e851f0d26 0x3d41df87031381))) (q (q (w 0x10d456983e108aa 0x50420b805908fe 0xf428d851f0a46 0x506044803f0002) (w 0xc2c1f4851b1169 0xf40a0846b086a 0x6044803f0002 0x266c2568485140d)) (q (w 0x11e4434403d828a 0x32c48b403f908e 0xa5a044c309060a 0xad40c88e5b1cd2) (w 0x120c21e84f68283 0x16e441e85510206 0x3aec0e58075055e 0x50433c88f7054e))))) (q (q (q (q (w 0x1acc2fe813d0286 0x311408b8201118e 0x41c4fa86490c96 0x1a5450d88bb016a) (w 0x3124209838d0956 0x2db428c83290a42 0x10ac02c8a6d0b8a 0x23c5cc845d14ee)) (q (w 0x3c433c41038af2 0x2d4463810f0282 0x79c62f806f0c92 0x1a540a2899b1332) (w 0x29b42e2851d071a 0x94a0b9c08f00b2 0x19c11b85d50292 0x16f436f82af0ada))) (q (q (w 0x156427c85631286 0x28842c88d070846 0x20f440787931076 0x249c2fe88b7131e) (w 0x193432786690752 0x22ec25f86490c96 0x11c0b98c4903ea 0x14dc004808914d2)) (q (w 0x164536833d0b8a 0x15e40478a770856 0x22bc01e40678b52 0x14741c686951332) (w 0x15e402c8a6d0b8a 0x2c2c2428842807b 0x22ec32486690d3a 0xfc189803d1892)))) (q (q (q (w 0x40c673806716d6 0x29bc22e8b990af2 0x299c215862d0902 0x19e000830714ee) (w 0x80477d82ad1005 0x22243e689f5088a 0x40e02c87e910c6 0x108c27f82371191)) (q (w 0x341c49585910752 0x1dfc3e484bf1442 0x1f443e787bb0f7e 0x263c32688b700b2) (w 0x5ce2e282e30c9e 0x4942ea82c3028d 0x108c27f86291286 0x288436683a901ca))) (q (q (w 0x1fac3b087ed088a 0x1f6c3c187e50fc6 0x242c02c81730972 0xb8c32688b70c92) (w 0x380462241478b8a 0x5ce02c87f10faa 0x51c38b84b90e29 0x1924485810302e6)) (q (w 0xd4c171804700c6 0xe7454b8165024e 0x117449683ad09c6 0x22405a81070216) (w 0x1e7c5158481081a 0x171421583230456 0xcf4184830505fe 0x148c28f851b070e))))))) (q (q (q (q (q (q (w 0x1640008ad300ce 0x250c03885d4808f 0x1c8421184fd1336 0x204c3cb8af10d9a) (w 0x13ac05b80bb109e 0x296442a8a9903d2 0x248442d8a9b154e 0x147c2918ad3008e)) (q (w 0x16404580670a36 0x201a023c001067a 0x1f4a033c89914b6 0x1d44cd40898f42) (w 0x40e1d38da08177 0x38ca0a3c3a71139 0x7e65468a910f4a 0x1da2115c7bd10b9))) (q (q (w 0x192a11ac76b08f6 0x211a1d4ca911aae 0x1fe21dfc85908f6 0x1a4a1e1c20d08f6) (w 0xf1c4528b210652 0x350a1f4c42b060e 0x222a1f7c769142a 0x2262ad80890176)) (q (w 0xb244bf80bb0ee5 0x2260da8089134e 0x1643b08da91a85 0x147428c808887eb) (w 0xb2408189a68113 0xfbc1fa80891a02 0x22602c8ad3036a 0x14643eb80bb111d)))) (q (q (q (w 0x51c02c87f30a3a 0x2b4c0da80891096 0x12041f4845d00b2 0x4023842b142e) (w 0x2234771899a8113 0x1fc428e85190faa 0x1cc4664873100b2 0x16456980891092)) (q (w 0x1f7c6f882528113 0x266c42940bb80b2 0x2ec23d80750fc2 0x33bc54785510402) (w 0x2ee02c851d0a32 0x2b4c4d3855903f2 0xb2454689a100b2 0x8ac4748649124e))) (q (q (w 0xcdc41c4103846a 0x2ec5488a21074e 0x120420b89290ab2 0x164569810308ba) (w 0x249c1648a8d1342 0x23a432688b70c92 0x40e04482350456 0xefc6088e250c85)) (q (w 0x23a4325893d0206 0x164569822b0592 0x40e04482351342 0x249c45b8a110175) (w 0x2a3c4cc86490c9a 0x22d20a3c5c50a3a 0x193445b85930ab2 0x2b4c2e28a911176))))) (q (q (q (q (w 0x2e720fcc9a100b2 0x285c20b81f9028e 0x2684546810308d6 0x11c18383050112) (w 0x22602c800115a6 0x28ac2068de30901 0x224191842b008e 0x28c4a041038002)) (q (w 0x1dac1b28772828f 0xb2438782c91cc6 0x22740fa8d6e83f3 0xcde3998323911e) (w 0x2fc52d88f71019 0x21743be88a10fae 0x288a1b2c0590fe6 0x35b41fc43e98592))) (q (q (w 0x156c6bb8da1116e 0x7e416f89a70c9a 0xfbe02c8ad30b8a 0x6d41f7832310b9) (w 0x1f420dac05915a6 0x32cc42a4323922a 0x1544100832287df 0x16b40fc85591446)) (q (w 0x21720fcc69300b2 0x11ac49681f9066e 0x2fc49541f988ba 0x288406f88530fd2) (w 0x154445a82010646 0x120420b85930ab2 0x11c000830503f2 0x24f432489270d26)))) (q (q (q (w 0xb8c32688b70c96 0xfbc2e2805915a6 0x147c2918387152e 0x608180890a36) (w 0x1fc43ab80bf02e5 0x37e02c8ad310b6 0x5ce22e81b51259 0x120420b8a2111e5)) (q (w 0x22dc28d863f02e6 0x16456982e30c9a 0x2a5c06f80010b8a 0x22428f8523070e) (w 0x24fc50b41738206 0x2a5c06f800102e6 0x11c28d851f0a46 0x60818089070e))) (q (q (w 0x29dc2168b130871 0x17a46778550808f 0x2acc1438243008e 0x24f42ac85b30b4a) (w 0x11745cc864b134e 0x9cc2168afd05be 0x128c5368a770592 0x171452f808f14de)) (q (w 0x31aa023c00100b2 0x2a2a044c8a50f6e 0x8d41158a9118ea 0x14642908a1b0112) (w 0x2cac62640df8b8a 0x49c16b86931bb6 0x16842ba8287025a 0x1edc5928d291a62)))))) (q (q (q (q (q (w 0x1641e38db30012 0x11a42338e1501be 0x269a06fc45d08fe 0x169c2d0826b0ab2) (w 0x1bf41d38ec08207 0x2a440fa82e10ca6 0xc44164810309b6 0x2a2411a8a8d0456)) (q (w 0x11a42338e1501be 0x37e2e2845d08fe 0xf0a081c0b101b5 0x16407080f5132e) (w 0x5ce03a8c98824f 0x1642e28839041a 0x2c402041b5951a 0x1f7c05f80db01ba))) (q (q (w 0x6d423d880f0f26 0x1a423184950a02 0x2ec2ac854b134e 0x249c5478a8d00b2) (w 0xb8432685f70c92 0x8d4164851d0c62 0x11ec3ef40418b8a 0x1d1a034c0590fc2)) (q (w 0x30d2058c74508f6 0x147454781270082 0x1924463841714f6 0x1a405882731582) (w 0x2fc0814041846a 0xe9c407883917de 0x16bc2978463068e 0x2a440fa84fb1446)))) (q (q (q (w 0x2a3429b85c50082 0x192c49e82c9082e 0x193c4c7864d0bee 0x1a405882731582) (w 0x10cc1b88a8b046a 0x120453d822b148a 0x11c06f8afd124a 0x1dd2020c0010b0e)) (q (w 0xb24731893d16ce 0x171417189a70c96 0x1d845ac87ec808f 0x11c13987e30fd6) (w 0x2ee496845d00b2 0x3b4206ec32f1661 0x24440e6810f01e2 0x37403788bd016a))) (q (q (w 0x5144cd8649188a 0x1ccc44782731332 0x9bc2ac80bb0fe6 0x147c2918a970bd2) (w 0x1642e280090a36 0x24b45cc8041070e 0x2ee000847f1c2a 0x215428d82e5154d)) (q (w 0x243c3b5872104e6 0x2ec490884d01bb 0x22c0208059125a 0x213406e8a9a8177) (w 0x22c05d8afd1242 0x2ee020800100b2 0x119c23486350479 0x2acc2f3855081bb))))) (q (q (q (q (w 0x13ec2eb40df8b4a 0x1fac3b087ed0592 0x164023826b04e6 0x40e0a282ba808f) (w 0x1fcc42e888f0fae 0x1a4c06f8559008e 0x37428d851f152e 0x16422e847f125a)) (q (w 0x405d8523070e 0xa1c4c540478082 0x1f6206ec1370262 0x49e3f58761132e) (w 0x1d4439a89970e7d 0x24c41ff8127017e 0x1222093c059118e 0x49e2e281270c92))) (q (q (w 0x1fcc3ac8103111d 0xeb454b8313024e 0x1144106839d0a3e 0x4ac07080f50212) (w 0x105c219826f14a6 0x11c57e8481124a 0x1041c380bb0a46 0x10602c800101ba)) (q (w 0x244c09984db0a29 0x323c22982870b7a 0x11ac3058ab30b42 0x16406e847f08e6) (w 0x92471640478ae2 0x3d432787cb131e 0x2a4422b82df03ea 0x142c1c082af04e6)))) (q (q (q (w 0x1a40588a4509f2 0x27a453b8a89151a 0x11c57e8481162a 0x16400080dd0b8a) (w 0x329406f40478082 0x42b8805908fe 0x1ea205dc0470082 0x9144af4103994a)) (q (w 0x294c07a8ca50f96 0x27a42188103124a 0x11c05d8afd0902 0x16406e80410ae2) (w 0xc4c5b540418002 0x2c9424284a707c6 0xe3421c8bab19ce 0x12f4251803f08a6))) (q (q (w 0x16cc52f8a771752 0x1924325869d127a 0x128c5cc82c91582 0x23c23f845d0b8a) (w 0x24b402c8a6d04e6 0x19e40838d32808f 0xfcc1d6820f146e 0x297c1c6852518ee)) (q (w 0x267c6738a7708a6 0x15e462488bb0c92 0x24b402c8a6d04e6 0x16842ac85b9007a) (w 0xc4c195834b19ce 0x11c44898b6b16da 0xfc139804708e6 0x297c2298a6d14ee)))))))) (q (q (q (q (q (w 0xf6496847f00b2 0xb245118f031d81 0x192c49e8d970b8a 0x16438e80670736) (w 0x2efc647403f9a02 0x1c74139803e808f 0x32c08385251a66 0x2eb426b8c8b016a)) (q (w 0x24b422e87b70c7a 0x119c02380dd1752 0x16423f803d08d6 0x2eb41d482de807f) (w 0x2a2c31e82c904e6 0x2a2411a822b00d2 0x11fc22e85c5007e 0x37401e846b125a))) (q (q (w 0xf6020800100b2 0x11ec05f8a5b0ff1 0xfe0348059041a 0x2aec034c1db0559) (w 0x11541e980ab193e 0xefc218803f01ea 0x120453b82350162 0x104000803d15fa)) (q (w 0x5146108998807b 0x1de43b9875f090a 0xfe2e2870f0eea 0x1b9a047c51b0079) (w 0x10bc4b3808f0a3e 0x11fc01e80410c6a 0x2c602c800101ba 0x12a40398095042d)))) (q (q (q (w 0x266c0e68253188a 0x249c34e8485028a 0x19243e28a59117a 0x7d445d85230a3e) (w 0x9cc42a808f154e 0x2164409884f0e42 0x10402c80b11242 0x23e045892d007a)) (q (w 0xf431a8de50c79 0x406e808f08fe 0x13ec40240b180b2 0x2fc29783650bde) (w 0xb4c65d820d193a 0x1bc041807f0212 0x2c425e8047073a 0x263c5d48bcb0696))) (q (q (w 0x113c13982e30c9e 0x16406e851b0a3e 0x11fc047846b08ce 0x24b402080010b0e) (w 0xf42918387152e 0x121456340b18b8a 0x20144018809101a 0x17bc10082a700ce)) (q (w 0x113408780b51256 0x1acc05883530732 0x9cc01f82e30c92 0x147c2918a97089e) (w 0x2ea402384bd0a36 0x161c02c85c501ba 0xf41c380410002 0x119c235892d08fe))))) (q (q (w 0xfa4406403f811e 0x11e3b18805100e 0x62c10284c30249 0x73412984a90bbe) (w 0x22f4493869d016e 0x19240398071188a 0xb8c4cd8145090a 0x286c54c8a59154e)) (q (w 0x1714291851f0a36 0x1c8442788130f2e 0x164045892104e6 0x22c54d885910aa) (w 0xfc57e803d0082 0x678002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031711),(4,133605160050835),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(16,103375480398456633684475911),(26,68915671629080378624761991),(30,1687647),(31,1810527),(32,1990751),(35,14020660535079234928698),(39,11677712430),(44,1499231),(50,16616688715103144019930474951534026758),(51,1785951),(52,842270998598467727),(68,601708682971479263127449272524),(78,282280555164959807612756787240),(79,130869245464505973024653331),(89,14362820694),(108,1035947225669755014),(110,16711983286),(111,9187577560622266253494),(130,76471457997163262328856714),(136,80273610948643),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,175930249510928),(146,14905419600110310195234),(148,873793445264703622),(149,9187505489833484738763),(156,1026919682631073959),(160,6369216419668155497473163940569105),(163,932343540901691539),(165,10846928735012546469894),(166,10847144907794660253719),(167,10847144912192706764806),(175,819750800968704134),(176,1035923583082487942),(177,55012618834602977764950150),(185,463043377573878752699323113489),(196,120410416005259),(202,13355924648406880313355),(203,163425616307353245215308726278),(204,2150183021712667094620374800023562),(208,95669055742090),(209,102266125508746),(210,102266259726474),(236,9298276039460415529135),(253,16107577518),(254,101717040857265),(255,131953543487656),(257,11585118260682304167978),(262,117660227911766),(265,11289668611578937106450),(266,1089998668676251814),(278,1089971177462849682),(279,599232499111769452597506064552),(280,52174511276858908223245567086349860904),(285,2434178864865948503441732438204450),(287,1139544860908798132),(288,126034796609696959604080660),(311,133604085973038),(315,1139547609419415733),(328,7505387856700126030729720984199195),(332,4722789853673566847002),(350,960671695881713977011655163933),(357,2515266397298923014271456770277404),(362,128106997809320),(370,37783101309053011734274065),(371,80273610948675),(382,14499591248083033849922),(385,138555110088899),(395,75264561522083467676434626),(400,12027664488512367419398),(403,932356187030143111),(409,1035945575865450695),(410,977398780709625990),(412,69521315270132644193656966),(413,1035945575865442438),(420,842270998598467723),(423,1103501219409182857),(426,2332724719933924086383570313297926),(432,990912328974688403),(437,113263389532298),(438,119860459298954),(439,119860593516682),(446,19084608424911073897227272737965378333444705984738815713230877),(452,13355929156955920785479),(453,7890714018136336792444254701240335),(456,117659958689849),(457,32340979549718945017839630),(459,120960977576075),(463,123314603015258981706301506),(471,1135041812513890484),(477,19109680895795185690677187267669344262),(480,626470808745917169124538679442),(487,1089990970954121427),(488,981902380739747986),(489,1089988771796639890),(490,1089990970819895442),(492,921139219441970303187357696050),(495,981847947598389338),(500,14020088508102268911645),(504,990912328639299723),(505,13651113095330943262770),(524,122408203798455938494070850),(526,14497194187),(532,9187505488733838868674),(535,9187568539678377894089),(541,9335174027911947329752),(559,136128400889713847613745612530154444308486),(571,34760233285634986286137366),(579,549957784193497929607120731413282958934050),(581,4722789854223926640666),(582,1982691),(610,2454431560583041301546289728946210),(612,11585037196439035723823),(615,2271889873848535090615370251567138),(616,297137347494716228791800496162),(617,13282196226605859799080),(624,1117024664621465800),(626,1080992019110232232),(627,1117020816129196200),(628,1117024664621220008),(630,517286689427102108695301729244003095109658),(641,623997044361407791257462661287),(644,13429788193594314162220),(648,8929210537655118815371),(649,138554573168812),(651,138554371711148),(668,136904768422005),(676,9187573050425635963059),(678,11585690244223527698479),(688,767588415002580724163533004850),(693,13724918087124272185396),(695,10884029392041627942946),(697,1121529913046376658),(703,9335169527061367193780),(704,1117027414004367540),(705,9298262528113656627335),(706,1049465170840576134),(739,28992077918),(746,14351864145614343323654),(748,14499438098204019736582),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,11437526317883374059567),(753,15089887040847405711394),(754,927808049665204302),(755,101717040849064),(756,75264635363109006095352008),(757,232760536037143348928926007322),(758,3547451),(760,3186959),(762,14499591230488700059682),(764,3547417),(767,3547421),(768,127008090284167),(769,14794739135668052885538),(770,4125806661722910743014263376384913609589063714),(771,3187015),(772,3186983),(773,1139547611231617208),(774,3219763),(777,977398780709626007),(778,8929210537655454359691),(779,1089970077414260850),(780,14647165200672710262850),(781,111829881547431942942285874),(784,4722789847075960176654),(786,3547439),(787,1094498968694874259),(788,14942313105852063088706),(791,80273610948709),(793,163354646046384696539016463816118745096239),(796,3547447),(797,60487216347533177735584826015986638892),(798,1026942225773822146),(802,113258086907965),(803,1035908187906162790),(809,3547457),(810,1089951383434608754),(811,2028448957264014187361744988487686),(812,1080944184179867760),(813,80273610948636),(814,1116972981198831736),(815,15052993570294320398402),(816,80273610948714),(818,626472924366146514227314466984),(819,42041886231448482895675260791904452743),(821,1139544311555612853),(823,284757342233196325944452268046),(824,3481935),(825,3514703),(827,1441220604195176496),(830,3449175),(832,3514711),(834,2842945),(835,133605831188693),(838,3514715),(840,977399330868134008),(841,1884387),(843,1859759),(844,16711868611),(845,11437526324480443850790),(847,1049465171377447046),(848,3449191),(849,8966085996559346000006),(850,2941275),(851,8154447284910385840270),(854,76472970801336635897733314),(855,584369360696313373854480572554),(857,3383659),(858,1094502817254269082),(859,35063092006408789468790858),(860,2974043),(866,136355885326525),(869,8929291605748087439565),(871,264948790558054204299589271594),(872,8560262138234951499910),(873,35063091988392191935791142),(874,38689574254271261716135983),(881,1544798451580813394),(885,8486331036855090684078),(887,16711983319),(888,916151800548492188689950965810),(889,133605831123122),(891,11142189231282564972561),(892,824256598411174023),(893,102816753819802),(895,1441214006856900633),(896,101167352135815),(898,28186771550),(899,28455207006),(900,38689869442725882091987023),(901,1026919683100868776),(905,104575551798932480008347677),(910,131955221250102),(924,80273610948632),(942,284757342233196325944452268058),(960,1441222253462618141),(962,819735405792378934),(964,837749804301860922),(967,23287824478),(968,4722848418613416312911),(970,927821796849270862),(972,963869287847886934),(974,981864992377716826),(980,9003105606939157643476),(982,7969961822627082592394),(984,2329668603827925542803029412029136331589442111276283396130),(986,972895730904776839),(987,14497276099),(988,1135006073687965820),(997,9335174031209609511092),(1021,138551150149809),(1106,1094495120471548102),(1107,11677868081),(1108,196819561537603),(1109,196819561537571),(1110,136347495833649),(1112,1364621477110136854),(1113,58639839069354977142194310),(1114,1139544862251253964),(1115,3449209),(1119,13872496542763753201752),(1120,27717009502),(1121,4722911482202540408888),(1122,316949223900487379383126261798),(1125,3481959),(1126,38689869460746878073749542),(1127,69520134534379144305860742),(1128,25301090398),(1129,4464634545523806421080),(1130,100615380738099),(1131,11142297321521979711530),(1132,103366642720795),(1133,175929444204591),(1134,28723642462),(1135,136347495407675),(1136,131948912025659),(1137,100617260548135),(1138,11142315338119512449038),(1139,8965991420966902775942),(1141,118209782169742),(1142,1396182408629731366),(1143,1121529912375042229),(1144,837771247731761298),(1148,139104596893867),(1149,9150458859502760444038),(1150,7627107077052457967525339045756980),(1151,1139547611231568050),(1152,963850593868234838),(1153,38690090848697360352739384),(1154,3449143),(1155,3121473),(1157,3383643),(1158,3416379),(1160,1134987379708313724),(1161,1139536064882999490),(1165,3481903),(1166,1445681871819423758),(1167,16980418746),(1170,14765744323),(1171,3383607),(1175,16980418780),(1177,38689426680315922522431502),(1178,1544761063621574670),(1180,1117010367546572857),(1181,9335079443522806939842),(1182,3416445),(1184,113811198787734),(1185,14315123807345938333762),(1186,16980418748),(1187,133606032556210),(1188,103366643826827),(1190,120409073827982),(1192,7932924192900087103622),(1193,102814740168794),(1194,96217603424395),(1195,102816082477195),(1196,14430003350),(1197,139104597270716),(1198,2580791),(1199,1139547611231699122),(1201,3416411),(1202,2842967),(1204,9335174030109896622264),(1205,136353804197974),(1206,1139547611231748312),(1207,1544791853705510950),(1209,8929260079443331440723),(1210,16911933499),(1211,70375052902448),(1212,68725785362461),(1213,126456320278589),(1214,133053390143549),(1216,16912302141),(1219,16309330130),(1220,972895731307430035),(1221,16711983288),(1222,102816686727315),(1223,3481969),(1225,1441218404903411729),(1226,11585037196439035699226),(1228,1441222253261217809),(1230,3449203),(1233,101716705263788),(1235,563013731270230072),(1236,1914089222441615402),(1237,2842935),(1238,103366643761203),(1239,103366642786347),(1243,1035943925054292115),(1244,9335174031210079281335),(1245,2170465435547780508135207559380998),(1247,3416435),(1249,11142315338119445266446),(1250,136346555850807),(1253,32644945066125572801159182),(1254,2580783),(1255,16643465271),(1256,4722636731286638903322),(1258,1116994973847191595),(1259,1139544312495382732),(1260,120960977617083),(1261,11437445227251558113302),(1262,10334953487),(1263,13208332681418425950255),(1264,31435871654542306642878486),(1265,1135009922515615898),(1266,113643749955255696299327544),(1267,139104597278781),(1268,1139547611231649980),(1269,76472675234545006568734776),(1270,18136064262251954405949466),(1272,136352528539703),(1273,1117027414004408500),(1274,4169211886128809058326),(1277,3481963),(1278,139104060407989),(1280,11585073225236054728730),(1282,3416427),(1283,1089984367172116495),(1284,1103514963975757970),(1285,138554572284028),(1286,977399329055998120),(1287,14698438810),(1289,108208048306936699987705926),(1291,16980336856),(1292,2028404384168196360188290012364806),(1293,16107552817),(1294,11843327642267988451354),(1295,16106528815),(1297,14020088508102268911676),(1298,14765695187),(1301,118211393167510),(1302,1745107),(1303,124806851911818),(1306,118211594215559),(1307,8412710711340798935190),(1308,113813010833543),(1309,972895728220422279),(1310,118211594494102),(1312,1026940026482163906),(1314,1121521666105114818),(1315,16644513965),(1316,120410617782426),(1317,1026941675749605570),(1319,930969599781064652067789275161),(1322,136903694032953),(1323,1540348726613663766),(1326,8486326530506415587462),(1328,21270183513565901537836806884918157372),(1329,307042983687456028022492430370),(1333,9298280542513307254996),(1336,8539496120686536751460354921783334),(1337,131956025802831),(1338,1094477526070509718),(1343,113262180835386),(1344,1094477526070542490),(1345,132506990739505),(1346,9335169527061367455961),(1347,990912329109119178),(1353,6774919088359350094984720541106190),(1354,1441222257623244817),(1355,11677581361),(1359,842270998531358858),(1360,1035858154019414040),(1362,1121530462131003561),(1365,963886330949066886),(1366,1094495120471548054),(1367,119861331779735),(1368,1094498968963555482),(1369,136905573990569),(1370,1094498968359362743),(1371,4612231017210527285304),(1372,4722789871818260496410),(1373,116011027513491),(1374,136903627784342),(1375,8117553796213143863490),(1376,175930249510941),(1377,2028466291749516060052333485178886),(1378,120409141239986),(1379,13356005721448725102666),(1381,32342381650910976496230442),(1382,134702725243050),(1384,287236849347507371761057022026),(1385,16644489273),(1386,1441247546860748860),(1387,1099011914909311159),(1388,102815746965565),(1390,27918336094),(1391,25569525854),(1392,4722929496601989464156),(1393,113809789468811),(1395,66526762164272),(1396,4722789854223926706202),(1397,1080963969751326737),(1398,238052656480285),(1399,4722789852024635015190),(1401,118761685926023),(1402,4929066279031579845472555744329754),(1403,1802329),(1404,69521204589670402503540930),(1405,75264635363109006095343816),(1406,16711909591),(1407,623996742240588306150480822446),(1408,8486331036855090659496),(1410,15906570445),(1411,119859250946183),(1412,73148092724472930144239754),(1413,13208413754460270772294),(1414,116010826260627),(1417,1121530463808970968),(1418,1139547611231781084),(1420,145657470096019569166547312004427082432546),(1421,623997044361407791257462669479),(1422,103367400792108542938767439),(1423,9039481125595769438268),(1424,9298276039463033012434),(1425,7302553858654636807934968194465862),(1426,75264118741673954950840514),(1427,69521167687175055829696706),(1428,133603012305043),(1429,120409141239978),(1430,9335151509363786055874),(1431,1040450275608510671),(1433,16711909589),(1434,873792346357121158),(1437,626472924366137526820678467778),(1438,842273746773524627),(1440,492728548786953075409384194062),(1441,238052857839672),(1442,2170475350252355925755882562535503),(1444,9187577545778120958135),(1446,70375052902456),(1447,626472924218563573681246240962),(1448,940909693458729988909940834361),(1449,972895730502123655),(1450,13318846477486608433158),(1451,1135007165749575709),(1454,284758853980834210783664201807),(1455,103366642786331),(1456,3039579),(1458,62128715694127),(1460,118761684885575),(1461,8929206035155875692742),(1462,8929264583050610270409),(1463,1139544311555875029),(1464,1139544311555596466),(1466,13318999609771288756258),(1467,571997214891525551191091675330),(1468,2535600816102142132265419658395682),(1469,9334894772295564476554),(1470,76473524199153047258488986),(1471,1040450275608289415),(1472,8929066404872709161106),(1473,8929206034605582499975),(1474,7708108006276379245455877534613533),(1475,226507985715248),(1476,8929215044004330766538),(1477,101167351947411),(1478,68725785452592),(1479,626472924476854024459007885506),(1480,1139544862318362829),(1481,8929188018558074314926),(1484,138553297944777),(1485,1666466566462398514),(1486,73148129640483477639512268),(1487,14315123789751940145186),(1488,1094477526137757862),(1489,8929061901822569136274),(1490,111834825621627465345155122),(1491,136905574121529),(1492,76171514204269013838307544),(1494,9298280542513911234761),(1495,1441222257891827768),(1496,175930249535536),(1497,1139547610493149365),(1498,1139547609687875765),(1499,8929070911221921120426),(1500,139104597278893),(1501,4722888963654916227154),(1502,120410281820243),(1504,1121523865061089449),(1505,1121523315305275561),(1506,97318457401512),(1507,1769565),(1508,1639378441600868396),(1510,130306826453197),(1511,626470808413911806794144604354),(1512,626472924476817990714052501698),(1513,1441222253462593561),(1514,1094478076094898330),(1515,1139544862318100653),(1516,14905419600110645796898),(1517,73450729886136926427529384),(1518,120410617757883),(1519,9335174029561080512725),(1520,9187564044322335940742),(1521,8929215044004330725581),(1522,13651153627726985224245),(1523,8929206035155875651785),(1524,15089945614031377539106),(1525,13208413748962376736809),(1528,1026942225639629000),(1529,102816485294234),(1530,1094493471136735379),(1532,4722911475605470642232),(1535,1089990971155439762),(1536,1040450275608486035),(1537,1544798451580682290),(1538,9335169527061703000269),(1539,819754099772031030),(1540,76473708765688919074701484),(1541,12618090910408166268950),(1542,12618090910408166268998),(1543,995408229805039670),(1545,133605831155925),(1546,27808651550416138681237526),(1547,981904030141407378),(1548,139102986346675),(1550,27506309415048039130251290),(1551,842273196279382070),(1553,1121529913046163637),(1554,6936818042713322913947),(1555,103366643761299),(1556,94905289007702009469853725),(1557,76472970792326687394119834),(1559,1630433364417462314),(1560,35063091988392191936053318),(1561,1103514961828012178),(1564,1950085030084952078),(1565,986406528444915883),(1566,138551150141612),(1567,138551150141617),(1568,563001634427650090),(1569,6899906535768877908119),(1571,824256598410469415),(1573,873796744135131270),(1574,8966135548799832473746),(1575,114852675792886373519163437),(1576,8486470663288824971407),(1577,8486470663288824971398),(1579,1094498968963571890),(1581,73450582456316567458594962),(1582,8929066404873044705419),(1584,1441222253194059793),(1585,1441222253462552605),(1587,118207634554904),(1590,563012082136997935),(1591,599232499111764944048062873734),(1592,1360149213027319846),(1593,2089335797133173826439968242941962),(1596,1080966169043017775),(1597,8080624277618901082254),(1598,120409074057386),(1599,15369437304),(1600,1878064824006098994),(1601,4722789847626051567654),(1602,11437499272096421175334),(1604,4722636725238720970790),(1605,128107534688406),(1607,1121530462130905270),(1608,134706416558269),(1610,69823878784448976383066262),(1611,76473745654669620723523789),(1612,56523849801498869098733582),(1613,1441220604195102737),(1615,120410684416142),(1616,1139547611231699154),(1617,100615448510550),(1618,1859791),(1620,117659959222411),(1621,824243403734728790),(1622,873799495061913738),(1624,103366643761291),(1627,9298276039463032791218),(1628,1139531665762648237),(1630,102816753819818),(1631,76473487157030168680571050),(1632,995415378779332754),(1633,9187577545776107536564),(1634,1139527816330961034),(1635,792729753094504583),(1637,118209245298823),(1638,833262149740863630),(1640,1099011912761753775),(1642,968389380350853254),(1643,131955221282874),(1644,96217066496016),(1645,73147945028910507017592978),(1646,986403780940742794),(1647,968374534997622918),(1648,968374537145409671),(1649,950362337122140307),(1650,8744783630964809621698),(1652,73146948904731627220058258),(1653,7158142929604531273862),(1655,1974499),(1656,1139547611231781052),(1657,8486321992267675230262),(1658,113257281159185),(1659,1139544862250991788),(1660,1139513522210095274),(1661,131946697130001),(1662,16106995791),(1663,16106774556),(1665,981897976048467985),(1666,9187577558973266985127),(1667,13577348635934797389872),(1668,13577348635934797389871),(1669,1121528814205739184),(1671,9335174027362191507637),(1672,12765628834750780792858),(1673,4908912642396202648349303235002568),(1675,1117010367546597430),(1677,891813343278465159),(1678,7158165463545855164550),(1680,9298280542513307353304),(1681,986394982230483078),(1682,6752183951195412414550),(1683,986403780873633931),(1684,70428415467721786926940354),(1685,133606099534002),(1686,599229175598796675348692066443),(1687,968376736503939206),(1688,1121514518809747640),(1689,58639839069350577686372486),(1690,8412710713540292042946),(1691,990912328639299788),(1692,4722875441308544245777),(1693,131957301805227),(1694,14832722075),(1695,9298276039463032750258),(1696,73146875099735434166681735),(1697,563013731270197277),(1699,13208386729564038815782),(1700,981886983415644295),(1701,13208337187767973437478),(1702,74055635513298410416554126),(1703,9298194954321929101383),(1704,103916131229846),(1705,599232500292500697545736077446),(1706,101167351849095),(1708,75264635363083714307678375),(1709,133602945056915),(1710,873798944500670602),(1711,126457662546022),(1712,136353267253361),(1713,8855225365589321138288),(1715,1099011915244781735),(1716,1121530463808970936),(1717,7158165463547801387146),(1720,1116991675178483832),(1721,100615649910926),(1722,13087727702),(1724,13355924648408021327914),(1725,103366643605651),(1727,1139543211641364653),(1728,76171477315259724081848489),(1729,13651113095330339184727),(1730,9335169527061702738093),(1731,132506990280809),(1732,73450729886136926427553966),(1734,98967590600720),(1735,465521978879489530049099808910),(1736,133054732320881),(1737,133057014775922),(1738,8929061902373466005673),(1740,124806650757288),(1741,8412557571359201657000),(1742,76473745663672971553079447),(1743,1135041812513841332),(1745,7583948828),(1746,1121521666306441410),(1749,108203325485551235583762502),(1751,113643749955257346237980728),(1752,1099011914909573335),(1754,1094478076094898346),(1755,1094477526137757831),(1757,103367622207080622914215958),(1758,8154424767462272884882),(1759,9298262511619103187123),(1760,1878064824006230066),(1761,76473708765688919074701489),(1762,2332742055024220950795652145274959),(1763,968375087236792467),(1764,69823878640316744065187990),(1765,4612231017210527318076),(1766,14020498343915904991292),(1767,968375087236694151),(1769,9298280542513306992820),(1770,11437499272096421175318),(1771,1121521114201645228),(1772,76472970648196653763477643),(1774,100615448510488),(1775,108202661326189092844003375),(1776,113813011087511),(1779,98967590600728),(1780,833234658325659677),(1781,1099011912291958931),(1782,1026919682631098536),(1783,927840490828922958),(1784,8486430115490425069607),(1785,284758551638698843234070356047),(1786,9335156015712460841136),(1787,9335174031211085889705),(1788,139104664527064),(1789,1139547610829095128),(1790,1035926881885814886),(1791,2170472873464402218495466168180754),(1792,9150620988537844391975),(1794,8966144560948835467414),(1795,233104854622302),(1796,38689869460746878073782314),(1797,1139544311555645621),(1798,1441222257086529583),(1799,11437247068317056942099),(1800,1819518574713471015),(1801,7158165463547801428106),(1802,16711983320),(1803,16644964481),(1805,1099011913835569335),(1806,124806113878154),(1807,6863017558368784269427),(1808,411078048925814595148352666896638757109794),(1809,1914089222441812010),(1810,761945),(1811,113811198754843),(1812,38689869402176441069002778),(1813,10067492891),(1815,8966135553199758000274),(1816,117659489140822),(1817,963883577538953233),(1818,76473745654671820283650242),(1819,891425031574052344718489354278),(1821,487304290122605574901487157182466651111458),(1822,103916131229862),(1823,1121515067961442473),(1824,9298262516566905512115),(1825,9187568541327712297144),(1826,11142099159290017587238),(1827,950361788171845811),(1828,576512433108410385),(1829,12214280208),(1830,1094495670428688586),(1831,1117027414004433076),(1832,76473745663672971553325268),(1833,616567287988912271905296867522),(1834,1000352270272777460026809008157),(1835,12618469225971206258775),(1836,963817604559265807),(1837,4722722300228710776849),(1838,38689869460740830558609487),(1839,117661569523798),(1840,136351656124432),(1841,138554572144701),(1843,6604510890821396422682),(1844,981897973699403803),(1846,100616455241785),(1847,792372905794208221731897073678),(1848,1121528813870317752),(1849,73450287285873046319087750),(1850,11807051246230196125743),(1851,138555109081149),(1853,297140974715045566830390820916),(1854,544997683627483183),(1855,11843233084270147420234),(1856,1022417731935420554),(1857,13208332681419566997542),(1858,126456924520550),(1860,1117005962520502327),(1861,1117005969499996217),(1862,9150404814659709632569),(1864,1080962878159519856),(1866,594245071879327059109264850984),(1867,9187573055923462537397),(1868,113813011087375),(1869,129361814882706616266219546),(1870,1026919682966642856),(1871,108203104088588605979025455),(1874,7626800101776549144912080545464376),(1875,1116994970222714923),(1876,1094498966950027442),(1878,1080966172666880043),(1879,968389381894357081),(1880,138554572914812),(1881,981883686357368922),(1882,8855473044873370263623),(1883,1139547609419407541),(1884,8043712771770679378055),(1885,981897974504611855),(1887,8929075414271926919334),(1888,940910601038889697840082829372),(1890,626472924476817994559859818664),(1891,8965959893569615552647),(1892,69521167673662056447795350),(1893,9298276039463033053394),(1895,41875712504042078660114793304267882552),(1896,1135009369000632363),(1897,1040450275608486038),(1899,69520577260745462375579798),(1900,38690238436166247341867100),(1902,940906973449409311594649436220),(1903,8523269561548874596490),(1904,1094495120403906699),(1905,1117005965338992655),(1906,12618662935181008764995),(1907,73148092724462484783751307),(1908,132506989699121),(1909,131955758317654),(1910,16107814936),(1911,134156727894211),(1912,8855274857350157426731),(1913,284758551601751309691830812694),(1914,1134975281925677083),(1916,6937153602757642903437406078885910),(1917,1035947767908229147),(1918,7158178974346951868550),(1919,1080930438539321431),(1920,1035945570160394329),(1921,7584170063),(1922,118209849516210),(1923,136351186878542),(1925,131956832059494),(1926,139102919475402),(1930,73450729886136376067539078),(1932,8855473103705027756171),(1933,69521167570066619963170950),(1934,594267742928275589939755794544),(1935,623996742166607659126263726214),(1936,8929174493463661822102),(1937,626471110608410154864590667915),(1940,102814740168732),(1941,1080966725309087856),(1942,986406528176316550),(1943,968374536943911051),(1944,932345739924947091),(1945,1094498968963309715),(1946,1116995522328051832),(1947,6937183316948720518830955654995990),(1948,8966153571994233585811),(1949,599229175598801197092744413318),(1950,626456299680519723188659241094),(1951,118761685926071),(1953,8892366572059559641222),(1954,133605830647955),(1955,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16406e812b1711 0x12042188afd007a 0x19c0208001007e 0x21e441583108003) (w 0xbd400d8c4c807b 0x2574500403f85ee 0x446040419baa 0x173c2e4889c80b3)) (q (w 0x212c688886c80cf 0x3bd44364071912e 0x22e76e886480e7 0x3bb2047c3a70e19) (w 0xbc20940b184e6 0x172c44d40b78066 0x45c640bb8b92 0x49e000878e8207))) (q (q (w 0x407582c10bd5 0x288a0fcc359036b 0x1bd427a8d11051e 0x237446089fb0d1a) (w 0x427d85cb1c0e 0xadc045421786b2 0x13c0c8848a8457 0x173415b88430a3a)) (q (w 0x8d60008e691096 0x8f60008e6715e9 0x6440da8e5b0e1d 0x326a0dac2b706b2) (w 0x1dd439587130d0a 0x396a0dac001036a 0x21943918191056e 0x146457c83ad036a)))) (q (q (q (w 0x1474027823508ba 0x6d62e680011732 0x3b441ac89750bd5 0x6d444b886d00e6) (w 0x1474027823508ba 0x1e420dac0010516 0xd642f54235875a 0xb4e11a8af88577)) (q (w 0x51431043239096 0x1e3c03843378002 0xe3626e8bc086cb 0x8f21ccc2b71d81) (w 0x85c3ba423d856e 0x261c5bb42178eee 0xea60008a608737 0xe621dfc521009d))) (q (q (w 0x8f449e80eb042e 0x2ec10bc45d15ba 0x8aa11ec1b50002 0x2ec22e823d15be) (w 0x85a11ec001036a 0x17a210bc001036a 0x173410b43999c2a 0x1684258854e842f)) (q (w 0x2ec40f483be8787 0xf0c20643bf8002 0x1bf432983be8787 0x6d4433845d0456) (w 0x2c7c1cc422b842e 0x219c2e5845d1732 0x85c11582b7036a 0xd9210bc001047a))))) (q (q (q (q (w 0x22742e9845d00e6 0x11fc00081b5042e 0x85e03a801c836b 0x2742115c359158d) (w 0x210c15a82810322 0x212473487690e8a 0x1e443898774847b 0x33462643658002)) (q (w 0xd921dfc009081e 0xd960008add12c6 0x1db443281410e45 0x50656e8365121a) (w 0x146434983bf075a 0x1474027823d08ba 0x1c7a11ec0010516 0x43b488451a72))) (q (q (w 0x13c000814087df 0x41cd8521075a 0xeb41b28a728283 0xfbc0a08693077e) (w 0x11cc22e823d0516 0x21220a0c1b508e2 0xad415d423d8ba2 0x1dec44a89d501d6)) (q (w 0xaee000828b0ba2 0xefa1b2c5d110d5 0x147415d43bf875a 0x8f41b28e1708ba) (w 0x28c2ab41418282 0x2d4a1f7c40f189a 0x7a416e43f5819e 0x154412e80de85bb)))) (q (q (q (w 0x244c26b8c8b0d26 0x15c42d08e150c16 0x5060da814107f3 0x153c1ffc39b0d25) (w 0xfba212c307060a 0x10ac48943ef87fe 0xa2c21cc91f07ff 0x21d20a0c1b50282)) (q (w 0x6d641f8987046a 0xc0a11acad305c5 0x35d401f43038d32 0x5061f6828b0282) (w 0x1faa21ec00112ed 0x1e4444a872b1326 0x194c000804f15aa 0x228a222c0010b8e))) (q (q (w 0xb4a226c5cd0ba2 0x11743fc88050a32 0x89457f42d3889a 0x1474222844f95ae) (w 0x146457c8693075a 0x2e64169844d08ba 0x1e4444344458282 0x303c1298df1028a)) (q (w 0xa9c100845d15a6 0x258c31c844101c2 0xabc22e8add0b8e 0x1474137844f0002) (w 0x146457c8693075a 0x2e640a082d3088a 0x1a1a169c475089a 0xb4e23f82d319de)))))) (q (q (q (q (q (w 0x1acc59084830455 0xea437a83ad0457 0x1d8c40382c9008e 0x11343fc8805101a) (w 0x45698b4c808f 0x39da228c44d088b 0x47318c0f1cfa 0x1a8c78f445388a2)) (q (w 0x11d42298bf516fe 0x504023852104de 0xb4c23f8b9908ba 0x7d4091873288a7) (w 0x398c2e3865305c6 0x42268ad308a2 0x113a091c52503b2 0x114c09141d983b2))) (q (q (w 0x11740a082d3008e 0x48e322884a808f 0x109c20684b515f1 0x2e6402383e30d0e) (w 0x171c13a8aec808f 0x113e1f18b2685a7 0x3c52228c6530469 0x334229ca751476)) (q (w 0x11ee0708ab888f3 0x113c0ec82d30fc5 0x11345cc85190d26 0x21ac0a087fd10da) (w 0x76600080470eda 0x24f4000844d15b9 0xb2422e81d90116 0x11e023886d0eda)))) (q (q (q (w 0x2e12045c00116c9 0x1a3c48586530dea 0xd642e682c9087e 0x1fe4402880d0ec6) (w 0x278a0ecc0010ffa 0x10b406f854b08f6 0x43498c23075a 0xc8e191889685a7)) (q (w 0x1d22169c2d31649 0x79c391447b84e6 0x21b43b682c912ee 0x428e826f05a6) (w 0x278c083845285a7 0x147461182d3044a 0x1a4c59283ad03b2 0x11740a0842d0a32))) (q (q (w 0xe52169cb99008e 0x225c399835900ea 0xc4c33885cd1096 0x41c22084130d16) (w 0x37c2a589e301c2 0x461183ad085a 0x11f62e6886c88a7 0xb4c23e847908a5)) (q (w 0x11740ec851d04de 0x2c941d686930282 0x11c5cc842d0a32 0xb4e09189a683b3) (w 0x269c6a18da31cc5 0x12cc2d3826b05a6 0xb4e1e1840d0ab2 0x1f7c38f827305c9))))) (q (q (q (q (w 0x1da442188450e8a 0x10fc1ac8cfc85cb 0xb2417086491216 0x236a1e1ca1f0002) (w 0xd6413984539cfe 0x1dd43b087770e6a 0xeb400085cd0786 0xb4e75882d305ca)) (q (w 0xfb406686a31a49 0x180466b82d305cb 0x1484137842d0012 0x7645cc814108ba) (w 0x241c70642d3808e 0x148416483e904de 0x1db4432886708fa 0x2e6422e82d310da))) (q (q (w 0x173456e42d383b2 0x174c19143c38002 0x11044b183c3113a 0x466b89e301c2) (w 0x15d459283ad085a 0x2c9421683990a96 0xc8c539883a8647 0x2e640a0845d05a6)) (q (w 0x1c5a023c1d9008e 0x1c2a0ecc729028a 0xaa4153821f0336 0x104c1d68b4085a7) (w 0x29d2191c001081e 0x20121ccc15d019e 0x239a1e1c7f90f22 0x98a23cc55715e6)))) (q (q (q (w 0x12261128dd702ae 0xd643c88b690729 0x1734505448f8002 0x12ae0cf811c8947) (w 0x386a258c27514e1 0x1fb21f5c3e307d6 0x1e4225ac889028a 0x11741fc880b0ba2)) (q (w 0xfbc1d688050ffa 0x20041ff847308e2 0xfbe0a080470ff2 0x14740278e490e3d) (w 0x39f402744b98002 0x195a265c0010a42 0x10fc07480e506ae 0xf6c2a783ad0882))) (q (q (w 0x12c42c881490ab2 0x1a4c4208903097e 0x2b7445b89630996 0xcf425c88450e0a) (w 0x8f474587df1226 0x20ec42487691086 0x20f44078793107e 0xd5e000804708ba)) (q (w 0x218444085d10369 0x47248728836b 0x12c6000870487b7 0x1e4433086c51291) (w 0x155c20983ad0656 0x95c10080b50aa2 0x514258890511da 0x24349845d07b6))))))) (q (q (q (q (q (q (w 0x79c48e89928013 0x3aec4318723028a 0x392439840098012 0xffc48989cf0012) (w 0x4023845d036a 0x147428c804f06ae 0x22c2004c00107de 0x79c19181d1016a)) (q (w 0x38043988ee306b2 0xc8e4e785d1112a 0x13c1ab800906ca 0x147428c81b507fe) (w 0x26000804708ba 0x19c424780750e2d 0x1fc43f585d10e0e 0x6d41ff80090fc6))) (q (q (w 0x11c22e851d009e 0x5ca004c00106ae 0x7a44fa872b0402 0x1d44330889101e2) (w 0x80475d8c9882e7 0x1d244a981e913ea 0x18040b9879110ce 0x104c05a8521009e)) (q (w 0xf2c70b80010652 0x244c1ff839b075a 0x11c4239845d036a 0x11c1f7800906ae) (w 0x10fc228868e82e7 0xffc0f4839b075a 0x1f9c3f587ed06b2 0x148402781730fc6)))) (q (q (q (w 0x11c238847308ba 0x40048e1706ae 0x1b140788d3282e7 0x28dc2a78af308f2) (w 0x33f43c88a7287b7 0x11cc29283db075a 0x6d41ff86931c2e 0x2b9a0dac04708ba)) (q (w 0x6d41f743db8002 0x260b983570012 0xfe20b9c0011571 0x366476241b5885a) (w 0x11c0da800886af 0x202c2e883c28013 0xf0e21283ad036b 0x14640da8693077d))) (q (q (w 0x13c1d68452836b 0xefe00085210736 0x15641df88d11d49 0xd6439f82810786) (w 0x1fe4402880b0ba2 0x244c00081b5100e 0x117423984710872 0x5043fe80471002)) (q (w 0x36d41fa8b34836b 0x1b1448983ff17aa 0xefe3138ad7093e 0xb346cc818106a1) (w 0x151c5d08a4719ee 0xca41cd84b7095e 0x1a4c677891307fe 0x11c23983bf0932))))) (q (q (q (q (w 0x6d60da800907d6 0xe6e5ea805f1b69 0x15c421c8b491225 0x6d400481411002) (w 0x12246cc43bf808e 0x4841cd82cd059e 0x386c1e589b90732 0x2abc13243998ae2)) (q (w 0x26e41cc86928787 0x11c00481b5077e 0x230c05a8eae8013 0x27c42e8800115de) (w 0x6c55a878505e2 0x155c1008011002e 0xbdc17a854f0ab2 0xc0c2a785711066))) (q (q (w 0x2417b82f50fee 0x113c68940098282 0xfea0a0c00915f2 0x422141b58002) (w 0xe6600084408607 0x10021dfc001087d 0x420143eb8002 0xfee00083fc87df)) (q (w 0xe521fec001088d 0x44bc43958002 0x100e0008ab68803 0x230a212c00115dd) (w 0x42e344398002 0x11060008adc887f 0x1c1a221c00111b9 0x456844478002)))) (q (q (q (w 0xa660008298889f 0x1b3a027c001009d 0x454944518002 0x11e6000856088a7) (w 0x1c4a244c0011881 0x4466448f8002 0x132e0008bba8973 0x2b82271c00111a5)) (q (w 0x46e544eb8002 0x14060008ae889ff 0x381a28ac0010bd5 0x427645478002) (w 0x157e00086d489db 0x38222b0c00118d9 0x464145638002 0x159e00089328acb))) (q (q (w 0x39f2245c0010915 0x4714456d8002 0x16b60008ece8af3 0x3b622e2c0011205) (w 0x477c45c78002 0x17a60008bf88baf 0x39222f5c00114ad 0x479b45ef8002)) (q (w 0x600089ea8bef 0x5022fec0e107f9 0x3ac1c941418c7a 0x18863bc880912fa) (w 0x4fc1d08a6309e1 0x7441ca82c3094a 0x189433889fb05b6 0x3444347868b0ca6)))))) (q (q (q (q (q (w 0x281c31082a901c2 0x185c0d381b70e5e 0x16d429a81e102f6 0xd64135824b1922) (w 0x21a43bc89690b42 0x244c235847f09b6 0x211c3d7852708ba 0x146444588930a36)) (q (w 0x1734450851d0fa6 0x31ca09fc87d105e 0x9e46ff44a58316 0x189416d81cf03a2) (w 0xe541dc86750ca6 0xee618c8359183a 0x73c0e882790949 0x19d4329862505b6))) (q (q (w 0xee41ca80e501d2 0x2e4c4ec886906b2 0xc64503877905a2 0x216415781bd0eaa) (w 0x343c2e084170862 0x14cc298848115fa 0x211c416887b03c2 0x146444588930a36)) (q (w 0x1734450851d0fa6 0x38d429a43b9827e 0x325c52244a58902 0x4fc1dc8481094a) (w 0x21f441785cd1142 0xee617b8eee827f 0x2c542b8850b0622 0x9cc4f04531925e)))) (q (q (q (w 0x188634083ea8a67 0x2172315ccef0a9d 0x3d422b462d8b9a 0x5ec29a83810c63) (w 0x23c406e8a45050e 0x1fca31ac59f0486 0x17343ac463f8b9a 0x19162e6888e8c87)) (q (w 0x353a325c96f0369 0x19140a2864b0b9a 0x168c25e862d0c7e 0x146c21684170c6a) (w 0x1a0c2f6854c8c6b 0x225c6a7880d036a 0x18d456b862d0b9a 0x146428d851d04de))) (q (q (w 0x15443d482010156 0xee431583ad19de 0x10cc298842d082e 0xf0e1e185548c57) (w 0x20da2aac5cd1109 0xd644e546358b9a 0x51449a83ea8c97 0x2734264464f817e)) (q (w 0x2ef40da44c991ca 0xe4c33e80e100e6 0x20340e789750c3e 0x278a331c8971da2) (w 0x36fc6db8c171a46 0x3ce43318ab51742 0x1ccc0f3864f0fe6 0x1a4c20b85cd1a9e))))) (q (q (q (q (w 0x1cca334c6450c5a 0x19d62e6884b00ea 0x18d452286430cd2 0x146428d851d04de) (w 0x127c2198531085a 0x9be315859d0aea 0x1202298c5cd1095 0x9be09f8b3304de)) (q (w 0x14ce05f83190a65 0x169c0fec1fd0a69 0x14c431f8533097a 0x1cc40645338c86) (w 0x1c634685cd00e2 0x173444b854d1019 0x2ad410080710c82 0x14cc79c83d11c5e))) (q (q (w 0x18b4322804f08ba 0x9bc34387a90aea 0x1a1c1888b05027e 0x146c67785190a3a) (w 0x9bc31a8555027e 0x1ce2e6889680e3 0x11fc1378b9900e1 0x146c023407184de)) (q (w 0x18d4137813f00e2 0x5ec28b8534808f 0xcec3684071825a 0x145e06680c90677) (w 0x1ccc4ba81e70725 0xd42299c80d112e 0x14ca2a6c0330056 0x43c07080f50b9a)))) (q (q (q (w 0x3b8419d45338a9a 0x19d42998f43023e 0x1c41438f330a2e 0x33bc28c851d009e) (w 0x16842d385750a36 0x11c31e843309b6 0x9bc09f86350aaa 0x11ac67787a8808f)) (q (w 0x244a299c57108e2 0x10b470a85a109b6 0x14ce2b883b90a66 0x9be09f826f008e) (w 0x13a315ce430901 0xcd425d463f8a42 0x371a19ac4d91786 0x31c4c4421b8436))) (q (q (w 0x19a606787b48c87 0x67c07c8c4303bd 0x1a5664584e48cf3 0x314a34cc1690399) (w 0x134234ec00d136e 0x1a6471044d182e2 0x194c3128e6e8d33 0x1b2602c86f48d67)) (q (w 0x64414c45b38b66 0x62e880008533 0x2972366c2c91c19 0x36dc66d46cf8df2) (w 0x88c05082ac8da3 0x564111811a8dab 0xb5a36fc26704ca 0xfc2373cbd51e46)))))))) (q (q (q (q (q (q (q (w 0xf0616b846b0782 0xe72374c28504c9 0x1b4413346f99a7a 0x58a368c0cb01da) (w 0x58e61e8c3f025a 0x1bf66ce8bd10c15 0xff2381c3b702e5 0x1ae42784705876e)) (q (w 0x2cc5da87988d73 0x1c4e2428b448e0f 0x146c2514715904e 0xd6433a866e8ebf) (w 0x13c447889708fa 0x18d428e8519062e 0x128c02385370aaa 0x1134216862d082e))) (q (q (w 0x276218bc75f0a62 0x198c23e877f9726 0x1ccc33a81e70cde 0x11c29b851d009e) (w 0xd4c2988431082e 0x353c447843317e2 0x18d452283170a32 0x10b431684a30aaa)) (q (w 0xc5e2e6875f089a 0x17d2331cc9f07a5 0xd1c59186ab02d6 0x15546904675895a) (w 0x128c0238537062e 0x371423e478f889a 0x12f4240845d0c7a 0x191403984850f1e)))) (q (q (q (w 0x1d7c2988519175a 0x14dc2aa86350c5a 0xc5c22684a3008e 0x14640a0848080e7) (w 0x155431a847d8a36 0x11c29b8073175a 0x11e251844d062e 0x120423583f916d5)) (q (w 0x1ab402387b71c2e 0x146c70b8e150902 0x2f7a039c7b7008e 0x146c70b80470a3e) (w 0x385a039c42d00e6 0x1ce03983178a36 0x227a1fcc5d11015 0x146c0fd444d8ba2))) (q (q (w 0x174c44c44a38a46 0x215c1db88668a63 0x9c5aa45558ba6 0x1a042568b2307de) (w 0x1b5c36c835f1196 0x2224242853f08a2 0x20a443b88671122 0x3a42013c8570f56)) (q (w 0x23e467b85a50492 0xc4c013462d954a 0xe6403780e5073a 0x1b64312868d039e) (w 0x18b42ac853f0db6 0xcf4242845106a6 0x219c44887771112 0x161c2aa85d3007a))))) (q (q (q (q (w 0x11cc238845d030e 0x148c02780470902 0x3967288530804f 0x148c0278a1f004e) (w 0x146c24084710d26 0x147c0238073062e 0x201c15a8514804f 0x11462e988670eee)) (q (w 0x219c3bb80eb100d 0xe72228c5d308a2 0x2c02880570d3e 0x16d40e186af0a3e) (w 0x11cc2d2862b0b4e 0x1b2028c60b0902 0x16942da81c300a6 0x7ec02882cf0552))) (q (q (w 0x1204239802700e6 0x148c02383170a36 0x15e2e98e9080a3 0x15c2e98e3f0079) (w 0xc5c239847100a2 0x9dc28d8481008e 0x201a028c047062e 0x1bc15a86f90552)) (q (w 0x246c32481d105b6 0x51412b8637124e 0x2224291804f1436 0x2fc2d084d70696) (w 0x92414187530fda 0x9ac01383170afa 0xf4039885700a2 0x174c3bb847108e6)))) (q (q (q (w 0x9de28d80470902 0x1a0c027863913b5 0x22242aa83ef0a46 0x2fc18983250a62) (w 0x1fb43a9835112da 0x3a4414281810306 0x174c42b803d04ee 0x11cc238831700e6)) (q (w 0x9ac023851b0902 0xa94403427780a2 0x151415782b50402 0x1a24329899d05b6) (w 0xaa2192c5d30d1e 0x123c0708807059e 0x155424283250732 0x148c50d87a90a62))) (q (q (w 0x219c238845d00e6 0x174c02388910eee 0x168426b88890d26 0x1441358027062e) (w 0x11cc2e9803d04ee 0x146c023848108e2 0x201c192848e8a2b 0x22240298dd9090a)) (q (w 0x70c28f806d1122 0xa1c29181fb1436 0x16d42dc85310aaa 0x219c3bb85150ae2) (w 0x4cc09681350ba6 0x11cc028826b04ee 0x1cc023848108ba 0x9e28d8027062e)))))) (q (q (q (q (q (w 0x11a028c20f100d 0x385a013c027142e 0x9c28d82778866 0xc962e88894862f) (w 0x291228ac5d11ae1 0x146c70b846b125e 0x11c01382f306c6 0xb4460c855086c7)) (q (w 0x27a42878631194a 0x2e241888b8f0ae2 0x11ac2188925125e 0xc5c01380731c2e) (w 0xd8e28d8363008e 0xf2287c5d10cb9 0x1a0472b403d8ba6 0xa5c0378641073a))) (q (q (w 0x1ddc07582b50726 0x18b644888071d5a 0x51410086670fd9 0x232c4df84ad0a8a) (w 0x303401b867f0cf6 0x222420b831301b2 0x11da31ac857076e 0x41410087ed017e)) (q (w 0x42403f8f3d153e 0x18b431a839d0106 0x13c7288531090a 0x148c54b86931122) (w 0x219c3a9851f1112 0xc0423985d310ae 0x146c70b8431007a 0x105c0398387008e)))) (q (q (q (w 0x18b61b18317004e 0x9f413c818b14c5 0x194c4fd82db09ee 0x1adc29f86db0dae) (w 0x222444883b7090a 0x215c3d588670ea6 0x17042ac82af0ba6 0xdc41c0837f0b76)) (q (w 0x10c4728803d0a62 0x13c70b8693143e 0x11c2d485230a36 0xd8c18b802700e6) (w 0x1dea013c62d06a6 0x201a039c0eb0ba2 0x174c3bb43178ba6 0x18b62e9886686c7))) (q (q (w 0x1d4a013c51f004d 0x174c42b46358ba6 0x19163468d108c83 0xc92333c37b14c5) (w 0x8f2357c827148a 0x1ade0138811148a 0x291209fc13f0899 0x1d7e2e8888d1046)) (q (w 0x4400b801b0a1d 0x1e3e6778c128a1f 0x17443ab80bf0fe1 0x1e8628c875e8f3f) (w 0x105c54284f916ba 0x1e3c09f86af0d6e 0x34dc1b2842712d6 0xf9c18583e1061e))))) (q (q (q (q (w 0xf9e2188047004e 0xefa3c7c46b1739 0x13e44b18a8508ba 0x2c745ae83b70cf6) (w 0x25ac3c7836506b2 0x105c0238a410ebe 0xc942878027047a 0x4c409a85148ebf)) (q (w 0x11cc60247a5826e 0x1ed62e887f08f4f 0x1e943d385190ebd 0x1d7e09f83e7008e) (w 0x13c25681cb1af1 0x19fc28e88cb13f6 0x2c743378319090a 0x146440c8e8506b2))) (q (q (w 0x29143578011102a 0x10b409f84170d6e 0x259458e41cb8ebe 0xd641db8871077e) (w 0x21d4430851908ba 0x72c41f892f10a2 0x105c01380470f1e 0x1d7c216813f07ce)) (q (w 0x1abe13982da8397 0x1faa35bc74f0fd2 0x1adc24287510d5e 0x14fc2a182010dd6) (w 0x1a0c33d8653137e 0x99c3ef46af83c2 0x37bc3a28175017e 0x99c3f446b7816a)))) (q (q (q (w 0x37f43a78175017e 0x17dc05a86b7163a 0x147401383b70d5e 0x51448e82da8d5f) (w 0x6b453146b784e6 0xb6c0e784f104f2 0x1b5c329862513f6 0x1bac10085410db6)) (q (w 0x121403a86b70fc2 0x21543cb835902ca 0x1c1c3a388530e42 0x11c2d486af1072) (w 0x14740278527004e 0x370433d46af83c2 0x213443285d7090a 0xa7405a8a491076))) (q (q (w 0x5d475f82671726 0xc3437582010e16 0x193c3f14707837a 0xb423ddc7491d76) (w 0x13c3dd87bd8efe 0x6f4357870703c2 0x16642528371055e 0x15642ce830d0602)) (q (w 0x27f42e0851d1722 0x11c28c850b08e6 0x4fc3af842d0396 0xc64013841707ce) (w 0x1dfc31987f88f77 0x210c3a287df04e6 0x9c41e880f1076 0x21323e0c04f0a4e))))))) (q (q (q (q (q (q (w 0x1f023e4c0b30efe 0x161c01387070f76 0xabc0de86af0f92 0xdc428c85590b3a) (w 0x16642528417027e 0x27f42e0851d1722 0x11cc18683010a16 0x1d7c21680470396)) (q (w 0x1ef4431470787ce 0x12940de86af0e0e 0x15642cc859d055e 0x2e444fe85c10a3a) (w 0xdc428c84730a16 0x11c0e5830d0602 0x10b409f83e7082e 0x11e43f8413f8ebe))) (q (q (w 0x105c45b89050b2a 0x12960f387308397 0x1b942cac59505b6 0x72c3268479124e) (w 0xabc2dd8559082e 0x2b4c02780470b82 0x4fc29b826f0f6a 0x15403183848397)) (q (w 0xff40708a9f055a 0x72c1008557075a 0x1a4c18884bd0d1a 0x2e84013823d06b2) (w 0x147416881790306 0x4b43d2850f07ce 0x27f41a684a109ce 0x170429b826f064a)))) (q (q (q (w 0x165202ac047027e 0x2b4c02a86510dda 0x27f420b82d11742 0x170415785bb0ab2) (w 0x5e40c1812d097a 0x128428e804f09ce 0x4fc29b826f069a 0xa741684055808e)) (q (w 0x1541b28c570d6a 0x17044fe83e7086a 0x139c0968693008e 0x4fc29b826f0942) (w 0x17444464055869a 0x9bc02a85190397 0xfe202ac13f0a6e 0x1bac6c482010992))) (q (q (w 0x1d5a1a6c04f03c2 0x3b8c1a687b50d6e 0x13c28a817b0ba2 0x14740f081bd0396) (w 0xabc02a85350a32 0x11c01389fd0b82 0x4fc29b826f064a 0x1e8418c864e80ab)) (q (w 0x1ed4013823d082e 0x143c3d28a4112d6 0xd3609f853704de 0xd321f3c0271dc5) (w 0x9bc1f38757094a 0x12921a6c13f0a6e 0x11e609f853704de 0xd4c1ac863106c9))))) (q (q (q (q (w 0x19c4472839507f2 0x8f4341867f0c4a 0x192c1b244c9804e 0xeb455a8abf07f2) (w 0x72c18c84c9036a 0xd3423c851919de 0x9c11e841707ce 0x29044b584f9064a)) (q (w 0x1e9402380550a16 0x4fc29b826f0a1e 0x11fc28e85d1009e 0x152413582da80ab) (w 0x1a341df83ad0aa6 0x13c435e86bb0ca6 0x13e415784830d26 0x2c542b889e91ca2))) (q (q (w 0x10c401e8473085a 0x11c02a82771c2e 0x15a09fc359086e 0x1844167814f02ca) (w 0x44c0c385df0552 0x43c03781d1039e 0x3a602380e101d2 0xabc08080d305b5)) (q (w 0x150a080c0550c6a 0x13e42ac84f5135e 0x3a408085c10b7e 0x10c401e8473176a) (w 0x194c50f804704ee 0x27ec34785ff0c4a 0x2e405a899d0d16 0x1a2433e8c0b017e)))) (q (q (q (w 0x18d420b83b7077e 0x15470b842d0c82 0xc5c0c8845081d3 0x847728b1d01d2) (w 0x1a2c34486710cfa 0x4fc29883b7077e 0x190420b8363143e 0xd6421b8e17085a)) (q (w 0x148444440e980aa 0x19f458e81018ba6 0x14c41db83bf0d12 0x385c2168641082e) (w 0x1a5c728413f80aa 0x3a4027813f029f 0x15470b8431085a 0x3a61ac8437008e))) (q (q (w 0x385c218842d029d 0x4fe21b804700aa 0x65a0a7c5d31111 0xa440d680230132) (w 0x12b4024847709ee 0x114c242831916ba 0x232c33888291112 0xff44df867f13f6)) (q (w 0xedc1fd867b12c6 0x14842e9809986b2 0x14c40e28417004e 0x385c2168641027e) (w 0x1bc715419780aa 0x2d4080866f0eba 0x105c09f8531032e 0x15470b842d0c82)))))) (q (q (q (q (q (w 0xa146e4410186b2 0xaa415682cf1b36 0xc4c2cf84ba827f 0x3c460e815d1dbe) (w 0x4fc0708f2b01da 0xedc20b81871d5a 0xff209fc537091a 0x18744b1836308be)) (q (w 0x287c1b881cf074a 0x385c2188277007a 0x1cb409f807500aa 0x1eac41488770fda) (w 0x2e405e80bf0ba6 0xc041868635016a 0x11c13b8431007a 0x40402780e906b2))) (q (q (w 0x385c2168641076e 0x2e9c06d413f80aa 0x15c2ac80fd09b2 0x804167854306c6) (w 0x17e431a82ad0552 0xfec33d89bf0d06 0x38420b842d0c82 0x10c401e8473176a)) (q (w 0x11c02a82771c2e 0x3a40c38191062e 0x258c1fe8101009e 0x105c09f83fb0cf6) (w 0x385c2168641076e 0x1cb202bc35900aa 0x13d42968a1f0dee 0x19fc31289fb00ae)))) (q (q (q (w 0xedc09f83fb0d06 0x385c2168641082e 0x404027835900aa 0x9ac25785a280af) (w 0x27a4157857105b6 0x10c401e804708e6 0x15450f8e1704ee 0x120c27886bd0ca6)) (q (w 0x14c458a8e5109f2 0xf4239842d00ae 0x15413b8e170862 0x13c1ac8437008e) (w 0x19bc07240578202 0x53c2e9872d00ea 0x40402780570d26 0x190420b843706b2))) (q (q (w 0x15470b8431085a 0xabc1c94057808e 0x115c4f4831701c2 0x287c2168b890c62) (w 0x9dc01e804708e6 0x36e02a8e170862 0x19cc35f80210ba9 0x187c3118bc90cfa)) (q (w 0x23940d380e301ce 0xc5c16883931396 0x190420b80470b52 0x20a43d58e17085a) (w 0x1dfc157805506c6 0xe0458a89fd0b82 0x287c03a80db06a6 0x15c316842d038a))))) (q (q (q (q (w 0xf402384730e5a 0x15470b843104ee 0x198c05580688043 0x3d41c08b1507a6) (w 0x6d2034c63113b2 0x83c4f640db8dc6 0x77c3f6813b04e6 0x38407781091ad6)) (q (w 0x121406d83ad1492 0x6f4290814f0632 0x15642ce82af0372 0x16ec2e0853105a2) (w 0x105c1c08b1513fa 0xe5c18086350c82 0x840278069062e 0x11cc02b862d0ba6))) (q (q (w 0x10b42188277007a 0x36e02a80471c2e 0x15c43e58c1919a1 0x13c03480db1712) (w 0x11cc180842d0042 0x9dc70b8431007a 0x11c02a80570c5a 0x174c42240218ba6)) (q (w 0x174c448403d804e 0x8602a803d0042 0x135c34940558902 0x244c70b896d1ca2) (w 0x21e4415847108d6 0x11c02a85d30042 0x12f4389889080af 0x11ac316845d0ba6)))) (q (q (q (w 0x53c298804700aa 0xd64242844e80d3 0x16842ac80db9122 0x385c010814f00d2) (w 0x174c320862d08ba 0x11ac02b85310aaa 0x13a034c04700aa 0x19c4290839500ea)) (q (w 0x22441ac83bf0d16 0x15c298855500d2 0x1cb4235862d08ba 0x15e2e9804700aa) (w 0x8540c0802d0085 0x135c4b685a706a2 0x15c1898319029e 0x1544898e170042))) (q (q (w 0x174c43c882b008e 0x1214448402d8c82 0x18b422e80da8087 0x15645b6814f0a62) (w 0x245b5834b0b42 0x244c238846b004e 0x20ac02a8e17005a 0x11c01085d310f2)) (q (w 0xad4075804080af 0x41c3f68ce9062e 0x28dc05a80cd018a 0x16e41358057075a) (w 0x2dac1a585a10b4e 0xd8c01680090a62 0x11ac23884730c5a 0x20ac43c80551226))))))))) (q (q (q (q (q (q (q (q (w 0x9c0238e170ba6 0x16d40fe402d8042 0x25a42d0857d0083 0x84023845d0576) (w 0x9c6948481005a 0x26ac18140578042 0x5141ac845d04ae 0x2014401848104e6)) (q (w 0x146402b87d90e7e 0x103c05a804f005a 0x103c06680578042 0xb428e80210166) (w 0x16842dc8ce880d3 0xc8c3da40db9a62 0x1204083845d01b6 0x2be469480cd018a))) (q (q (w 0x14dc0108027081e 0x1464023851d009e 0x2f1c68840db805a 0x3442072c61d12c6) (w 0xb3c48585c108ba 0xb6c3cc86490a1a 0x31cc3f082c3071a 0x64c0c58145197a)) (q (w 0x3940e781d1030e 0x1c8413581e700ea 0x213c42a885312d2 0x1a428c80db12d6) (w 0xbb41d68021008e 0x147402783bd076e 0x147402b4069805a 0x8420780cd005a)))) (q (q (q (w 0xeb4034876b01b6 0x1edc40a4057876e 0xedc010805700d3 0x2c4c69485a080af) (w 0xfe428780da81cb 0x102039c96b00e6 0x844b484810b36 0x330c020c0470afa)) (q (w 0x36e010804712d2 0xcc489859b06a1 0x21c2e085bd0056 0x1e64655850d059e) (w 0x1bec06d838d1bb2 0x2cc01389690a3a 0x11c0108851102a 0x104072402b805a))) (q (q (w 0x103c06687b7004e 0x1cc01580db8042 0xb41db805701c2 0x1744771402b875a) (w 0x95431b8671072a 0x2ad43da8ad30f3e 0xd6410082bb07f2 0x13c34983250aae)) (q (w 0x72c18c845d0a3a 0x1204004896b0a32 0x9c21b802d0042 0xeb4015826f089a) (w 0x285c1b2402b805a 0x19d202bc021008e 0x232c16d84a70586 0x150436d86d70ca6))))) (q (q (q (q (w 0x43c58382a50402 0x15340d38319090a 0x2134431851703c2 0x14d419d8eb3178a) (w 0xe3428e80db0a32 0x15f402085b90b6a 0x136c2d088650ab2 0x217c3b684811226)) (q (w 0x25a41358a170f36 0x161c29380271c2a 0x15c13780470042 0x10601683ad0056) (w 0x1041798f0d1031 0xae01583ad008e 0x1682020c50b1a6d 0x344c1e740738af6))) (q (q (w 0xb207ec57b01d3 0x1ae41df41018a32 0x20647428359090a 0x244c2358011104e) (w 0x127426d848108ba 0x9bc28c8dfb09f2 0x11c010802d0056 0x53e1ac844e827f)) (q (w 0x36c04f80b91099 0x2b41ea820101c2 0x31cc61382a50552 0x74416181930ffa) (w 0x1d2416d81cf11ca 0x205c3b6885f1d76 0x1b6c3298625029e 0xac01384850a7e)))) (q (q (q (w 0x1174016826f0a6e 0x11c2dc855908d6 0x150c4d6897a813f 0x1a24329899d05b6) (w 0x218c1ac83bf0d1e 0xb4137802b013e 0x16e42ac846b08ba 0x2d841cc409f808e)) (q (w 0xaa410080e10a86 0x1a1416d40ad854a 0x2b440282b5091e 0x69c04f877510ca) (w 0x7840bd89a3178a 0x1474135804f0a6a 0x1cc137802b0b4e 0x16e42ac846b08ba))) (q (q (w 0x84016813f0902 0x146401085a1008e 0x12144134073805a 0x208c03483191862) (w 0x12f42ac859b12d2 0x1c54034409f89aa 0x11ac48988191046 0x135404f85bb08ba)) (q (w 0x1cc25e849b09b6 0x84023826f027e 0x199a039c02b005a 0xb3c166851502ca) (w 0x62c27c82370b7a 0x2b2c2788545022a 0x13c24283f90a7e 0x146428e81cb0576)))))) (q (q (q (q (q (w 0x11c01685270b52 0x1a244ce868b13f6 0x1cc1928359077e 0x1cc1b2845d0056) (w 0x53a04fc0210902 0x72c1928485178e 0xd9404f85590a32 0x1cc015802d0042)) (q (w 0x27c21b8056813f 0xaec1b2405780e6 0x1cc240845d08d6 0xfe428e80470042) (w 0xf4204fc073005a 0x1e7c55a851d1576 0xd644b58319182a 0x11ac23883650012))) (q (q (w 0x1a4c04f805508ba 0xb40158027064a 0x72c02b844d008e 0x72015c0730202) (w 0x14d2016c0170036 0x29c08740578876 0x4c006808714ba 0x147401e40738186)) (q (w 0x6dc65f409f8056 0x15f43198def0ff2 0x25a42d0826b02f6 0x20f43ef809f009e) (w 0x15c2e985d1101e 0x154421891309b6 0x204411e826f0a6e 0x11c01e883f0042)))) (q (q (q (w 0x27e013802b1082 0xedc2a680ad1a91 0xf5406d88390676 0x6dc0fb851700e6) (w 0x16846f785590b72 0x14dc04f838d1766 0x20ec238845d04de 0x244c26d805708d6)) (q (w 0x8f402a883f1022 0x84015803d004e 0xac01e8519008e 0x9e02c8b868043) (w 0xe62015c0f11bb1 0xedc1f7403d876e 0x33bc3438e50808f 0x143458a8b8f0012))) (q (q (w 0x25b447784db1bde 0x1561c6883f1022 0x1da43fc80eb1329 0x20e204fc2af059e) (w 0x2b61d683b71e7e 0x16f4141809f1bdd 0x2b426585590b4a 0x24ea04fc43f0bda)) (q (w 0x2b62d085bb09b6 0x2c0413585ef0e3d 0x2b42ac85410402 0x12c44ce809f1076) (w 0x147442187c3090a 0xe34420883f1022 0x37bc2868055108e 0x8428c838d1d6e))))) (q (q (q (q (w 0x104441c40558a36 0x109418980b507ee 0x169425e826b094e 0xeb425886a10b42) (w 0x83c2a085450ab2 0x1f7c258899d1082 0x8428d851900aa 0x1374541843c813f)) (q (w 0x170415782cf1bde 0x15f404f87f90082 0x842ac84cb075a 0x12e2020c51b108e) (w 0x2dac3e183131be2 0x20e442388410a3a 0x15ec020883b076e 0x146401085590996))) (q (q (w 0x10628d8055108e 0x12e4012804b1431 0x37c419b84f7039a 0x14745db87c3030e) (w 0x84410280410b72 0x20f42ac857d0a82 0x26744208793101e 0x246c2208a050962)) (q (w 0x1543ef8021088e 0x211c04f87f90a32 0x14743e140418a36 0x168425e84a91be2) (w 0x12c435088410082 0x8428d851900aa 0x1542b880de8083 0x211c242804080ab)))) (q (q (q (w 0x146c420869300aa 0x10628d88430a32 0xf6a02ac2810e89 0x1a041f7409f83ea) (w 0x36e31c843e815b 0x32e206fc6c90b5d 0x7a40134101859e 0x53e6408440827f)) (q (w 0x20544178181876e 0x6b6010843c832f 0x72e13386130b4d 0x111a0fbcb43087d) (w 0x27ec22341fd9352 0x9be29081a0847b 0x37e27d85cb01bd 0x111a13bc2af03ed))) (q (q (w 0x9cc2f742bb9196 0xb6e01087210e8e 0x1f8218bc0210acd 0x8b216dc7c505b6) (w 0x174c09f43238156 0x36e06d8252864b 0x80406d433b828a 0x25604a85dc81b7)) (q (w 0xb7c12982570466 0x7cc0f786530c72 0x38ca1a6c027087e 0x14f41fe43518a46) (w 0x33da1b1c3591af2 0xb6a1b2c1330afa 0x133a16dc72106a2 0x94471b435182de))))))) (q (q (q (q (q (q (w 0xf3e16d8e308727 0xebe6b483af1ce1 0x3a7a1e8c0590dc9 0xaee42c88550576) (w 0x20e40f08e590acd 0xf9e28c88530a36 0xf9c29a84f90711 0x12e4242851b1072)) (q (w 0x12f442c814510aa 0x1f1428c88530576 0x215c22389fb0fc2 0xaee01083cf05b6) (w 0x24e20fec35903f9 0xa9a1c4c26b1bee 0xe2442b43e7984a 0xf9a1c4c2bb05b6))) (q (q (w 0x8410687e101b6 0x5143cc838904ee 0x146467788531c16 0x215c3f083cf0f8a) (w 0x8410682bb05b6 0x155c7a28dbc81b7 0x3ba42c84277854e 0x249c32486e505c6)) (q (w 0x51413b820104a6 0x24e428c8cef10a6 0x15642bb87c510b6 0x2f5c28e8cf10b82) (w 0x1f8406d82cf0a1a 0x83415d82db10ae 0x147402740db8042 0xe44560876a841b)))) (q (q (q (w 0x217401080590c92 0x5142b240db81b6 0xaee010843e84ef 0x4cc6778ea907cd) (w 0xd641fe421f843e 0x1f8c3ef87eb076e 0x74c7788c7885b7 0xffc542438983a2)) (q (w 0x173c4f287e88723 0xe8c1cf43cf8fe2 0x3ac15a848a873f 0xfe615a81ac8747) (w 0xc641ffc6210885 0x10de0fa81028823 0x13aa21dc2b70b65 0x2b0c0da444d8ab6))) (q (q (w 0x2bf42168140889f 0x20ac79588b288a3 0xb3c748445f82b2 0x54422f8479859a) (w 0x3a441248f1c88bf 0x3caa241c15902a2 0x140c378448f82b2 0xb7c13582650402)) (q (w 0x12c421f899d0ca6 0x842478a81055e 0x117c0ad84830372 0xa8c12d8f1c88bf) (w 0x96e22f81590336 0x366c15181d7021d 0x117c0a8887904b6 0x358a12dc1591e56))))) (q (q (q (q (w 0x255c12d8ccd167a 0x12c44ce86f088bf 0x20ac36f44839b86 0xa6c22f448f92ae) (w 0x86443c8d9b1812 0x12c44ce86f1091e 0x96c53a85210042 0x120c663445f8402)) (q (w 0x1bc422f819b059e 0x29d429084b1133a 0x196410c820104b6 0x117e01089570446) (w 0x8401381e1198d 0xa14748819b04d6 0x196410c848f08be 0x9a412d89570446))) (q (q (w 0x3cac1a4425b84b6 0x96c06180c90cb2 0x117e12d825d0693 0x219c28883670781) (w 0x10840ef8099037a 0x32b43a9885700fa 0x14844228891019a 0x2d40e2882b0a46)) (q (w 0x86436a889b08be 0x89444c825b04be 0x32c46b540998692 0x96c41586d50132) (w 0x67c6ae409988be 0x26612d882b0132 0x104435084171425 0xd2618c84850962)))) (q (q (q (w 0x117c12d882b1c25 0x2c6c1268d588907 0x97c0a882a31bb2 0x26422f825b10f2) (w 0x14840058f2b1502 0x219a151c483033e 0x2824648847707e2 0x5fc2d385a3082e)) (q (w 0x121415481bd1d22 0x80410c88910a46 0x2224151826303be 0x215c54085211132) (w 0x2d40668f2b00fa 0x2c04c845f04b6 0x266241819f0026 0x5fe44b84610ee9))) (q (q (w 0x202a11ec23d09ed 0x84220425b84ea 0xbbc27888248547 0xf742b543f185d6) (w 0x1bd415b843b0b5e 0x2aec66e445f80b2 0x32b207bc01301ee 0x11de1548bb700c2)) (q (w 0x302a241c3a719b1 0x283c3ce83b7174a 0x110425889bf0cfa 0x47c12e80b50402) (w 0x328c11282230caa 0x10fa247c1070042 0x186c41c44af9872 0x20ec42388431082)))))) (q (q (q (q (q (w 0x133e1b6839c8993 0x367c1e983e10b49 0x11e18c804687c3 0x123a080c4730201) (w 0x142c29a448f8192 0x6160c2834f09ab 0xd3e43483f310c9 0x1f1a1f9c3f30ee9)) (q (w 0x1f143e787cd1de6 0x104439044d98fa6 0x25cc1fd44e78e52 0x79c20044eb8822) (w 0x13ac27ac85d0ed6 0x19f44ce84c909ce 0x349c28d84d90962 0x105c01080170622))) (q (q (w 0x3c405a82010862 0x147426d822307c2 0x262c6e9848f019a 0x89412e8219075e) (w 0x16947208480875f 0x6b21d7c25d075e 0x143e15484eb855e 0x1322273c07509cd)) (q (w 0x18940e784e70a36 0x1364258843f133a 0x61c14d85191e76 0x105c0c281e10a1e) (w 0x13741c680210b46 0x33407883af0056 0x894100898b0a3a 0x2c12f825d016a)))) (q (q (q (w 0x11da0c2c48f002e 0x18c1ce429b80c6 0x287c21e82af0552 0x614078807f0042) (w 0x334247800b01b2 0x8450f843c875f 0x11dc287c2af09cf 0x5c10c839d00c6)) (q (w 0x169c34f818500fe 0x97c29184d9075e 0x9741008225016a 0xebe066848f0016) (w 0xa6a23bc0210885 0x1fc00b839d0c56 0x97410c85a70d3e 0x334247800b04be))) (q (q (w 0x147c1d78417044a 0x129c242872a8537 0xc6433f88cb074e 0x3bcc42143af8bae) (w 0x357c6c883af1076 0x150c1db834e875f 0x13662eb883a869f 0xd3c36c86810bee)) (q (w 0x300c60545159b22 0x1454445886312e6 0x85429280991cbe 0x168c0e584170ab2) (w 0x26fc22041cb8b4e 0x8040108559069e 0x105c1d74515844a 0x12f478585150b4a))))) (q (q (q (q (w 0xa6c12f80cd0396 0x89405a825d030a 0xd2442241cb8402 0x3c2c01081cb1122) (w 0x2d412e81850536 0x8940c2829b1b26 0x226404587d28397 0x8450d843c8693)) (q (w 0x67415482af075f 0x72c19a85210e16 0x262c078848d0016 0x123c0c280cd0536) (w 0x89410c825d04be 0x3340c2829b1dd6 0x135c31e89d88397 0xcd40158dd307c2))) (q (q (w 0x864111898b1e32 0x5c005825f04ba 0x1854288848d030a 0x123c0e58225019a) (w 0x19e40de83c084bb 0x144430a836704ba 0x3c40e58f3b1a5a 0x8641118225019a)) (q (w 0x6160c2848f0016 0x70a0e5c3e507a9 0x1be46ec425d833a 0xa6e4c584df0696) (w 0x134219ac2c90e1d 0x1bec6f64367868e 0xa0c74b43c182ee 0x15d41e188ee87c3)))) (q (q (q (w 0x99a10ec283043a 0x29142d343c39472 0x77459e8794891b 0x102406c41dd8102) (w 0x10260c2826681b3 0x3a7429a859b148d 0x2c042a88db50376 0x34fa247c225025a)) (q (w 0xb3c0de85350b36 0x4b4580848f0382 0x34fa247c2250aa2 0x5ec14281831bea) (w 0x16dc16b417b8aa2 0x2e8437581790a6a 0x123c1f38def02f6 0x154428e8519043e))) (q (q (w 0x146c41f822519de 0xf2c063841482f7 0xdc53a432d865a 0xc4763448f8072) (w 0x1b540dc8d7a89a3 0xf046cc894689bf 0x5dc1128a810372 0xbd455a43c18492)) (q (w 0x35ec288c11d0242 0x387455a45159b6a 0x4c36a80a509be 0x9a41e08bd489bf) (w 0x3c521e0c22504ca 0xf047a28697096e 0x89400684df04d2 0x9a425b869289bf)))))))) (q (q (q (q (q (w 0x31ec7174517844a 0x13442478225156a 0x19a42ce828889a3 0x137c0ae852509a2) (w 0x92c13481770782 0x134611282650aa2 0x1344296c0f10235 0x9a41e084df02f6)) (q (w 0x89428b8ab505ea 0x13440ac852c89a3 0xf0428b8ab505ea 0x134626f822504d2) (w 0x3d406480cd1ce5 0x4cc16789e301e2 0x58228bc4df044a 0x38f41dc8cd11ace))) (q (q (w 0x2112126c12f049a 0x148428f804f0116 0x14420bdc17b055e 0x39ca296ca810dce) (w 0x5ec29680f101ea 0x89406480cd049a 0x5ee268851709be 0x5ec1cd80c90a29)) (q (w 0x20446ae417b89a2 0x1ec2f886a8849b 0x158c242804b1c6e 0x74c42081e503ce) (w 0x4ec0ae8c71039a 0x161c00f824d04d2 0x10fc3128847030e 0x1ee01084b10d42)))) (q (q (q (w 0x210c03d80ed0251 0xa94153805f1022 0x28409f865880f7 0x286027802114ba) (w 0x9a409d8a1f0ac9 0x2c0413580a10192 0x17c03d851b0a3e 0x8415382a5030e)) (q (w 0x17e096804f02f6 0x32fa03dc46b1b49 0x11ac52540a18266 0x93620482628253) (w 0x10260f485351121 0x43a268c083021d 0x145607a80810192 0x55428bc2850499))) (q (q (w 0x14c66bd810e8a5b 0x87a213c4270d21 0xc2c4eb421f8a3a 0x14fe0068f1a8a7b) (w 0xe5a2a4c46f1809 0x3419c439788d2 0x15362e68bae8673 0x1eb22aac5d31c19)) (q (w 0xe0c365456b8f6e 0x15de00688ce8707 0x7e22bdc00b0d45 0x174c36641f988c2) (w 0x16562e48a4e8afb 0x2a52082c0130209 0x1edc57c459f8ba2 0x16de70a8ba88b67))))) (q (q (q (q (w 0xea22e8c7b71a51 0x60c03843a98b96 0x60e08a819880e3 0x171a0ccc49306a1) (w 0xbb41dd43518b96 0x77629181dc8777 0x10220a0c7b70281 0x166407e440983c2)) (q (w 0x19e03385ac81fb 0x362170c02105c1 0x173c2e240d9806e 0x11362e4844c8b5b) (w 0x199221dc5cd0875 0x3e477345c58506 0x31e063869c81f3 0x3f20eec07d03b9))) (q (q (w 0x161c03340fd8ae2 0x2040a981de80cf 0x172e291804e8b8f 0xb346cc45cd91b6) (w 0x78c0cc45d3859e 0x177624984a88333 0x115a15fc2bf189d 0xe46235839119ca)) (q (w 0x127443e80090b75 0x4ec12645f1893e 0x17fe03a872c8bf3 0x53c4df834f12e5) (w 0x1cfc140880a869f 0xf2c11485568c23 0x96e12d87d88c27 0x18563f682751135)))) (q (q (q (w 0xcee3a7833b0e79 0x7064f481c11629 0x25d43b182c91019 0x187e18c81b48c3b) (w 0x24bc2408b911481 0x1a4356840c8c43 0x3ad4422440d87da 0x1fa405f874e8c47)) (q (w 0x60a315c61f07f6 0xa54149804d0352 0x6a61358f048307 0xa561cd81a11b69) (w 0x1092316cdb71e29 0xcb46954631816a 0xf3a1e5c2270796 0x8401343cf9a2e))) (q (q (w 0x18d601087908c67 0x206422e851f1022 0x1a41db882708d6 0x33c4417846b1032) (w 0x6fc09a8311037a 0x135c240847108e6 0x13946f980408c6f 0x20bc41380691046)) (q (w 0x10625e82ff1032 0xedc26585590b79 0x19060de81bf0042 0x38477d82a91005) (w 0x190424280210e06 0x11ac22e81b7037a 0x320c6370902 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(4,1094496220117393614),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(16,129),(19,8590393392),(21,9335079424828693086347),(22,13087326224),(26,68915671629080378624761991),(30,12765664863547799822362),(31,133603750527158),(32,42041886285922681176119243733042790492),(33,1080927140004552803),(35,103367400792108542871592982),(39,1425454),(40,8855274888140710928435),(42,113257818472505),(43,76473745654669071034810544),(44,3383424),(47,616550965977547804638369390670),(50,16616688715103144019930474951534026758),(51,76171255940843675956478008),(52,14497112150),(56,1135039612081086633),(57,1035941176275222675),(61,9335174022963272450242),(68,601708682971479263127449272524),(69,7583793199),(71,7583948824),(74,2312442300355490579888528234397719),(76,1080966727188471920),(78,282280555164959807612756787240),(79,66528037232657),(80,9335142475223409205418),(86,1932092074401251350),(88,131955220226103),(89,14362820694),(91,118761685377159),(93,136355549028477),(99,8486470661088258408595),(108,126458401448087),(109,14362787926),(110,16711983286),(111,563013732679901244),(114,616567892931419408538531381442),(116,599232500292505204447992463560),(123,986401580642582675),(124,8929210537654111821963),(126,5132066197918740406717715165331656),(128,139101979762861),(129,8389091376),(130,9334894775044343546003),(136,80273610948643),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,138552290164797),(146,14905419600110310195234),(147,2842752),(148,9335079442423026909378),(149,9187505489833484738763),(156,1026919682631073959),(159,70376327938095),(160,69521647338553068435914952),(163,932343540901691539),(165,10846928735012546469894),(166,10847144907794660253719),(167,576524531696025650),(175,819750800968704134),(176,1035923583082487942),(177,623978908260229533159916683398),(185,576511335945879578),(189,133603213631566),(191,138545579401307),(192,4722888963654446407730),(193,52174349017582079009859655311515041832),(194,1121499123834839191),(196,120410416005259),(202,13355924648406880313355),(203,73147908171420916624613426),(204,277330306866150144393750110242),(208,95669055742090),(209,102266125508746),(210,102266259726474),(212,118209782366265),(214,491568),(218,1540279456911474758),(224,1139547611231649965),(229,1103514964244193426),(236,1035927973007777808),(238,6899906538516516036686),(251,8590426168),(252,37782879876059936313393181),(253,16107577518),(254,4722852930459380867114),(255,131953543487656),(257,11585118260682304167978),(262,1974318),(265,11289668611578937106450),(266,1089998668676251814),(267,5387070839944347246607),(269,968375087236817043),(270,9187573047676252905653),(271,133606837543093),(277,562188345865896851137014916450586490265679),(278,1089971177462849682),(279,599232499111769452597506064552),(280,52174511276858908223245567086349860904),(282,1441288232415264816),(285,2434178864865948503441732438204450),(286,576519582752784426),(287,1139544860908798132),(288,126034796609696959604080660),(294,1121499123901980838),(301,1116994974383554617),(302,71333560175304735051579531),(311,127005137133706),(315,4722830383871055749162),(328,7505387856700126030729720984199195),(330,8965964399369407283372),(332,4722848400468722704410),(333,344407132271707200249010179025904319185035),(337,416),(349,432),(350,960671695881713977011655163933),(351,114852675792886373519155245),(357,2515266397298923014271456770277404),(361,73450656103665879947215002),(362,128106997809320),(365,856720401243530424248489656346),(366,11806492730052850417711),(368,21475328048),(370,8966085996559346057350),(371,80273610948675),(382,14499591248083033849922),(385,1558296054712582170),(395,463901001410535438),(400,12027664488512367419398),(401,1089987120515678387),(402,7583760431),(403,932356187030143111),(406,8966158069548157690003),(409,1035945575865450695),(410,8389107728),(411,4722830383870988599310),(412,8486488680436113793171),(413,69519949819175549807222808),(420,1090003062896869436),(422,2596430713752214895135509665071138),(423,8458364037223038675620901568569394),(424,563013732679901276),(426,2332724719933924086383570313297926),(427,76473745663674068514472104),(432,990912328974688403),(433,7343088965789655503642497999257626),(434,1139547611030061237),(435,36271648864092855810228258),(437,113263389532298),(438,119860459298954),(439,119860593516682),(446,19084608424911073897227272737965378333444705984738815713230877),(449,1090001416650145997),(452,11142914386688873906190),(453,7890714018136336792444254701240335),(454,1121528812863414441),(456,5132063721131782954265311001985178),(457,59822521210098784730594229708680224808),(458,1504245711217672206),(459,14698520715),(460,1558296054712647706),(461,1094478076094898315),(463,15053052125886106165314),(465,576510784042254365),(468,309519165923766794971811274812),(471,16107552828),(476,16376553667),(477,2332724718724998253256490438705158),(479,1558296054712647754),(480,1094477526070411414),(481,7637861874807835115655),(485,1094492920844050579),(487,931005871429888218022766116918),(488,3088512),(489,1089988771796639890),(490,1089990970819895442),(492,921139219441970303187357696050),(493,8120623152),(495,981847947598389338),(496,9187573055923462529205),(499,846779546229653676),(500,14020088508102268911645),(501,1540279456911376406),(503,1540278906820018198),(504,24294293571),(505,13651113095330674393116),(506,972895730502393991),(508,3959816221),(509,1540279456911474710),(510,1558295504352788506),(511,576509136654090262),(512,8389001245),(513,563016481593032760),(516,1062977062522200111),(518,76472970801337186190508239),(520,4722830402015615115286),(524,122408203798455938494070850),(526,14497194187),(530,576491542320398358),(531,119311441690744),(532,9187505488733838868674),(535,9187568539678377894089),(539,68727060520977),(540,576527280542253112),(541,68726725247035),(542,8590426160),(543,3539072),(544,3408000),(545,3506304),(546,136351656706108),(547,3473536),(550,563016481593196636),(551,465522895143708307142464802077541291606022),(552,75264118800223498885726402),(553,827016490278240978391219650574),(559,921066079466777105720622407732),(571,428),(572,9335133469124001595504),(573,119852807692343),(574,8892357583004730196162),(577,788210208736157775),(579,549957784193497929607120731413282958934050),(580,68723436568618),(581,576493741612023834),(582,9187523509178924023992),(583,1094484123408851079),(593,1695921),(594,136347495309359),(597,7158178969948368552070),(599,576487143736950798),(600,3440768),(602,8855473083357954695207),(604,4722884455657577693222),(610,2454431560583041301546289728946210),(612,916148777569752264777151397938),(613,576524531696156754),(615,8043712773423704948874),(616,113809789468807),(617,13282196226605859799080),(618,1139543212446818480),(620,6937153602761000305435512970862614),(623,133603213631635),(624,1117024664621465800),(625,544999334170386520),(626,1080992019110232232),(627,16106618927),(628,1117024664621220008),(629,1548336),(630,63145347830456800377835441619514777626),(634,1135024759613284369),(639,563016481593065532),(640,576493741612089370),(641,623997044361407791257462661287),(644,13429788193594314162220),(647,16107675695),(648,73449143448125039587704966),(649,138554573168812),(650,986391135013691527),(651,1121499123834757286),(662,1121499123834757255),(664,846779544618819726),(665,1139547611231822045),(668,136904768422005),(670,139104530333909),(671,8486470650642897944723),(675,28455182449),(676,9335169527061702992077),(678,175930249535544),(682,175929444237359),(687,4722848401019082522671),(688,68727060521007),(689,4722884455657577725994),(690,576487143736950822),(691,4722830383871055749134),(693,972895730300936330),(694,66528037232687),(695,10884029392041627942946),(697,1121529913046376658),(699,8486344547653704138899),(700,4722884429816101527578),(701,1094492919501873291),(702,1441220607818981405),(703,9335169527061367193780),(704,1117027414004367540),(705,9298262528113656627335),(706,1049465170840576134),(714,113643639274792352479641625),(719,175929980952593),(726,544997684231733304),(729,8486475169637500305608),(731,9298280542513307295960),(738,76473745650164369345388712),(739,792729753094529159),(741,1695790),(742,175935752904760),(744,8597218685024632193230),(745,1139535512979595432),(746,14351864145614343323654),(747,846820508149126327687409426454),(748,14499438098204019736582),(749,14315123789751604543522),(750,1612345298226266150),(751,14942159955973048975366),(752,11437526317883374059567),(753,15089887040847405711394),(754,927808049665204302),(755,101717040849064),(756,576527279736946744),(757,188030850195478),(758,3547451),(759,70372502659089),(760,9335083945472898482290),(762,14499591230488700059682),(763,846824135369716858559388114966),(764,1121499123901980711),(766,1558330689328922698),(767,1080925488522059791),(768,127008090284167),(769,14794739135668052885538),(770,4125806661722910743014263376384913609589063714),(771,3187015),(772,3186983),(773,1139547611231617208),(774,3219763),(776,136351924568121),(777,1094498968694907027),(778,1117024661197946937),(779,1089970077414260850),(780,14647165200672710262850),(781,111829881547431942942285874),(782,16912957501),(783,12618036865563303231567),(784,9335151512112028377282),(785,8855473096552094556231),(786,3547439),(787,1094498968694874259),(788,14942313105852063088706),(789,103371643899028217363316815),(790,73450729886136926427529366),(791,80273610948709),(792,680113916235669554),(793,458800),(794,481935743771099215),(795,76473745618639723924168877),(796,3547447),(797,60487216347533177735584826015986638892),(798,1026942225773822146),(799,1892398),(800,42041886263634620578691447283178496087),(801,972895731307700371),(802,15827788350986566361114),(803,1035908187906162790),(809,3547457),(810,1089951383434608754),(811,2028448957264014187361744988487686),(812,1080944184179867760),(813,80273610948636),(814,1116972981198831736),(815,15052993570294320398402),(816,80273610948714),(820,972895730905047175),(821,1139544311555612853),(824,3481935),(825,3514703),(827,1441220604195176496),(830,3449175),(832,3514711),(835,133605831188693),(838,3514715),(841,1884387),(842,8855486620552029077654),(843,1859759),(844,411078048925822023393198867443441444667426),(845,11437526324480443850790),(848,3449191),(850,2941275),(851,8154447284910385840270),(857,130872972157224901929197582),(858,1094502817254269082),(866,136355885326525),(871,8486326530506415587471),(872,7932942225992777425031),(873,35063091988392191935791142),(884,1121496924475957398),(887,16711983319),(889,133605831123122),(891,11142189231282564972561),(892,995409330391179406),(894,5132066197314093011453614564507799),(895,1441214006856900633),(896,101167352135815),(897,4722884447410435317786),(898,12765664862997775466522),(900,38689869442725882091987023),(910,131955221250102),(924,80273610948632),(960,1441222253462618141),(962,819735405792378934),(964,837749804301860922),(967,76473487301162951090225356),(968,4722848418613416312911),(970,927821796849270862),(972,963869287847886934),(974,981864992377716826),(979,1139547061408899277),(980,9003105606939157643476),(984,2329668603827925542803029412029136331589442111276283396130),(987,14497276099),(988,1135006073687965820),(1021,138551150149809),(1106,1094495120471548102),(1107,11677868081),(1108,196819561537603),(1109,196819561537571),(1110,136347495833649),(1114,1139544862251253964),(1115,3449209),(1119,13872496542763753201752),(1122,316949223900487379383126261798),(1125,3481959),(1130,100615380738099),(1131,11142297321521979711530),(1132,103366642720795),(1133,175929444204591),(1135,136347495407675),(1136,131948912025659),(1137,100617260548135),(1138,11142315338119512449038),(1139,8965991420966902775942),(1141,118209782169742),(1142,1396182408629731366),(1148,139104596893867),(1149,9150458859502760444038),(1150,7627107077052457967525339045756980),(1151,1139547611231568050),(1152,963850593868234838),(1154,3449143),(1158,3416379),(1160,1134987379708313724),(1161,1139536064882999490),(1165,3481903),(1170,14765744323),(1175,16980418780),(1182,3416445),(1184,113811198787734),(1185,14315123807345938333762),(1186,16980418748),(1190,120409073827982),(1192,7932924192900087103622),(1193,102814740168794),(1194,96217603424395),(1195,102816082477195),(1196,14430003350),(1197,139104597270716),(1199,1139547611231699122),(1201,3416411),(1204,9335174030109896622264),(1206,1139547611231748312),(1213,126456320278589),(1214,133053390143549),(1216,16912302141),(1221,16711983288),(1222,102816686727315),(1223,3481969),(1225,1441218404903411729),(1228,1441222253261217809),(1230,3449203),(1233,101716705263788),(1244,9335174031210079281335),(1245,2170465435547780508135207559380998),(1247,3416435),(1249,11142315338119445266446),(1250,136346555850807),(1255,16643465271),(1258,1116994973847191595),(1260,120960977617083),(1262,10334953487),(1263,13208332681418425950255),(1265,1135009922515615898),(1267,139104597278781),(1268,1139547611231649980),(1272,136352528539703),(1273,1117027414004408500),(1277,3481963),(1280,11585073225236054728730),(1282,3416427),(1283,1089984367172116495),(1286,977399329055998120),(1287,14698438810),(1291,16980336856),(1293,16107552817),(1294,11843327642267988451354),(1295,16106528815),(1297,14020088508102268911676),(1298,14765695187),(1301,118211393167510),(1302,1745107),(1303,124806851911818),(1306,118211594215559),(1307,8412710711340798935190),(1310,118211594494102),(1312,1026940026482163906),(1314,1121521666105114818),(1315,16644513965),(1316,120410617782426),(1322,136903694032953),(1326,8486326530506415587462),(1329,307042983687456028022492430370),(1333,9298280542513307254996),(1337,131956025802831),(1338,1094477526070509718),(1343,113262180835386),(1345,132506990739505),(1347,990912329109119178),(1359,842270998531358858),(1360,1035858154019414040),(1365,963886330949066886),(1366,1094495120471548054),(1367,119861331779735),(1368,1094498968963555482),(1369,136905573990569),(1370,1094498968359362743),(1373,116011027513491),(1374,136903627784342),(1376,175930249510941),(1378,120409141239986),(1379,13356005721448725102666),(1382,134702725243050),(1385,16644489273),(1387,1099011914909311159),(1388,102815746965565),(1393,113809789468811),(1397,1080963969751326737),(1401,118761685926023),(1403,1802329),(1405,75264635363109006095343816),(1406,16711909591),(1408,8486331036855090659496),(1412,73148092724472930144239754),(1413,13208413754460270772294),(1414,116010826260627),(1420,145657470096019569166547312004427082432546),(1424,9298276039463033012434),(1425,7302553858654636807934968194465862),(1428,133603012305043),(1429,120409141239978),(1430,9335151509363786055874),(1431,1040450275608510671),(1437,626472924366137526820678467778),(1438,842273746773524627),(1447,626472924218563573681246240962),(1448,940909693458729988909940834361),(1451,1135007165749575709),(1455,103366642786331),(1461,8929206035155875692742),(1462,8929264583050610270409),(1463,1139544311555875029),(1464,1139544311555596466),(1466,13318999609771288756258),(1468,2535600816102142132265419658395682),(1469,9334894772295564476554),(1470,76473524199153047258488986),(1472,8929066404872709161106),(1473,8929206034605582499975),(1476,8929215044004330766538),(1477,101167351947411),(1480,1139544862318362829),(1485,1666466566462398514),(1486,73148129640483477639512268),(1487,14315123789751940145186),(1488,1094477526137757862),(1489,8929061901822569136274),(1494,9298280542513911234761),(1496,175930249535536),(1497,1139547610493149365),(1498,1139547609687875765),(1499,8929070911221921120426),(1500,139104597278893),(1507,1769565),(1510,130306826453197),(1511,626470808413911806794144604354),(1512,626472924476817990714052501698),(1513,1441222253462593561),(1514,1094478076094898330),(1515,1139544862318100653),(1516,14905419600110645796898),(1517,73450729886136926427529384),(1518,120410617757883),(1520,9187564044322335940742),(1521,8929215044004330725581),(1522,13651153627726985224245),(1523,8929206035155875651785),(1524,15089945614031377539106),(1525,13208413748962376736809),(1529,102816485294234),(1535,1089990971155439762),(1536,1040450275608486035),(1538,9335169527061703000269),(1539,819754099772031030),(1540,76473708765688919074701484),(1541,12618090910408166268950),(1542,12618090910408166268998),(1547,981904030141407378),(1548,139102986346675),(1551,842273196279382070),(1553,1121529913046163637),(1555,103366643761299),(1556,94905289007702009469853725),(1557,76472970792326687394119834),(1559,1630433364417462314),(1561,1103514961828012178),(1564,1950085030084952078),(1565,986406528444915883),(1566,138551150141612),(1571,824256598410469415),(1573,873796744135131270),(1574,8966135548799832473746),(1576,8486470663288824971407),(1577,8486470663288824971398),(1579,1094498968963571890),(1581,73450582456316567458594962),(1582,8929066404873044705419),(1584,1441222253194059793),(1585,1441222253462552605),(1587,118207634554904),(1591,599232499111764944048062873734),(1592,1360149213027319846),(1598,120409074057386),(1599,15369437304),(1602,11437499272096421175334),(1604,4722636725238720970790),(1607,1121530462130905270),(1610,69823878784448976383066262),(1613,1441220604195102737),(1615,120410684416142),(1616,1139547611231699154),(1617,100615448510550),(1620,117659959222411),(1627,9298276039463032791218),(1632,995415378779332754),(1634,1139527816330961034),(1637,118209245298823),(1638,833262149740863630),(1640,1099011912761753775),(1642,968389380350853254),(1643,131955221282874),(1646,986403780940742794),(1647,968374534997622918),(1648,968374537145409671),(1649,950362337122140307),(1653,7158142929604531273862),(1655,1974499),(1656,1139547611231781052),(1657,8486321992267675230262),(1658,113257281159185),(1659,1139544862250991788),(1660,1139513522210095274),(1661,131946697130001),(1663,16106774556),(1665,981897976048467985),(1666,9187577558973266985127),(1667,13577348635934797389872),(1668,13577348635934797389871),(1669,1121528814205739184),(1672,12765628834750780792858),(1677,891813343278465159),(1678,7158165463545855164550),(1682,6752183951195412414550),(1687,968376736503939206),(1690,8412710713540292042946),(1691,990912328639299788),(1693,131957301805227),(1694,14832722075),(1695,9298276039463032750258),(1696,73146875099735434166681735),(1699,13208386729564038815782),(1701,13208337187767973437478),(1702,74055635513298410416554126),(1704,103916131229846),(1705,599232500292500697545736077446),(1706,101167351849095),(1709,133602945056915),(1710,873798944500670602),(1712,136353267253361),(1717,7158165463547801387146),(1721,100615649910926),(1722,13087727702),(1724,13355924648408021327914),(1725,103366643605651),(1727,1139543211641364653),(1728,76171477315259724081848489),(1729,13651113095330339184727),(1730,9335169527061702738093),(1731,132506990280809),(1734,98967590600720),(1735,465521978879489530049099808910),(1736,133054732320881),(1738,8929061902373466005673),(1741,8412557571359201657000),(1746,1121521666306441410),(1749,108203325485551235583762502),(1751,113643749955257346237980728),(1752,1099011914909573335),(1754,1094478076094898346),(1755,1094477526137757831),(1757,103367622207080622914215958),(1763,968375087236792467),(1766,14020498343915904991292),(1767,968375087236694151),(1769,9298280542513306992820),(1770,11437499272096421175318),(1771,1121521114201645228),(1774,100615448510488),(1775,108202661326189092844003375),(1776,113813011087511),(1779,98967590600728),(1780,833234658325659677),(1781,1099011912291958931),(1782,1026919682631098536),(1784,8486430115490425069607),(1788,139104664527064),(1790,1035926881885814886),(1792,9150620988537844391975),(1794,8966144560948835467414),(1797,1139544311555645621),(1799,11437247068317056942099),(1800,1819518574713471015),(1802,16711983320),(1806,124806113878154),(1807,6863017558368784269427),(1809,1914089222441812010),(1810,761945),(1811,113811198754843),(1815,8966135553199758000274),(1819,891425031574052344718489354278),(1821,487304290122605574901487157182466651111458),(1822,103916131229862),(1826,11142099159290017587238),(1827,950361788171845811),(1829,12214280208),(1830,1094495670428688586),(1831,1117027414004433076),(1832,76473745663672971553325268),(1833,616567287988912271905296867522),(1834,1000352270272777460026809008157),(1837,4722722300228710776849),(1838,38689869460740830558609487),(1840,136351656124432),(1841,138554572144701),(1844,981897973699403803),(1846,100616455241785),(1850,11807051246230196125743),(1853,297140974715045566830390820916),(1856,1022417731935420554),(1857,13208332681419566997542),(1860,1117005962520502327),(1861,1117005969499996217),(1862,9150404814659709632569),(1866,594245071879327059109264850984),(1868,113813011087375),(1869,129361814882706616266219546),(1871,108203104088588605979025455),(1875,1116994970222714923),(1878,1080966172666880043),(1880,138554572914812),(1884,8043712771770679378055),(1885,981897974504611855),(1892,69521167673662056447795350),(1893,9298276039463033053394),(1897,1040450275608486038),(1899,69520577260745462375579798),(1903,8523269561548874596490),(1904,1094495120403906699),(1905,1117005965338992655),(1917,1035947767908229147),(1918,7158178974346951868550),(1919,1080930438539321431),(1920,1035945570160394329),(1921,7584170063),(1923,136351186878542),(1930,73450729886136376067539078),(1936,8929174493463661822102),(1940,102814740168732),(1941,1080966725309087856),(1942,986406528176316550),(1943,968374536943911051),(1944,932345739924947091),(1945,1094498968963309715),(1946,1116995522328051832),(1950,626456299680519723188659241094),(1954,133605830647955),(1955,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38407582a91009 0x193601087028c97 0x6dc32087750c96 0x1906240845d037a) (w 0x1c8c0fd85231a05 0x10448984db10ce 0x11740de81bf19e2 0x190431b8135025a)) (q (w 0x3642320c48108d6 0x7ea325c899070e 0x33c432588470a46 0x136c32081bd037e) (w 0x33c431b80411226 0x117423581bd037e 0x7ee09a8481025a 0x1b4a320cb6b10b1))) (q (q (w 0xa9412682010276 0x16f424285590b36 0x2cc429885501b6 0x7ec3208b6b097a) (w 0x18dc02089130696 0x11740db8135025a 0x6f40df8cf108e2 0x111a020c48108d6)) (q (w 0x7ee46581b78042 0x18ca2cdc9630545 0x1040f085a704d6 0x18de0f086328083) (w 0x11c402085810b79 0x4cc0df81bd0902 0x190425180088c83 0x36aa251c48108d6)))) (q (q (q (w 0x1d9c48946418632 0x135c489464b8ee2 0x19462b88ab28c9f 0x210a331c2b50ed1) (w 0x79c1fc46658322 0x19be32086468ccf 0x20e441d8181108d 0xb7c2aa86148303)) (q (w 0x19c422346758042 0x36940cb88188cf3 0x8409a81cb157a 0x309c5dc85590202) (w 0x6ec15281850402 0x1ea0cbc2cf0b82 0x40409a8197124a 0x224430d888880f7))) (q (q (w 0x65e42b889910ce 0x2ee4099807b1c9d 0x291c76b86f880f7 0x11fc08481070b42) (w 0x1ec28f8523025a 0x65c0f4852f097a 0x12c4223899d131e 0x148c02785b50042)) (q (w 0xb3c15482a50402 0x11ac28f84f90376 0x33451b45b580f6 0xf5408081350b6a) (w 0x6ec1678c2708e2 0x133a2dac07b08d6 0x169c16a834b0536 0x236c359826b00de))))) (q (q (q (q (w 0x7a4329846b0042 0x93214dc523009e 0x29142ce801102c2 0x65a16ac135025a) (w 0x12c4100899d0536 0x72c206805f087e 0x11ac1c3812d0aee 0xb5409a802100f6)) (q (w 0x16d42bf85bd0a46 0x40428f82cf0266 0xa6c0c2805e8537 0x4cc2da857f0a46) (w 0x97202fc387059e 0x5c0298a450082 0x14e1678101026a 0x1040ea859d0499))) (q (q (w 0xaa4029806d0386 0x15fc2de85250336 0x17c16781010266 0x363c24181dc80a7) (w 0x20bc72e881483ab 0x206440881dd904e 0x4d451b81d51ad6 0x77a0eac45d0042)) (q (w 0x2640ea825f021a 0xaa41528c270a4a 0x21343208862821b 0x4320eac86b10ca) (w 0x6ec61383d50056 0x4d40968053037e 0x11ac23882cf0202 0x2db2029c05f00f6)))) (q (q (q (w 0x15640c0410d9482 0xaa415388f90402 0x43441c870301c2 0x20ec42388111226) (w 0x11741678101026a 0x2d7c0a7418188d6 0xb3c0dfc3b70e06 0x1ec2ac802108ba)) (q (w 0x215c09f87c484bb 0x135c2d3826b04ba 0x4040998581148a 0x84029852108e2) (w 0x4fe03d81351226 0x8442a81271a21 0x23e415480e10e06 0x60422e82cf027e))) (q (q (w 0x1ec010805f00a6 0x1a6446c8d10824f 0x111c013868d1236 0xd240f484770586) (w 0x22643bc87d31126 0x69c093887b0f5e 0x128422e82cf049e 0x17c02981810a42)) (q (w 0x11ac539802100f6 0x1ec02f80530302 0x77440c41278042 0x604235845d024e) (w 0x8403d805f00a6 0x4fe1f68d74824f 0x49c09f810d1225 0x11ac080813500a6)))))) (q (q (q (q (q (w 0x342c489405380f6 0x20bc0df8814821b 0x10408688190f6e 0x14642ac851d05aa) (w 0x14c6c2850d17ae 0x4d403d845d08d6 0x10616781010042 0x14446788a471b6d)) (q (w 0x36d41cd84df0376 0x1cd2020c2cf0082 0x14dc5d640538502 0x2e7c72285da80f7) (w 0xcda086c26d04e2 0x383a093c18f00ee 0xdec27840c18182 0x5a4254413f86e6))) (q (q (w 0x9241ab416982e2 0x27a430586511c2a 0x27a44dc82d08303 0x200a0c7c66b0382) (w 0x1faa0eec805090a 0x64446b424999e6 0x13bc3508dde84bb 0x19e41ca83370962)) (q (w 0x7040c0429b8632 0x13418e86568303 0xcfc1de83b31af2 0x12146888395027e) (w 0x27ec33883590f22 0x136221868d088e 0x3d4168c0c909a1 0xcfe56c808a85ab)))) (q (q (q (w 0xd2644782c90ee5 0xd2e1ce80370785 0x9c1abc5231435 0xdce13580210a36) (w 0x13921bdc00b1d71 0x35541bd84e10a5a 0x21ec6c1884e86f7 0xece24b849110be)) (q (w 0xdcc28f851b06f5 0x13d4390437385aa 0x21b4200876c86f7 0x287c013440d8e0a) (w 0x172c13584718042 0xd3e1a784408907 0xdec4dd8c2f0b79 0x15042a28559077a))) (q (q (w 0x12140b482af0472 0x213442a85ef0116 0x7c39088531026 0x111c4fd88cb009e) (w 0x11044df81970766 0xb5428f80210a46 0xd2a0b4c38702f6 0x22c15785bf1a7a)) (q (w 0xf0a11cc08305a2 0x1caa017c34b005e 0xba1a5c7290c36 0xb44070840d06a6) (w 0x5a41a785590472 0x1a3450d804f0906 0x11044df81970886 0xb5428f80210a46))))) (q (q (q (q (w 0x185a017c38702f6 0x17e2968bb300be 0x138c72a84fd0831 0x156402f889f1a12) (w 0x1de42be88a10472 0x20b444588591126 0xdcc0cb802f0f5e 0x10fc329804f0906)) (q (w 0x26fc1d980590d8e 0x8428f85230882 0xbe16a838702f6 0x120c01782010e01) (w 0xd2c391402f8a36 0x5a650d802680bf 0x324134423984d6 0xdce0068d4085ab))) (q (q (w 0xb421bdc42d0cd1 0x3ee006800b01f6 0x4ac29182390785 0x3ec28d80c90042) (w 0xfe211cc37b005e 0x1dc443c82d183ea 0x146c11c88010e4e 0x394a11cc37b005e)) (q (w 0x1874135846b0c16 0x441ab843d004e 0xdec01780fb0042 0x3ee28d82391c2a) (w 0x38bc05480a50781 0x7fa11cc225156a 0x3b2c57941ff825e 0x9fc2c687b086af)))) (q (q (q (w 0x8cc243427f84f6 0x16446d784cd16f2 0x9fc283855b0b9e 0x1bd44ce85050c52) (w 0x12c427f844d0d8e 0x1d943ad876f00b2 0x8ce2ad83510b9e 0x156c2e780530b25)) (q (w 0x9fe3bd85cf07a2 0xd1411984230e69 0x173c13f80590dca 0x100c20b8bc70ef6) (w 0x1cd2119c77b00a6 0x1caa13fc0530b2a 0x1b8422f434583ea 0x13cc2448be90a76))) (q (q (w 0x151c4fd84fb0406 0xadc06f843f0bda 0x14ec73d852e86a3 0x80c279848906a2) (w 0x17b42a389fb131e 0xadc06f83dd087e 0x80e27d843b06f2 0xde410183471631)) (q (w 0x263c33b852f04e2 0xf7421f86530a8e 0x13ec21d82b701be 0x13c1cf8f068407) (w 0x1ecc10181e917d2 0x149c05d887f1062 0x10ec15b80df07ba 0x80e405889509f6))))))) (q (q (q (q (q (q (w 0x194c101826d0a99 0x202c29380bb087e 0x7d428e889a8177 0x27540108731087a) (w 0x1952101c80b051e 0x281c257428f81e2 0xd466ae8268868f 0x8c21bcc51d1131)) (q (w 0x17e40e6437b85b2 0x1f4c15981ab1012 0x246c3e981e3087a 0x9a1cfc021088e) (w 0xd1a013c1e504fa 0x21ec404819106f6 0x84013843f0bda 0x227c13987ef073e))) (q (q (w 0x9ac3e988930502 0x281c0e840278eaa 0x1f4c010843f0c4a 0x9ac013824d0276) (w 0xa0444f82730fde 0x79c39740278eaa 0x1cba013c7d3004e 0xe1c01383479332)) (q (w 0x843e9843f0ca6 0x10fc3298346804f 0xaa21a3c7d30042 0xf9c0c38223051e) (w 0x228409d8041039a 0x1de44be82c9049a 0x1cbc0f3843d055e 0xa043f7889f01f6)))) (q (q (q (w 0x211c1a3826b04e6 0x10fc3128755004e 0x148c013c7d30042 0x66c02080a0839b) (w 0x30240a88516851f 0x33dc1528acd1b36 0xa042108000868f 0xde40e68d9086f7)) (q (w 0x11ac22b4027804e 0x82c1da8544839b 0x1afc36085d50c32 0x5bc295850914c6) (w 0xd0c02580250362 0x18946a381d30aca 0x26fc22388cb087e 0x121411e83770882))) (q (q (w 0x14bc29188a68417 0x1b1c59684f906ef 0x105c27180590ab2 0x1d4c25f85cf0856) (w 0x1d0c3a687450a36 0xde63a7842d0eae 0xdda1cfc51b0e89 0xe7c3a984bf09f6)) (q (w 0x1d642e480590d8e 0x1d3c3a8874506f2 0x1d1428f842d0eae 0x1464047875286ef) (w 0x7e439a437986ee 0x7e63a883770322 0x1bd41d6822b004d 0xb241f483a9089a))))) (q (q (q (q (w 0xdda115c4fb08c2 0x30121bbc753011e 0xf5c2d8439f9226 0x150410484c5056e) (w 0x1bd44ce858f057e 0x16425884cb0dca 0xe7c3ac85c90ab6 0x1d0439b8027090a)) (q (w 0x1d3c1b887430e9a 0x64410642098eae 0xafc13a82b70462 0x10e42c781710b92) (w 0xddc10485370e96 0x10ac3a687431482 0x1b9421f85ed082e 0x1cfc2e480590dea))) (q (q (w 0x10b43ab83790ea2 0x1d240fc820c857f 0x1d6415f85591b62 0xddc39f82090d26) (w 0x1d0c520875106f2 0x105c216842b0e9a 0x101c1328ad283f3 0x10e4100826b0aae)) (q (w 0x8415784170abe 0x18842e0873b0ab2 0x7e4489850b0a3a 0x10ac20b873f0412) (w 0xde434987511482 0x1d0c1bb842d0eae 0x101c31641f98e9a 0x10e4569826b156a)))) (q (q (q (w 0x147431085590042 0x10ac20b8913073e 0x1d5c1bc86931482 0x1d343a18377085a) (w 0x36045ed420983f2 0x150410081a8857f 0x9ac15f8027090a 0x1d3c2588439133a)) (q (w 0x1d5c3ac85c90ea2 0x2b4c21c41a98a3a 0x1d5c3ac85c90352 0x7e41bb8379082e) (w 0xcea0d4c42d0412 0x1474100873b15a6 0x156c0138ad70aa2 0x1d642e481a90ab2))) (q (q (w 0x1a4c1bb81f90412 0x6a6216875706f2 0x12040fcc51b0011 0x15642ad80271b62) (w 0x82634987570352 0x373215fc1e70e19 0xb2439a433b8352 0x82402c86f50676)) (q (w 0x8263ac87570b92 0x1c4143433b95fa 0x242ba8aad019a 0x136c5d685a1091a) (w 0x1d3419d8141060a 0x146c10481a90e86 0x11ac0fc40718a32 0x5060d480710902)))))) (q (q (q (q (q (w 0x1c3401080750099 0x1cec3a587410e6e 0x11743a780270a3a 0x2f9c3a887450e92) (w 0x120423581411226 0x1c43a1874d0352 0x1c40d48a1683f3 0x1d0c3a68bce8413)) (q (w 0x8240fc81a900e2 0x148c67a40718282 0x50603887530e1a 0x1d4c209832f19e9) (w 0x3b439c81a900e2 0x300429f41f998ce 0xfb405b8d25010e 0x30042b3874e8413))) (q (q (w 0x7a4010800d010e 0x1bc03887530e76 0x7e408782090e7a 0xcbe0d4814118ce) (w 0x43c19780b70e71 0x1c3463381a903f2 0x6a603f8cf4816f 0x7e6038833f0ea5)) (q (w 0x1d3a197c07119f5 0xcbc3a2851f04ee 0x34bc39e81f9030e 0x2c078870d0352) (w 0x50439d81e9016e 0x2de01080710ea6 0x1d4c38682d10e69 0x2de05b873f00e2)))) (q (q (q (w 0x5060c0864f12d9 0x11120d4c1f50e19 0x2d442a641f98042 0x36c40044277856e) (w 0xa4a197c5230d2e 0x71e1078c85038e 0x1fb219dcc57004d 0x21aa19fc753017e)) (q (w 0xfbc1db87490842 0x277412c437787d6 0xde6235845484b3 0x20421cfc557004d) (w 0x11ac49243a98a36 0xbfc21685b2876b 0x23fc01343bd85ea 0xf46456889a8787))) (q (q (w 0x13c43c885ab0995 0x841ac844713f6 0xb7601082dc87af 0x841db855b0995) (w 0x83c136818287d3 0x85c3ca418382da 0xfbe0108630842f 0x10360ec80751be1)) (q (w 0x9a20cc5ff1089 0x88401343c7878e 0x108e2a880268443 0x9a21dc54f004d) (w 0x239c013443d8aa6 0xb8e01082e2887f 0xf52116c5370459 0x15c401343d58a6e))))) (q (q (q (q (w 0x110e01085968883 0x9a222c0210b21 0x14dc1e943c5878a 0xf361e6802687a7) (w 0x14ba223c54b004d 0x842d7444d8042 0x120e01085b088bf 0x9a112c225004d)) (q (w 0x89c01342298452 0xb7e01082de844f 0x29aa243c53713e5 0x2ad401344a98a6e) (w 0x13165588026895f 0x1092266cb21004d 0x29d401344258042 0x135e29e8026899f))) (q (q (w 0x162270cb6f004d 0x8421c40598042 0x12c601084b08873 0x9a271cb29004d) (w 0x1bcc01344e58d0e 0x13d6452802689df 0x9a27ec5371739 0x14dc5c4450597a2)) (q (w 0x14263d480268a0f 0x1c2228bcb7d004d 0x14dc217452f8042 0x14ee0108bd2885f) (w 0x31ba29ecc5b004d 0x14dc5d145478a6e 0x153e4dc80268a97 0x31722a8cc23004d)))) (q (q (q (w 0x8463145538a6e 0x159e29b85b68aaf 0x132a25cc0210971 0x32dc01344cb8042) (w 0x15d64af80268ae3 0x9a2bbccd1004d 0x36c401345819a7e 0x163e29b8d848b1b)) (q (w 0x9a2c8cad7004d 0x2e8401345939b6a 0x16ae67880268b2f 0x9a2d7c5371a99) (w 0x14dc2c145b196e2 0x15fe29b857e8b07 0x9a2d9c5371811 0x8428045b5989a))) (q (q (w 0x16de35a80268a03 0x9a2e4ce05004d 0x37ac01345cf9c16 0x13b601084ec8bf3) (w 0x9a2afc0210abd 0x19ac01345ff93d2 0x185e71780268c17 0x140a30cc02111f9)) (q (w 0x842b145038a6e 0x159601085648ac7 0x122a310c0211331 0x84630448b8042) (w 0x193e0108e5a8c63 0x15e232ac0211189 0x14dc03345798042 0xdf6010837c80cf)))))))) (q (q (q (q (q (q (q (w 0x17a2117c537045d 0x3b8401345e98042 0x19a629b8d948caf 0x17ba07cc53701f1) (w 0x14dc2fb45ef8042 0x19ae78a80268bef 0x9a313c627004d 0x8474d46799e66)) (q (w 0x19fe0108c888cf7 0x15221c1c5370705 0x14dc79045498a6e 0x1a1629b8b828d07) (w 0x9a343c5371aa5 0x3d14013457b8af6 0x2600480268d13 0x8d219bc021066d))) (q (q (w 0x393401342358042 0xe6e1cd80268d23 0x9a169c2d3004d 0x22401342e585ca) (w 0x5ce01081728113 0x1e9a01fc03f004d 0x14dc10a46998a6e 0x1a7629b8b08842b)) (q (w 0x2eda34fc5370f1d 0x8435946a38a6e 0x3a629b80e88d53 0x9a356ce51004d) (w 0xee401346af9942 0x1ace37e80268773 0x30ca299c533004d 0x841a646b58a6e)))) (q (q (q (w 0x1ade0108780869b 0x8f2208c0210821 0x2f54013423d8042 0x7f601081fc8d73) (w 0x2f8a10fc21f004d 0x841ff46bf8a6e 0x5ee0bd802687ff 0x374a1f0c3e1004d)) (q (w 0x14dc26446c18a6e 0x144628880268993 0x9a1c8c5370721 0x14dc5c043c18782) (w 0x1b2e29b8bfe8d93 0x53a26fc4df004d 0x8473a414f8042 0x72e29b81ca8d9b))) (q (q (w 0x9a10ec21d004d 0x123c013432d865a 0x28629b80a0891f 0x65a2b9c573004d) (w 0x70401341978a6e 0xa5614a80268383 0x7da1d1c0210745 0x8414c41f78042)) (q (w 0x194632880268533 0x9a1e5c3cb004d 0x18b401346138c26 0x6fe01081be8c5b) (w 0x5a2093c021024d 0x8402641698042 0xa6e010829a809b 0xd3e29b8021069d))))) (q (q (q (q (w 0xdca1d9c5370765 0x60401343738a6e 0xc8e29b83228303 0x9a1abc357004d) (w 0x8e4013418f831e 0x1b4e6ad80268473 0xd1a147c537051d 0x8410543478a6e)) (q (w 0x5060a080268417 0x9a010c02104ed 0x23844034027865e 0xcbe02c864884ef) (w 0xff229bc2b503ed 0xd34433459b8b36 0xd363f1879b10be 0x7dc0bf83590245))) (q (q (w 0x1a341a6839907fa 0x404520434d88ee 0xd342e785f10272 0xeb4365842d15a6) (w 0xe40a9856b146a 0x2c145813b02b2 0x1a5c0708011001a 0x332c07a85230a3a)) (q (w 0x10e41e8863282a7 0x77c15085770ab2 0x2b4c01d804502fa 0x105c216842b080a) (w 0x24240851d0022 0x148c0068a2d07aa 0x32c0a98ccb01ea 0x41e8403b8102)))) (q (q (q (w 0x105c23f8ad30c66 0x147401d8af3157a 0x25141a3403b8196 0x3384020829d0542) (w 0x32c665803b099e 0xa2201dc1530a3a 0x333434a8a0d0b42 0x338412182a10b06)) (q (w 0x14746658267099e 0x20406581530a42 0x1fec351417d8076 0xf520ffc1df03fe) (w 0xe142134347945a 0x105c23f8ad300ce 0x144c1a38af3157a 0x340ff819b00d6))) (q (q (w 0x148c1b785210a3a 0x32c0be81530016 0x332c07a803b0102 0x1c8c115870e80cf) (w 0x398c0fa87310e66 0x18cc0fb89810246 0x2bf45698357145a 0xec0be80670012)) (q (w 0x3d4291851d0d2e 0x191423b403b9996 0xeb42cd406788c2 0x1e541ac80e1073e) (w 0x484291866112a6 0x3b4078803b023e 0x54e13981f680d7 0x1a1c0668c67183e)))))) (q (q (q (q (q (w 0xabc03580f50a46 0x148401d80ed01e2 0x3b4255811f054a 0x319a035c0f10076) (w 0xa941578cd502a6 0x337c60f806b05ea 0x5f601d80ed01e2 0x2d463382730849)) (q (w 0x5f41008cd503ff 0x337c60f806b05ea 0x5f601d80ed01e2 0x109434689fb06c5) (w 0x319c1398477036e 0xa844ac839f016a 0x1e54070817d030e 0x484291866112a6))) (q (q (w 0x337c60f806b05ea 0x1ae01d80ed01e2 0x8f424285210c8d 0x1ac1ac86c9030e) (w 0xec2918795049e 0x1e7461d86c882fb 0x93c035803b02fa 0x47c0ff895882fb)) (q (w 0xbd408e41ff8402 0x5f40ff82ad073e 0x198401d812100d6 0x338c66a417d8076) (w 0x31408781ff83b6 0x5f601d806b02fa 0x7fa115ccdf0f09 0x1ac062810f0076)))) (q (q (q (w 0xd1e15781f683ff 0xec0be81ff0455 0x58c2dc802682fb 0x1f401d83c713b2) (w 0xaa41568f2f0aa6 0x9e035817d033e 0xaa4156807d02c5 0x1ac0be8f2f033e)) (q (w 0x1acc0fc403b8076 0x17c434b8015199a 0x2fcc2a980170a46 0x255c03e82af004e) (w 0xaa401d82cf1e5e 0x56035817d033e 0x118416084ed052d 0x255408d402781d6))) (q (q (w 0x18ca01dcccb12b2 0x1214711406b95a6 0x189415d4163836e 0xf84349821c82fb) (w 0x87625f8d4683ff 0x171214bc3670899 0x3a7c3ec434d825e 0xf621abc8051006)) (q (w 0x83c14c43678dba 0x105c56984028533 0x43f9436f8fe2 0x11fc20b8ad306de) (w 0xe16216836f8fe2 0x1fb21ccca870a0d 0x8d40fa81e7041a 0x132a1e8c0590c92))))) (q (q (q (q (w 0x14645c882490ab2 0x158c3f543e188e6 0x13e40c3804b052e 0x2442e086a30bbe) (w 0xabc1638065024a 0x18cc0d6827901aa 0x5941f087ed03ea 0x11cc0808bb5180e)) (q (w 0x1f941e88587148a 0x1f743f387db0f06 0x16436385f3076e 0x2e43b08c0d0052) (w 0x11dc3408c0b0e7a 0xe1406d84170fc6 0x34c03280fe8097 0x3ac35b853b04fa))) (q (q (w 0x1f9402587d9056a 0x17ec32487db0f06 0x1d84606802900b2 0x1a04605873d0172) (w 0x36c20b87e308ee 0x1cf2025c717070a 0xe1406d87f106f6 0xb82032c04b08d6)) (q (w 0xabc38b851915d6 0xe0c3ef85c10c56 0x1f9c0328a450256 0x11ac1cc84170fba) (w 0x1a0402c86490096 0xfdc1c280db08ee 0xb82048c38501b6 0xe541578717011a)))) (q (q (q (w 0x4ac1c187df0b82 0x19cc0488065148a 0x1f9c02c84770c92 0x11ac1cc83530fba) (w 0x74a048c3850096 0x4ec027819300ee 0xfec10a83bb0a42 0x1894189831b062a)) (q (w 0xaec1ff87e90d02 0x1fac208859908ee 0xdc41c187df0b76 0x2440328a450256) (w 0x1f94025846b0732 0x105c3ee87e70f06 0x2fa2025c38501b6 0x1f643f683f90a76))) (q (q (w 0x1fa432f89d90a32 0x1afc3ef8411062a 0x19243ed87830fca 0xec41d683ff00b2) (w 0x11a439e837107f6 0x1f8c3f387dd148a 0x105c23b86811816 0x1963b0838501b6)) (q (w 0x1fa4124814b1c6d 0x17d428c86090d56 0x7b413c87ed0bb6 0x2b040fa81f103ce) (w 0x1e0c3f287170802 0x1a8402c86490ec2 0x1cf405e85870962 0x36c02587f300ca))))))) (q (q (q (q (q (q (w 0x12c2025c36f070a 0x1de60580658cfa 0x7da048c3ad0875 0x80c14940b9856e) (w 0x16d43448454817b 0x35613a843881a7 0xb7c08680790ba9 0x202c4e181270182)) (q (w 0x2254424888d1c02 0x93c418887f0f66 0xaec31c86250ca6 0x1e457b80d480f3) (w 0x93c28e804f01b6 0x146c67780d3078e 0x35fc5dc8559055e 0x143423585c1049e))) (q (q (w 0x342c5a740798a32 0x16ac23783b9037a 0x4d403c81c10882 0x1d418b40798a1a) (w 0x116407085788183 0x34e17a82f30fee 0x150c07083ad1855 0x13c1ab820f0af2)) (q (w 0x93c25e84db0a3a 0x26743508559026a 0x2ee428c80d30962 0x35fc28685c1055e) (w 0x6f429a807908d6 0x34e286846b0b82 0x221a06ac25b03ed 0xa4c2af89d50bc2)))) (q (q (q (w 0x18e42f680d5041e 0x93c28e804f0576 0x34c2c782cf055e 0x15fa03cc51900f2) (w 0x170a069c133059e 0x97444640d58c96 0x18dc6c340ff9016 0x14dc3fc410d888a)) (q (w 0xad450e41258ed2 0x1dd440280eb0d6e 0xad42bc412790ca 0x1ac41c983d882cb) (w 0x9c430185e30dba 0x72402641bd84da 0x14743fc804f1af2 0xabc2e0845d0a36))) (q (q (w 0x1ff40de863303ee 0x1ffc3fa8787100a 0x14340d385a90a4e 0x27ec258899d0d42) (w 0x38ea026c079036e 0x17740a281d383ca 0x18cc28e804f028a 0x12c435081a70a4e)) (q (w 0x6f412885dc8407 0x150408b82050406 0x13416785bd0ab2 0x14340d385a90a4e) (w 0x136258899d0d42 0x1742101c51b1085 0x102426d859901fa 0x6fc0c380db0aca))))) (q (q (q (q (w 0x51410183870142 0x147422e8559009e 0x219416785c10b7a 0x93c026848503ba) (w 0x13603c85870a1a 0x163c069825b068d 0x17bc39440a18a1a 0x3f6139874e81a7)) (q (w 0x13428e804f01a6 0x1dca026c24f0142 0x6f2050cefb02ca 0x3ac08a885f07be) (w 0x1adc500829304ea 0x69c2d48527056a 0xaec2f68653041e 0x284258899d0d42))) (q (q (w 0x1dd2069c079009a 0x15641f94165890a 0x6f20dfc50d0b7a 0xabc0fb827502ca) (w 0x34c3ad876f037e 0x12c4350899d0142 0x16a4293804d041e 0x13628c8079034e)) (q (w 0x7da03cc5330381 0x1e60268079139e 0x22dc08685ef0e61 0x147402785590962) (w 0x1e415785ab0b7a 0x16ac4e7804d0a1a 0x143403c82af009a 0x9540a68252809b)))) (q (q (q (w 0x2860a189ba80f3 0xcec34480a30b91 0x37a424640a38a7a 0x11ac3b087f3099a) (w 0x131422a8a4908ba 0x15641e387dd0b6e 0x34e3f386930b1a 0x1f9c05183c713b1)) (q (w 0x10a404480d2821b 0x1f9c1e387dd1492 0x1f9c07a80a28113 0x22423584cc8147) (w 0x43405183c709ca 0x105419886928113 0x28e0658089078e 0x18405180ef0f09))) (q (q (w 0x1861e3869108aa 0x28e3ee87e71a6a 0x22434983290c79 0x1843f380a309ea) (w 0x167424340618fba 0x28e4ce84b08113 0x154a069c0b507d5 0xacc302410d81e2)) (q (w 0x59614085ee829b 0xb7a0d3c2730bdd 0x2b423b41bf84ea 0x70649e82a2815b) (w 0x1dc43042039446 0x946235892e842b 0x20fa12dc4fb02c5 0x24bc291845d0c6a)))))) (q (q (q (q (q (w 0x148c41f427d90ea 0xedc13e87b907ae 0x21d43cc8dfd090a 0x4c409b80150a42) (w 0x127c2c88861026a 0x2d410a427d8932 0x12a4017841714ba 0xf5c1008881107e)) (q (w 0x37f4242861b07d2 0xedc3dc849b061e 0x1e64258899d10c2 0x16440988137026a) (w 0x1dc210ac499093e 0x147c41f863508c2 0xedc3dc827d042a 0x4dc09a879910c2))) (q (q (w 0x126424f85910262 0x109c254421590ea 0x126c187830d1102 0x1dc423082c909fe) (w 0x4dc09887b9042a 0x127c2c88861026a 0xa0463f42158932 0xabc3a681f704d6)) (q (w 0x127424f82150b7a 0xad406a8884842b 0x127c18482af056e 0x7d40d640d5893a) (w 0x2a0a13ec0d50e4e 0x6b4163c49d0936 0x35413e830990f2 0x85610a827d9002)))) (q (q (q (w 0xc360f482c710f1 0x4dc135898b1d19 0x142218ac1350262 0xc6e187849f0932) (w 0xc54194c0d503ed 0x16543a64331842a 0x22141a3894486df 0x12c445b831506de)) (q (w 0xc6c10a80dd1102 0x4c409b81350f32 0xcc619888008637 0x54027830d07b5) (w 0x22043f38331061b 0x37618d821501ba 0x220413a83291001 0x1bbc440830d0dde))) (q (q (w 0x355402d8d1c842b 0xb5c14482231656 0x3d412888eb13c6 0x207c09a8131026e) (w 0x1f9c13e86ef01ba 0xb243b84215842a 0x9f612887b903ee 0x4d406e824f062a)) (q (w 0x372186c131026e 0x4d4098813704fa 0xc3c58683d284fb 0x126424f859113b2) (w 0x21d41018308861f 0x1dc4164830f08ba 0x9443dc827d04d6 0x4dc09a821501ba))))) (q (q (q (q (w 0x37618687e70262 0x37440080d50359 0x21e40fa8d8c81ab 0x4dc09880d5058e) (w 0x9ac0fb40d5826a 0x4c607088ea81bb 0x1a1209ac0cf06e5 0x1941fd40cf819e)) (q (w 0x4de192880680cb 0xb8210ac6a70901 0x4cc11642519436 0x9f63648a9f0342) (w 0xdb2032c41700c9 0x5a2163c39d083a 0x179c359430995a6 0x11d418485750ca2))) (q (q (w 0x1a4c1ea851b06fe 0x148c1f1839d042a 0x102c240810b0a3e 0x35405282f5080e) (w 0x120422482c68217 0x20c01b8065073a 0x42c06d8aab0016 0xeba01bc3ad016a)) (q (w 0x5ec291861d0a36 0xf8c66083d308d6 0x33405283870902 0x4ac47d4065806e) (w 0x3646f080d506d2 0xbd40328c170a3e 0xdc06680c9014a 0x1961358262806f)))) (q (q (q (w 0x191c33081450971 0xf5400440d98f0a 0xaec2068c388217 0x354188412b8aca) (w 0x98e06a8912842b 0x2bea163c0d51481 0x354522430981aa 0x6606a8018861b)) (q (w 0x10a2007c0d5001d 0x35459d430f81aa 0xc5606a85048623 0x325218dc0d51855) (w 0x3546cd432981aa 0xd606a80348663 0x37b21b7c0d5146d 0x354169437181aa))) (q (q (w 0xdce06a847c85a7 0x1142015c0d50055 0x35409c437f81aa 0xe0e06a83908273) (w 0x502094c0d50251 0xae415e40d581aa 0x39c071855f0baa 0x4f40a18299041e)) (q (w 0x6b41ee823a81c7 0x37e06f820303ee 0x4cc14180350499 0x13c0c8823c81cf) (w 0x4f63fa82ef05d6 0x50659780371da5 0xadc2a681831761 0xbb417480ac8307))))))))) (q (q (q (q (q (q (q (q (w 0xbac71383fc8407 0x7ec256423b85da 0xbbc17482b9828a 0x147415c87be857b) (w 0xbbc17485191042 0xe1603a871a8573 0x203c0db8671072a 0xba415e88210a3e)) (q (w 0x209215ec7bf05d6 0x2d411d4391827a 0xba423b80ad0d1a 0x14a41f8439385da) (w 0x6dc35089fb094e 0x208417782e90962 0x151215cc2b91052 0x148415c40a38146))) (q (q (w 0x3ac3b242b9857a 0x2457e42bd87fa 0x203c1d3871a8733 0xec628e88290a46) (w 0x31f21ddc671036d 0x4f4112823d030e 0xae43ed82ef05d6 0xc421d8c8250762)) (q (w 0x38941df431188da 0x11dc340868d089e 0x206c17d82eb05d2 0xbb400280030f16) (w 0xec440b881305f2 0xbee28e8390800b 0x11040c08b91061d 0x4135862c861f)))) (q (q (q (w 0x12044188aaf082e 0x33bc0048575095e 0x14741d882250a36 0x146415c87db000a) (w 0x2bf42c0400185f6 0x1a4c1c3821f0012 0x417d822502f6 0xae43ed8519000a)) (q (w 0xe1c1cc40018762 0xae43ed817b0762 0xabc07086b8800b 0x194c34682dd07fa) (w 0x20d456386bd0d76 0x165c1358dd70082 0x1a4c34b84b70f7e 0xbac41280050472))) (q (q (w 0xec440b82ed05de 0xae43ed80011052 0x258c2fe83c0800b 0xba405682a3016a) (w 0xae43ed82ed05d6 0x209216ec3b1102e 0xff434589fb158e 0xbbc17583c101c2)) (q (w 0x1f6c000882905da 0xec440b88350572 0x1f6c16e8813019a 0x3343ed42dd8572) (w 0x2b440942fb8572 0x2d417682e905f6 0xe6625b84ce85f7 0xb9c09c82cf0735))))) (q (q (q (q (w 0x5741cc86130c16 0x894132817705ba 0xae43ed82fb099e 0x12fc57b865482bb) (w 0xba4004815d1042 0x4ec00288310762 0xbec132826b099e 0xe1c15c87db044a)) (q (w 0x3872002c0011052 0x174c2c9839b0082 0xb741d880050472 0x133c112826502ee) (w 0x5ec15c87db05f6 0xe42002c2b90fb6 0xec440b80050726 0x203a0aec80f1026))) (q (q (w 0x4c41fe407f80fe 0x13dc03f86bb0d1a 0x20941e5819105ce 0x1fd417682ef05d6) (w 0x5741d88817000a 0x203c15c87db01f6 0x1d9415a867a80ff 0x3cbc11d80e10d1a)) (q (w 0x205c00287f5019a 0x1f6c0ae880f0762 0x1fc3df81318572 0x1f6c07d83cb05ce) (w 0x1fe0ae880f0572 0x4c441280050279 0x89c1968a5c8263 0x334042808305ce)))) (q (q (q (w 0x57440782b90fb6 0x1a9458540838262 0x147c070882107fa 0xbbc17582e911d6) (w 0x20a415c87db05da 0x203c1d888170002 0x20c03f883102ba 0x7d4329855680ff)) (q (w 0xff43b2871b0d1e 0xbb417588eb01c2 0x143fa80011052 0xae43ed83b1102e) (w 0x258c2fe810e8003 0x204c05682a3016a 0xbb417582e90002 0xaf2000c3b1102e))) (q (q (w 0xe54336896305da 0xba403f800100de 0x1fd41d8881705d6 0xbbc0514001800a) (w 0x20a2002c00105da 0xe5203fc3250a32 0xbac17480838776 0x35c3a04085870a)) (q (w 0x11dc34081b500fe 0x1fe17682e90406 0xc942f482370331 0xa0400284cb0c66) (w 0x105c21688310e82 0x203c03f88130282 0xbb43c582ef010a 0x1efc250800105f2)))))) (q (q (q (q (q (w 0x12b406688e280ff 0x1425882010d42 0x1fc41082ef05d2 0x20c2042c2b90fb6) (w 0x105c2c484bd0b42 0x156435081b51152 0x11dc26584b10d02 0x417682ef05d2)) (q (w 0x214409807f1042 0x84c15981f680ff 0x162c307860d0bea 0x12b4454816b0296) (w 0x132c25882370d42 0x206c17782e9000a 0xbb400380030f16 0x403f81c50572))) (q (q (w 0x1fa001c8311042 0x148400140078a42 0x10b42f5400380fe 0x12f413485a1016a) (w 0x1a8425688a90276 0x12c434082010ab2 0x208423b80050996 0xbb417782e9000e)) (q (w 0xae43ed80030002 0x39c29683708003 0x16004830e8007 0x201a003c52d001d) (w 0x3064116407f8132 0x1643248674810b 0x211474583248147 0x4f656983248263)))) (q (q (q (w 0x110a003c0e7000d 0x2341714141897e 0x6dc3388359072a 0x1e8a046c2bb0ca6) (w 0x46608981191d06 0x3e007833119f1 0x29720aec27703ed 0x5b4118416b838a)) (q (w 0x194c2f682e105be 0x6d604c8a9e8333 0x16945598221050d 0x7042414203887a) (w 0xb0410181c18ab2 0xde41868777113a 0x115422e8a490036 0x80e40383cd01de))) (q (q (w 0x84e1e680ef06f1 0x185410980b91139 0x70205cc24f100e 0xf34113843d056e) (w 0x80c05c41c1913a 0x70440340b98fda 0x3bc22a845d08d6 0x2a7a05cc3cd0172)) (q (w 0x10fc1cf86930a42 0xf3405c801b001a 0x337205cc01301de 0x706055801301de) (w 0x6c62583290671 0x3bc055800d0026 0x3ab44a0804e8407 0x6c62588890ac6))))) (q (q (q (q (w 0x2e4448800d0026 0x3bc055845b06a6 0x25020e0c1c10a3e 0x3bc0a3421381de) (w 0x74413680a0828f 0x287c2f78631039e 0x21dc4a6806f0e5a 0x6dc48d80590c92)) (q (w 0x22440a3804f0002 0x4c00d8c4b0126 0x70411187ed001a 0x3bc055801319ba) (w 0x4c11181b48127 0x3ab4798804e8143 0x22444448485047a 0x28428f80b901de))) (q (q (w 0x286077845b06a6 0xebc052c0a50425 0x2ae0558ac5055e 0x23920a3c06f193d) (w 0x13c0bec89102fa 0x201c052804f143e 0x28605081470156 0x1ddc07182591385)) (q (w 0x241405087ed041e 0x13c0db84b11236 0x224405c88770f56 0x148c000880701de) (w 0x4c0498a9e8143 0x24e07785230142 0x3bc049801319b9 0x188c19f80ac8143)))) (q (q (q (w 0x3404380990a42 0xf2442b83ad0026 0x2860508c9f0126 0x371c052c26b02b9) (w 0x2ae05080930406 0x24c009800d010d 0x2e606180ef021e 0x114c1a98b0d08b5)) (q (w 0x24c0ae826b0a42 0x1bc05084770ce6 0x2e40558857021e 0x18ca049c0c301de) (w 0x1dda055ca1f04e6 0x24c3f682730d6e 0x201c02c86490ea6 0x9cc31040938142))) (q (q (w 0x1adc46a85008143 0x1ddc13b80b981d6 0x38e02c86490516 0xa22077c2730d6d) (w 0x38a0a3c5750b62 0x38e04988670186 0x1d4c02c864901dd 0x38e07187ed0eee)) (q (w 0xa0406186e91135 0x11e40a981f70fda 0x3b43a982a7055e 0x9420dac0e3100e) (w 0x54c32487ed00fe 0x1d4c0da8e6300b2 0x5442b407f81c6 0x2ac212804f067e))))))) (q (q (q (q (q (q (w 0x80477e87ed04e6 0x4c00d800d00fe 0x1fe07188070ea6 0x177a055c0011375) (w 0x431440e38002 0x7060008942836b 0x1752101c00105f9 0x42ec42138002)) (q (w 0x8de000838a8443 0x82a11dc00106f9 0x18e412b40018002 0x13c25a820b8576) (w 0x17bc39642518fda 0x1fb41398015009e 0xa2e0668753050f 0x226c140801502d1))) (q (q (w 0xa1a0b4c42d0ea6 0xb9414342b9891e 0x5a4209807f0572 0x2220b4c28b0ea6) (w 0x42c66040898496 0xa1e1de837e8217 0xe0a094c3b50251 0x7d4730428b876a)) (q (w 0xaec32981ad05be 0x62401b845a8573 0xb82079c0f306d2 0x7020c4c01d03ce) (w 0x79c37b41c18426 0x7ee0fd8d46857b 0xb3e3ac82811145 0x22fc30f85590121)))) (q (q (q (w 0x6561ae81948123 0x15a405782070481 0x80c2fa82b104f6 0x2be0a5860f0442) (w 0xacc465899d0379 0x6dc2588633090a 0x22441ed8103035a 0x176a0a5c7ab10ee)) (q (w 0x13ec0fe42038426 0x88629081a4840f 0x10448882c90311 0x13c02c86490cb6) (w 0xea441541898a42 0x6260c482208483 0x9ba16ecbdd1031 0x4cc13741898312))) (q (q (w 0x57c27484ba84df 0x148428c81a1025a 0x47417882ff0242 0x1174181412d8312) (w 0xd640dc80e10b82 0x1e540d08a9f0d1a 0x34ec28f852108ee 0x1464357822d0cc2)) (q (w 0xbd4090879d025a 0x8840c4811d0602 0xbcc17a8bdd04de 0x254a096c221023a) (w 0x13ec3ca827d03fa 0x1e720afc9110cc2 0xe7c1508cdd03fa 0x198432c84fb02be))))) (q (q (q (q (w 0x147c29085190f2a 0x8840c4812d1222 0x47417a8121030e 0xcdc0a28258825b) (w 0x19620afc4b1120a 0x14743308795040e 0x1e740af804f0a46 0x27c42224189941e)) (q (w 0x196402c84bf0dca 0x20cc21d85590a3a 0xa840c488370d5e 0x14443c2839f0402) (w 0xbd40c3812d0c8e 0x13a0c4c11d0242 0x804150818902be 0x61c288839f0f0a))) (q (q (w 0x191c08e82f50242 0x40b1415f825a 0x16a433080d90003 0x514127862f0222) (w 0xea2088c647009e 0x96c27b882b071e 0x27ec33080d9090a 0x4444888647036e)) (q (w 0x191c0c3824f066e 0x4740af804f025a 0x1e541ac82dc81b3 0x96c27b882b0a36) (w 0xbd44888661090a 0x191c0db89fb05e6 0x57c06c87dd0082 0x6840c3811d025a)))) (q (q (q (w 0xd641da881881b3 0x121412d823d106e 0x147433087950cb2 0x61c0af80d90a46) (w 0x3660968647023a 0xd642e0846b1031 0x121412d823d106e 0x1e540968647030e)) (q (w 0x34ec32c86610a46 0x6e408e83010a3a 0x192a088c0d90346 0x20dc14985c1056a) (w 0xbfc15d84890bda 0x44417a839f0402 0x14740d18d3b0372 0x4741808121030e))) (q (q (w 0x3640d280d90f12 0x122c160865a81b3 0xc64041411181c2 0x14602887ec8107) (w 0x10f2096ccef0b01 0x1a20afc24b0486 0x1a618083ed084e 0x58e3be82330eed)) (q (w 0x62620986cb0829 0x6964ac8a3d0429 0x13a05dc0bb1145 0x7f60f081df83be) (w 0x319c0a282730415 0x120c44b4207816a 0xabc22e85590b72 0x8c01284b88417)))))) (q (q (q (q (q (w 0x960cd804e8047 0x15ca0cdc2b702a5 0x1dc26c4221878a 0x24e049865880ef) (w 0x8ce2ac8201069d 0xa8c4df8051032d 0x164324818280a3 0x15840c1c2a3121a)) (q (w 0x37e15b80de832f 0x1e0c3ec87eb0fda 0x15bc03c423d8fca 0x6660f1819880f3) (w 0x1d82121c2810d6d 0x7cc03c424b8a6e 0xae212cc2b30562 0x96e3b087ed056a))) (q (q (w 0x1eaa12cc259037d 0x662137c11318e2 0x22747568103056e 0x66615d880710ee) (w 0x2ee30a82750175 0xf6c13a856d04b1 0x21bc3d187e9041e 0x241402c86491112)) (q (w 0x18ec1ec42598962 0xacc2f186c30dc2 0x9f6258899d0562 0x6c60c681b109e5) (w 0x9f40b7816703f5 0x9f624281f70c66 0x298a094c5490251 0xe0445a42c1827e)))) (q (q (q (w 0x178c370861885bb 0x125c24a845e85cb 0x2234023886a85cf 0x9c40f982e285d3) (w 0x86e141821a85c7 0x1aba175c2850cd1 0xc5407242ed8d26 0x1682072c3c70882)) (q (w 0x6c40de42ef8ba2 0x129a0d8c48504fa 0x60c44b42f994aa 0x1224447418390e6) (w 0x52e0d8814a85f7 0xeb445a8bcd0b75 0x6c62a085450ab2 0x212217ec0670fe5))) (q (q (w 0x15640a742ff8bca 0x3a2417f8140829f 0x50642288411092 0x200c3fe80470ff1) (w 0x227401387768603 0x446088845a861f 0xc562ba8e470d5d 0x1c8a13fc27f0ef5)) (q (w 0x9e399870f004e 0x13a0a8c151009d 0x204027415982b2 0x21e0e280868103) (w 0x13a0d0c1c50341 0x56c027419f833e 0x1f603e804e82b7 0x13a0edc1db009d))))) (q (q (q (q (w 0x71429241d783ae 0x5860e281608653 0x13a196c1c51345 0x71455d435d8d2e) (w 0xdf60e2854686d3 0x2dea1bfc553009d 0x346c0274381838a 0xe16666804e8707)) (q (w 0x2f821c5cd6b009d 0x7145804391838a 0xe660e285f88727 0x19aa117c1c5045d) (w 0x71429f439b838a 0xea60e28f3c873f 0x13a1d7c957009d 0x71454f42d385a6))) (q (q (w 0xeee0e286ce8763 0x1ca063c1c5018d 0x7140824073838a 0xef60e283e6820b) (w 0x3da04cc099009d 0x171c02740f7838a 0xf2628a804e877f 0x13a14ac1c50529)) (q (w 0x714104428f851e 0xf2e255804e8413 0x13a01dc03b009d 0x4340274015802a) (w 0x7160e28250821b 0x13a128c2eb009d 0xac4172404f826a 0x7dc37281f303de)))) (q (q (q (w 0x4d613a805907b6 0x7da172c1f50e31 0x2e6c2e842eb8c3a 0x15021e8c5a70b4a) (w 0x1d621eac4970922 0x54c05b43d78dfe 0x9cc39f43dd8c3a 0xf8630e84e687bf)) (q (w 0xf8e3ac861d02a5 0x1e21f3c1f50c65 0xacc15881670226 0x18e40fb8633190a) (w 0x12c44ce83d50576 0x71c33b4079841e 0xadc32986390bda 0x71e0f4844c82cf))) (q (q (w 0xedc13585390995 0xfa640387fd064a 0x5321f5c2630901 0xc9404582e304da) (w 0xf7c1728632829b 0xc1e183831085cb 0x80a12cc2591119 0x52404b81ef0562)) (q (w 0x375431981f70226 0xf5415d8639190a 0xb8c258899d041e 0x222204bc0590c92) (w 0x281435087ab0296 0x267410783d50546 0xb9440341138962 0x10e02188888297)))))))) (q (q (q (q (q (q (w 0x3be3a880ef0ee9 0x121403cc0fd00f1 0x192423581b101de 0x83c258899d00b2) (w 0x10dc39440ef8296 0x9cc04b41b1911e 0x28144258759032a 0x267424285450546)) (q (w 0x40a101c20f0962 0x6c4101819b0352 0x3bc0c1c5cb0306 0x66c3a941b18296) (w 0x52c07781b1113a 0x6c621682ee81df 0x49a101c9c5024d 0x49e21683d104d6))) (q (q (w 0x36c02380bf0ea1 0x221c4328203024e 0x11dc340824f1086 0x49e258899d041e) (w 0x5241a081950641 0x87458585ad012e 0x181c36e83d904ea 0x281435085db0c06)) (q (w 0x192417183d50546 0x2674242854500b2 0xacc158820f0962 0x1e6c7a387928293) (w 0x2f42bc4203822a 0x17b402c8649037e 0x132205ec20f0576 0x5241f6861b03aa)))) (q (q (q (w 0x93c12c8203017a 0x2814258899d0d42 0x25a05ec20f0546 0x132430d819508f6) (w 0xeb42ac81b101b6 0x93c24285450a82 0xa8c50284b1133a 0x49c05e8079041e)) (q (w 0x3bc0a585cb0b52 0x44c13b81be80f3 0x19242d480791122 0x60c03cc14b00b2) (w 0xf7402840978296 0x93c0778079012e 0x29cc1d3834a80a3 0x180c108836680f3))) (q (q (w 0x6ac01180978156 0x1554136838918e2 0x4dc0a284bf0986 0x7741ab8805100e) (w 0x93c3c387ff1006 0xaec31280590c92 0x144258899d0d42 0x224437f8750817b)) (q (w 0x3be02880590c92 0x51412e82d91909 0x25ec089c20f0abe 0x2f410780ef0abe) (w 0x14415d86390c4a 0xe743fc40bd8b52 0xc4c1a9838f00de 0x5144ef8ac70712))))) (q (q (q (q (w 0x7744028807101a 0x1a8415d86251006 0x1441518a050962 0x44c17d4127817a) (w 0x3bc0a4c20f0322 0x18e402880bd024e 0x18fc028c2bb0c4a 0x3be08a826e817b)) (q (w 0x192440386ff0e7d 0x4f208ac0bd00b2 0x28c15a8777049e 0x53444840a3849e) (w 0x83c1ea80590c92 0x189407784b1133a 0x53c2de41278576 0x12427c82130136))) (q (q (w 0x23942ed82970286 0x7a417188db18e2 0xf5402c86c70c92 0x189407784b1133a) (w 0xabc14c81910576 0x83c2af82b30562 0x49c2af82b50eee 0x83c25080a30b0e)) (q (w 0x45405e80510b52 0x22440cb88968093 0x12c44ce820f07aa 0x12241eb889c80a3) (w 0x83c02480510322 0x2f402c8649022a 0xc5412283648093 0x146024824f0aea)))) (q (q (q (w 0x1874045409b86ba 0x1c4425f81348147 0xf6c0fa87290e4a 0x2f446f82b8817b) (w 0x18540ae40bd849e 0x52c31f85a9017a 0x26e04d8049049e 0x26c12780bb05d5)) (q (w 0x1d4c39b80de8177 0xadc0cd82e70ea2 0x52c1f180590dea 0x2ec2c3809b017b) (w 0x287c11a409b8092 0x93c05dc0590c92 0x143c2ff40ef8136 0x35606a843304c6))) (q (q (w 0x93c028803f0d26 0xfe04d80ef0092 0x3bc02485870179 0x126106803f807e) (w 0x192438c86b70e1d 0x9d402480590bde 0x189425280fe80a3 0x146402488950576)) (q (w 0xb2a028c03f00a2 0x2dd4269409b840a 0x6bc0f2809a817b 0x18e40fb863304a6) (w 0x78c46b409b8576 0xb0c0e940ef8316 0x6f40fb86330136 0x16a401f852703ba)))))) (q (q (q (q (q (w 0x5143ff87870b0e 0x3bc258899d0d42 0x200c02882bb0c4a 0x394002409b900a) (w 0x18940898750800b 0x39613982bb0c72 0x1ca204dc09b0091 0x32140248621028a)) (q (w 0xaec31c80590c92 0x10b44b440ff8136 0x1dcc15a855e8227 0x3fc02480e5110e) (w 0xc5204dc09b041e 0x14cc2ba80ff9832 0xfc12786930136 0x14601f851900a2))) (q (q (w 0xb7c31982c503a5 0x12c435080590c92 0x9b41388e3a8137 0x20340a280ef0136) (w 0x1ffc40281dd1006 0x189401f85270f0e 0x14425886a10576 0x221c07281668137)) (q (w 0x26c4c9871881cb 0x26e02480590c92 0x26c0a480e5112d 0x14415d86390c4a) (w 0x79404a409b8092 0x18cc1298257058a 0x18e402c864905be 0x51407783df0576)))) (q (q (q (w 0x2014401880d0092 0x189404d87870ffe 0x1cca04ac0510576 0x225c447825d03ce) (w 0x25402882bb0c4a 0x326c38640518092 0x25402480510336 0xfc28c80590c92)) (q (w 0x1a341488704807f 0x2814258899d08ee 0x40a024c3b70546 0xc1a028c897068a) (w 0x18441f340958616 0xfaa04dc8070e32 0x161c034842d085e 0x1f64569824a81cb))) (q (q (w 0x29c1be40ef807e 0x29e06688eb02d6 0x37743ce8dbb0cb9 0x40e05a80c90186) (w 0x287c23883f900a5 0x1dea029c5cb0136 0x226c0f4811587f2 0x14e2e580531016)) (q (w 0x49e1928c4718e1 0x4d63a9828102b9 0x1c3a029c51b00a5 0x192414082430bde) (w 0x79c0e7413d80b2 0x22a0a1cea70e62 0xf0a0a4c761056a 0x108a0a5c227079a))))) (q (q (q (q (w 0x3cc0a58121023e 0x48622083b901f6 0x142401b8a2b0611 0x110426b86930d5e) (w 0x486090851f0297 0x172c01f81490fd9 0x53606185ae8293 0xe240c8806f0cc2)) (q (w 0x387c09d8d0518e2 0x3cc049832504d6 0x18940a4834d01f6 0x24e02985cb0576) (w 0x1bc1a780a70165 0x31c41c48559051a 0x9ac70f813b1a0a 0xd3407d83250116))) (q (q (w 0x172c15d86250292 0x35ca053c09300a6 0x1aa4135806f1716 0x7a406182bb064a) (w 0xfc0a487d8829f 0x3341f480b28293 0x8bc1be80f302f2 0x9ac0a78d1d1c3e)) (q (w 0x1fdc403813703ba 0x14c0a480fb0b96 0x3ab41d1877681f7 0x172c053809310ce) (w 0x14c0a4834d01f6 0x24c1f085ca8127 0xfc05181988127 0x52402981210b96)))) (q (q (q (w 0x14e28f851b0126 0x33419c8f2d0075 0x3342a5815b0d0e 0x1fe201dc053009e) (w 0xe12049c0530cca 0x28e52382890346 0x29e029803f0e39 0x3ee02983390075)) (q (w 0x1d12090c05319ad 0x23a09bc84906f6 0x22b408a408f86f6 0x11ac04781368293) (w 0x6b412181a8811f 0x164324861d02c6 0x4840598149011e 0x23e02980a701f6))) (q (q (w 0x18cc35b81f50e1d 0x1a1c586826b0136 0x29c02780cd18a6 0x14c04782bb0ca6) (w 0x26e0298a7e809f 0xeac1af831f015d 0x124585813f0366 0x121410e8d07035a)) (q (w 0x210c41d81f50b3e 0xa8c029803f0e3e 0xaec32989fb131e 0x6dc46584bf1156) (w 0x93 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20605366676720917908702815054700265506),(1,9187320822454533054599),(2,76473745654659724179161202),(3,1121499123834781831),(4,995415378846400626),(7,76471457997162163891142791),(10,14429937710),(12,98967590600851),(14,80273610948624),(16,114859759901112008570535995),(17,517972787932028935),(18,102815948431406),(19,940939013525975979596590833680),(21,1139513522344231051),(22,13087326224),(23,963884132261617799),(26,6899911046515666509959),(27,14161666199),(29,7932937721840910884910),(30,12765664863547799822362),(31,1523767),(32,139100771770541),(33,1080990362124550243),(35,103367400792108542871592982),(36,296757130960416661840950313755752683495470),(37,119309226369078),(38,139104395567159),(39,614090803521196144189026213934),(40,138546049269819),(41,1695930),(42,113257818472505),(43,76473745654669071034810544),(44,413),(47,111834124798475051578310672),(48,986406528108871734),(50,100617260679225),(51,4612167953620597448730),(52,14430003320),(53,16644489264),(56,16174997528),(57,1035941176275001391),(59,846820508149536170096974290966),(60,7505085834091252965625834859257906),(61,9298280541962477576307),(62,9597706286),(63,16107331696),(64,9597673518),(65,463918595677175822),(66,9335043393282626437235),(67,927820147581829167),(68,134704738541683),(69,7583793199),(70,3948013102775342137361),(71,614090803521214158587535695918),(72,62480652945560966867165760774480781391),(73,102259816259627),(74,9335174029560342290626),(75,2268186199260011093222982293004695722995455806136694095878),(76,1080966727187955758),(77,12483174458),(78,282280555164959807612756787240),(79,66528037232657),(80,1441182120482643985),(81,74960263838167325425614894),(82,131953879097456),(83,16107651254),(85,264949393471234821048244518918),(86,47834259308566),(88,131955220226103),(89,14362820694),(91,1761304),(92,96720817753091287584038941),(93,136355549462575),(94,2434166482744992814041768730624034),(96,3800385093794521276433),(99,8486470661088258187311),(103,8043748803868984664179),(105,1540314091594899526),(106,76473745650164919838851119),(108,94018043199622),(109,14362787926),(110,1515580),(111,309521281802300121994276331554),(113,1823976541990764550),(114,9335174017465445900403),(115,1121499123834855559),(116,569518312498392242719450267763),(119,16644522166),(121,14698537099),(123,986401580642361391),(124,8080637777418975797363),(125,69521315270121649077116974),(126,126450682765367),(127,626472923849592645266617819250),(128,139101979762861),(129,846825948315620872931395919959),(130,9334894775043001311279),(133,8154442781860782784658),(134,842273195205484590),(136,4442367699072356643938626420826154),(137,9335174030109829513400),(138,136347495391280),(140,1612415116274950179),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,16107651130),(145,138552290164797),(146,113262180548664),(147,91280651690958685013925930),(148,9335169526510470750323),(149,8486430115488411803690),(150,9298276038360434098290),(152,9150666037732418633775),(154,131953878573168),(156,98967590600871),(158,66524413288473),(160,931005871798895170283389960247),(161,11142950415490791890958),(163,9335070416529591173234),(164,136347495833659),(165,76473745650164371694411890),(166,74053569468954403520233587),(168,100616656707630),(169,4026982425),(172,100616522227758),(174,131953878499384),(175,115461137539186),(176,1035920284480225327),(177,1135043461646278684),(178,66523607801873),(180,1080982120619196528),(185,50583642456090),(189,102816619053134),(190,8854941590977664901134),(191,138545579401307),(192,1139547609688113266),(194,1121499123834839191),(196,8043748798918967836787),(199,9335174021863827759218),(207,102815813951534),(208,94569476735023),(210,968390482211733654),(211,30239724085265),(212,7583703064),(214,491568),(218,1824012830304206920),(219,424),(224,247613398103517339262421909510),(226,72544035498868365467181078),(227,1657386792527921199),(229,1103501769634365555),(230,139102919409818),(234,7261716725888061932480330596040783),(235,94019452526638),(236,1035927973007777808),(237,11476787246),(239,792727004046802990),(251,491576),(252,16644489276),(253,517972787999858726),(254,765703205647949870),(255,9187564036076602826866),(259,7932780071112055119919),(260,534855083633995089846713008175),(261,1711502563407798378),(262,1974318),(266,116561924391106),(267,7600716159789226647567),(269,1121514516997644435),(271,132503701987442),(272,1121520566727778418),(274,102816619585650),(275,100617327632498),(276,102816350888050),(277,968354193495605302),(278,819754100241612915),(279,569508639911113083534466506799),(280,52174511276858908223245567086349860904),(281,9039940543890756362327),(283,963221926042033299857642635279),(284,8338910223695779127410),(285,284382826427598206187929266003379983757773406944378909),(286,72542412185397030147735606),(287,1139544860908798132),(288,13087146062),(289,1441218405171699737),(292,1035927977571672118),(294,1121499123901980838),(296,9187316318854703898670),(301,1117024661197512758),(305,139103053611202),(315,131953878499389),(318,492749472769627473792103545274663564673058),(319,13873068504864365666332),(323,1121522765482541256),(325,76473708662093485073186931),(327,1139513521672708142),(330,6936818045461967290415),(333,32342566095827116572925966),(337,416),(349,432),(350,1360130521329647633),(351,3288719384),(352,60150082105389812032584132286841421858),(355,119311441690818),(359,138555109113913),(360,62126366629905),(361,6936818037214422122542),(362,100617260679303),(365,856720401243530424248489656346),(366,9335151511563413455051),(367,21475328056),(368,21475328048),(372,6937198172229634782358807857717270),(374,1139547610359152754),(380,108208048306892169431007289),(382,623976789872637226950875914266),(383,1117005963258945614),(384,6937153602761000625204830342168598),(385,1558296054712582170),(390,136903761952962),(391,7708172398804795323937215912566843),(395,463901001410535438),(397,9335038905077571535002),(401,950359589014364275),(402,7583760431),(403,932356187030143111),(404,131956832059439),(406,101716705247279),(407,321),(408,842273747646120104),(409,1035945575865450695),(410,8389107728),(411,463901001343385614),(413,1017933926738837618),(415,1080963973643952151),(418,7584170033),(419,1548344),(420,138553900974141),(422,9335174029561080242357),(423,8486484122404553154610),(424,7158160957199126675594),(426,2332724719933924086383570313297926),(430,1859630),(432,990912328974688403),(433,7343088965789655503642497999257626),(434,1139547611030061237),(436,116011027292207),(437,113263389532298),(438,119860459298954),(439,995413729243398294),(440,98967590625448),(441,1085486271882133698),(443,103372308143959300899389462),(444,139102919475354),(445,1139531660124676121),(446,569508639874070957905364803631),(447,6899902023371278147630),(448,9334894772294222168111),(449,891813340661211182),(453,7158165463545855164462),(454,1121528812863414441),(456,9187564044321865908271),(457,8486331036855090610223),(458,1504245711217672206),(459,14698520715),(460,1098981123281535023),(461,69520134534365949092315183),(463,8486470650642897723439),(465,50031738830877),(468,626456299680429646797528416303),(471,102814404665390),(472,842270997189050415),(473,1666451723256750181),(474,16980336835),(476,16376160370),(477,8486326530504804917295),(478,846779546229637167),(479,792727004248072238),(480,842273745968218226),(482,120410819158130),(483,120410953375858),(484,986391135013363758),(485,7158178967747667476526),(487,931005871429888218022766116918),(489,963886882650996851),(493,8120623152),(499,7583760401),(503,83016886444082),(506,972895730502393991),(508,3959816221),(509,1540279456911474710),(510,1558295504352788506),(511,48384350666774),(512,8389001245),(520,463919145969901590),(524,1080977167783157775),(530,30790016974870),(540,66528238829624),(543,7158178972145177116786),(544,139104933027954),(547,134704335839346),(571,428),(573,119852807692343),(581,32989308600346),(583,896319142465953906),(593,1139529467410391213),(594,136347495309359),(596,9298280537014675341427),(599,1017928977057505394),(600,420),(604,517972787932479526),(612,916145150349553544317935140914),(613,63779392733266),(614,9298276030116244635762),(615,842273746773524594),(616,113809789468807),(618,1139543212446818480),(619,139104328786034),(623,102816619323506),(624,1139534964968824946),(625,101167351881842),(626,124259646742642),(627,16106618927),(629,1548336),(631,124259109585010),(638,66499000716595771708375155),(640,32989308665882),(641,623997044287575753677247668339),(643,8117553798412569755763),(647,16107675695),(651,76472675608380615521681522),(663,4243215057748501389391),(664,846779544618819726),(665,1139547611097440370),(669,175925820301337),(676,9335169526510470668403),(677,6863013045421294633075),(679,9335174021861613166706),(680,1121520564580032626),(690,26391433527334),(691,9298280537015010918515),(693,972895730300936330),(696,9298276030114432434290),(698,1139547610090455154),(701,968376736503914610),(702,1441220607818981405),(706,1049465170840576134),(712,1099002566443196530),(715,842274297670320242),(727,74053569468954403721560179),(729,76473708756653131980701811),(741,1695790),(742,175935752904760),(747,846820508149126327687409426454),(753,15089887040847405711394),(758,3547451),(759,3758481425),(763,846820507706404471567714803734),(767,1139547609687883890),(768,127008090284167),(776,136351924568121),(778,1117024661197946937),(779,8338910223695174844530),(782,16912957501),(784,175925618925585),(785,8855473096552094556231),(786,3547439),(787,1017931725567844466),(789,103371643899028217363316815),(793,458800),(796,3547447),(799,1892398),(800,886401642377635721902182555727),(801,972895731307700371),(803,1035908187906162790),(806,517964540790104090),(807,355817359065563153),(809,3547457),(811,986406525961592946),(812,1080944184179867760),(816,80273610948714),(817,113254932652091),(819,32438747373585),(823,487322567697236210098364656279447784841295),(825,3514703),(828,1017933924591100018),(831,270242369075757094),(832,3514711),(833,7785363769252576936051),(835,569518312461471699435135221875),(838,3514715),(841,1884387),(842,8855486620552029077654),(844,1139547061341495411),(845,11437526324480443850790),(846,66196584758190690435940467),(847,76472638728416462399701107),(848,3449191),(849,6936818044912748806259),(852,15975704609030874193934),(854,76473745587107379573063794),(855,1139547610090717298),(858,1103481976277581939),(859,175925820325917),(860,846779546565034098),(864,9298280537012527595635),(866,136355885326525),(868,6899902032168378056819),(870,1441290435330244655),(872,7932942225992777425031),(873,100616455217266),(895,1441214006856900633),(898,12765664862997775466522),(910,131955221250102),(924,80273610948632),(962,819735405792378934),(970,927821796849270862),(974,981864992377716826),(1125,3481959),(1130,100615380738099),(1141,118209782169742),(1142,1396182408629731366),(1149,9150458859502760444038),(1152,963850593868234838),(1160,1134987379708313724),(1165,3481903),(1190,120409073827982),(1192,7932924192900087103622),(1193,102814740168794),(1197,139104597270716),(1204,9335174030109896622264),(1213,126456320278589),(1216,16912302141),(1222,102816686727315),(1230,3449203),(1265,1135009922515615898),(1267,139104597278781),(1277,3481963),(1282,3416427),(1295,16106528815),(1298,14765695187),(1303,124806851911818),(1315,16644513965),(1316,120410617782426),(1360,1035858154019414040),(1369,136905573990569),(1374,136903627784342),(1376,175930249510941),(1378,120409141239986),(1385,16644489273),(1393,113809789468811),(1406,16711909591),(1425,7302553858654636807934968194465862),(1438,842273746773524627),(1451,1135007165749575709),(1480,1139544862318362829),(1487,14315123789751940145186),(1507,1769565),(1516,14905419600110645796898),(1518,120410617757883),(1522,13651153627726985224245),(1525,13208413748962376736809),(1529,102816485294234),(1551,842273196279382070),(1555,103366643761299),(1556,94905289007702009469853725),(1566,138551150141612),(1576,8486470663288824971407),(1598,120409074057386),(1607,1121530462130905270),(1615,120410684416142),(1617,100615448510550),(1620,117659959222411),(1634,1139527816330961034),(1646,986403780940742794),(1647,968374534997622918),(1653,7158142929604531273862),(1655,1974499),(1659,1139544862250991788),(1663,16106774556),(1672,12765628834750780792858),(1691,990912328639299788),(1699,13208386729564038815782),(1701,13208337187767973437478),(1704,103916131229846),(1710,873798944500670602),(1712,136353267253361),(1721,100615649910926),(1725,103366643605651),(1757,103367622207080622914215958),(1767,968375087236694151),(1779,98967590600728),(1788,139104664527064),(1800,1819518574713471015),(1822,103916131229862),(1829,12214280208),(1840,136351656124432),(1844,981897973699403803),(1846,100616455241785),(1856,1022417731935420554),(1866,594245071879327059109264850984),(1868,113813011087375),(1871,108203104088588605979025455),(1880,138554572914812),(1885,981897974504611855),(1892,69521167673662056447795350),(1903,8523269561548874596490),(1905,1117005965338992655),(1917,1035947767908229147),(1918,7158178974346951868550),(1919,1080930438539321431),(1920,1035945570160394329),(1921,7584170063),(1940,102814740168732),(1941,1080966725309087856),(1946,1116995522328051832),(1955,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x232c02486411e05 0x1260298d61036e 0x1ca40fa897b0359 0x12604d8049015f) (w 0x4de41d82ff0bed 0xc641748f010bad 0x12209bc377026e 0x267402780b30766)) (q (w 0x18ca024c08f0962 0x152a027c1e11cda 0x3bfc208408f80fe 0x12e409d808f016a) (w 0x3ec05986231122 0x22240298845014e 0x14ba09fc0491136 0x219c01d80b31dfe))) (q (q (w 0x2114444889b027e 0x14c053804900fe 0x11ac01087f28093 0x2bf432486f508ba) (w 0x10b407d87d900b2 0xbe2053c049007e 0x1d8418c86b70492 0x14c01f804b0fbe)) (q (w 0xaec32981b71196 0x7d433181ac827f 0x720a7c0530e3e 0xe9c2ce8383029a) (w 0x1204199804500de 0xd4c18283970106 0x8fc04a85070d3e 0x9441a683b508d6)))) (q (q (q (w 0x8ea022c0530166 0x1c3c39984c10a56 0x7bc0fa84a70e4a 0x1440d6848503e6) (w 0x46418c80450c3a 0x2cc04d813f029e 0x1bd40db89fb1196 0x2bc02480a700b2)) (q (w 0x6b40fa8716808b 0x1f643b082b5012b 0x11c3ca40a7807e 0x82c0e1413f8f3a) (w 0x37e425c81d700da 0x4ec475830515fa 0x3a42d083130946 0x104c25486830152))) (q (q (w 0x643218abd0d2a 0xec06680130436 0x14c02c86f5085a 0xad405c401984a2) (w 0xe9c036c7230e1e 0x26c0a780590c92 0x1db416887228153 0x53c05480b5008e)) (q (w 0x29c00c80b30136 0x11402484770d02 0x2942d34019815e 0x23c05a83ff082e) (w 0x12e4253813b097a 0x232c31188910086 0x222401d81b70166 0x12400c87ed00fe))))) (q (q (q (q (w 0x63a00cc053007e 0x135c356403b88d6 0x195c0af80a28087 0xf1c0668ec918a2) (w 0x116029803f00c2 0x12601f825b0fb1 0x2441d384210e19 0x53c37286810292)) (q (w 0x186349805908ee 0x6402280b30242 0x4d444d4045815e 0x11ac07f4045808a) (w 0xfc11e87f30aea 0x37c399408f8b0e 0xd1438c87110e4a 0xec30e81ad03ea))) (q (q (w 0x3a52048c35d0b0e 0xcf40f6846508c6 0xc3410a872d0042 0x1d4c1c5853b072e) (w 0x227432986f502da 0xaec02c83f904d6 0x201c3bb815d0076 0x23c33c80911056)) (q (w 0x64022835d0442 0xfe4140877a8043 0x1b405b81f50c66 0x26c15d8653019a) (w 0x1402022c0490042 0x184100897b1df6 0x1a4c02280b30c2e 0x11601080190136)))) (q (q (q (w 0x14417081f5004d 0xaec2f686530c3a 0x11dc34680590dea 0x1460bb8146804f) (w 0x11427186d3044e 0x6404d8693004e 0x272022c0490042 0x9ec1fe8501031a)) (q (w 0x5b41ac80eb0746 0x219c44d889105c2 0x57443b8807108a 0xfc02282770eee) (w 0x11dc34682bb0ca6 0x11600c802100a6 0x14043f982010ae9 0x1d8415a8587047a))) (q (q (w 0x1a4c075803f0fb2 0xfc3ec87e30ec2 0x12602280210032 0x63c02186270215) (w 0x18634982ed09ae 0x9e0fa80270e31 0x201c433830f1121 0x18430e81ad004e)) (q (w 0x17b402480210032 0x1a3402c86f50576 0x66022805308ee 0x62434380390a95) (w 0x8602980cd018e 0xad438783a7029d 0x64013c08b0136 0x18fc00c84e704ee)))))) (q (q (q (q (q (w 0x287c20c817c8033 0x6201cc80700a6 0x6600c8039004e 0x14c3fc8d4b1005) (w 0xe626d8566804f 0x2c8a022c07b050d 0xe2024c485074a 0x14c240828708d6)) (q (w 0x6201cc42d0032 0x90c3a84061841a 0x1dd2036c8050eea 0x1da203dc72b0cce) (w 0xa4a047c71f0cce 0x1c3c15a86b711aa 0x1ec0c8808f057a 0x17b431280590c92))) (q (q (w 0x50a048c0530576 0x1c7a04dc0531dc6 0x122a04ec74502ca 0x14c0498e690cc6) (w 0x14c2a48d368127 0x64432740a38032 0x256c39f870d055e 0x13f405983e506f6)) (q (w 0x11ac051806d0252 0x18400c809d0a92 0x27602c864900a6 0x7dc0d68281057d) (w 0x276030809d0c3a 0xc6435880491129 0x3ec44685e30166 0x232c0f881ed04f2)))) (q (q (q (w 0x6dc1fc81f70c7e 0x21243d9887f0a4e 0xad43ab873100a6 0x202c00c80ef0ef6) (w 0x79c08a4049813a 0x27440587310092 0x14c02a81248093 0x1c64308862080ab)) (q (w 0x64415e870c813b 0xe8c38740a3827a 0xaec31282bd0e46 0x2940c8807a814b) (w 0x164324809d011e 0x126024806100a6 0x1d143a480470e9d 0x11dc3408076811f))) (q (q (w 0xc6406b808c80ef 0xc0439f88050a5e 0x14c38c87fd1006 0x1dd2046c4770d02) (w 0x79c38b40a584fa 0x1f643b082b5035a 0x8ba053c061007e 0xe342d28393048e)) (q (w 0x2242d740a98032 0x1dbc05287728113 0x27ec02c86490d6e 0x2d403b40a5836e) (w 0x14c0548267082e 0xe601c8048815f 0x2e4408381090111 0x10cc18683d30636))))) (q (q (q (q (w 0x6423584810862 0x105c06940898092 0x1c6405483190122 0x79c13587290e3e) (w 0x22430e81ad03ee 0x29c03980390166 0x18402484770d02 0x24c3fc403980a6)) (q (w 0x244046407380a6 0x2cc20b8077016a 0xe403980a70042 0x232044c06100a6) (w 0x224054826b014a 0x149c2d480730232 0x6dc46585870032 0xe405380210166))) (q (q (w 0x9a039c04900c2 0x15642d184bd0122 0x2d41328201069e 0x2bc20b813b00ee) (w 0x18740fb826b0152 0xe401080b300e6 0x14c03081b71196 0x6428c80a70092)) (q (w 0x154051806c8043 0x1924312809b013a 0x6410680590576 0xe60f381ac804f) (w 0x8fc67784e50d59 0x7fc02980050882 0x29c00c80270042 0x18401c8718800b)))) (q (q (q (w 0x33bc01d80398c3a 0x640138021014e 0x64439282308093 0x5b40f181e70bda) (w 0x7dc0d682bb00f6 0xec30e804900ab 0x29c030803f19de 0xee0108019004e)) (q (w 0x15401d80050071 0x18740108061007e 0x442002c03b000a 0xed441b88270322) (w 0x6c3fb82f305ea 0x18400280170022 0x11c05a837c8043 0xfc3ee8cdf0166))) (q (q (w 0x4400d84770d02 0x14c4088823002e 0x14010881900c2 0x20dc61487668073) (w 0x206401c86af104e 0xaec2f680610042 0x1fdc17a82f7004e 0x1600c8519000a)) (q (w 0xab41bf832319b9 0x1200cc00517e6 0xb3400240218432 0xe621f8004804f) (w 0x1201dc0f50009 0xa84002403f81e2 0x12614e8004808f 0x12029c0ed0009))))))) (q (q (q (q (q (q (w 0xaa40024055854a 0x1b6155800480c3 0x12039c2a70009 0x8940024077855a) (w 0x96012800480f7 0x12044c19f0009 0x88c002408d8452 0x24e0ce80048123)) (q (w 0x1204dc29f0009 0x12bc002409d92a6 0x29626780048147 0x12053c3690009) (w 0x307c00240a98a2e 0x2ce4a68004815f 0x1205cc54f0009 0x154400240c7984e))) (q (q (w 0x35e1c0800481a7 0x1206fcb3d0009 0xd400240e98662 0x3ae2c88004806b) (w 0x12076c5970009 0x3e400240ef8732 0x3d61cd800481e3 0x1207cc39f0009)) (q (w 0xebc00240fb8752 0x41e4c6800481ff 0x12088cf350009 0xb4c00241159e52) (w 0x4864f180048233 0x12092cf2b0009 0x1a8c00241298762 0x4f63688004826b)))) (q (q (q (w 0x12082c1050009 0xef4002402b8056 0x26604c80048287 0x120a3c6b90009) (w 0x35ec00240f781ee 0x53610f80048293 0x12080c1010009 0x2f74002414f86c2)) (q (w 0x5760bd800482b7 0x120afc3c90009 0x6140024167849a 0x5b6298800482d7) (w 0x120bbc3c10009 0x2b1400241798d92 0x5f626f800482f7 0x120c1c48f0009))) (q (q (w 0xa5400240418082 0x63611c8004830b 0x12017c02f0009 0x15ec002418f851e) (w 0x65663e80048323 0x120cbc2090009 0x5400241998796 0x4360868004802b)) (q (w 0x12073c0e70009 0xc002419b9dfa 0x1e00380048007 0x12007c00f0009) (w 0x2543f6400582d2 0x12422585fe812b 0xa140a8816682d3 0x676281816682a3))))) (q (q (q (q (w 0x1f7a0cfc6b519ed 0x68e3f487e31e8e 0x31e063819f00a9 0x67e41d81d510cd) (w 0x59a0d7c20100e5 0x940eb83710506 0xc0cc415182a2 0x76c64f4003804a)) (q (w 0x172c66e80190d3a 0x6600a810d0076 0x45404e80670f29 0x96029803f01c2) (w 0x2760648081021d 0x2ca086c13f0c8d 0x45604481511aba 0x6540b580ff0335))) (q (q (w 0xe2a08ac15f022a 0xf1422a4107820e 0xb7422b413f88ce 0x11ac10681518b76) (w 0x6c620087f282bf 0x1d843f982c905c1 0x68e0d187ea8367 0x1aba0dec32f0365)) (q (w 0x6ba0b4c57502d2 0x8cc67b41af855e 0x5a40af41bf80e6 0x7e20afc35d0882) (w 0x63c0df8169855e 0x6fe00c801501b6 0x6fc7588ac102c5 0xaec32985cb15a6)))) (q (q (q (w 0x3845e3864c837f 0x172c0cf80db037e 0x5400c81b71196 0x5063158140837f) (w 0x70e330866f0f29 0x6fc20b81410095 0x1b94465819f076e 0x11dc02c81b70d02)) (q (w 0x5400c85cb01b6 0x5a4054404b841a 0x1c32054c46b06f2 0xcfc05f8757013e) (w 0x36c19f83cf013f 0xd220a0c0590dca 0xfec17f81f70632 0x13341d68141015a))) (q (q (w 0x4fc23b86810152 0xec2e58ad30d26 0x83400a80db0096 0x2b61e787ec8153) (w 0x80403982af05bd 0x2b4c0a080ad04aa 0x16432986390dca 0x50610680150576)) (q (w 0x27c12a82010c2d 0x2b415d863901b6 0x5402c86e515a6 0x14c34980a90096) (w 0x6a2025c20d0282 0x46204fc2e102a6 0xfec20b8ab3191e 0x111c04080b3016a)))))) (q (q (q (q (q (w 0x36c66e8039075a 0x32a407f40a9802a 0x2a409040ad802a 0x12c00c80d302be) (w 0x11dc34080ad0d26 0x6bc1f740198b96 0x2d4047827302a6 0x6640d18081021e)) (q (w 0x1a0406d8179030e 0x640db89fb08ee 0x68a047c5cb002a 0x1cc0c382af013e) (w 0x27ec15d865300ee 0x1e4264409f836e 0x23c03f809f0402 0x172c00c84b1133a))) (q (q (w 0xfba03cc01501b6 0x2d5c04a407f8162 0x204087807f0ec2 0x2b430b82010072) (w 0x12c34980790086 0xe600a85cb0032 0x10c01c808d0241 0x6400a807901a6)) (q (w 0x1d1200cc04b0d26 0x6201cc12302a6 0xedc2654019841a 0x210441d8843090a) (w 0x1c8c23d83e680f3 0x106c0e0407f90ce 0xdd41ad8751083e 0x193438283630c56)))) (q (q (q (w 0x84403c807f076e 0x7c2ac834f022e 0x61c04d819919ee 0x6dc4fd868100a6) (w 0x38423b868d05b6 0xec258899d0766 0x5406d80190b96 0x7841df4079831e)) (q (w 0x54c1708de70e72 0x194c06382af004e 0xfc0c780790576 0x11dc34682db00a6) (w 0x642e5803b01c2 0x5fa03cc01501b6 0x1fe326870506b2 0x21b43b6847b1581))) (q (q (w 0x1a3401c807f011b 0x23e15d865308ee 0xb6c047820d00f1 0x11dc34680e101b6) (w 0x5400c803b0b96 0x1d444c0815280f3 0x3ac40338cfe812b 0x194c01c808d012a)) (q (w 0x1e410680430576 0xec02586930b96 0xe600a801901c2 0x1fac3b082fd0fbd) (w 0x83402180390fc6 0x38401d85cb00f2 0x1a4c02580150032 0xe60ac811a8033))))) (q (q (q (q (w 0xcf441c879706a9 0x98c01e830302e6 0xf623b868d08ba 0x10e01080490b65) (w 0x66408781d701bd 0x6404e80891aba 0x182025c0770093 0x77c0f081ad055e)) (q (w 0x66c07f807d04be 0x6404e80490096 0xe402383508093 0x64024803f00a6) (w 0x4440e18900808f 0x77a025c053007e 0x12c0648081009e 0x540db88cb0b96))) (q (q (w 0xb5447d404b8132 0xe4023804b00f6 0x64024803f00a6 0x4346514047841a) (w 0x7f2025c0b50192 0x9a40cd86330102 0x9ac23b86810096 0x172c08380030072)) (q (w 0x634024803f00a6 0x5402381150d26 0x94a001c63f0032 0x2f200ac20504da) (w 0xc5c19b816f0316 0x6dc48d81ce8033 0x2aa023c06f0073 0x156c5f585410422)))) (q (q (q (w 0x26745f283370032 0x51425c83430962 0x1260db88cb1d3e 0x25a000c0010971) (w 0x7241ed863302e2 0x1a8474f899d0046 0x54000818b0962 0x8e15d8639028a)) (q (w 0x95c108802901c5 0x2f6400c827511da 0x5401181d103d2 0x64c15d86390c4a) (w 0x1a8474f83430002 0x60a284b90962 0x21b44518dbb0eb1 0xa140ab8166802b))) (q (q (w 0x8e01a82668033 0xa613d82c305bd 0x860a180210b65 0xd9201ac56715f9) (w 0x289434f4027804e 0xb7a025c37908d6 0x9ac0e5826313ce 0x1a1c011840f07ea)) (q (w 0x21da011c041058e 0x13e2498495038e 0xe440b0812f0d81 0x66c094406782ce) (w 0x49a03cc00301e6 0x1540c3811d0292 0x66c001808b055e 0x86020802080fb)))))))) (q (q (q (q (q (q (q (w 0x2bc09286ff0e71 0x1ca040c053007e 0x33aa039c22d0a1e 0x34044c003010e) (w 0xc039801301ae 0x5b40c3804680e7 0x1f432c404780c2 0x8b409981a080fb)) (q (w 0x4a2045c12902f2 0x1cd2044c0030112 0x9cc3ac87530afa 0x47c036408d8d9a) (w 0x147c07c409581b2 0xc0668ae319be 0x266067802e812f 0x8ac32382070d0d))) (q (q (w 0x334343409b8a32 0x27e6a8806c813b 0xdba023c4eb008d 0x29c062814f1492) (w 0x29e00180f30116 0x13aa054c1a100c1 0xc00e809503ce 0x17e0f3805e812b)) (q (w 0x1d3c39b84850001 0x1a72000c74b0ea2 0x5e2055c0f701e2 0xa6c32340ad80b6) (w 0x2be3ca8785042e 0x43a056c0ad0115 0x4c0618087810e 0x1ce01380728163)))) (q (q (q (w 0x136c19680570901 0x10b403983730226 0x76412b40578006 0x14640d180a100e7) (w 0x18e4502806b143e 0x2b4c15d82a30ca6 0x18c05a81cd00ae 0x5e408781870126)) (q (w 0x2dc00180fb015a 0xd6216803480af 0xaec0de86530119 0x2f60018093943e) (w 0x31e0fb83350e65 0x10b405e85190089 0x17bc063404580ae 0x114063cad3017b))) (q (q (w 0x6ca022c0570006 0x3f202bca1f011a 0x392c0f381b3062e 0x33e15d8653017a) (w 0x11406880ad021d 0x31404340458006 0x4c04440878026 0x14642734045808a)) (q (w 0x734030809d055e 0x3344a8805d00b6 0x1612043c8eb010e 0x10b420980350966) (w 0xa042524035819a 0xd415d80bd0d52 0x334475806f010e 0xd1c0364035816e))))) (q (q (q (q (w 0x66c08e811b00ca 0x13541864087808a 0x59c4b484dd02ea 0xc00c82850652) (w 0x8628780208033 0x216c39081650e8d 0x17e02f81ac8113 0x18403b82af0402)) (q (w 0x4dc05a810f00b6 0x1a6428c804b0112 0x12c4340899d0042 0xc015801908ee) (w 0x43c0b5806c8097 0x7442b2806f030e 0xabc13581670276 0xaec27386330c4a))) (q (q (w 0x9ac05e405b943e 0x16c28c806700db 0xa0439840678006 0x2f420081e70e1a) (w 0xb3c02c86e504fe 0x22403bc0bd00df 0xd4043804b00ce 0x1140588003008a)) (q (w 0x39403540358006 0x24a022c51b143e 0x11401a80030a36 0x11601a8003014e) (w 0x1140688ae30129 0x287c0234045806a 0x11401a80030a36 0xc28d805a808b)))) (q (q (q (w 0x146c28785b2808f 0x41407d802b025e 0x11402380030082 0x54044402b806a) (w 0x1a0450f81630802 0x2b8c05a851b08ee 0x11c0158079012a 0xc01a8045012e)) (q (w 0xa240d0809e802b 0x9941dd8157148e 0x2446b980c301be 0x11402380150026) (w 0xa009c003006a 0x4c006800b0116 0x59c020806c802b 0x3240878031000e))) (q (q (w 0x291c61e80a88057 0x6246e782690516 0xcc006800b032e 0x36064810f0062) (w 0x146403082af00bd 0x35c01081a10402 0x1dc258899d0082 0xac00680ab0112)) (q (w 0x5406484d1021e 0x2e00180130016 0x992006c3a70c29 0x944884013833a) (w 0xf475d40158cc2 0x4ac01c85c10c02 0x4040c381bb061a 0x139c157814300aa)))))) (q (q (q (q (q (w 0x9c00f822d009e 0x14c0708a1f0102 0x16436382bb0ca6 0x86001800b0076) (w 0x198404d80af1201 0x104c1958372804b 0x1ca015c0cb085a 0x40508273017e)) (q (w 0x9401580db05b6 0x194c2d480210a32 0x11dc34682bb0c72 0x38401f803b00a6) (w 0x36a000c0030016 0x6f404780a100e2 0x2f402b8e4b03ce 0x38415d86530002))) (q (q (w 0x600580030076 0x46c00e80650bdd 0x10407480070043 0x2c029803f0032) (w 0x492003c0010006 0xfc3ca801d074e 0x3b7c009401980a6 0x1b40058053007e)) (q (w 0xc00580190192 0x14c01f80148027 0x214a00ac00b000e 0x218a00cc85503f6) (w 0x6403f886503f6 0x4ec10084bd0992 0x59c09e82650d82 0x2f4346899d04d6)))) (q (q (q (w 0x39c06484770962 0x5428c803b01c2 0x2c00080070026 0x117404240018006) (w 0xabc688804d0286 0x1cac38f87230e2e 0x1a3405d85ef03ee 0x14c0708ad308ee)) (q (w 0x2c00080030076 0xc08f8020800f 0x4e0058053007e 0x56020804304d1) (w 0x1cc4391803d06f5 0x26741d980e10e1a 0x66005803b0962 0xf40da855d10d5))) (q (q (w 0x16fc70883a50742 0xaf42ac81d10356 0x804264834f00ea 0xb8413582af04c2) (w 0xecc00c81e70bde 0x18944ce80230112 0x1a6415d84b10ca6 0x3c0aa80150a32)) (q (w 0x684009801f0192 0xfc07080070082 0x4001803b00a6 0x1bc04440078016) (w 0x31c05e826b027a 0x400380c70026 0x3982000c00b0006 0x287c0988633001a))))) (q (q (q (q (w 0x1e140d3801c800f 0x36029803f0e72 0x33141b683270429 0xc0a181350202) (w 0x8b4000803b007e 0x424287800b00a6 0x9c0058003001a 0x3e28d8000801b)) (q (w 0xaec017862500f9 0xfc072800f001a 0x4005803b00a6 0x3405d8002801b) (w 0x4e04c8012801b 0x2c01d800f001a 0x4c049400d8002 0x4005803b0006))) (q (q (w 0x6000851b001a 0x2e3a282730fbd 0x29407a81550271 0xb1c203812d0202) (w 0x13bc085848115fa 0x33bc0a680a30676 0x1ec001817d0a32 0xc340c0400d8002)) (q (w 0x422085331722 0xec1e38378801f 0x6546ae81768027 0x56000807b0076) (w 0x111c21280b50349 0x16fc0a1850b0402 0xc02684e10b82 0xcfc0e240198002)))) (q (q (q (w 0x11ac0a8401d864a 0xc04980010882 0x79c060401f8076 0x2c1398e4b0e9e) (w 0x7c28c800f017a 0x3c0d8401f8006 0x1d8438b81e70e3a 0x1200fc003003e)) (q (w 0x1740594005864a 0x10d4182836b1952 0x4c23581cd0902 0x2f4000803b027e) (w 0x4e001801f15a6 0x400180d50651 0x164324808c803f 0x7e38e8003003e))) (q (q (w 0x2f400580751c95 0x7c28c800f019e 0x4002400b8006 0x1c00140058006) (w 0xabc00c40078016 0x242f781f70e2e 0x2c56980130006 0x1c00085190d26)) (q (w 0x94c05f8aa0801f 0x1340a18201084a 0x6615d86390006 0x20c22e8237173d) (w 0x1fa41ac837b0052 0x1cf43f887610fc6 0x1e0c3f287df0fd6 0x192434682af0032))))))) (q (q (q (q (q (w 0x16423b863303ee 0x4c001800f01b6 0x2c003851915a6 0x2c5698003017a) (w 0x2e06e80ec800f 0x9940298e8100a1 0x6440668129014a 0x4003807b0006)) (q (w 0x2e25b800a801f 0x5ec03186c508ad 0x2e401d8015032a 0x3c34980eb031a) (w 0x4003807b0a32 0x15c42ce856a8027 0x46c740818301d6 0x4a4052826500a6))) (q (q (w 0x1ec0018191019a 0x18c0e640198002 0x1ec01d8015032a 0x2c0c640158002) (w 0xca40c282af002a 0x40038041001e 0x4ec71e400b8006 0xabc50f82d70cfe)) (q (w 0x6540bd81870372 0x3e001800100f6 0xc000850f028d 0x28bc74080a4802b) (w 0x63400a803f00a6 0x40058019001e 0xec090400b800e 0x4c677814d031a)))) (q (q (q (w 0x4003807b001a 0x7406d40078016 0x3628f80068017 0xec07984d101f5) (w 0x3bc01b814b0006 0x1a4c00184410d5e 0x232007c0010a36 0x3c02c86490a36)) (q (w 0x4e0068003000e 0x4c3f681e90379 0x146c001838702ba 0x1c006800f0002) (w 0xc002800a801f 0x574006800f15a6 0x146c0008007070e 0xe0088001800e))) (q (q (w 0x2002c2f50001 0x5c000400785e2 0x3600d80008017 0x2007c2f30001) (w 0x207400040118f1a 0x19641d3802c8027 0x4001800d1022 0x146441140158016)) (q (w 0xb0427840178106 0x121434d84c70092 0xaec31c85271a8e 0xa8c50284b10d42) (w 0xd641ca831d00d2 0x11dc339815b1032 0xcdc0c581451022 0x209c11585191046))))) (q (q (q (w 0x40098011002a 0x14001800d0016 0x2b4c21c4011801e 0xee42408559082e) (w 0x337c2c380110012 0x2c000815b00d2 0x3c002800d0006 0x2400b88148013)) (q (w 0x209c0ad881906b2 0x1400080151022 0xc0058217001e 0x2600a820d001a) (w 0x3a6418b4011870e 0x208c120802d03d6 0x2440a822b0a3e 0xc000800f000e))) (q (q (w 0x36005800d0022 0x99a009c51f0011 0x173413581670206 0x208c18b87dd02ba) (w 0x1a040e8813b0026 0xaec312865308ee 0xb40f5815b001a 0x2c004800f0482)) (q (w 0x1400180110002 0x3c00380091d32 0x42e580088003 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h111 h112 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4058,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1235,(R Z2195 u59 59),Z3488⟩,⟨⟨(R u79 Z343 79),Z4150,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1413 32),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3722⟩,⟨(R Z694 u16 16),(R u98 Z1731 98),Z2762,Z3881⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3015,Z3982⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1271,Z2233,Z3540⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1490,Z2594,Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,(R u127 (R u119 Z2850 119) 127),(R Z3907 u72 72)⟩,⟨(R Z1072 u117 117),(R u40 Z2015 40),(R (R Z3118 u123 123) u128 128),Z4004⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1311,(R Z2299 u61 61),Z3595⟩,⟨Z528,Z1510,Z2653,Z3813⟩,⟨Z926,(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),(R Z3926 u76 76)⟩,⟨(R u82 Z1120 82),Z2093,(R (R Z3227 u125 125) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1388 u95 95),Z2339,Z3642⟩,⟨Z618,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2694,Z3849⟩,⟨Z966,Z1874,Z2971,(R Z3944 u78 78)⟩,⟨Z1182,(R u98 Z2145 98),Z3327,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,Z2205,Z3495⟩,⟨⟨Z354,Z4154,Z354,Z354⟩,(R (R Z1446 u76 76) u96 96),Z2512,Z3737⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1737 98),Z2779,Z3885⟩,⟨Z1025,(R u40 Z1959 40),Z3085,Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1280,Z2252,Z3555⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u82 Z902 82),Z1780,(R u40 Z2871 40),(R Z3912 u72 72)⟩,⟨(R u18 Z1077 18),(R u40 Z2027 40),Z3177,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1325 82),Z2307,Z3614⟩,⟨(R u79 Z555 79),(R u32 Z1516 32),Z2657,Z3827⟩,⟨Z937,(R u98 Z1827 98),Z2947,(R Z3930 u76 76)⟩,⟨Z1132,Z2103,(R u63 Z3265 63),Z4026⟩⟩,⟨⟨⟨Z262,Z4130,Z262,Z262⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2357 112),Z3665⟩,⟨Z627,(R u34 (R u1 Z1663 1) 34),Z2699,Z3860⟩,⟨(R u18 Z972 18),Z1893,Z2981,(R Z3949 u78 78)⟩,⟨(R u32 Z1191 32),(R u98 Z2157 98),Z3335,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1251,(R Z2220 u123 123),Z3505⟩,⟨⟨(R Z374 u16 16),(R Z4158 u117 117),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1464,(R u34 (R u18 Z2551 18) 34),Z3753⟩,⟨Z830,(R u98 (R Z1745 u66 66) 98),(R Z2800 u117 117),(R Z3898 u72 72)⟩,⟨Z1038,Z1973,(R Z3093 u59 59),Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1290 18),(R u112 Z2261 112),Z3572⟩,⟨Z471,(R u32 Z1501 32),Z2623,Z3800⟩,⟨(R u82 Z909 82),Z1792,(R u119 Z2889 119),(R Z3916 u72 72)⟩,⟨(R u18 Z1089 18),Z2067,(R Z3200 u61 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1343,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨(R Z562 u76 76),(R (R Z1547 u78 78) u96 96),Z2671,Z3833⟩,⟨Z948,(R Z1850 u104 104),(R (R Z2960 u123 123) u125 125),(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2112,(R u63 (R u32 Z3271 32) 63),Z4030⟩⟩,⟨⟨⟨Z303,Z4142,Z303,Z303⟩,(R u32 Z1399 32),(R u112 Z2367 112),Z3684⟩,⟨(R u79 Z658 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R u18 Z985 18),Z1905,Z2992,(R Z3954 u78 78)⟩,⟨(R u32 Z1199 32),Z2175,Z3382,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1262,Z2226,Z3528⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,(R u127 (R u119 Z2837 119) 127),(R Z3902 u72 72)⟩,⟨Z1046,(R u119 Z2000 119),Z3111,Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1299 18),Z2278,Z3579⟩,⟨Z516,Z1506,(R u119 Z2639 119),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),Z1796,Z2920,(R Z3921 u76 76)⟩,⟨(R u82 Z1107 82),Z2077,Z3222,Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1367 u31 31) u59 59),(R Z2327 u125 125),Z3633⟩,⟨(R Z586 u16 16),(R u32 Z1617 32),Z2682,Z3840⟩,⟨Z960,Z1866,Z2965,(R Z3939 u76 76)⟩,⟨(R u119 Z1168 119),(R u34 Z2125 34),Z3319,Z4034⟩⟩,⟨⟨⟨Z319,Z4146,Z319,Z319⟩,(R u32 Z1406 32),(R u63 Z2396 63),Z3716⟩,⟨Z664,(R u34 Z1714 34),Z2753,Z3875⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),Z2998,(R Z3958 u78 78)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2188,Z3439,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4059,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1236,(R Z2196 u59 59),Z3489⟩,⟨⟨(R u79 Z344 79),Z4151,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1424,Z2488,Z3724⟩,⟨(R Z695 u16 16),(R u98 Z1732 98),Z2763,Z3882⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z3016,Z3983⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1273,Z2239,Z3542⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1494 u95 95),Z2598,Z3789⟩,⟨(R u18 Z891 18),Z1777,(R u127 (R u119 Z2852 119) 127),(R Z3908 u72 72)⟩,⟨(R Z1074 u117 117),(R u40 Z2017 40),(R (R Z3119 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4109 u117 117),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u82 Z1316 82),(R Z2300 u61 61),Z3596⟩,⟨(R u79 Z550 79),(R u32 Z1512 32),Z2654,Z3817⟩,⟨Z934,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),(R Z3927 u76 76)⟩,⟨Z1126,Z2094,(R Z3229 u128 128),Z4022⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1389 u95 95) u123 123),Z2348,Z3644⟩,⟨Z624,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2695,Z3854⟩,⟨Z967,Z1880,Z2972,(R Z3945 u78 78)⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1245,Z2211,Z3496⟩,⟨⟨(R u40 Z357 40),Z4155,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1447,(R Z2537 u117 117),Z3738⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1739 98),Z2793,Z3886⟩,⟨Z1027,(R u40 Z1962 40),Z3086,Z3989⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1282,(R u112 Z2254 112),Z3559⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u82 Z903 82),Z1781,Z2872,(R (R Z3913 u72 72) u117 117)⟩,⟨(R u18 Z1081 18),(R u40 Z2030 40),Z3194,Z4009⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1329 82),Z2309,Z3615⟩,⟨(R u79 Z556 79),Z1525,Z2664,Z3828⟩,⟨Z938,(R u98 Z1828 98),Z2948,(R Z3932 u76 76)⟩,⟨Z1141,Z2106,(R u63 Z3266 63),Z4027⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4131,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1394,(R u112 Z2358 112),Z3670⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),Z2707,Z3861⟩,⟨(R u18 Z974 18),(R Z1901 u117 117),Z2989,(R Z3950 u78 78)⟩,⟨Z1192,(R u98 Z2160 98),Z3337,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3510⟩,⟨⟨Z406,(R Z4159 u117 117),Z406,Z406⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R Z2801 u117 117),(R Z3899 u72 72)⟩,⟨Z1039,Z1976,(R Z3094 u59 59),Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1293 18),(R u112 Z2266 112),Z3574⟩,⟨Z472,(R u32 Z1502 32),(R u119 Z2626 119),Z3801⟩,⟨(R u82 Z910 82),Z1793,(R u119 Z2892 119),(R Z3917 u72 72)⟩,⟨(R u18 Z1094 18),Z2070,(R Z3201 u61 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3619⟩,⟨Z568,(R (R Z1549 u78 78) u96 96),Z2673,Z3835⟩,⟨Z949,Z1852,(R (R Z2961 u123 123) u125 125),(R Z3936 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2114,(R u63 (R u32 Z3273 32) 63),Z4031⟩⟩,⟨⟨⟨Z306,(R Z4143 u117 117),Z306,Z306⟩,(R u32 Z1400 32),(R u112 Z2369 112),Z3686⟩,⟨(R u79 Z659 79),(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨Z995,(R u40 (R u34 Z1906 34) 40),Z2994,(R Z3955 u78 78)⟩,⟨(R u32 Z1200 32),Z2181,Z3392,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1264,Z2227,Z3536⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1478,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,(R u127 (R u119 Z2840 119) 127),(R Z3904 u72 72)⟩,⟨Z1051,(R u119 Z2003 119),Z3112,Z3997⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,(R u18 Z1303 18),Z2281,Z3589⟩,⟨Z520,Z1507,(R Z2644 u123 123),Z3808⟩,⟨Z917,Z1798,Z2921,(R Z3922 u76 76)⟩,⟨(R u82 Z1109 82),Z2080,(R (R Z3224 u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R Z588 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2690,Z3841⟩,⟨Z961,Z1867,Z2966,(R Z3941 u78 78)⟩,⟨(R u119 Z1171 119),(R u34 Z2131 34),Z3323,Z4036⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4147,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u32 Z1407 32),(R u63 Z2399 63),Z3718⟩,⟨(R Z669 u78 78),(R u34 Z1715 34),Z2755,Z3876⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1917 34) 40),Z3003,(R Z3959 u78 78)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z2191 u59 59),Z3451,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1239,Z2198,Z3491⟩,⟨⟨(R u79 Z346 79),Z4152,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1429,Z2499,Z3733⟩,⟨(R Z697 u16 16),(R u98 Z1735 98),Z2767,Z3883⟩,⟨Z1021,(R Z1955 u104 104),Z3017,Z3984⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4093 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1274,Z2243,Z3543⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2610,Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R u119 (R Z2855 u117 117) 119),(R Z3910 u72 72)⟩,⟨(R Z1075 u117 117),(R u40 Z2018 40),(R (R Z3120 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4110,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R u82 Z1319 82),(R Z2301 u61 61),Z3602⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),Z2655,Z3823⟩,⟨Z935,(R u40 (R u34 Z1810 34) 40),(R (R Z2938 u59 59) u61 61),(R Z3928 u76 76)⟩,⟨Z1129,Z2096,(R u63 Z3235 63),Z4023⟩⟩,⟨⟨⟨Z249,(R Z4128 u117 117),Z249,Z249⟩,(R (R Z1390 u95 95) u123 123),Z2349,Z3651⟩,⟨Z625,(R u32 (R Z1632 u16 16) 32),Z2696,Z3858⟩,⟨Z970,Z1882,Z2977,(R Z3947 u78 78)⟩,⟨(R u32 Z1187 32),(R u98 Z2151 98),Z3331,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨⟨(R u40 Z363 40),Z4156,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1452,(R Z2539 u117 117),Z3739⟩,⟨(R u79 Z761 79),(R u98 Z1740 98),Z2794,(R (R Z3895 u72 72) u76 76)⟩,⟨Z1032,Z1969,Z3091,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1285,(R u112 Z2255 112),Z3560⟩,⟨Z460,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3795⟩,⟨(R u82 Z906 82),Z1789,(R u40 Z2873 40),(R Z3914 u72 72)⟩,⟨(R u18 Z1083 18),Z2064,(R Z3198 u61 61),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),Z2311,Z3616⟩,⟨(R u79 Z557 79),Z1533,Z2665,Z3829⟩,⟨Z940,(R u98 Z1839 98),Z2958,(R Z3933 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2109,(R u63 (R u32 Z3268 32) 63),Z4028⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4132,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u32 Z1395 32),Z2361,Z3682⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1668 1) 34),Z2710,Z3863⟩,⟨(R u18 Z981 18),(R Z1903 u117 117),Z2990,(R Z3951 u78 78)⟩,⟨(R u32 Z1196 32),Z2170,Z3339,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨⟨(R u1 Z420 1),(R Z4160 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,(R Z2802 u117 117),(R Z3900 u72 72)⟩,⟨Z1043,(R Z1984 u55 55),(R Z3095 u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1296 18),(R Z2273 u76 76),Z3575⟩,⟨Z512,(R u32 Z1503 32),(R u119 Z2632 119),Z3803⟩,⟨(R u82 Z912 82),Z1794,(R (R Z2911 u104 104) u128 128),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1100,Z2074,Z3220,Z4014⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4119 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z573,(R (R Z1550 u78 78) u96 96),Z2678,Z3837⟩,⟨Z951,Z1854,(R Z2962 u123 123),(R Z3937 u76 76)⟩,⟨(R u119 Z1162 119),Z2115,Z3317,Z4032⟩⟩,⟨⟨⟨Z310,(R Z4144 u117 117),Z310,Z310⟩,(R u32 Z1401 32),(R Z2380 u78 78),Z3688⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2995,(R (R Z3956 u78 78) u117 117)⟩,⟨(R u32 Z1202 32),Z2183,Z3410,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4089,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1265,Z2231,Z3538⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1479,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R u127 (R u119 Z2841 119) 127),(R Z3905 u72 72)⟩,⟨Z1057,(R (R Z2006 u104 104) u111 111),Z3113,Z3998⟩⟩,⟨⟨⟨Z146,Z4106,Z146,Z146⟩,(R u18 Z1306 18),Z2291,Z3591⟩,⟨Z521,Z1508,Z2647,Z3809⟩,⟨Z922,Z1799,Z2932,(R Z3923 u76 76)⟩,⟨(R u82 Z1113 82),Z2083,(R (R Z3225 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1370,Z2329,Z3639⟩,⟨(R Z590 u16 16),(R u32 (R Z1628 u31 31) 32),Z2691,Z3847⟩,⟨Z963,Z1868,Z2968,(R Z3942 u78 78)⟩,⟨(R u119 Z1174 119),(R u34 Z2134 34),Z3324,Z4037⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1411 32),(R (R Z2404 u15 15) u48 48),Z3719⟩,⟨Z678,(R u34 (R Z1729 u2 2) 34),Z2756,Z3879⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z3004,(R Z3960 u78 78)⟩,⟨(R (R Z1233 u72 72) u96 96),(R Z2193 u59 59),Z3452,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4061,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1241,Z2200,Z3493⟩,⟨⟨(R Z349 u72 72),(R Z4153 u117 117),(R Z349 u72 72),(R Z349 u72 72)⟩,(R (R Z1441 u76 76) u96 96),Z2511,Z3735⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1736 98),Z2768,Z3884⟩,⟨Z1023,Z1958,Z3071,Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4094 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1277,(R u112 Z2250 112),Z3553⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u82 Z901 82),Z1779,Z2859,(R Z3911 u72 72)⟩,⟨Z1076,(R u40 Z2021 40),(R (R Z3122 u123 123) u128 128),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,(R u82 Z1323 82),(R Z2302 u61 61),Z3613⟩,⟨Z554,(R u32 Z1514 32),Z2656,Z3826⟩,⟨Z936,(R u40 (R u34 Z1811 34) 40),Z2946,(R Z3929 u76 76)⟩,⟨Z1130,Z2102,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4024⟩⟩,⟨⟨⟨Z261,Z4129,Z261,Z261⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2356 112),Z3661⟩,⟨Z626,Z1659,Z2697,Z3859⟩,⟨(R u18 Z971 18),Z1887,Z2978,(R Z3948 u78 78)⟩,⟨(R u32 Z1190 32),(R u98 Z2154 98),Z3333,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1248,(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨⟨(R u40 Z366 40),Z4157,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1455,Z2541,Z3741⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1742 98),Z2799,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1037,Z1971,(R Z3092 u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1286,Z2257,Z3564⟩,⟨Z469,Z1500,(R u119 Z2621 119),Z3799⟩,⟨(R u82 Z907 82),Z1790,(R Z2881 u55 55),(R Z3915 u72 72)⟩,⟨(R u18 Z1087 18),Z2065,(R Z3199 u61 61),Z4011⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1341,Z2320,Z3617⟩,⟨Z558,Z1535,Z2670,Z3830⟩,⟨Z941,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R Z3934 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2111,(R u63 Z3269 63),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z300,Z4141,Z300,Z300⟩,Z1397,Z2363,Z3683⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1669 1) 34),Z2719,Z3864⟩,⟨(R u18 Z983 18),(R Z1904 u117 117),Z2991,(R Z3953 u78 78)⟩,⟨(R u32 Z1197 32),Z2171,Z3341,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4083,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1260,Z2223,Z3524⟩,⟨⟨(R u1 Z421 1),(R Z4161 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,(R Z2804 u117 117),(R Z3901 u72 72)⟩,⟨Z1044,Z1997,(R Z3096 u59 59),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),Z2276,Z3577⟩,⟨Z515,(R u32 Z1504 32),(R u119 Z2633 119),Z3805⟩,⟨(R u82 Z914 82),Z1795,Z2912,(R Z3920 u76 76)⟩,⟨(R u82 Z1103 82),Z2076,Z3221,Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z575,(R (R Z1552 u78 78) u96 96),Z2681,Z3839⟩,⟨Z952,Z1860,(R (R Z2964 u123 123) u125 125),(R Z3938 u76 76)⟩,⟨Z1167,(R u34 Z2122 34),Z3318,Z4033⟩⟩,⟨⟨⟨Z316,Z4145,Z316,Z316⟩,Z1404,(R u63 Z2394 63),Z3708⟩,⟨Z663,(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2997,(R Z3957 u78 78)⟩,⟨Z1212,Z2185,Z3434,Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4090,Z88,Z88⟩,Z1268,Z2232,Z3539⟩,⟨⟨Z429,Z4165,Z429,Z429⟩,Z1481,(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,(R u127 (R u119 Z2849 119) 127),(R Z3906 u72 72)⟩,⟨Z1063,(R u40 Z2014 40),Z3117,Z4003⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,(R u18 Z1308 18),(R Z2297 u61 61),Z3594⟩,⟨Z522,Z1509,Z2652,Z3810⟩,⟨Z924,(R u40 (R u34 Z1800 34) 40),(R (R Z2933 u59 59) u61 61),(R Z3924 u76 76)⟩,⟨(R u82 Z1115 82),Z2091,(R (R Z3226 u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1381,Z2336,Z3641⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2693,Z3848⟩,⟨Z964,Z1872,Z2969,(R Z3943 u78 78)⟩,⟨(R Z1176 u95 95),Z2140,Z3325,Z4038⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4149,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u32 Z1412 32),(R u112 (R u80 Z2474 80) 112),Z3721⟩,⟨(R Z692 u16 16),(R u98 Z1730 98),Z2757,Z3880⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3013,Z3981⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z2194 u59 59),Z3458,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
