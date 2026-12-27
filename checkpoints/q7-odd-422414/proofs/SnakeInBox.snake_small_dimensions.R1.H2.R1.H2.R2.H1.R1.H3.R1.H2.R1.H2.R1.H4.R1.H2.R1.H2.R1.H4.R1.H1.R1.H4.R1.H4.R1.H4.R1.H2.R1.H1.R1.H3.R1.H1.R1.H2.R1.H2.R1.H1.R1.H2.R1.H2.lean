import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107913306) (lf 155655) (lf 155655)) (lf 11142049619144025096206) (lf 16443449557) (lf 3309863)) (node (lf 10182981059645284720658) (lf 31339772796951) (lf 6241869909) (lf 3490139)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 128108608643271) (lf 133050571571216)) (node (lf 100067236446375) (lf 15772278987) (lf 7852679253) (lf 113261375242286))) (node (node (node (lf 1400973) (lf 128658296356966) (lf 1400973) (lf 1400973)) (lf 11215841098488869093392) (lf 118211661586583) (lf 3359031)) (node (lf 47830836371463) (lf 466999) (lf 1008927827197329612) (lf 3457383)) (node (lf 2214846493) (lf 1679561) (lf 1925227) (lf 16107372568)) (node (lf 11879653513) (lf 5302214727) (lf 7852499005) (lf 12214640694))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 5973385241) (lf 3522881)) (node (lf 119307280490633) (lf 32439015923739) (lf 6510321753) (lf 3408249)) (node (lf 88521223381137) (lf 127008023109831) (lf 1941613) (lf 16107405340)) (node (lf 129204361732267) (lf 1513262256455483408) (lf 3350935) (lf 133053390143546))) (node (node (lf 2214731791) (lf 4094107701) (lf 12765570287955625000986) (lf 3178833)) (node (lf 12550643867) (lf 4094124077) (lf 133056612303075) (lf 83572547584016)) (node (lf 1876149) (lf 1044953874296258696) (lf 64329148555347) (lf 16241279006)) (node (lf 7315234829) (lf 119861130461395) (lf 3375389) (lf 128656685744206)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3326251)) (node (lf 116560313417877) (lf 1396146674501730326) (lf 53332555767837) (lf 3375457)) (node (lf 8117414157133615890572) (lf 175925887434784) (lf 127558852821158) (lf 95667712540696)) (node (lf 3288670247) (lf 6241755211) (lf 134706483601589) (lf 11677769774))) (node (node (node (lf 1663119) (lf 133056611369066) (lf 1663119) (lf 1663119)) (lf 132503030849705) (lf 972895731106496662) (lf 3506487)) (node (lf 84023517546404981246148614) (lf 466997) (lf 1008927826794610844) (lf 3342697)) (node (lf 53328528793625) (lf 125358554317000) (lf 58830516477995) (lf 95667980976156)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 208914457788476) (lf 16107618358))) (node (node (lf 43432789811215) (lf 92487031319405306755432466) (lf 5973286937) (lf 3227973)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 12986944728738600517664) (lf 3219847)) (node (lf 123156108116112) (lf 1646665) (lf 13429720636300764741676) (lf 12214255646)) (node (lf 12550791339) (lf 63228026200147) (lf 3547567) (lf 15033172035))) (node (node (lf 792721505079378060) (lf 12416622771) (lf 121510733439131) (lf 3162451)) (node (lf 119859250954395) (lf 4094124061) (lf 893029) (lf 100065222246416)) (node (lf 56628003282983) (lf 58829979623499) (lf 1666395641519685682) (lf 13825064995)) (node (lf 15906218155) (lf 1744981) (lf 3440927) (lf 123159664394326)))) (node (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 47834326425623) (lf 3457327)) (node (lf 17044108140551) (lf 101167352135846) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 17044242358287) (lf 614467) (lf 7047274569) (lf 113259898847256)) (node (lf 3288670217) (lf 7315628109) (lf 7852466233) (lf 16107552814))) (node (node (lf 909820593553129612) (lf 1080961229026328744) (lf 53332287348821) (lf 3473723)) (node (lf 14362787991) (lf 101717107974297) (lf 6510338079) (lf 3309933)) (node (lf 18143888220177) (lf 56630687948871) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 58827026571307) (lf 13893157006) (lf 3162371) (lf 117660227125306))) (node (node (lf 43433863536647) (lf 133603213631667) (lf 123709622509721) (lf 3162439)) (node (lf 32437673631771) (lf 846779546229620890) (lf 1859683) (lf 3539325)) (node (lf 811043) (lf 729161) (lf 1080994218402152620) (lf 14362001438)) (node (lf 1417261) (lf 63228026183699) (lf 3244303) (lf 1966147))) (node (node (lf 1812111379) (lf 12685090997) (lf 120960977617050) (lf 3359063)) (node (lf 85837127663781805736280076) (lf 499741) (lf 1941733) (lf 117657408552976)) (node (lf 56628003266567) (lf 12175328519691929477186) (lf 134156727894226) (lf 1876003)) (node (lf 15906349229) (lf 7852466261) (lf 3178789) (lf 128657222615126)))) (node (node (node (node (lf 109962438246537) (lf 1966181) (lf 109962438246537) (lf 109962438246537)) (lf 3288719401) (lf 12617996332616565440534) (lf 3162419)) (node (lf 47832447000599) (lf 100617260679318) (lf 121510733455517) (lf 3309923)) (node (lf 10551960965571011592206) (lf 696393) (lf 132506789404841) (lf 10201374744)) (node (lf 12416524455) (lf 15906611405) (lf 206715971371064) (lf 113261912113206))) (node (node (lf 13758603405) (lf 63225610018867) (lf 5973401673) (lf 3375425)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 6376054863) (lf 3391859)) (node (lf 6509830173) (lf 98531217785703672605851654) (lf 129758144512170) (lf 10469810204)) (node (lf 10994736874783114616866) (lf 6510206993) (lf 3260675) (lf 15369453626))) (node (node (lf 13892722831) (lf 1482805) (lf 1008925627771322520) (lf 3293515)) (node (lf 50031738740763) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 1482921) (lf 15638012103) (lf 16175177905) (lf 1875998)) (node (lf 4094042157) (lf 120410953392339) (lf 3522841) (lf 123159127523406))) (node (node (lf 3422773267) (lf 16443220149) (lf 53332555817045) (lf 3539287)) (node (lf 121508719763613) (lf 103916332548252) (lf 1612345848116297798) (lf 15369109520)) (node (lf 100617059377319) (lf 14698520779) (lf 2007157) (lf 16241279011)) (node (lf 26941189349415) (lf 14832804051) (lf 3309861) (lf 14630559834))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133055537627226) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1360113478899417126) (lf 16443482325) (lf 3162411)) (node (lf 99516339658901) (lf 31339772698647) (lf 6241869901) (lf 3539291)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 128108608413863) (lf 85772107743256)) (node (lf 126455515512999) (lf 15772377291) (lf 7852679221) (lf 117659421818926))) (node (node (node (lf 1663117) (lf 16108011622) (lf 1663117) (lf 1663117)) (lf 97318524526737) (lf 118761685926086) (lf 3408183)) (node (lf 47832447049751) (lf 3825655849) (lf 1008927827197329564) (lf 3539303)) (node (lf 53328528793629) (lf 1745097) (lf 59930565173323) (lf 133051108442136)) (node (lf 15637815465) (lf 5302214671) (lf 208914994790492) (lf 15369420854))) (node (node (lf 1171471) (lf 63225878437907) (lf 6510288969) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 53332555800609) (lf 3424633)) (node (lf 123705863938201) (lf 117661570236615) (lf 7315742797) (lf 133051376877596)) (node (lf 12550774955) (lf 1728595) (lf 3449251) (lf 13825065027))) (node (node (lf 6493974569610265067656) (lf 7852204085) (lf 12765570287955624935450) (lf 3211601)) (node (lf 14698127515) (lf 4094124061) (lf 1876069) (lf 85771570872336)) (node (lf 125356406571176) (lf 1663051) (lf 64329148424243) (lf 11677319203)) (node (lf 11879686315) (lf 133055269994707) (lf 3490077) (lf 16107814990)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 1761367) (lf 3359023)) (node (lf 1237015) (lf 1396146124410372118) (lf 6510321741) (lf 3408225)) (node (lf 18144022454295) (lf 175925887369248) (lf 127558852591782) (lf 100065759117336)) (node (lf 3825541159) (lf 761933) (lf 134705476960436) (lf 15369355310))) (node (node (node (lf 1400987) (lf 16242311282) (lf 1400987) (lf 1400987)) (lf 132503030849681) (lf 118761685827734) (lf 3522871)) (node (lf 118209782161559) (lf 3825541145) (lf 6510338139) (lf 3391851)) (node (lf 2214846481) (lf 1630279) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 3129438) (lf 133053121708086))) (node (node (lf 43433863553039) (lf 102816619602099) (lf 123709622509781) (lf 3260741)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 15101305049) (lf 3375485)) (node (lf 319523) (lf 598087) (lf 132507057873101) (lf 12482723870)) (node (lf 129205167055019) (lf 63228026216531) (lf 3383707) (lf 1876035))) (node (node (lf 792721505079378056) (lf 12685058227) (lf 121510733373595) (lf 3277139)) (node (lf 1286173) (lf 4094074909) (lf 958565) (lf 102264245534736)) (node (lf 56628540153895) (lf 58829979639883) (lf 1666395090623021106) (lf 14362001443)) (node (lf 12685025453) (lf 5973385299) (lf 3473695) (lf 14362124374)))) (node (node (node (node (lf 92919001391241) (lf 15436914790) (lf 92919001391241) (lf 92919001391241)) (lf 96218677297294) (lf 12617996333166656897094) (lf 3522863)) (node (lf 30238650343447) (lf 101167352135830) (lf 123709890978005) (lf 3539297)) (node (lf 10551960966121102983190) (lf 680003) (lf 7047274537) (lf 117657945423896)) (node (lf 7046832169) (lf 7315496973) (lf 7047159865) (lf 133052584837166))) (node (node (lf 1207006484530069517) (lf 1080961228892078224) (lf 5973401685) (lf 3506491)) (node (lf 1253401) (lf 101717107875993) (lf 6376087639) (lf 3285391)) (node (lf 2214830105) (lf 47834057990151) (lf 130307900334283) (lf 117658213859356)) (node (lf 58827831877675) (lf 113813011087502) (lf 3187075) (lf 119859250413626))) (node (node (lf 43433863667727) (lf 102266796671155) (lf 119311441666201) (lf 3211591)) (node (lf 50029859676187) (lf 103366643826858) (lf 63229100089443) (lf 3359103)) (node (lf 434217) (lf 860233) (lf 1067481769849749676) (lf 14630469662)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 3277077) (lf 16241279043))) (node (node (lf 1812127763) (lf 12416622741) (lf 120960977551514) (lf 3408215)) (node (lf 85837127663781805736230924) (lf 103916399665309) (lf 2007269) (lf 119856431841296)) (node (lf 56628540137479) (lf 129206509478091) (lf 134156727894194) (lf 15435874339)) (node (lf 15906218125) (lf 7852499029) (lf 3195173) (lf 16107880534)))) (node (node (node (node (lf 109962438312073) (lf 1966309) (lf 109962438312073) (lf 109962438312073)) (lf 3288719377) (lf 119311441748167) (lf 3277107)) (node (lf 30238650327059) (lf 1515577) (lf 121510733389981) (lf 3342691)) (node (lf 1318945) (lf 696397) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 11342766217) (lf 14832738445) (lf 206715166064696) (lf 117659958689846))) (node (node (lf 13758734477) (lf 63225878454323) (lf 5973401625) (lf 3408193)) (node (lf 84122774184073) (lf 33539064487979) (lf 6376054815) (lf 3424627)) (node (lf 2214797329) (lf 118211393167559) (lf 1062978719843958954) (lf 15369207836)) (node (lf 10994736881380184383522) (lf 6510190609) (lf 3285391) (lf 126456320278586))) (node (node (lf 113811198713999) (lf 3825639475) (lf 1794139) (lf 3342667)) (node (lf 50031738707987) (lf 102816283967642) (lf 133606435250403) (lf 3473791)) (node (lf 1876137) (lf 13490512009) (lf 16175145137) (lf 15435874334)) (node (lf 3288702989) (lf 133605092925651) (lf 3244315) (lf 13825253454))) (node (node (lf 5570256915) (lf 16443154581) (lf 53332555817037) (lf 3359067)) (node (lf 121508719730837) (lf 103916332482716) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 127005338443943) (lf 15772262603) (lf 958579) (lf 100067235512366)) (node (lf 26941189349391) (lf 16443416787) (lf 3326245) (lf 15369715802))))) (node (node (node (node (node (lf 1006706695) (lf 15033213024) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 14832803989) (lf 3244331)) (node (lf 117108525703317) (lf 1396146674501828646) (lf 6241869853) (lf 3244381)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 127008828350631) (lf 10200793112)) (node (lf 126456052383911) (lf 1679437) (lf 958549) (lf 119858445107246))) (node (node (node (lf 1269903) (lf 133056342933606) (lf 1269903) (lf 1269903)) (lf 132503030849709) (lf 972895731106496662) (lf 3424567)) (node (lf 47832446984199) (lf 3825655833) (lf 1008927827197264028) (lf 3211625)) (node (lf 18144022437905) (lf 1745101) (lf 59930565173291) (lf 10469228572)) (node (lf 12416524425) (lf 5302181903) (lf 208914994790460) (lf 126456051843126))) (node (node (lf 17043571204103) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3178821)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 6510321697) (lf 3449251)) (node (lf 123705863938193) (lf 126457663258823) (lf 7315742765) (lf 286750)) (node (lf 129205167038635) (lf 50033618231379) (lf 3482023) (lf 14362001475))) (node (node (lf 720655664502898824) (lf 4094074901) (lf 12765570287405265141786) (lf 3260753)) (node (lf 120409073885339) (lf 499771) (lf 827491) (lf 9663922192)) (node (lf 1368103) (lf 50033081294923) (lf 1666395641519816786) (lf 12214255651)) (node (lf 12684992683) (lf 133055538430163) (lf 3359007) (lf 133054732320846)))) (node (node (node (node (lf 2617434119) (lf 16107962464) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 48934106587207) (lf 3408175)) (node (lf 17044108140563) (lf 101717107957911) (lf 53332555702301) (lf 3440993)) (node (lf 18144022454287) (lf 175925618933792) (lf 127008761233574) (lf 102264782405656)) (node (lf 7046766631) (lf 893005) (lf 7852597337) (lf 126455514972206))) (node (node (lf 1663131) (lf 132503030833297) (lf 118211594469526) (lf 3359035)) (node (lf 12215058583) (lf 466985) (lf 6510338135) (lf 3457387)) (node (lf 53328528793617) (lf 47834058006599) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 1400875) (lf 13893189830) (lf 1974497) (lf 12482797626))) (node (node (lf 25840603750407) (lf 133602945179827) (lf 119311441764505) (lf 3293509)) (node (lf 1269787) (lf 103916399583387) (lf 15101304993) (lf 3391869)) (node (lf 352291) (lf 5973286983) (lf 132507057873069) (lf 548894)) (node (lf 15772016811) (lf 50033618214931) (lf 3178765) (lf 15435874371))) (node (node (lf 792721505079361672) (lf 12148170901) (lf 120960977617098) (lf 3293523)) (node (lf 33537319477275) (lf 499765) (lf 1876195) (lf 9664225296)) (node (lf 30239724199943) (lf 12175256455500821782594) (lf 134706483585203) (lf 14630469667)) (node (lf 15906250925) (lf 6241820755) (lf 3490079) (lf 15369683030)))) (node (node (node (node (lf 110511187435657) (lf 15704342629) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 12617996333166656897046) (lf 3211569)) (node (lf 47830836387863) (lf 828762948696850582) (lf 123709890977997) (lf 3162467)) (node (lf 10551960966121102983182) (lf 811075) (lf 13282128667113555558440) (lf 119856968712216)) (node (lf 7046897705) (lf 14832738507) (lf 206715971502168) (lf 102266795671606))) (node (node (lf 10537279629) (lf 1466419) (lf 53332287348809) (lf 3522875)) (node (lf 31338296188951) (lf 101717040857256) (lf 6376087631) (lf 3482023)) (node (lf 2214830097) (lf 56630151012359) (lf 130307900137643) (lf 119857237147676)) (node (lf 58827831894059) (lf 6510207053) (lf 3195139) (lf 123157785346106))) (node (node (lf 9961593105863934074886) (lf 133053122248883) (lf 123709622493337) (lf 3342663)) (node (lf 32437673615379) (lf 103366643826842) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 1080994217999302828) (lf 15033171998)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 3211543) (lf 117661569302606))) (node (node (lf 3422740499) (lf 16443187381) (lf 120410617757850) (lf 3424599)) (node (lf 121506840682651) (lf 103916399599773) (lf 1892455) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 13893214411) (lf 134156727763122) (lf 15704342563)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 3227941) (lf 133055269191766)))) (node (node (node (node (lf 1171597) (lf 16241279077) (lf 1171597) (lf 1171597)) (lf 3288702993) (lf 119311441748119) (lf 3309875)) (node (lf 47830836371475) (lf 3825655861) (lf 123709890928797) (lf 3408231)) (node (lf 18144022470681) (lf 827477) (lf 1049465172316979368) (lf 126454038577176)) (node (lf 15637749927) (lf 1062970472097464460) (lf 7852630109) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 6510288981) (lf 3440961)) (node (lf 101715094462601) (lf 33539064487963) (lf 6375989279) (lf 3252619)) (node (lf 6509830169) (lf 127007486189767) (lf 129758144315562) (lf 126454307012636)) (node (lf 102816082665643) (lf 6510157841) (lf 3293443) (lf 128655343566906))) (node (node (lf 13892968591) (lf 4094074931) (lf 51133398278219) (lf 3457359)) (node (lf 10404224882845128286226) (lf 1548349) (lf 128658297356515) (lf 3506559)) (node (lf 1482925) (lf 15638143177) (lf 132506990739632) (lf 15704342558)) (node (lf 7315267629) (lf 133605361361107) (lf 3293467) (lf 15369617486))) (node (node (lf 5570453523) (lf 9002857885867424759956) (lf 6510321755) (lf 3391835)) (node (lf 121508719730829) (lf 103915929829532) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 127005875314855) (lf 129207314800843) (lf 7852679253) (lf 102266258800686)) (node (lf 26941189316623) (lf 14295916693) (lf 3162407) (lf 126458467762266))))) (node (node (node (node (node (lf 1543626759) (lf 15369764960) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 16443416725) (lf 3309867)) (node (lf 116560313385109) (lf 1396146674501828630) (lf 6510321749) (lf 3318163)) (node (lf 8117414155484147122316) (lf 175925887434800) (lf 127558852821190) (lf 10200834072)) (node (lf 1384489) (lf 630859) (lf 958517) (lf 123156980039726))) (node (node (node (lf 1400975) (lf 16108044394) (lf 1400975) (lf 1400975)) (lf 97318524493969) (lf 118761685926038) (lf 3473719)) (node (lf 84022336846697872777953286) (lf 3825639449) (lf 995415378645057692) (lf 3309929)) (node (lf 2214846489) (lf 1876181) (lf 59930564976683) (lf 10469269532)) (node (lf 15637881001) (lf 43435743043599) (lf 208914994659388) (lf 128655075131446))) (node (node (lf 25840603766799) (lf 92487031301390908245950482) (lf 6510288921) (lf 3195205)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 6510288929) (lf 3187075)) (node (lf 123705863905425) (lf 126458200129735) (lf 7315497005) (lf 11677319198)) (node (lf 15772000427) (lf 63227757764691) (lf 3514795) (lf 14630469699))) (node (node (lf 792713258540826760) (lf 7852236853) (lf 121510733439179) (lf 3342673)) (node (lf 14698373275) (lf 4094124077) (lf 860261) (lf 9663963152)) (node (lf 30239724216359) (lf 58829174317131) (lf 1666395641519816754) (lf 12482723875)) (node (lf 11611234445) (lf 133055538446547) (lf 3408159) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 133055940280416) (lf 4764917767) (lf 4764917767)) (lf 96768768688270) (lf 48934106587159) (lf 3440943)) (node (lf 30238247673875) (lf 100617327796375) (lf 6510321693) (lf 3490145)) (node (lf 18144022421519) (lf 581699) (lf 1908841) (lf 10201096216)) (node (lf 3825606697) (lf 630797) (lf 7852597305) (lf 128654538260526))) (node (node (lf 1663147) (lf 132503030800529) (lf 1777753) (lf 3391803)) (node (lf 14362542231) (lf 466969) (lf 6510338127) (lf 3244397)) (node (lf 6509830175) (lf 56630687899719) (lf 1630362445917274154) (lf 10469531676)) (node (lf 32438747504683) (lf 13893189774) (lf 1966304) (lf 113262180548666))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 123709622509769) (lf 3342661)) (node (lf 17044376608787) (lf 102816351084699) (lf 123709823844512) (lf 3416479)) (node (lf 417827) (lf 7047028807) (lf 132507057627309) (lf 13825064990)) (node (lf 15772115115) (lf 63227757748243) (lf 3162383) (lf 15704342595))) (node (node (lf 1543675923) (lf 16443154611) (lf 990912328639266970) (lf 3342675)) (node (lf 85837127663781805736280084) (lf 499757) (lf 1908965) (lf 113259361976336)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 133605898215603) (lf 15033172003)) (node (lf 12684992653) (lf 6241853525) (lf 3522847) (lf 126458199326806)))) (node (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 3288719405) (lf 12617996333166656798742) (lf 3244337)) (node (lf 30238247673863) (lf 101167352037526) (lf 123709890977949) (lf 3228003)) (node (lf 10551960966121102950414) (lf 630857) (lf 132506789404873) (lf 123155503644696)) (node (lf 11879653543) (lf 15906480331) (lf 206715971502136) (lf 12214362166))) (node (node (lf 13758505101) (lf 32439284441139) (lf 6510288983) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 101716906541208) (lf 6376087583) (lf 3359091)) (node (lf 53328528777233) (lf 56630687883271) (lf 129758144512202) (lf 123155772080156)) (node (lf 10994520702001000833058) (lf 6510207049) (lf 3227907) (lf 12483076154))) (node (node (lf 11745239183) (lf 133053390684339) (lf 123709622395033) (lf 3162443)) (node (lf 50029859659795) (lf 103366643761306) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 1417385) (lf 14564270279) (lf 16175177961) (lf 827422)) (node (lf 7315234859) (lf 102158438020455122562727954) (lf 3490073) (lf 119860592590926))) (node (node (lf 5570224147) (lf 12685058197) (lf 1810525) (lf 3490135)) (node (lf 121508719730843) (lf 103916332548268) (lf 57731273482279) (lf 9664503824)) (node (lf 88859811120682653817520134) (lf 129207314784459) (lf 133605831098546) (lf 1966115)) (node (lf 1433647) (lf 14564368595) (lf 3260709) (lf 123159932829786)))) (node (node (node (node (lf 1269901) (lf 16242221170) (lf 1269901) (lf 1269901)) (lf 3288670225) (lf 119311441649815) (lf 3326259)) (node (lf 30238650327047) (lf 3825655833) (lf 123709890863261) (lf 3424615)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 1080992018976014504) (lf 128653061865496)) (node (lf 12416589993) (lf 1695823) (lf 7852630077) (lf 123157516910646))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 53332287332377) (lf 3506497)) (node (lf 119307280507017) (lf 33539064422427) (lf 1843297) (lf 3375481)) (node (lf 6509830161) (lf 127008023060679) (lf 129207784521898) (lf 128653330300956)) (node (lf 11745468587) (lf 1513252360850833424) (lf 3326211) (lf 16107651130))) (node (node (lf 1187857) (lf 7852171315) (lf 12765570287955625001034) (lf 3490127)) (node (lf 10404369013426366930962) (lf 4094124085) (lf 133056343867619) (lf 3539327)) (node (lf 1876141) (lf 14564270217) (lf 1990771) (lf 1966110)) (node (lf 7315365933) (lf 133605361377491) (lf 3326235) (lf 126457662455886))) (node (node (lf 46732801187861) (lf 1499191) (lf 53332555816989) (lf 3440987)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 1612345298024710182) (lf 16107307024)) (node (lf 127005875364007) (lf 14698537163) (lf 7852679221) (lf 11677491246)) (node (lf 25841409253391) (lf 14832836821) (lf 3211559) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a416c3df0845 0x17922b6c2930ada 0x20be31c85e58daa 0xeba307c6c50c1d) (w 0x20ce29e8831804e 0x111c38e483586e6 0x20e636a8638906f 0x1c8241dc82f0615)) (q (w 0x44a41ec80d088e 0x16c1d7483f81b2 0x19062e486409083 0x210e34f86c50bd1) (w 0x18fa41bc8371011 0x21162f6830d0b8e 0x1b0a423c0cd05a9 0x212e31e88498d8a))) (q (q (w 0x141a426c0d90f69 0x114c194484f89b6 0x214e36a860a90a3 0x1b0e36186c50d19) (w 0x16aa42ac5e50d11 0x21662e388578dba 0x217608b885b8bda 0x217e2e586d30b55)) (q (w 0x1b5434448618d7e 0x1a2436a86d290c7 0x1b5431648658b56 0x193434385f88c5b) (w 0x1662433c31f02aa 0x1714350486190c2 0x182a434c4ff0d43 0xdf4236460b9072)))) (q (q (q (w 0x21b619583ac90d7 0xeb2437c29b0525 0x67428f48718682 0x21d61ef846c90e7) (w 0xca243bc0290761 0x21dc1d6487986ea 0xca243dc34110ef 0x941d7487d873a)) (q (w 0xdfc440c47310ff 0x22161c088329107 0x17ba443c373075d 0x72c10945ef8b92) (w 0x222e0b782029113 0x17aa446c25105a5 0x1cd2447c6110d6a 0xa4a448c30905c6))) (q (q (w 0x36408a48938116 0x142c0d38290912b 0x12c43a9489782fa 0x12dc3aa48998956) (w 0x81244cc8990fee 0x22763a5889b836a 0x4ac37a489f8e8e 0x1b1c30c48a1825e)) (q (w 0x55412385f10c33 0x229615082849147 0x229e1ac85030a39 0x162a454c2e5060d) (w 0xa429e48ab84ea 0x704112854d041e 0x211e16e8846915b 0x18e2457c26904a5))))) (q (q (q (q (w 0xc2416188b18c5a 0x1922459c12f05ca 0x124418f86850d7a 0x19260bf85088923) (w 0x1a16185882f022d 0x22d636686cf0d15 0x1a3a2e5c5cb0d95 0x22de31f868f8d22)) (q (w 0x197a32ec6b50cb9 0x170c312465f8d22 0x1b34367863a8b87 0x19ea45dc30b1173) (w 0x22f6344867b8daa 0x18ba45fc5c70c65 0x230e2f388c18d9e 0x1eca45fc8bf0d01))) (q (q (w 0x16aa462c0e101c6 0x113442848c78db2 0x17162e2861090a3 0x23263a784bb0fa9) (w 0x232425e84b90ea1 0x232e36a86209193 0x18e2466c84b0b31 0x234614488cf9196)) (q (w 0x18a2469c2350589 0x17b414486298b8e 0x235e362867491ab 0x1b5433848d98bd2) (w 0x184435a86da91b7 0x237610386118b56 0x1e6a309c5c90c25 0x5fc14c48df8542)))) (q (q (q (w 0x1e7c21b879a91c3 0x239636786cc91c7 0x1e7a2e3c5c70bd9 0x16ec30d48e78542) (w 0x58a2ddc5f70492 0x191418f45f78fda 0x5542e085fa8fdb 0x17ee02e82128b83)) (q (w 0x11ca474c0250425 0x12b43aa48eb86fe 0x13cc2b948ed8976 0xb4a478c4ed11df) (w 0x23d616a88f38056 0x14f247bc8b70615 0x136c29c48f98396 0x23f6367867c91f7))) (q (q (w 0x136c2bb48ff8ce6 0x240e1a083b09203 0xec2482c65d0bd5 0x183c312490780ba) (w 0x101407d80888c1f 0x5fc109462584ee 0xd1c485c02f1213 0x243602e83b1075e)) (q (w 0x1b4a487c3cb0ff9 0x20e62d5830b1072 0xbc4394491185e2 0x211642281169227) (w 0x23b43f484b10ea1 0x2024258875a91db 0x245e269875c922b 0x134c40549198ec2)))))) (q (q (q (q (q (w 0x2464258880f1237 0x247e1368088923b 0x24863ac84b1100d 0x248e27684f30ae1) (w 0x249602e81c9041d 0x249e103888f022d 0x1b72494c54f0ab9 0x10dc3c146dd8d22)) (q (w 0x1cdc24287f69257 0x7940f8853c925b 0xba40da82c6925f 0x24ce10d830c9263) (w 0x18a35dc6c50d75 0x1ada49ac021004e 0x24e631c89378daa 0x24ee2d388b90611))) (q (q (w 0x24f635c86cf0c45 0x166a2e5c5cb0d6d 0x13c42a946b78d7e 0x9a413882d4927f) (w 0x250e31c83089283 0x251618488b10589 0x16c2307c60f0411 0xc2f889478d8e)) (q (w 0x252e0d8894982aa 0x1ae24a6c50f0b2d 0x6d4104494f8d9e 0x1ae4367869c92a3) (w 0xd7e1af80188d73 0x182e102860b0615 0x16c62d985b10005 0x15a22d9c37f075d)))) (q (q (q (w 0x1b3c30649538af6 0x25561fc84a88c1b 0x10924abc2a10ef5 0x172431a44258656) (w 0x18d60b784fe8b93 0x1b2a26fc4ed09bd 0xb6c3da49598c5a 0x2576016853e92b7)) (q (w 0xdf41d7495f8056 0x9c014853e92c3 0x12bc258874e92c7 0x1f6425e875492cb) (w 0x22641be896592ca 0x25a60e5820e92cf 0x25ae3cf84b10e91 0xeb24b6c23f0ad5))) (q (q (w 0x12c43a3496f8676 0x12c43ae49718f0e 0x1ad435649739016 0x83a318c6310d5b) (w 0x83a35ac1e503d6 0x8fc1624975832e 0x14bc31882c692ef 0x25e636786aa8c63)) (q (w 0x1aaa4bdc5c90585 0x1b1c334460d8c1a 0x195a355c6450cd3 0xdf423a46578d8e) (w 0x25fe10d86fe92fb 0xcec21549818f22 0x11d24c2c44f1307 0x1b1434f498787be))))) (q (q (q (q (w 0x60c0cc82929313 0x26361a083b29317 0xca24c7c4950651 0xd5c213499187fe) (w 0x8ce0ae82329327 0x2656225844f0651 0xada4cbc2350531 0xfe4194499982ae)) (q (w 0x2676249898e9337 0xa624cfc6cf0ce5 0x251c32249a19316 0x25224a3c31f0006) (w 0x162a11ec237047a 0x13442b949a384f2 0x269e1288298934b 0x1e0a4d4c25105b5))) (q (q (w 0x1e124d5c7810972 0x13724d6c7830966 0x12bc3c344dd89da 0xd5c1a144af8f02) (w 0x23de47b84c8935f 0x128e25183250949 0x15c2252c3df084d 0xf7423889b18806)) (q (w 0x264e4c9842c9367 0x219a2ddc5bb02a9 0xab41fa839303c2 0x3c42d385a90552) (w 0x1784365830901de 0xe5423841e18c72 0x254089439388ea 0x9442bb45e18976)))) (q (q (q (w 0x26de28284de936b 0x21824dcc6cf0bcd 0x219426449bb8af6 0x26f647e86d690cb) (w 0x11f44dfc5ab08be 0xd944a349c18956 0xbc406981e09387 0xb423641e18242)) (q (w 0xc224e3c471138b 0x233418449c985e2 0x154e1cc85529397 0x1026210841f0811) (w 0x251a4dcc9b90cf9 0xca24e6c3cd078a 0x118a22ac45708aa 0x166222bc36b01a6))) (q (q (w 0xb4a4e7c4c90602 0x44a4e8c26f04f2 0x47c38149d381a2 0xd0421649d58dc2) (w 0x276623e846293af 0x21fa4bac9750425 0x22f4264487f805a 0x18dc32d48bd88c2)) (q (w 0x276e001836f0b7e 0x147a4eec2510ae5 0x277e2c481630a9a 0xc2314c6290ced) (w 0x73c4d449e1806a 0x5f428c850893c7 0x193c1db831e93cb 0x27a622384c893cf))))))) (q (q (q (q (q (q (w 0x1924f5c47d10c9 0x65c0c149ed806a 0xb74083872893df 0x27c62d185a5090a) (w 0x1b762d586dd0ced 0x216c41f49f3882e 0x27de34584c893eb 0x21924fcc6d70b55)) (q (w 0x27d43be49fb891e 0x1b3c36b49fd8e8e 0x27fe2d586d78d9a 0x15e423e8a018b46) (w 0x193e327831e9407 0x2d408d80c70e11 0x166426484170536 0x1b3c360868b0ce6))) (q (q (w 0x101c23e85a30d9a 0x132205ac5790802 0x267c20b468b88fa 0x2d42d1808b0d9a) (w 0xb6a05ac57908fa 0x1b060e7825110fe 0x1d1c25b812913f9 0x27f62d68790933f)) (q (w 0x1b044cf8a058f0e 0x109c04580ab0e12 0x216434046c18802 0x22f423d89db08ca) (w 0x16fc31b866f07aa 0x4a4048808d0006 0x109c2268709133e 0xfa429087630efe)))) (q (q (q (w 0x1d1c06c84ab0816 0x267c38448598efa 0xe7c42c808b0156 0x22f6055870890b3) (w 0x21642178447084e 0x15d412889fd0f0e 0x27aa360c55f0d82 0x12ac5014859825e)) (q (w 0x18824cfca050a82 0x188614384c910c6 0x11f43a380930252 0x1c2415284ab046a) (w 0x15d43bd842f089a 0x1b6c2d54129933e 0x255c09786208db7 0x1886255847d0ef6))) (q (q (w 0x1d1a431c059075d 0x109c04582350c42 0xebc02181168c43 0x215c34885ed098e) (w 0x22c31087470956 0x267c2ba8129084e 0x4a650287850d82 0xeb22f6c2e50ef9)) (q (w 0x4a60948621868e 0x12d4360c13d13d5 0x265422687870e12 0xc943c58423085e) (w 0x19de3488676933f 0x1d1c4edc0a313e5 0x27ce19884b50ef6 0xb942d586d70b51))))) (q (q (q (q (w 0x11f44f982510efa 0x12d419880b50aea 0x28143c1892b0a82 0x4a43c08345133e) (w 0x1b7a094c78d0f0a 0xb262d582c90b92 0xba416289590b51 0x33411a80e70efa)) (q (w 0x100c2ba80e30e52 0x4a423a846d08ee 0xe041a241298a82 0xe043c049598846) (w 0x27ce36789f8933f 0x8c01689ff13e1 0x15e42a08785135a 0x14cc2b88403080e))) (q (q (w 0x15c420089590706 0x2722094c1290a66 0x18aa299c6930c82 0xa1c36f862b8c86) (w 0x4f443249f18b56 0x28160a384ce9407 0x1b5e2d586d70b49 0x5940be828b0ef5)) (q (w 0x15340b185190a12 0x1b3436786230f22 0x15043c5847d0b46 0xa3c0c046cd8116) (w 0x281e26d89df0a12 0x281c0ab85ad0aa9 0xc9421386cd0f0e 0x10042c485790f16)))) (q (q (q (w 0x136c2b88577046a 0xe041a146cd8252 0x7a44ef853f0a0e 0x2d24efc4db02ae) (w 0xcac2d687871256 0x15540b185190a0e 0x1b343c189ad13be 0x1e2c19285410f0a)) (q (w 0x4a426d85710b12 0x2d44e289b2816b 0x4a426d85710806 0x4a61a28422816b) (w 0x1b36194854b0f21 0xa4205ac78b016a 0x5640c149b38306 0x40c39449c58522))) (q (q (w 0x46c16e80cd01da 0x19fc34585a908c2 0x1b5436286890d96 0xcc420986710cea) (w 0x1e0c49586210f02 0x11f41ed83fd07f2 0x1e2c3c8854b0652 0x1e3405a83c30a82)) (q (w 0x267a076c7870956 0x19cc49584130662 0x11f422f867d0d9e 0xe5c19483db0f06) (w 0x1e2c25580ed06c6 0x1e1c3c680b50786 0x19c6051811281db 0x3b43c283dd0d99)))))) (q (q (q (q (q (w 0x10aa076c78b016a 0x1b1c3224673868a 0x3b2322c31f0d2a 0x67c14b40ed93fa) (w 0x1a3446b84148cfb 0x1a2e0be85088cff 0x1b3629f802b08e5 0x1432367c3430a0d)) (q (w 0x18ba439c50710e6 0x267e163862f93e6 0x14fa4efc27905a9 0x27ce1c088319062) (w 0x6042864a0789b6 0x14640b1824d0686 0x15cc50384db0d9e 0x152c19483db07f6))) (q (q (w 0x2d43c587910a9a 0x20d405ac0ed09b6 0x146e0ce851a81db 0xe4a41ac0d908c5) (w 0x193418f4a098056 0x15dc137858a8c9b 0x255c1844a0b8ae2 0x283e0978746941b)) (q (w 0x3b63c580ed0651 0x10bc508ca0f10c9 0x2842509c7870252 0x3b4509892b0956) (w 0x16b43c384ab08fa 0x282429e40ed8f22 0x1e2c1948377016a 0xc7a076c0ed0f0a)))) (q (q (q (w 0x28261eb86ab8d56 0x4a44acc9591065 0x2856143877a9427 0x11d2340c6910d01) (w 0xb243be4a1781ce 0x28c14342cf859e 0x286e22581289433 0x1322257c4af1356)) (q (w 0xbc29b45338a66 0x1d1a50ec5391357 0x27f43c3892b10b2 0x18be31782c490b3) (w 0x1c22509c0b51425 0x284c21788510d82 0x1e1c07683250f16 0x22f2360c85913fa))) (q (q (w 0xc2242cc957055e 0xdf4310484b9096 0xed450448bd8f02 0x104c27c80770a22) (w 0x1b1433a869f082e 0x1dfc2d583310db2 0x19d61f4855f0f12 0x27f43c3892b117a)) (q (w 0x1e34076857109a2 0x1a7e3c186c10f0a 0x1b043c6867501d9 0x8d40d682ce8ceb) (w 0x19d426885770a72 0x1e044fe87871256 0x100c238886b019a 0x1e1407680b50d3e))))) (q (q (q (q (w 0x4a2167c7830d82 0x19d6225849310d6 0x18e407285ed0611 0x1b4c24786d50e52) (w 0xabc09e85ab10ca 0xffc42884710e12 0xc943c58129085e 0x21ac1ff8a128d3f)) (q (w 0xb3c33a87870d3e 0xb3e07686c10f0a 0x12b443584930f0d 0x2562256c783135a) (w 0x25c425784ad0896 0x3b607680b5059e 0xb3e2d589bd08c1 0x12b647d84db1355))) (q (q (w 0x1652076c0b501da 0xd0421144af8a1e 0x1a7e02481148ceb 0x22aa360c4ef114d) (w 0x13cc2c546c589e6 0x147e277851e8b17 0x15422aac4f10aa9 0x13bc28e455189e2)) (q (w 0x1b4e20189a28a3b 0x14520dcc14d0371 0xc441b8451589ce 0xdbe188836e86e3) (w 0x6ea1b6c31106d9 0x53c12441bb829a 0x91e0a782468493 0x1522122c14f0489)))) (q (q (q (w 0xc4c1eb454989d2 0xf4e18983d287af 0x6da1eac31307a9 0x52c0bb41b7829a) (w 0x5d60a5817482ef 0x135a19cc30f0671 0x54426a44d782a2 0x13660a884d889ab)) (q (w 0x276236ac4b7107d 0x53c45146d98956 0x228e0a6894a907f 0x27aa453c3111385) (w 0xc4c4e648ab8956 0x16f62de8002917b 0xa2dfc5bf0005 0x16dc00145b58b6a))) (q (q (w 0xe2dc80028b6f 0x5522dcc5f102a9 0x17d40aa45f18be6 0x5562fc81548be7) (w 0xc7a2fac647063d 0x1b7c2d5431f8c96 0x175e34885d68b57 0x17622f1c6910bc5)) (q (w 0x1b1c34a45d98c86 0x190e36386508bf3 0x17f22e7c6c70b9d 0x1b1c30145fd8d8e) (w 0x16d636485b48c07 0x17d22f8c6c90be1 0x1af434b45f58d92 0x16de35e85b68c8f)))))))) (q (q (q (q (q (q (q (w 0x19922f9c6bd0be5 0x1acc001464b8d66 0xc7e359831e8007 0x19622eec6870bb9) (w 0x1a1c33646518d0e 0x16f634385bc8cb3 0x177a326c6870c99 0x18dc30445df8c6e)) (q (w 0x187e31b861e8c13 0x135a2dfc6370b7d 0xc5426a44d7862a 0x136618a84d889ab) (w 0x135226bc4e509ad 0x139426c44d589ca 0x138627684e089b3 0x1b4a31bc19d0d81))) (q (q (w 0x12ec338466589e6 0x19c625d89da8cdb 0x119420c81110751 0x1b6c47e88d70cba) (w 0x22ba343c9f9118e 0xb8c184428d851a 0x144428988668d23 0x1a5e42f86388d2b)) (q (w 0x26c2359c5bd0c39 0xfec2bb46bd87f2 0x241408a43fb8ae6 0x271c3c246c18752) (w 0x28404e85be8d8f 0xbbc2e046c9822e 0x1b7e1b183ae8da7 0x22be199832d128d)))) (q (q (q (w 0x21a4a5c6970619 0x19ba4acc10504ee 0xf0c2ba49a38b7e 0x269611a89a49357) (w 0x1df2437c23510dd 0xc2439482e501ca 0xf0c23849ad9392 0x171c08949b1819a)) (q (w 0x190418449bd90ae 0x273634b83089387 0x117c2b285230b45 0xd1c1d849d991ca) (w 0x22ec2d349db8052 0x22ee2bd848505e2 0x1552504c1130e8d 0x287e29f8a1383d2))) (q (q (w 0x229a449c2351125 0x19343584a21865a 0x28960ef8a238a92 0x289e2f886a50a29) (w 0xa4c04589bd0e8d 0x18e44d6829b12ae 0x11c24d6c0cd10be 0x195419c4a29805a)) (q (w 0xf0c21346558b7e 0x33411a82d49457 0x28be3c58162945b 0x26fa518c6ab07a9) (w 0x59428449bf86d6 0x6560ca85149467 0x117a51ac8610b2a 0x136c1e1853706c6))))) (q (q (q (q (w 0x4f41844a3781da 0x28ee2bd8a009473 0x152251ec3e50845 0x28fe2d185a703be) (w 0x2892520c6af0a91 0x290e2d185a7076a 0x23943bf87890af6 0x291621e844313f2)) (q (w 0x291e19f85170a0d 0xcac1d4804f0b7d 0x1d8c3bf84230e8e 0xf0c1e883b50c9e) (w 0x10f4522836b137e 0x1e24217892b0886 0x291642b865f0efe 0x29142bd89cf0b4d))) (q (q (w 0x27e4347884911ca 0x273e23e8857118e 0x1d1c06b866b07a9 0x23f41da8463063e) (w 0x1e241b589bf13f2 0x136c5234a458efe 0x292e03d83d49493 0x13e41d089c10db2)) (q (w 0x1934335869909b2 0x168c2c683b5063e 0x27e44c488fd11ca 0x292405a4a4d918e) (w 0x1b64525845e949f 0x293c526878c9497 0x1e4c3bf87890a82 0x10dc21e8a450f1e)))) (q (q (q (w 0x8541864a4d8886 0x13e428785930aba 0x28dc3c68a4f8742 0x2704320898911fa) (w 0xf0c2d588c713f2 0x193434c84d901da 0x3b41ed8329070a 0x1e4c3bf87890f16)) (q (w 0x10dc21e8a450f1e 0x292a51bca4d0886 0xed418f866b149e 0x27e4320898911fa) (w 0x1e3426885ab118e 0x293451b8a49143a 0x1dfc3c48a450f1e 0x10f421b84430f26))) (q (q (w 0x273c4958791141e 0x136c50549cf9422 0x105c00383a8946f 0x136c29b4a458666) (w 0x273e23e89ce9497 0x142a526c0ab0855 0x11dc3634a4f867e 0x231c46b84130786)) (q (w 0x24ac3c189cf0662 0x105c03b83d68d8f 0x145c4274a518826 0x14ac3c74a53816a) (w 0x294419583a114a6 0x1fb434c866909ae 0x1dfc3c483b70c9a 0x294e3c985410f1a)))))) (q (q (q (q (q (w 0xbbc0aa83b70c99 0x26ec2d282ad0552 0x122c2438a530af6 0x1d8c3bf87890a82) (w 0x1b1c4958783139e 0x23944bc88c711ae 0x21743a34a5393f2 0x212451a4a558822)) (q (w 0x9345174a35918e 0x554149851903a2 0x63c14d89570aba 0x16841858309042a) (w 0x10540458a350b0e 0x1e2426283a514aa 0x235c2d586410ec6 0x19a4528878d118e))) (q (q (w 0x17d432687ed0d4a 0x235c1db87930f12 0x255e1c5877f118e 0x1a962fa86a51469) (w 0x255c245857b076e 0x1e0c4e7877f0f12 0x121c52986c71256 0x255e1c184728d8f)) (q (w 0x6542cc4a2f81c6 0x1b1c3c841958b2a 0x159403e83d28d8f 0xddc29b4a358ace) (w 0x7741854a538a96 0xaa40aa82ef0b4a 0x19343b18789098a 0x15ec2ca85130a22)))) (q (q (q (w 0x19043bf87891376 0x239446388490b56 0x2956243848b13f2 0x11dc52bc3df138d) (w 0xedc52a86a494b3 0x121c245877f0f12 0x1e1452c87930af6 0x2822352c6c7139e)) (q (w 0xcac21546c78116 0xe441c4852a9413 0x1a9626086a48713 0x239443083010b4d) (w 0x38c2544a5593f2 0xcfc2114a59930e 0x29763528a1094b7 0x297e2d388b50991))) (q (q (w 0x298618488b70991 0x135451f85cb1469 0x1fb434c86b10cd2 0x1e2429083b50c9a) (w 0x10f421b84430efe 0x1ca22e5c4f50af6 0xca42d88499019e 0xea42388393009e)) (q (w 0x1b1c1958747019a 0x1dfc3c584270846 0x17b2358c42f0ec6 0x15a411a89ad05aa) (w 0x17bc2bd86b10786 0x197c46386bb0b56 0x148c26382dd10ae 0x150c3f68669146a))))) (q (q (q (q (w 0x1aec47285a30b4e 0x138452388c713f2 0x1dfc3c485cb0f1e 0x10f421b84430f0a) (w 0x290a291c7930af6 0x110c3bf87890a42 0x28d22e5c57b087a 0x1e3c26985430d56)) (q (w 0x1aec47285a30b96 0x148c3c688c713f2 0x1dfc3c487930af6 0x148e21e84370886) (w 0xe0c190832314b1 0x1ac22e5c3df01da 0x109c04581170746 0x1fb4507842f0e8e))) (q (q (w 0x1dfc3c485a30a86 0x16ac2f7843d0886 0x215c32f89f911ca 0x17b62178423067e) (w 0x16442ba823513e1 0x1af450546ab8af2 0x1e3c35585ed09ba 0x22c055877b0b96)) (q (w 0x148c1ef8a57084e 0x10bc35284bf0f16 0x1c244e787851256 0x261a291ca5d088e) (w 0x148c3c845cb81c6 0x6ae00981aa8a47 0x14222f6c3830d99 0x1322352c50d06b2)))) (q (q (q (w 0x1b144e2467f8cfe 0x9e42c546ab8b16 0xb5c13582548d63 0xbc16b425585b6) (w 0x1b3607082d68d8f 0x18e41864763839e 0x26b64ff85a68f13 0x148e29185ad0f0d)) (q (w 0x20e24e7c2e50b49 0x2844534a3f85ca 0x295e19884129487 0x169a52cc3c30825) (w 0x12140f04a5d8b22 0x148e291879083c3 0x28f2531c451099d 0x23d2532c323067e))) (q (q (w 0x22c5154a6784a2 0x29ae1f189c694d3 0x193a536c2510521 0x12641944a6f8916) (w 0xe645094a718936 0x6e2509c5370a7e 0x14220dcc5f30c0a 0x9a412b46058302)) (q (w 0xc32539c299052e 0x27420c4a758536 0xb941844a77879e 0x29ee172830a94f3) (w 0x159253ec5ff02e9 0x32253fc8c70d76 0xf2c52b4a818026 0xb52541c6dd14af))))))) (q (q (q (q (q (q (w 0x191426c4a8584a2 0x2a261f08570950f 0x16e24d9c2511365 0x2a3626c8a8b8bf2) (w 0x1054230810b0e8d 0x141a547c6770d02 0xd5c3104a918682 0x2a3c4324a93875a)) (q (w 0x219a547c3cb10ae 0x17c430a4a958312 0x1641d946158442 0x1fb432b836e8767) (w 0x2a5e1bf83ac86df 0xce254cca7108e5 0x2a6e20a8413001e 0x2a76291887b0f01))) (q (q (w 0x2a7e191833b1479 0x1e02550c33d0759 0x2a7426f852313e6 0x2a8e26f89f2953b) (w 0x169a552c37d1101 0x244c52f48b5916a 0x2a94538857b141e 0x1e141be83ad067a)) (q (w 0x1e043c9878b151e 0x24ac55187830a46 0x1e1c2918781153a 0x2a3e1bf88709227) (w 0x132254ec57b0b4d 0x24ac50846c38d86 0x148c3c0887b1257 0xf0c2164a118f0e)))) (q (q (q (w 0x8d447a877c9547 0x169c2b382dd05ca 0x1aec42f86cb0af6 0x28443c684d3118e) (w 0x1e363c989130f1e 0x1e3e289816b09f5 0x20fa489c0a3022d 0xe041d74a1184b6)) (q (w 0x2a9e02183b0954b 0x142a554c3951321 0x1642d94aab8a1e 0x2abe02c8aa4955b) (w 0xebc02188950e8d 0x2d44194ab186ea 0xca41ed80ec816b 0x62453e40ed8f16))) (q (q (w 0x29f62a0855c9067 0x2ace21788650f0d 0x2ace5598a0f0f0d 0x3b255ac33b10ed) (w 0x2d655a80b506e6 0x2ac42c82351429 0x3b621385770116 0xb6c16e82511419)) (q (w 0x1df41d7802705ae 0x1e14558887f06ea 0x3b41ed83df0652 0x1e2c26484470e12) (w 0x190446385c309ba 0x217c34485ab0bde 0x148c3c0887b016a 0x148c3c08ab5141e))))) (q (q (q (q (w 0x1e343c38ab31256 0x3b61ca899a816b 0x14c21b9c61b0489 0x38c4754709835a) (w 0x11f43c2848f0e52 0x1e0405a84770f0e 0xfdc1f240b58a46 0x141c1ae88728a47)) (q (w 0x1df602c83b08e53 0x10523c0c1970301 0xf2c20947878796 0x2d64fe80b48f17) (w 0x10623c6c57b1395 0xb1a42cc45f11fe 0xcec41648bf917e 0x266e11a82909257))) (q (q (w 0x27f6122861f0c9d 0x1552506c4db10e5 0x1e62507c58b02ba 0x11dc4324a158772) (w 0x14f42ac820e9563 0x2ade0e482d69567 0x1ea255cc12f0e91 0xb8c41c4abb8b5a)) (q (w 0x14ce2478532957b 0x2afe178848f11ed 0xb6a50aca150dd1 0x136c29f4ac18396) (w 0x2b1655d879e9587 0x16a2563c6971151 0x111c4324ac985d2 0x2b3603c883e9597)))) (q (q (q (w 0x2982567c05d075d 0x58a530c447055e 0x16fa568c2f505e6 0xbb41844ad381aa) (w 0x98c2d34ad58552 0x16e256bc2ed0612 0x16f256cc2170432 0x12741944adb81ae)) (q (w 0x8640aa4add893e 0x9ac16d4adf842e 0x1e8c0b14ae185ae 0x2b962bd856495c7) (w 0x15c2105c20b0f01 0x1e7a3c0c40107ee 0xb9454e4ae78b5a 0x1e0626d878095d3))) (q (q (w 0x2bae4ba81850425 0x263a4dbc55f136d 0x15ec45a498f87fe 0x2bb60bd8508916b) (w 0x612577c8db0d6d 0x136c50f4af1833a 0xd9c2974a1f9496 0x2bce0bd820c86cf)) (q (w 0x2bd606984b70229 0x2264210802508e9 0x2bde4b283ab11da 0x55c00c80c5056d) (w 0x95c16b814905fa 0xa5c14c8269123e 0x29c420d816f12d6 0x11cc23a897107f2)))))) (q (q (q (q (q (w 0x164012805d130e 0x59444c8921004e 0xd0448a83ab0676 0x6657b88ed12ca) (w 0xeae4b2887111d9 0x226209bc1370e49 0xffc238496b88ea 0x5941034af78652)) (q (w 0x226454b896495f3 0x259443f896a95f7 0x25ae4b2889906fe 0x159257ec5410a59) (w 0x642bd84ff0d72 0xf7c48e87610786 0xca41ba83af0656 0x23b44b583d90676))) (q (q (w 0x2bec4b289211132 0x2be63098af88d73 0xf7c26f89f312c9 0x11d257dc89911da) (w 0x1ae44b38afb10fe 0x1ae627a889912ca 0xeac4b2837f1131 0x14b21d5c6b90eb6)) (q (w 0x184c10246b983f2 0x2264440896492cf 0x220644c896506fe 0x6b40da823512b5) (w 0x184c4a782090ad6 0xf0c27d86a30d3a 0x25cc4408469101e 0xeac2588afb123a)))) (q (q (q (w 0x23b444c896b07be 0x15744064469922a 0x184c2878207042a 0x25c41cc86a308d2) (w 0x6402e832909fe 0xebc195833b0086 0x245457d891d075a 0x12c44b2892110e2)) (q (w 0x23b41ec83df0756 0x22644b5888108ce 0xeae13582fc8033 0x2344186446983d6) (w 0x15c413782528d3b 0x15142d246a38aee 0x109c1ab83449103 0xf7c2bb4899885a))) (q (q (w 0x15c4137857691a3 0x7544a448ed87be 0x23b41298576922b 0x72412a48ed87be) (w 0x24861c98af6923b 0x2baa4adc17f052d 0xec41d78341005e 0x1a7614f869c92cb)) (q (w 0x141c286819d0301 0xb8c09a830a92d7 0x25ce1cc855492e3 0x142a306c60d0a5d) (w 0xd042864af786ba 0x2bfe19f832895f7 0x15aa580c34112d5 0x95c1494b038786))))) (q (q (q (q (w 0x29cc0c181590332 0x5c40b48948960b 0x2c262698564960f 0x2c2e1b185410a79) (w 0x80a586c94f0ad1 0x8fc1424b0f8c26 0x13bc54888129623 0x106c1d84b1389da)) (q (w 0xc542728948962b 0x2c661a0850a962f 0x2c6e1ae83590855 0x13f258ec33f12d5) (w 0x7c42aa4b1f8696 0x109c19f89209643 0xcfc2154921885a 0x2c96217842a9647))) (q (q (w 0x11ca593c21b14f5 0x2ca650b83e307f2 0x2022595c3f907c5 0xcf457b4b2d82de) (w 0x265e0b28996965f 0x159a598c357068d 0xe5c29f4b3389a6 0x14c3724b358a72)) (q (w 0x11c377404b8096 0x2172025c04b0e9e 0x2cb43cf4b3780a6 0x2ce60518414965b) (w 0x1b259dc2f10e6d 0x3443984b3d807e 0x1d0259fc7af0e9e 0x2d063df875f01a2)))) (q (q (q (w 0x14e25a1c48f0991 0x2c8416b4b458a9a 0x16aa590cb350a72 0x2d1e172897b92f6) (w 0x2d260db85bd0c0d 0x83a5a5c81f02c5 0xee43754b4d804a 0x2d3416b4b4f8f5e)) (q (w 0x2d4e3ac816296a3 0x1b162b983fb0d89 0xd0a361c6c30b31 0x136c2864b558d4a) (w 0x2d6626d850896af 0x8325adc27105a5 0xf825aec19f0332 0xee43d74b5f87f2))) (q (q (w 0x1f8a5b0c6eb0f6a 0x1ad416b4b638772 0x9a45ad4b65837a 0x2a1e2888a8696b7) (w 0x1c525b3c4470e05 0x2c6c28e4b69888e 0x2dae2d687be9637 0x1a6c26b4b6d8f6a)) (q (w 0xcac1d44b6f8b82 0x11f4247873496e3 0x2dd61dc87d696e7 0x1e625bbc57b0fc9) (w 0x134c3d24b798662 0x2df6014898696f7 0x26aa5bfc50f0a11 0xee437849ab8af2))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc5ba87f69703 0x20345b186fe9707 0xc8419184a6970b 0x24b65b9892c970f) (w 0x83a5c4c0ad084d 0x2d325c5c1c900ae 0x2e3616982db03d6 0x11ca5c7c1c11689)) (q (w 0x9c1084b9181c6 0x2e4e0cf819916ba 0x2e56116822f16a5 0x2a525cbc0150189) (w 0x645014a95870e 0xee43724a03897e 0x2e6e1b584629733 0x28f25cec0e508e1))) (q (q (w 0x54c1234b9f868a 0x16f4300861d02ee 0xb0c163800900f2 0x214c3168203040a) (w 0x54e0da83070c72 0x1d4a5d0c1b50a59 0xd5c4274ba388fa 0x5f41294ba586ba)) (q (w 0x1c9416e8106974f 0x14645d385089753 0x287c0f481cf16a6 0x2eae26d8a4b0a7e) (w 0x22925d6c5190ab9 0x18125d7c62b02ca 0x69c14b4bb18a3e 0x282c1c183e09767)))) (q (q (q (w 0x136c3ac8323067e 0x16942428ba8976b 0x101c42f86cb0b46 0xd0c1ed85710af2) (w 0x1d4c25a8023005a 0x2ed419486bd0706 0xbc29c8b350a82 0x281c3a784db0eb2)) (q (w 0x15c42c48baa880f 0x136c19283fb07b6 0x15cc362856c9753 0x56428f8605049a) (w 0x5f45d985088adb 0x162c5a9857304a6 0x282c210841b0ada 0xd0c5d483290a96))) (q (q (w 0x281c3ac81cd039e 0x101c29f8a4b03d2 0x854033441b89b6 0x15b610482030096) (w 0x15b25d4c5ad0ea9 0x73401087470c22 0x101c29f81ad12c6 0xcfc50388c906b6)) (q (w 0x136c20d86a502ca 0x106e14b8252880f 0x15b62a585170651 0x15b428f8321143d) (w 0x25ac5a9824d07f6 0xbc0e681c71496 0x136c286819d0eb2 0x16e23a3c407109e))))) (q (q (q (q (w 0x7dc4b548c98c32 0x213c2ab875e940f 0x136c3a38539080e 0xbe40ae82fa880f) (w 0x4f414f894a85f3 0x134c43486da85f7 0x1d1e21d870a8aaf 0x21a621b843b0e2d)) (q (w 0x21a43f484470e25 0x108c1ac812890d3 0x2ece013820c9757 0x2b3a5dac2570521) (w 0x2ac3a84bb786c6 0x259602e89649773 0x1d825d9cbb30421 0x11c44964bbb880e))) (q (q (w 0x4fc3aa4bbd88ee 0x22aa450c8a10dca 0x1e6252ac47d14aa 0x113c4c74bbf80a6) (w 0x154e2788552931f 0x20d228dc4ef0a35 0x12ec59c4835896e 0x1e1e25987869673)) (q (w 0x1a7a22bc4b508ad 0x12dc44a469f897a 0x295e25a8a56912b 0x244a53bc4bb14ed) (w 0x12c442b49138976 0x2c5e0a88b169783 0x282a2b6c4f10ad9 0xc4c5184a0b9246)))) (q (q (q (w 0xdbe188836e9463 0x2d22541c4b51505 0x4e455f4b49829a 0x12e625c8a44957f) (w 0x2c1a42cc4b310b1 0x139c34a4a458296 0x1b2625d86c88d2b 0x1e2a343c4bd0d0d)) (q (w 0x12d44df44b38966 0x26fe09e8a608f17 0x29862db85d100a9 0x2c1e1fd858b0ae5) (w 0x213a5e1c47708e1 0x134c27d4bc58686 0x2f262818af0978f 0x2f2e37183b90e61))) (q (q (w 0x287213ec2f904f9 0x9ac14942f989e2 0x2f3e01783ae979b 0x147a5e8c02b1699) (w 0x137a5e9c5090d4a 0xcbc45e4bd58ade 0x2cd42aa4337866e 0x2d542864bd78a72)) (q (w 0x2f662bd87f496ab 0x8325edc36b0a61 0xe5c49f41c18382 0x84431b83b097bb) (w 0x2f7e05582928c6f 0x1b125dccbb90e09 0x5f426e4be184a2 0x2f8e1288a6d160e)))))) (q (q (q (q (q (w 0x26525f2c3cb0ac9 0x15ec40f4be7893e 0x13b40b14be982c6 0x2fb6125816297d7) (w 0xb5a5f7c57b1055 0x1d1c3cd4bf1805a 0x2fce0e58b508e8f 0x16fa5fac3df0ae1)) (q (w 0x2442df40cf819e 0x2fe6072847297ef 0x29e2da85d5014d 0x83a5fdc383142d) (w 0xbd45f64bfd8456 0xb425ffc2db05ae 0x3ca600c2f30496 0xee43aa40338066))) (q (q (w 0x29be2e08a6e9807 0x109c21683571321 0x301601289089323 0x1c12600c0e11801) (w 0x7b429c4c078156 0x257416b4c0997ae 0x302e0d18bd292bb 0x2f0a606c17f0521)) (q (w 0x9c5e74bc38786 0xa5c0be8bec979f 0x27fc54e4c0f8526 0x11844d585a69823) (w 0x217c34086cb1357 0x22d42644c1390ae 0x3056198874e916b 0x101e3b084070eb9)))) (q (q (q (w 0x2faa60bc23f050d 0x277260ccb5b16ba 0x16b400c49df93be 0xac01789869837) (w 0x307e2d68720983b 0x308621184670759 0x124c194833b132a 0x1f740b14c23892a)) (q (w 0x1f7c0b78798984b 0x30a60688734984f 0x226a615c115112a 0x18c2306c1b50c1a) (w 0xdac3fb4631836a 0x3646144c2d8fb2 0x5940d6820c9853 0x28c0498712985f))) (q (q (w 0x1ed4565870c8e27 0x2b2c3914c318032 0x1cb2565c019101e 0x2543cd4c3381a6) (w 0x1c72389c7130e16 0x58a61ac16f0126 0x204c0b14c37900e 0x2c3e58785aa9873)) (q (w 0xf7c1c9899108e1 0x30f61c589469877 0xd761ac835d1059 0x20b4280837f1755) (w 0xd741948aa90d7a 0xf7c2388393130e 0x140625e86c086bb 0x80a360c0a30511))))) (q (q (q (q (w 0x2f5416d4bab922a 0x285c07381cf0a7e 0x13ec2bc89a497ab 0x170c4c48597114a) (w 0x6b410149a59092 0x49c1844c3f85ae 0x15646044c41853e 0x14c3ec4c098a72)) (q (w 0x249e02989269887 0x40c07f803f0941 0x1e9c0b78820988b 0x8c2623c2071136) (w 0x8c603480650342 0x312638e81270eb5 0x15d24a5c2a11295 0x5744cc4c4b84a2))) (q (q (w 0x7cc0f6806882bb 0x266623b810483e7 0x217a626c5ad0fe5 0x2c5a627cc4d0032) (w 0x86410b8b0704b2 0x82403a8007046a 0x5bc14488a50406 0x3146268879b11be)) (q (w 0x271636289c5160d 0x8d41288b470f61 0x184c3158c51138a 0x134462680190b56) (w 0x1fd427a81f70a52 0x18ac45249c589a6 0x15742a08a0098a3 0x1a5c56a4c539836)))) (q (q (q (w 0x10f424584c30d2a 0x1dac3e2858d18a6 0x143c2d687e91836 0x167c2c889cc98a7) (w 0x13641c68a3a98ab 0x16e40aa85f90c9a 0x10f42d5864115aa 0x4bc3a84a3b8886)) (q (w 0x31662d687e918af 0x316456a8a6f1475 0x1fac3e2843d0886 0x19042d687e90ed6) (w 0x219262dcc1b0b56 0x16b43f48c1b18b2 0x16542bd84d898bb 0x317e2dc86950bf2))) (q (q (w 0x317c154858710c1 0x316c62e848b090e 0x86410b88c71092 0x306c3b587eb0f8a) (w 0x157262dc5ad0fd2 0x83c1d786370a6a 0x27743d8463780b6 0x165c172857917b2)) (q (w 0x231c32088490612 0x4bc62ecc1b0b56 0x31862d687e90ea2 0x8d42bc857317b1) (w 0x18ac42488a50b2e 0x318e60d85ab118e 0xab46318c610f35 0x2a32630c5130312))))))) (q (q (q (q (q (q (w 0x1ec2546c57b0b0e 0x319616e82e517e6 0x319e0aa83bb0c99 0x169c2d481dd1519) (w 0x31ae0ee85a498d3 0x2b5418481550b22 0x31a424584c30c9a 0x16ac4fc864111ca)) (q (w 0x1f146308443087a 0x1fa460d876b0fd6 0x85462d878318ca 0x1fcc2d684d10fe2) (w 0x31be243864c98db 0x2a1a51cc2af1471 0x1912543c59b1376 0x15ec3ea84d9076e))) (q (q (w 0x77437885a50c6e 0x2a1c1548c5f043a 0x2124634848b090e 0x31844fc88c711ca) (w 0x306c3b587eb0f8a 0x1e0c63285ad0fd2 0x13443f8821518b6 0x16a231bc7f318da)) (q (w 0x1a64326848b0a8e 0x10f42bd8a8d09b2 0x130c2d345478886 0x28fa261c30b0a8e) (w 0x72c37887b1027e 0xc2a2a3cc090456 0x31942d5864118ae 0x151c2d687e91836)))) (q (q (q (w 0x1fa460d87f109a2 0x151e31b87f30b5a 0x6b416e888d17b1 0x1ec410183070b2e) (w 0x171432088490f36 0x16ac4638c63158e 0x144c1568c1b0db6 0x18dc3f984d102d2)) (q (w 0x165a0b4c5470f06 0x122c51d830118a6 0xbbc54681550c9a 0x239442484c305da) (w 0x16ac4fc88c70c82 0x306c3b587eb0f8a 0x110c21e81690c6e 0x19163f985ad0fd2))) (q (q (w 0x28ea369c2ed0da5 0x19342cb848b0602 0x80c546815509ee 0x130c0d682ed05de) (w 0x10f422186451812 0x13443b587eb0f8a 0x18dc2d687e90fe2 0x190436d85c502d2)) (q (w 0x21244fc88e50b56 0x1e0c3f98c1b118e 0x316418544c38a8e 0x13dc0728c3e8c8b) (w 0x2a3452a85950fce 0xb7417282ef0f62 0x130c55f87330c8a 0x231c2e286411092))))) (q (q (q (q (w 0x1e0c0b486db0b56 0x306c3b587eb0a8e 0x18dc3f985ad0fd2 0xbc43b1873282d3) (w 0x167c2cb44c385ba 0x18de2c28a308a8f 0x2f5c60481f116a1 0x2f6251dc1cb0a72)) (q (w 0x2d4252ac57913ba 0xa143cd4a878392 0x30fe62b830c958f 0xf82322c2e50c89) (w 0x2c1c4ef83fb01ce 0x26d63d88251136a 0x1fa461f88df0c8a 0x315c18446458b5a))) (q (q (w 0x318a62dc2e518a7 0x31543cd852f152a 0x165c62e843d0886 0x1dac3f587c50b36) (w 0x1b6c35685ad0fd2 0x76456a88c71092 0x306c2d586410612 0x24fc1908620952b)) (q (w 0xd8c1dc855d0faa 0x185c1108a7d0a5e 0x2a5428785130be6 0x7645a881ad037a) (w 0x315c56a830905ba 0x13d43b587eb03ee 0x85436d86ad0a42 0x16ac3208c5b0f62)))) (q (q (q (w 0x1fcc2d687e91836 0x1e6c0b78c62927f 0x231c424859714aa 0x8d45634a959836) (w 0x14bc0d682d3111a 0x314c16e8a7d138a 0x1e0c54a850f09ee 0x1fa462d87b1127e)) (q (w 0x18ac36d86ad0b5a 0x16ac3208645042a 0x134c3fa87f31836 0xb1a27bc4d102d2) (w 0x14940ee8b47159a 0x6d41de8220927f 0x17cc0aa86170c9a 0x15cc11a8b4703a6))) (q (q (w 0x16a42bc85850916 0x1724268893f0b4a 0xa844fc88e50b56 0x26d415482ff055a) (w 0x190432284f711be 0x16b460d87e90b56 0x1dac3f587c50fe6 0x5a426987f509a2)) (q (w 0x2c1c0e489d082d3 0x1a5a110c9dd04a2 0x150450e44f78032 0x122c243864e8c2f) (w 0x185e30b85a48c8b 0x274249fc3830a7d 0x27741288b07039e 0x271623e87e6936b)))))) (q (q (q (q (q (w 0x29ea54ac48b18dd 0x1fa427b8ac798ae 0x18e227bc7b1189a 0x59c4524acd989e) (w 0x315c261830a989f 0x31343f484f7159a 0x110c28a4c4d8fe2 0x5fc5d94c538b2e)) (q (w 0x315c18488df18ab 0x1e0c3f985ad0fd2 0x2b3417282150fde 0x185a62dc169189a) (w 0x1fcc5468c1b13fe 0xb9462d8219042e 0x1fc4268876b0fd6 0x5fc46f4a8d989a))) (q (q (w 0x72c632820d0612 0x315c56a8ad90f06 0x1ec43f985ad0fd2 0x1dac3f58acd151a) (w 0x13542fc87f10fde 0x2a36626821502d2 0x1fba626c55f1769 0x2dba62dc16918aa)) (q (w 0xc225b7c57b0b0e 0x1e0c62b8c5b11be 0x161c26b85f915b2 0x5a43b587eb0af6) (w 0x303446f4c5b842a 0x317662b83090536 0x110c62fc3530b29 0x8ec56f8c61952a)))) (q (q (q (w 0x318e3b587eb0f8a 0x2c1c34d82590b81 0x86463187f509ae 0x1afc11a8c5d0f06) (w 0x14940ee885f168e 0x1dac3f585a50b4e 0x2a340b487ef09a2 0x1fa45638c5b1836)) (q (w 0x1ec417287f30b5a 0x1fcc60d89ff159a 0x1b2c63085a693ff 0x1e0c56f885f0d7e) (w 0x85462d88df18aa 0x315c1858ad50612 0x1fcc2d68c1b0fd2 0x1fbc3b587eb0f8a))) (q (q (w 0x302a563cacd02d2 0x302e62a864902fe 0x316e324855b18a9 0x31760b487ef09a2) (w 0x80c102800902ed 0x280407289c498c3 0x31840d6852505ae 0x31743c185ab0c26)) (q (w 0xab452a85b90bfa 0x1fa461f88df0542 0x1fac3f985ad1836 0xbc439984d10ed6) (w 0x2b1c16e82ed05de 0x5a45468acd13fe 0x295623b84ce938b 0x314a546c51915d9))))) (q (q (q (q (w 0x170435f88610d52 0x1e0c10c885f16de 0x16b460d87e9150e 0x271410a82ff0fe6) (w 0x2b1c16e82ed05de 0x5a43b587eb13fe 0x5d6006817482d3 0x2e324e2c0750491)) (q (w 0x1ec51849ff8392 0x2b1e01a80fe950f 0x2bb62dc85fd18c1 0x23d25c6c8c90489) (w 0x314e128830b05ba 0x5760ae81c91831 0x83a378caaf0de1 0x29b262ec963039a))) (q (q (w 0x318e14d88df02fe 0x83a632c6ad0a59 0x31b60e68c6980ba 0x2e325eac38317a9) (w 0x159c15682ef00fa 0x253c61f830b15aa 0x217c4fc894b0c72 0x5a43b587eb14fe)) (q (w 0x314c3cd4b8d9836 0x306c42f894b0c72 0x16b43f484f718ae 0xae45c64c3f8fe6) (w 0x16b43f484f718ae 0x1fcc61f8bd90fea 0x5fc14d899a89ef 0x163c53e85a49337)))) (q (q (q (w 0x2ecc0b284fb0a1e 0xc2446f8c550fde 0x1b6c31c86cb0d42 0x85460d816910be) (w 0x315c3d882e509ee 0x13ee3f985ad0fd2 0x217c3658a5d10c9 0x1fc410d86f0971b)) (q (w 0x1bc627b84fb0f06 0xedc2e086451719 0x14c261fcad50612 0x122c37881b506da) (w 0x2e343ea865708fa 0x2b541848c3f15b2 0x2b3436d86ad18b2 0x5a43b587eb0f8a))) (q (q (w 0xb942d687e91836 0x1e0c10b82190f62 0xdb63f984f709f6 0x13ee27b821518d9) (w 0x13ec3ea8b8b1701 0x1fa41b684f7042a 0x88227dc7f30b5a 0xc2463188df09ba)) (q (w 0x306c27d885f0c72 0x16b43f4836d18ae 0x2e344a142218fe6 0x18e461f44fb90be) (w 0x394475465790be 0x123c3ea87e70e66 0x13ec32b847708fa 0x8843c18219042e)))))))) (q (q (q (q (q (q (q (w 0x306c3b587eb0f8a 0x1fa41b68c5709ee 0xdb2110c7f30b5a 0x130e3f882210986) (w 0x167c27dc94d14f9 0x1bc660d885f0d7e 0x1e6c11a81f90509 0x2d4444682d30f06)) (q (w 0x1ab4378852d035a 0x130c2d586db0c56 0x5a411082dd05fe 0xdb427b82151836) (w 0x2e7439942218fe6 0x11f424783c30fce 0x5a453f8c1108ee 0x16b43f4836d1836))) (q (q (w 0x1fcc11087f517b2 0x165c0c9815482d3 0x110c35f8a01152a 0xbfc430885f0de2) (w 0x2f640b482ed05de 0x1f1427b82150442 0x1fa460d876b0fd6 0x2b3a0b4c7f30b5a)) (q (w 0x72416d422186fe 0x130e2f98a4086db 0x13de258812f1399 0xf822f9c2151151) (w 0x26aa3c1c57707f6 0x16c23cdc8e511fa 0xd444a347e9813e 0xe3c1fa806f000e)))) (q (q (q (w 0x45408984c90b4e 0x1a3c36580f101de 0x18cc31685e30b8e 0xba4068848f058a) (w 0x10c107406f8962 0x3c642d869e81df 0x1e3a1c7c37d1061 0x3542d843f589b2)) (q (w 0x18b604d87e88963 0x6bc0b681670479 0x1fa60da897a847b 0xc1a3f8c5f909a9) (w 0x15fc2b348318c72 0x15fe34c815509aa 0x80a42dc04d0b79 0x1c4c3a848df835e))) (q (q (w 0x11f406c879a929b 0x26ae362829292f7 0x2b7a520c4db16a9 0x234c4bd4acd952a) (w 0xdac41a48d381b2 0x291410c820292f7 0x1e45084203907e 0x2422508c2c70586)) (q (w 0xf40344b81835a 0x1a2e0d3868a971b 0x41261fc1650529 0x9c41484c538282) (w 0x14c44a429184d6 0x318e42d8ade98b3 0x1caa636c57b0e85 0x1acc1244c6f8542))))) (q (q (q (q (w 0x31c656d81548d67 0x20e2639c1c90d99 0x176c06f4c7585ba 0x223c1044c778b6e) (w 0x16f456f4c79822e 0xc3c189841898f7 0x7f410880b498fb 0x31fe10a804302ca)) (q (w 0x32060a780790d65 0xc324b3c9670b55 0x1744ba4c83843e 0x321e0108106990b) (w 0x1a12644c47d0b4d 0xbc43984c8b808e 0x323e1988634991b 0xbf2648c04f18ed))) (q (q (w 0x86c6454c938496 0x2f2e2478bca9917 0x32563f283b90e01 0x217264bc2151071) (w 0x11f45ba4c998092 0x11f44d64b758992 0x2efe5df8748935b 0x326e15082af0e15)) (q (w 0x1c1264ec76d18ed 0x327e20587130132 0x1182650c053022d 0x2372651c681081e) (w 0x1344a348dd82de 0x2bd41e883eb070e 0xd442f7846108c6 0x27e42d5886511fa)))) (q (q (q (w 0x1dd4652c0d308fe 0x20a439f88150f9e 0x215c65189bc994f 0x248c40f4ca390ca) (w 0x32ae15086e89953 0x1b62656c47d0de5 0xbc43a04caf8746 0x1d0406988009963)) (q (w 0x1234244864e9967 0x10a65b884288913 0xc4c3e3878b0f9d 0x2be657c8296891b) (w 0x1b4a57ac5ef15e9 0xbc46084b71855a 0x328e06c8ca2996b 0x21742d5808b15f1))) (q (q (w 0x32de11a862e95f3 0x294265cc17d1769 0x7ec44a4cbb8696 0x215c51f899f0b8e) (w 0x165265ec0d905ca 0xa5a65fc4eb09ce 0x812660c1650536 0x330418642bf857e)) (q (w 0x8d45ef4cc1840e 0x1d2415089cc9987 0x1f9c051879c998b 0x332606b8946998f) (w 0x2892665c1ad0411 0x28962d185a7071a 0x118a5c6c22d1719 0x11ec4fc88fd070e)))))) (q (q (q (q (q (w 0x333e0e18bfe999b 0x334601a805900c9 0x1fd2669c01300c9 0x1dac3f38733194a) (w 0xc2266ac7c50fd6 0x9c0324cd79962 0x336e369864499b3 0x7d2137c26f02c5)) (q (w 0x3643ca4cdd85ba 0x338601f810099bf 0xe72671c21500d9 0x2140804ce5805a) (w 0x20c0614ce78932 0x2a061598a8099d3 0x2b62054c5d50151 0x9345ef45d58c5a))) (q (q (w 0xedc3224ceb8562 0x2b642fe817699db 0x183e307828a99df 0xf40e2854d03e9) (w 0x3396672810499e3 0x372679c23f0c5d 0x13fa06ec5b70bb6 0x10dc2cd45db89a2)) (q (w 0xcc427f4cf58542 0xbd41798b5299ef 0x33ee150879899f3 0x1cc2571c2a115c5) (w 0x1f1c4334cfd8272 0x219a67fc7f90eda 0x34063bb88190fa2 0x60a681c04300d1)))) (q (q (q (w 0x11f43ff4d058336 0x1e2c1da88bc9a0f 0xf1c4a34d09876e 0x104c03b80a6878f) (w 0x11fc22b40a7882e 0x11f425c8d0888af 0x231c46b843706d6 0x58a23fc6db0cba)) (q (w 0x5bc5e344b983c6 0x48c57a86829a13 0x4b4371445788ae 0x6045e9412d8246) (w 0x1efc0da88268303 0x4b409b86e48d07 0x1ebc029874a825b 0x2bd609189d2826f))) (q (q (w 0x1cda685c66907a9 0x4f4382411f823e 0x206c0b14d0d825e 0x344619888229a1f) (w 0x58a689c4470e21 0x111c3704d158ff6 0x345e2648d130772 0x346656181e91495)) (q (w 0x1cc268dc4470e19 0x11f468b4d1d891e 0x12fc41e84c89a3f 0x2ed61488bb4907b) (w 0x348659b8b3f1379 0x2dd24dac4db1369 0x345c68f8cad16d2 0x348e1ca80309a2f))))) (q (q (q (q (w 0x2d9a692c5050859 0x10aa57acd1b15ea 0xd40344d278e52 0x34ae071846e9a53) (w 0x349a696c9bb1055 0x2992693c3411626 0x2c4c3948873151e 0x349a394c4f50682)) (q (w 0x56465c487389ea 0x349e2bd85a49973 0x1ada697c1cf0a7d 0x3643eb46b790be) (w 0x45c0898053026e 0x10b41ab84589a63 0x107c4d74d33884e 0x34d633b8786883f))) (q (q (w 0x34de39680d30f65 0x247a69cc47d1821 0x2f7c21380c707fa 0x2fbc599491f8156) (w 0x1cd2599c82b104e 0x1ffa69dc9d30daa 0x68c2844d3d994e 0x255423a4d3f82fa)) (q (w 0x2f2c432495588e6 0x35060f985509797 0xd726a1c6891a2d 0x9fc64f435d89de) (w 0x249e25e8926993f 0x33c24efc24b13bd 0x9c45e64cf1845a 0x288e2748a22979b)))) (q (q (q (w 0x130a5b7c15116dd 0x53c11e44c389d2 0x32763e38c9c847b 0x1ba645c12b1915) (w 0x12f459b406f8246 0x2f8e0ac8be2966f 0x234a078c4bd01e1 0x12ac65248d38956)) (q (w 0x351626d8570994b 0x2e6a678c2f519e1 0x13ac5b744b5896a 0x12ae25589ac96df) (w 0x3292299c1390a65 0x2ccc41149ad8246 0x1f4c25987c49667 0x7a40b14b9b861e))) (q (q (w 0x23f44a789d883d3 0x305660a875a93b3 0x1b8a652cd3510ad 0x27543824125824a) (w 0x275408e812493ab 0x49663e87c4823b 0x2f4a5ebc1f117ad 0x10dc3da4d3582fe)) (q (w 0xc1b947b18f62 0x1bd408f875486e7 0x174552411f825a 0x1ed44fd872c825b) (w 0x2be60238af89a8f 0xb126a4cb670e6d 0x226a6a5c2e901a2 0x296c1944d4d8c26))))))) (q (q (q (q (q (q (w 0x353e2178a2a94b7 0xf7c4e386bd1415 0x17fc00081769aa3 0x60a785f1107e) (w 0xe722f8c89f0eb9 0x4c4372403b8076 0x47608e89d50e4a 0x4c62fb8437186d)) (q (w 0x227e3f984371019 0x134c0458a0909f1 0x1c14391871f13a6 0x13fa4eac42f1a92) (w 0xf0c195856b132e 0x134c4cbc4270856 0xebc017820e9413 0x35560bc8bb29aa7))) (q (q (w 0x30741078b4d16f9 0xf601e806c96fb 0x355e26e89df160d 0x269a6acc25113c6) (w 0x314a4c5c2511316 0x2b7c41c4c53806a 0x21943228a950da6 0x3576097875e9ab7)) (q (w 0x3562504c0ab1411 0x4bc3928d5f81c2 0xb943e04d618272 0x358e2c8857b0612) (w 0x34a26b2c0e31531 0x35a60a08d6780ae 0x1c8a6b5c4bf0b5d 0x1c143818715135a)))) (q (q (q (w 0x35b638c87070e1e 0x1cf43fe89ad1049 0x1dcc3e688110eb6 0x6b416e860a935b) (w 0x1d4a305c2db05aa 0x32963b08751194a 0x1c9266accd50ea1 0xb7427b4d6f81c2)) (q (w 0x1d6c4fa87fc9ae3 0x11dc33f4d738f76 0x19fe23a84730786 0x10dc6bac42702d1) (w 0x34140334d77885e 0x2bd438249ef93de 0x2da257ac08b0156 0x2ac3828d1b0daa))) (q (q (w 0x73449f4d058116 0x22c4de8bb8927f 0x4e409787249773 0x9b408d8ac70273) (w 0x329212bc25704d6 0x1d3a135c437025e 0x4bc3ad426d825e 0x32960708138958f)) (q (w 0x30e063835f0185 0x1521afc2151765 0x193c2e883b7077a 0x1c04e85bf0b6e) (w 0x174600a80648b6f 0x1a044328d4f08c1 0x26f40458d4f90ae 0x18bc045886e9af3))))) (q (q (q (q (w 0x24ca6bdc9bd09ee 0x2e8c43246978d2e 0x19ca499c751086e 0x22641f2832307ee) (w 0x8d41e189528ce7 0x1c1405589a1084e 0x219435d842f088e 0x265a6bec761118e)) (q (w 0x1aec2178447180e 0x246446388651312 0x156462e49198ec2 0x35f40e489190a72) (w 0x246626f875b1ad6 0x1c12603c9331746 0x262c31c80ab1472 0xb540e482dd10be))) (q (q (w 0x24cc603825105b6 0x301e19588769267 0xb6c16b8b451925 0x5442b54c5d839e) (w 0x193c2df8c93829e 0x12cc050809d065e 0x5a26bec3cb0f0e 0x1cd26bfc8ab086e)) (q (w 0x35fc3f3843713f6 0x144403e89fc9b03 0x15ec2ca85670aca 0x25e41c48ad5090e) (w 0x219431c86bf0d76 0x217c26988c713f2 0x1f1c15c827f0ffe 0x1f9c21b87fd0ff2)))) (q (q (q (w 0xb742bd86d68fcf 0x73c29c87630a82 0x35fc4018d810fce 0x1d0a36bcd5909be) (w 0x111c0698d6d1412 0x2dcc4328d79085e 0x26b465389890d76 0x1cfa3f3c0b5118e)) (q (w 0x1c0c39e87431412 0x35e4217844701a6 0x262435d8b7310ca 0x35ac26f8c5d118e) (w 0xb5a39ec6d71266 0x155c29881f918ea 0xec41d7832b06c6 0x26b626989f912f2))) (q (q (w 0x86c34b829b15f1 0x26b65e789ac93fb 0x217459b80431a26 0x134c4cb808b0156) (w 0x10bc46386bb1312 0x341c2bd8a249413 0x1b2c50488150f9e 0x2826221843d10be)) (q (w 0xff417a83f9020d 0x109c5408bed07ca 0xd405581411342 0x207c380872315f3) (w 0x20dc57c86fa98eb 0x27f463a8a091026 0x2d4455842f088e 0x1cf436b8933097e)))))) (q (q (q (q (q (w 0x2be602b8bfc9413 0x5e463ac22502c5 0x1c6c0218213041e 0x329e04580ab10ba) (w 0xd144928c8518e9 0x10ac1f28323064e 0x10bc2238ca7084e 0x1b5c4998d6b1156)) (q (w 0x1cf450481c91802 0x321600980669413 0x13dc653c5910955 0x1cf43b182dd1156) (w 0x1cf66ac89331412 0x22c4cb85231131 0x1ff440187d7166e 0x148c02c89ac8a47))) (q (q (w 0x317469e852389a6 0x262440184df1ad6 0x27f437988c70d76 0x148c3ff49978ffa) (w 0x231c35d89891006 0x1cf43fe89fd0de6 0x349a291c9330dae 0x14e43b1854105ba)) (q (w 0x1b2c4cb8523039e 0x137c49986d710be 0x32d2291c73d1006 0xf4a499c735125a) (w 0x18746088659090e 0x1f4168824505ba 0xae42b38a7f046a 0xf4e2bd88c70d76)))) (q (q (q (w 0x265e4b18c09041d 0x2b541e984d30ffe 0x72413f885f0c72 0x137c40185230f0a) (w 0x1cf43fe86d70816 0x72c6ab43d39ab2 0x356a291c25105b6 0x2b542ca82ad0a22)) (q (w 0x231c424857b1376 0x1d3a36bc85f0c72 0x2c1239eca571afa 0x282622389ad9a0a) (w 0x105c20a8779066d 0xcde3c388250f0e 0xcdc52bc08b1609 0x19dc424847b197e))) (q (q (w 0x10dc42b88c710ca 0x28244554c0982d2 0xf4c60488570b8e 0x1cf419589069413) (w 0x30263ae87610aae 0x1de42dbc5b71129 0x19dc2e38d7d0f82 0x11e446386bb10ae)) (q (w 0x84a62ec86508f6 0x1cf40b2805d179e 0x7dc62e87611812 0x231c35d88570cee) (w 0x1cf6432847b08f2 0x1d6c3b985b70f75 0x2e6c65f83370e7a 0x19dc424847908f6))))) (q (q (q (q (w 0x215c46388650b8e 0xcde0b4843703ee 0x164c18682151aa5 0x18e4463898909fa) (w 0x320a2c9c05d10be 0x170402a85b7855a 0x193c17082df0b9e 0x33346bd80070fda)) (q (w 0x1d6c6b980d9112a 0x1dcc3e688110f76 0xcac1cf81650b26 0x3414215867314e6) (w 0x10bc223843d0886 0x217c2e386391156 0xf4c19b81f710ae 0x10dc4f540559412))) (q (q (w 0xb9469c433782d2 0x22ac68d84470e46 0xcdc09686730156 0x1561e98a0900aa) (w 0x5340a782c90ecd 0x173e1548ade8b27 0x2b7c41c8b710619 0x27041b4864f0c9a)) (q (w 0xda642f863915aa 0x1edc3d687670f7a 0x2d1a39ec443087a 0x353c06c875d036a) (w 0x1e2c3ae47cd88fa 0x353c06c8a098e9e 0x8d43e6873c96e3 0x34146bb89a10786)))) (q (q (q (w 0x215c2e38d7f088e 0x1cf645583d3016a 0x1e2c1b18acf0f5d 0x2ac21383c31382) (w 0x22ac618842f0f62 0x1f3625f87bd08fa 0x2dc25cdc4371155 0x35dc1e189c1176e)) (q (w 0x111c42b85c71a0a 0x2e6c0b488ab08fa 0x1cf61e9873d0f9a 0x19342c88adf0619) (w 0x2b544e08387144a 0x217c365863908fa 0xf0c3e6c443087a 0x111c3d88d051aee))) (q (q (w 0x1d9c42b85c71156 0x148425f87b70f5a 0x8645084b71816a 0x14fc0d68b46976f) (w 0xd8c4d082350ade 0x34146bb83c31382 0x5a422388570b8e 0x1cf45b888ab086e)) (q (w 0x2d3a5b8c3d300aa 0x4b609681cd15f2 0x265a604c2291aa9 0x11f46bc4997839a) (w 0x5a4675870501b2 0x4b44f58437088e 0x3024456899717d6 0x35ac02a873d16e2)))))))))) (q (q (q (w 0x26b40b4405587a6 0x1a52096c437088e 0x2b542ca85a503ba 0x121c2bd82e5147e) (w 0x217c36586bf0c72 0x1f1c39ec8650716 0x200c3d987fd0eda 0x832456c169086e)) (q (w 0x2b324d6c22902f2 0x28fc56a8c110886 0x217c31c82e50dae 0x122c1568cfe93d7) (w 0x16940ee843d0886 0x1cf456a8c110612 0x1f1c2bd82e5147e 0x217c36586390eda))) (q (q (w 0x1543d988030ffa 0x196465d473d87a6 0x2b5410c8adf1ab6 0x10dc4328a3f090e) (w 0x215c33b885f0c72 0x1db43fc87c70cb3 0x33fa5b8c55f0f66 0x1db43e38695163e)) (q (w 0x8746b486f298bb 0x8545d9816518ba 0xc2451c82ad0e2a 0x24b4245848715aa) (w 0x219451f86391312 0xb9425f885f118e 0x10dc5b880b51907 0x2dc63d987fd02d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805979736741134342),(12,1835103),(25,47193029763942231168648881861938020368),(29,1062970472097464493),(30,6494033124652764766344),(37,113259361722383),(42,569518311280645862396552503328),(55,247617326743437667335059791901),(83,465521898161861758626222792861621575417862),(84,118477903405421912725274630),(90,11677712430),(97,55616786528941771532173456),(103,123615100178952994481725446),(110,163425615864568328805763137542),(118,1026942225236975816),(119,96768768688143),(120,355801964828901393),(142,85772108693537),(143,123155772473377),(146,1540348726613663766),(148,8486475169637500305608),(150,47524809761953137552010671199236071456),(152,8265105214309727010905),(155,927843781712404495),(156,10469777441),(169,155186539809360768382819225098628385595426),(170,14905419600110310195234),(174,1022419932166873240),(180,1753174),(186,10847144907794660253719),(187,10847144912192706764806),(192,8855477611151536537768),(202,13873572903073956429896),(213,70124486732194071539032209),(219,1342104577880981547),(220,262473513392659557448776220706),(221,1342130966965354539),(224,1058442681200779430),(240,1020092818874275429120720756765),(244,1067478468093370536),(249,1067448230181216398),(257,3367567710853278892426797391595888968754085906),(261,100067437764751),(272,14698537135),(280,72541969418522507976229004),(281,1080963428250878096),(286,247607957310063223079140941863),(290,11289668611578937106450),(291,11289920813158069854226),(292,11289920815357093109778),(298,1089973926376063130),(299,73146875081709490449162273),(309,599228873366936414735625887766),(310,113256207859745),(311,1103507265045233832),(318,73751338014049648795418772),(326,102266997989527),(328,103916131229862),(351,91276150149420264703877134),(356,423370803921633306),(359,423388948615282714),(380,15772459234),(381,436900844592824345),(399,14794739153262386675778),(411,963823652880212000),(412,12027736546106405347334),(430,1094502817254269082),(431,11745411121),(435,13355929156954645700650),(436,1193225997186952934182872111149612488259289120),(438,102816284008602),(439,32040223946947669793529928),(440,1486246157188956235),(441,163425616602537183590800834566),(452,1630361895557636173),(455,129207784661199),(457,120410617782426),(469,103915862720668),(473,113813011087505),(483,19109680895795185690677187267669409798),(489,569518311428350450711705403424),(490,12470512451469814947858),(491,12470512453668838203410),(506,108211921663782136047919145),(509,133605831123122),(515,127001244287006),(516,73752592532275843088703636),(525,6863017556719449718934),(527,119310837670039),(530,972895731106103367),(532,6774859662704140318266040957616142),(554,1026944424662892697),(555,32342344752912628957028366),(564,103915862761628),(575,264949395131653483256024260642),(580,123314123386407213708361757),(582,1053962165746786371),(584,2028478672963555933725056765018140),(593,123160135155868),(594,1094495120471548054),(597,63778184716348),(598,133606502392039),(599,206723823337560),(600,117570471193471488694116358),(601,12618090910408166268998),(602,12765628834750780792858),(604,1026919682966642856),(609,32947139636544433371283490),(618,194620672491619),(619,194621209362531),(620,194621209395299),(622,15705358563),(623,16242229475),(624,16242262243),(635,53330340937759),(637,13873037007704587870264),(640,23879015370781403396653070),(650,1621353597059530792),(653,1080992019110232231),(654,128108541313192),(655,131957033337000),(657,8966153550553756852378),(665,436900846807482397),(675,1693413390254841912),(676,1639370194860736556),(680,131957302050988),(681,130307833176236),(682,131957301805228),(683,4243233078744483151910),(694,8892398125847945208020),(703,67133518563449852033142546417290903586),(709,16443408564),(713,102260889903130),(725,3539038),(728,1751936541212688390),(729,14698537102),(730,1769950939722170374),(731,175924612169745),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(734,1823994135250616326),(735,1842008533760098310),(736,15089887040847405711394),(737,3449143),(738,3481903),(739,3514655),(740,3547451),(741,1094495120404332701),(743,14905419602859424866338),(744,7416311777693990502540),(746,2028404385075001414378051304939543),(747,3514649),(748,3547417),(749,1612413468081176614),(750,3318043),(751,3350811),(752,10551929440923711389721),(753,3514653),(754,3383583),(758,129207784669403),(759,3547423),(760,91282533294896190184472590),(761,175933739196472),(762,14499591248083033849922),(763,963869287847886934),(764,3187043),(765,113811198918822),(766,3186983),(769,3186987),(770,8560329705972183711912),(772,3350827),(773,56523849801454888566390798),(774,32644945066125572801159182),(775,16624574905800796888285198),(776,2482270),(777,3547439),(778,247603725700719154157431570448),(779,1711497066184605756),(780,3186995),(783,3350835),(784,1035945575932575944),(786,14832607381),(788,2810167),(789,3547447),(790,14351864157160289329175),(791,423371354281492506),(792,32644945066126123295170586),(794,13208332681418425950255),(795,289712427268374171202571796498),(800,3547457),(801,3187015),(802,15052993577442286829634),(803,3252579),(804,1044962122311065775),(805,3285329),(806,14942313105852063088706),(807,15052993570294320398402),(808,3318091),(810,252563344724350999822212415494),(811,16617317573799608729158049643358339104),(812,155185376633521742273348773259700265566240),(814,3481935),(815,3514703),(818,16443482301),(820,3187027),(822,10551929453568162258970),(824,396364600662482975),(825,8929260079450915717270),(826,1040450275608510671),(827,3514711),(829,3383643),(830,824256049930616982),(831,4442347877522810263375779480207382),(832,3514715),(833,1080992565912002603),(834,28411970586423007132172302),(835,27506272499040244306853919),(837,1040455771153162409),(839,3514721),(840,1441184320109936669),(842,259998541189180248672323338274),(843,423369154452783121),(846,2029358041783033077782),(847,10551893412126692425745),(848,3481959),(849,1094498968359354550),(850,127008761258150),(853,9039940540592490430638),(854,3481963),(856,16443408573),(857,282270278373146871829142585350),(858,103915594293390),(859,57180913598520),(860,109411771653782901061181479),(861,3449203),(862,133605831188693),(864,11437373169657520111647),(865,35062427860563494133235744),(866,133605830893746),(867,111613048217754),(868,1012721393541574235948188950542),(870,103366643761309),(871,8560329705974331457736),(873,1842027227269890082),(874,10551947470165694996502),(875,19109741775214669571631841707366301728),(876,1558298803491651610),(877,3473502),(878,2809950),(879,13892698187),(888,1085464274534899768),(900,1630397080533745738),(905,963870386016215063),(916,8929305122594753274063),(926,599232500292356553766800703520),(931,963870386016690230),(945,129205234262173),(958,13893157009),(960,1094503917571219669),(961,1094498968896454834),(963,12618090910408166268950),(964,226503153811488),(965,481935743771099215),(966,517962339686219808),(967,1612345298024587305),(973,1032515441575013017177448480794),(984,1008923976758140986),(998,144296340892051711744826099763278143307808),(1011,22107821764914138112058021551229512727697167745055),(1012,3948026603128125538351),(1014,14315123807345938333762),(1016,213862125977699),(1046,1094495120471548102),(1047,2629919),(1048,226503422312496),(1049,14462706747891402465286),(1050,12765561280205473407007),(1051,1035951069798907993),(1052,51681073430560),(1053,157783945510944),(1054,106394327247843223942168608),(1055,282280554095039643588122443794),(1056,113813010899089),(1057,2941215),(1058,28411823012470417455759374),(1059,102816283074587),(1060,3449209),(1061,207261968826400),(1062,8264979067335235330075),(1063,1094503917638443206),(1064,1026940026482163865),(1065,3383599),(1066,2892063),(1067,3506270),(1068,27808651550416138681237526),(1069,122406174417886809864421391),(1070,423355959239426062),(1071,3383390),(1072,63777983365176),(1073,13893189777),(1074,436900847076180000),(1075,2028448957264014187371642338213922),(1076,123159664853081),(1077,1058466873409683663),(1078,13893189703),(1079,100615380738099),(1080,127008023109834),(1081,8855477611153751400598),(1082,1094495670428688586),(1083,1695942),(1084,1026937277166215368),(1085,15503909071),(1086,71335036063469212674883724),(1087,1695899),(1088,1711431637256339501),(1089,14765744335),(1090,15839617231),(1091,129206509478030),(1092,1058448728514674830),(1093,11142297321521979711530),(1094,1094478076094898346),(1095,2482463),(1096,96722109052197495193927712),(1097,101167351095319),(1098,10551947470165694996494),(1099,1040440377856114857),(1100,1035946125889749142),(1101,11142315338119512449038),(1102,91280762051611474205589518),(1103,131956429471833),(1104,15033565217),(1105,2170465435547780508135207559380998),(1106,170427993702438),(1107,2028466290842674116885172300431366),(1108,175925820325936),(1109,53332421574688),(1110,4908912642396128730705389431767072),(1111,2028456387322359838346025126608914),(1112,2629947),(1113,3578934093467349237791),(1114,34760196405659836839591968),(1115,2892097),(1116,3121473),(1117,517963988148158493),(1118,247615514129579597174357114886),(1119,1562782060006162458),(1120,3416379),(1121,2580767),(1122,86322065391674),(1123,3440734),(1124,11326751249810657181730),(1125,3383607),(1126,176479401607224),(1127,2629943),(1128,1094498968963571890),(1129,1032536902406401416674587140127),(1130,1292563883072208918),(1131,3449175),(1132,2810143),(1133,3383639),(1134,3800452647788931833870),(1135,11142099159290017587238),(1136,1040432131183337622),(1137,1008923976489705526),(1138,3416445),(1139,123157516910649),(1140,96218677297307),(1141,120960977592474),(1142,8966135553749580988598),(1143,133606032556210),(1144,16309330098),(1145,103366643826843),(1146,12617998514),(1147,29319919527920163138961440),(1148,1062978718233223343),(1149,1094504467595583658),(1150,3416411),(1151,2842967),(1152,1094503917571162290),(1153,127008023109774),(1154,2744607),(1155,13893157039),(1156,1040432130981970062),(1157,1040443126635159694),(1158,963884133134033071),(1159,8486484121853924925523),(1160,51680267993117),(1161,10551929453568162258958),(1162,2028404386888390116774549011972102),(1163,1053905541636317214),(1164,40213812359073285966263405386588749854),(1165,8634085096041432768608),(1166,1089973926376104090),(1167,65289927187904618030137497),(1168,69823878784448976383066262),(1169,16309330130),(1170,113812004274351),(1171,23878056036510077672480790),(1172,1085495067303870637),(1173,8966104026902922125513),(1174,123159933321309),(1175,129206173802669),(1176,11585037195888474431514),(1177,8265123215510271148122),(1178,792727553399988360),(1179,3383667),(1180,3039553),(1181,522468138336845856),(1182,3039543),(1183,129207784661167),(1184,102816753819802),(1185,226503422312480),(1186,2213875032012842336282),(1187,247613398103517356855681761286),(1188,247607957051759260403119570950),(1189,51680737886240),(1190,963870386016665623),(1191,3416435),(1192,11142315338119445266446),(1193,203417369329714),(1194,8265127745504016564378),(1195,129207382007962),(1196,544757696257672149703024877708),(1197,1040432681274695830),(1198,1058470169864003754),(1199,15772434587),(1200,129207314800782),(1201,15772434575),(1202,118211393011887),(1203,423364756406353934),(1204,1058448728581857422),(1205,1040455772025569454),(1206,13651108582383788974135),(1207,118211393175753),(1208,1441184319573041169),(1209,131957301944492),(1210,96218677321870),(1211,11585073225236054728730),(1212,3416427),(1213,104576031414278396255363103),(1214,1058466323049865370),(1215,131951059410991),(1216,131953073455153),(1217,972895730905194646),(1218,1013428127551529110),(1219,1094495120404332698),(1220,3449191),(1221,8966153550553756844182),(1222,1040449725315760270),(1223,8412728729038447386839),(1224,8412710711340798935190),(1225,118211594494102),(1226,1026944424662982860),(1227,15772434607),(1228,6936696433977169379421),(1229,1040432130981044275),(1230,1026944424931451080),(1231,423371354281426970),(1232,1035928531555958934),(1233,1526756559844163590),(1234,127248408100490533333819430),(1235,1094477526070509718),(1236,1094477526070542490),(1237,1094498966547349654),(1238,1085468127255675049),(1239,119311374598343),(1240,120960976576539),(1241,73450729886136926427529384),(1242,1094503917570973879),(1243,124807925784691),(1244,2842911),(1245,63228227551288),(1246,423355959239458838),(1247,436900847075950617),(1248,53332421525578),(1249,238048294404128),(1250,11289920815357093109783),(1251,14765744338),(1252,175925618802717),(1253,522465939313590304),(1254,51681073496096),(1255,208914994790459),(1256,134702725243050),(1257,86441664356061815668711446),(1258,2194747647235532240692132993574806090311891670863026847768),(1259,1040449725517127830),(1260,1032477055856009047308482863186),(1261,1035945575932584136),(1262,1099011914909311159),(1263,8966135536155247419546),(1264,7453250304037310570638),(1265,1094503914618151066),(1266,1085494518957400233),(1267,123314123386402266375880770),(1268,12986944728738600058905),(1269,19109741775214669571532758667273453600),(1270,720662261774008456),(1271,8486285992060509077644),(1272,423369154989801494),(1273,15772434639),(1274,3468397745861227175958),(1275,15348127970173423124512),(1276,3407966),(1277,436900846807285789),(1278,6751931695183339708433),(1279,102816284008621),(1280,63778922938460),(1281,53332488683545),(1282,1013430876934185105),(1283,1040455772025569327),(1284,8634004018602950934558),(1285,133605831114962),(1286,73451099037217024275710150),(1287,1103513866007642316),(1288,52174511276858908223245567086349860904),(1289,1080993118353596618),(1290,927841588460920886),(1291,120410617757883),(1292,11437373169657520209951),(1293,69521536631065378811396296),(1294,15839617250),(1295,8966198612941531087050),(1296,16617195862012337906097615151594356742),(1297,32947139672586426409041964),(1298,940869492616817987341735493698),(1299,259998239548003133278107533346),(1300,120960977617099),(1301,118761685434451),(1302,103366642786331),(1303,129207382007965),(1304,282280555275775397087943393298),(1305,127558852821031),(1306,916177787583101432530488442964),(1307,8966176092744169717970),(1308,175928370495513),(1309,1080993118353318063),(1310,8929206035155875692742),(1311,51681006321696),(1312,8966176092743230144678),(1313,136128068501605072126751667825461470355474),(1314,255045873673483133110347685906),(1315,1085494518957662409),(1316,8966203116541158547657),(1317,1094504467595583690),(1318,972895730301067417),(1319,1044962121573015718),(1320,6937420966373282454330931436748870),(1321,1085496717980950733),(1322,123709554950237),(1323,8929260061856581926935),(1324,12618523257621661278278),(1325,69823878770938177635631308),(1326,1711418441908846649),(1327,35062427860563494133268512),(1328,193138595101796551330933891078),(1329,1013430876867133593),(1330,8929264583050610270409),(1331,133603280773303),(1332,118761684885527),(1333,1089992070801309908),(1334,1094477526137757862),(1335,16617317571325240029249762260622311458),(1336,1026942225773822109),(1337,1089973376687325334),(1338,175934275977248),(1339,12618090908207934595091),(1340,175925820325920),(1341,175925820260384),(1342,132506721845357),(1343,522480785271013458),(1344,65288746528717261354746001),(1345,4243215057748501389391),(1346,1094478076094898330),(1347,282280555275775397087943393307),(1348,9003105606939157643476),(1349,13097638680886774136866),(1350,1085494518957334697),(1351,127008291610831),(1352,1044962122311327951),(1353,1035947225669820618),(1354,14942313113000029519938),(1355,14698537158),(1356,8412701696994047139994),(1357,6937391252185562137352696987500616),(1358,208914927550524),(1359,8929206035155875651785),(1360,127007486197961),(1361,118210788769875),(1362,15772278926),(1363,13893156879),(1364,1026942225639629000),(1365,127006881923177),(1366,14698537105),(1367,15772278929),(1368,995348850271780896),(1369,8892389100502855794830),(1370,14430101705),(1371,103366643802266),(1372,100062068129825),(1373,15100985398),(1374,423370803787333661),(1375,436900846807416861),(1376,1058448728716075162),(1377,1094503917571096746),(1378,12214599734),(1379,126450683093025),(1380,1711427238203187229),(1381,8929233021562488848416),(1382,2028481148842970340620964043546658),(1383,13893189807),(1384,1026924631440031901),(1385,123615100291544634567647238),(1386,21475270688),(1387,1711543786435682336),(1388,14315123789751940145186),(1389,122407096840658888262115334),(1390,1026944424931295389),(1391,14905419600110645796898),(1392,102816485294234),(1393,819754099772031033),(1394,203417369460818),(1395,132503365746742),(1396,208914927550523),(1397,1035927981598785678),(1398,411078048925814595148352666896638757109794),(1399,188573224206392),(1400,128108541165735),(1401,1040428282691272873),(1402,47524262027944536291925330485001789464),(1403,1040450824424702118),(1404,132502896590993),(1405,1040455773166624934),(1406,1630433364417462314),(1407,8523422700980582056135),(1408,8523413693780991590574),(1409,1666447868322136114),(1410,8929260061856581927062),(1411,133605830852786),(1412,13651113095330943262802),(1413,129204025663563),(1414,1878064824006098994),(1415,423364756406353958),(1416,11437499272096421175334),(1417,125908511481958),(1418,977399330801049742),(1419,3652689537967054798854),(1420,1044962121573064870),(1421,1049465171444301974),(1422,8523413693780588937390),(1423,1612345848116092966),(1424,8855495625550381531290),(1425,1040450275608436886),(1426,118210788769881),(1427,1441184319505956881),(1428,8929210537655118815386),(1429,133055739773139),(1430,8486511180284925698087),(1431,1040450824827379878),(1432,126458401571015),(1433,13651680617611992547378),(1434,129207784546474),(1435,355810211233259542),(1436,12617969311018801094687),(1437,123155772080189),(1438,7563957791726800871560),(1439,927843788289327131),(1440,131953878859803),(1441,12986944728738331623453),(1442,1085496717980573866),(1443,51681006338090),(1444,19949416053143706691321862),(1445,1089970077414260850),(1446,96768768688283),(1447,927843787484176442),(1448,846779546095444138),(1449,98967590600734),(1450,1040455773099507878),(1451,1094503917571063974),(1452,1094503917638443174),(1453,102816753819818),(1454,101716571013289),(1455,121510666354899),(1456,1008919578712080442),(1457,131955220553745),(1458,842269349196808334),(1459,702645111263797276),(1460,981868288160776281),(1461,15101018170),(1462,12483035194),(1463,526977238139502632),(1464,4929195051999780401129336683053088),(1465,119857237205085),(1466,871575681714572170034147491857),(1467,133054732345422),(1468,7600878270131204579382),(1469,8486321992267675230262),(1470,1094495120404119727),(1471,127008760971369),(1472,1040432130981740587),(1473,1008926177124024410),(1474,131956429406352),(1475,121510666248348),(1476,972895731106365592),(1477,102816149790865),(1478,8892109854235006476430),(1479,1085496717980590253),(1480,120960977551517),(1481,12416573609),(1482,1085466478122246174),(1483,65289410570967669760229521),(1484,79171347406878),(1485,53332421566496),(1486,990912328639144093),(1487,599232500292505206097327014088),(1488,13355929156955920621615),(1489,119853277749278),(1490,1094503917571219657),(1491,8523233530552564129959),(1492,16174022686),(1493,3367548648892260790728930442054176270729756678),(1494,1085497268071956649),(1495,238055475044402),(1496,72544072590563283458965672),(1497,11812593830),(1498,8929075414271926919334),(1499,427413596380028176164827685574127175172138),(1500,55313927587465191147913240),(1501,129208119345182),(1502,1008921775722152029),(1503,927841582420713487),(1504,28723388447),(1505,120406858768467),(1506,73450914556265487358607560),(1507,13208386729564038815782),(1508,128106460790951),(1509,62265435742876078841724960),(1510,103916131229846),(1511,1695915),(1512,11812593819),(1513,1080990919329906854),(1514,129208053096635),(1515,8855504637700055998634),(1516,133055269216342),(1517,13355924648408021327914),(1518,130307833028780),(1519,968375087236792473),(1520,1094498966815842487),(1521,8966171564952333508777),(1522,13651113095330339184727),(1523,8412728729038313152669),(1524,1089970077414260853),(1525,124806650757288),(1526,8412557571359201657000),(1527,16242311285),(1528,111613048217770),(1529,1058449279075877039),(1530,1099011914909573335),(1531,123615100178952994213257234),(1532,990912328102273181),(1533,129207314825403),(1534,1085463728873414798),(1535,68915671624569631903293594),(1536,842273747780321437),(1537,123150604156945),(1538,1040432130981970075),(1539,1695815),(1540,132503433502889),(1541,1080990919330029743),(1542,1040432681274720431),(1543,69823878640316744065187990),(1544,63228227584060),(1545,73448811005867911578877978),(1546,1035941169831927838),(1547,11437499272096421175318),(1548,8375664084311025746090),(1549,1974367),(1550,133605361377451),(1551,15100739608),(1552,8154447287659701854406),(1553,8412728729038447370447),(1554,927840490828922958),(1555,8486430115490425069607),(1556,981870484633411611),(1557,708167594684214036332414230542),(1558,8265123242997524987979),(1559,96768767647783),(1560,8264979098121628237856),(1561,6862891406993494630427),(1562,69518842685763405895426071),(1563,1008905284121591904),(1564,1035926881885814886),(1565,8966144560948835467414),(1566,247616118481759394950677676038),(1567,828762948696719399),(1568,1441184869798633497),(1569,8265069139324829949967),(1570,4543799557155107736773363735101585),(1571,747786514375139103323181146126),(1572,126454038577185),(1573,1099011913835569335),(1574,6863017558368784269427),(1575,1396146124410445865),(1576,238047958810662),(1577,8117414155484147163281),(1578,127005875372207),(1579,117654254436385),(1580,86441553765684210439553055),(1581,1085494518957400239),(1582,59487374631711433399722758779116519462),(1583,206715971371081),(1584,747804643539490373091471999016),(1585,2028404384168196360188290884845583),(1586,1914089222441812010),(1587,16617317549038692323230089747301154833),(1588,113811266068650),(1589,1711431634102132781),(1590,133051376902172),(1591,100066027577372),(1592,16617195810009183558124995084640542726),(1593,103366643802269),(1594,8892357563210970554536),(1595,222849156487367541195838472198),(1596,232746933813729620145547165710),(1597,247607957051781782249547120646),(1598,1540282755446235158),(1599,51680335159311),(1600,34456821090472030252523526),(1601,4421998603743232982331565277667360),(1602,6494015106405159256204),(1603,8117414163180929892500),(1604,1711431636585504828),(1605,3468258127675641741329),(1606,113260167282749),(1607,108202661326189092844003375),(1608,14955417426364607916704153666395979791),(1609,203417369329699),(1610,1089984369185931361),(1611,97313087782944),(1612,3468343687822224572433),(1613,12215058489),(1614,65889777844154731103141894),(1615,83568722632727),(1616,86441664446142054620454934),(1617,240188780772735502077399400479),(1618,102814739865633),(1619,436899197607182393),(1620,15369650290),(1621,100065222270992),(1622,981863890114289680),(1623,12765583798203945533455),(1624,16107405373),(1625,1080983767805583387),(1627,806196014372839450),(1628,8929264565456276480169),(1630,3468397745862233817119),(1631,25233760344),(1632,792372905794208177751364730894),(1633,968375087236587571),(1634,819706813254729758),(1635,8043744286519219970071),(1636,16617195854582279560451134474103775238),(1637,1360181098864492558),(1638,436900847008981018),(1639,68915671624571281170735258),(1640,932333094333194376),(1641,6235720156976579199116),(1642,4908882930624119838829595729453088),(1643,1441283832623333408),(1644,770203506942509192),(1645,247617327739620402908436430882),(1646,8707655931444491026493),(1647,6863008500583537827867),(1648,66498483964537087903039633),(1649,720655664368648241),(1650,71334740847996841953042572),(1651,66196547657538609962229900),(1652,55617266144289887205113992),(1653,1094492919233421465),(1654,15052993577442286886978),(1655,16949685320931284633034605010952142854),(1656,8892389092256384262289),(1657,4243174508307478405146),(1658,1693410641006223415),(1659,13208332681419566997542),(1660,851283145185796126),(1661,113261912113209),(1662,927827291655487521),(1663,539769061058762446553242501160),(1664,72538648572195291275821096),(1665,792721505079361551),(1666,47524322946974777215977549222765658136),(1668,108203104088588605979025455),(1669,14352080346988189212690),(1670,10201341985),(1671,131953476337832),(1672,1080990360245231687),(1673,927825092632322126),(1674,981883686357368922),(1675,871575681714819895502048051232),(1676,1094503917571096749),(1677,837753100084912186),(1678,927827291655610446),(1679,871572052945076637018148790304),(1680,510087516991996268718086938646),(1681,8154384211972057055372),(1682,8523418197380820164758),(1684,792721505884709006),(1685,990912328639266973),(1686,1090003057527947320),(1687,129207784521915),(1688,5801308950768048489361797980348438),(1689,8265109735504090431638),(1690,8855477611151603654824),(1691,8043618171433854951451),(1693,708167594684214036332414230550),(1695,1040455771018895529),(1696,8855504637145870639246),(1697,1020128486429065528489942958112),(1698,1099011915513651410),(1699,67706708789827878559105056),(1700,1008892088639234076),(1701,1414162721943052317),(1702,15975362285431414972430),(1703,532359555190040806048942784538),(1704,133605831172311),(1706,100617126535337),(1708,1094501165839081626),(1709,136129065564588679443580005906813687185440),(1710,16106922017),(1711,1094501165839081629),(1712,8966153550553756213281),(1713,11807006180546370543648),(1714,1026941125121343645),(1715,792729752423342225),(1717,1966177),(1719,102814739316764),(1720,103910358843423),(1722,118761349890134),(1723,115458788040793),(1724,532343536812241440017150631962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86450881f918b9 0x2b542438309042e 0x18e43fc82e5147e 0x1724463898910be) (w 0x9fc432838b0b56 0x169a62ec7fd0abe 0xc2456f8591152a 0x18e41728a3f15aa)) (q (w 0x32d6221885f0d96 0x1fe43e380b518ba 0x29f262ec7b30eda 0x164468285a51636) (w 0x1b2c2e38447042a 0x215c6418a3f09ee 0x30243a982e510be 0x1ecc39e8b7118ba))) (q (q (w 0x35ac1e980550ffa 0xf4e0178b2880ab 0x1fbc3b586d70fe9 0x195a39ec415024a) (w 0x15ec5bb87d30ef2 0x1f4c3bc8d5a8fdf 0x1fbc2ca856906a6 0x1afc65f88c70d76)) (q (w 0xaa441c8219042e 0x1fbe42f86390612 0x29f258dcc97041d 0x29f62ca85a50a1e) (w 0x1fba1e9c3d305ad 0xb5c16d82dd046a 0x11cc1e1837f005e 0x2d4432847708e2)))) (q (q (q (w 0xa458d47ef80aa 0x219423b84730392 0x1543f78ab705ba 0x169c56688388fdf) (w 0x1fac5ec8ad505ba 0x10dc1e9876b0f8a 0x217c36586390886 0x2b2c1178c848ed7)) (q (w 0x27f44a98b4b0e02 0x11cc1e184771232 0x9c11a824b08ea 0xb540e1802f0042) (w 0x1aec6b584bf05ae 0x1543f7876b118e 0x1de432b87e48ed7 0xb6c11a85690fa6))) (q (q (w 0x11cc1e1837f005e 0x169423b84e908e2 0x231c35d86cb0b4e 0x85c10c859110be) (w 0x1dac16e88390612 0x15405a885f0c72 0x304464a45698fde 0x174014847308ee)) (q (w 0xb740e48af91636 0x1546b58569156e 0x19dc52b873c8ad3 0x217c35f8cbf10ae) (w 0x218232bc3c3016a 0x21941578a390b42 0x27aa2d0c85f0c72 0x1c74391870f0e0e))))) (q (q (q (q (w 0x32fc05585a10e1a 0x195c582885f0d7e 0x2b322d0c569016a 0x1dcc3dd8a7b15aa) (w 0x11dc2d084708caf 0x255a2d0c05510ca 0x2c243de470f9562 0x169c17287bb0f82)) (q (w 0xf0c23b873d9ac6 0x1b2c31c847508e6 0x1dae46386bb10be 0x139426989eb0f79) (w 0x254c2b2814f062a 0x1f4c3bc8cb48fdf 0x195a4abc7c1103a 0x15943f7831509ca))) (q (q (w 0x110c6b1873d12ae 0x1aec42f86cb0c72 0xb9468d4565918e 0x35dc23b80ab1822) (w 0x255c2b283c308e2 0x11d239ec43702d2 0x358c2d147ef8706 0x150423b86cb0c72)) (q (w 0xe0c42f853708e6 0x2d426f85a10e7a 0x20e22d0c0550ad2 0x191436985c118d6) (w 0xf0c53f8151062a 0x165465f847106a6 0x1b2c23b82a9055a 0x217c43289bb0d7e)))) (q (q (q (w 0x2c7c54a473d8af6 0x6cc106815502ca 0x163c1b1852f035a 0x29f423982ad0b3a) (w 0x25e423b8ad50612 0x18e435f86cb1312 0x231c4fc8865042a 0x20a41728a3f10be)) (q (w 0x209440e87d30ef2 0x1684387873d0f82 0x1c3e6b580550ad2 0x83c10a8a3f169d) (w 0xa4017837f17fa 0x137c4cb876a8e7b 0x15a42d0870f0e7a 0x29fa2b4cd6b00aa))) (q (q (w 0x1c7c4ea84d30b1a 0x12fc68d88370e46 0x231c4c488570b8e 0xcc432b45a1888e) (w 0x1eba32bc30f02d2 0xdfc18787690cb2 0x32fc209834b0cae 0x219431c86bf0cee)) (q (w 0x10dc22d885f10ae 0x1cf232cc0b502d2 0x356432c8d6b1ab2 0x11c423983c307be) (w 0x196602a85690abe 0x2bd426e84991415 0x5a41ef84270fde 0x10bc21b84470b8e)))))) (q (q (q (q (q (w 0x15a46ac886510ae 0x15632c847700aa 0x111c66a8bb9084d 0x2d4432842f086e) (w 0x15a606680e116e6 0x1f9c32cc9331005 0x15a45b983e71232 0x15a602a84bf01c2)) (q (w 0x111c6bb8d0502d1 0x1b5c401470f886e 0x22ac65f87c70ffa 0x171c096885f0d7e) (w 0x15a405a859310ae 0x2f2a096c055019a 0xac0708af9075e 0x4b402a802d004a))) (q (q (w 0x244439945699ad6 0x22ec6a44593886e 0x109c05587150e46 0x3845a682150b26) (w 0x4b402a84bf0056 0x15a62b48447085e 0x2dcc25f8d790cb1 0xf9c0708b731232)) (q (w 0xf9e02a80cd0ad2 0x15a61f388ab1159 0x17bc08988ab0ea5 0x22c0558d170d26) (w 0x3342b4887f0ce6 0x154015812d15f2 0x17946a145699ad6 0x21fc3398d050156)))) (q (q (q (w 0x15a421b844702d2 0x4b402a802b15f2 0x1cfa096c3e71ad6 0xb944cf81b513f6) (w 0x2f2a1f3c4bf1a8e 0xf9c05a8af910fe 0xf9e066802b01c6 0x29d448f456981ce)) (q (w 0x2be45a68149042a 0xf0c2d08565016a 0x217c5dc86391aee 0x5a4223842f019a) (w 0x38c01584bf086e 0x35ac09680e70ad2 0x257c02a412d80aa 0x20fa096c12d09be))) (q (q (w 0x2744583456583a6 0x15412889dd0056 0x2dc22b4c4dd025a 0xcde2b4812d066e) (w 0x15a42c9c8ab18b9 0x11f46a745a1825a 0x16ac2f78d050cb3 0x317419b8055019a)) (q (w 0x16842238569025a 0x32b443f8b748b43 0x1b5e42f88650d12 0x341432c8a3f0f65) (w 0x1b5c22385ab0bde 0xac57c820f042a 0xcdc02a80cd004a 0xcde2b48d6b0b42))))) (q (q (q (q (w 0x15a40b4843707cd 0x35446b58055066e 0xcde09684dd066e 0xbf40ac8b5b1365) (w 0xac07088f5125e 0x164a1f3c251005a 0x1541f38169086e 0x26822b4c12d066e)) (q (w 0x17bc3878d050ade 0x22ac223895f0b56 0xcdc2b483e718ba 0x2aca2b4c055025a) (w 0x164e01680250056 0xcdc6b580550ad2 0xedc32b8a588ad3 0x11dc68e8cbf08da))) (q (q (w 0x219442488d70c82 0x5a421b88c70b56 0x258409445a1954a 0x11b4254832307fe) (w 0x14f42a585a107be 0xb4012802b01c6 0x15425f83e7016a 0x15a409683371ad6)) (q (w 0x35ac02a83370b26 0x1d7423f874e80ab 0x9ac08587530e8a 0x1d7425a874e825b) (w 0xcde3a98ba304d7 0x27e447e812d025e 0x315c42f86bf197e 0xc400a89da825b)))) (q (q (q (w 0x4b45e7805900ca 0x34344508139006a 0x315a096c11b097e 0x4b602a812d086e) (w 0x1d6c3b08a830e9d 0x12aa1f3c12f0ea6 0x1d843a5857b05ca 0xf9a23fc12f0ea6)) (q (w 0x4b462b8437155e 0x4b602a84bf1142 0x12fc450812f1729 0xac412b829487cf) (w 0x1a44f783e71802 0x19cc01a8bcf00b2 0x4e425f88a10236 0x35ac0968d0d0156))) (q (q (w 0x329423f412d80aa 0x1ada096c055025a 0x1e434a883f055a 0x6d43f48545133e) (w 0xb9442f86bf197e 0x5c410b88de852b 0xcc41db80a71446 0xa543ae8aaf0e9e)) (q (w 0x16a42c38585071a 0x1b2c5d182e50956 0x184c46388d710be 0x1d343a984370b56) (w 0x5a4097874b0e8a 0x12fc450855f04fe 0xa565638d0d0166 0xd8c1e188631131))))))) (q (q (q (q (q (q (w 0xf9e23e86d908c2 0x6d43f485450405 0x176c29b420385ca 0x229c1b18171066a) (w 0x1d3c1e183b708be 0x80c3ae8aaf1132 0x36c2c385850a82 0xb941f384ab0b52)) (q (w 0x217c365855f1746 0x16ac30988c71312 0x1d5c3a989f911fa 0x4bc3a587450e9a) (w 0x343413f82950156 0x15456384bf1142 0x4b402a80b51ac2 0x21441bc8a98825b))) (q (q (w 0x333c0b1420388a6 0x268412582031502 0x11dc60842038156 0xf8c1e98b9d05ba) (w 0x4bc3ac82030ec2 0x12fc450803519ce 0x80e09c811b1a1a 0x1d3a14ac0ab1341)) (q (w 0xf4e1958331152e 0x13fc18285610b31 0x29c0038171040e 0x10dc1e984170826) (w 0x29e09787450e9a 0x184c053829502d1 0x16ac35f88d71312 0x4bc3b0885f118e)))) (q (q (q (w 0x228413f820304ae 0x2b1c68680b3097e 0x29e02a812d016a 0x11d41c184dd1415) (w 0xf4c36e84128407 0xf7c0b48437025e 0xd467382030786 0x12fc4508d0d0236)) (q (w 0x4b40538ac70272 0x4b409c80e300aa 0x134c5ed40a780aa 0x80e35e84a0825b) (w 0x8ac09c811b1acd 0x15425f88a104af 0x2ff202acd6b014e 0x4bc3ac429580b6))) (q (q (w 0xf9e1158d6687a7 0x234a1e3c3cf078d 0xb121e7c8c105ca 0x18fc319830910de) (w 0x1586093871088ff 0x12f63af84bd0fc5 0x1d7a2b4c11b099d 0x1d7a25dc1690976)) (q (w 0x21da25bc801096e 0x39c59445a18842 0x18ce40d83288bb7 0x108a32bc44f153d) (w 0x39c23945a18b42 0x16b425d465986f2 0x1a2c65c44bb8032 0x642d684bc8d17))))) (q (q (q (q (w 0x176a36bc883097b 0x306c25b45db86fe 0x253236bc6d7096f 0xcec31946d9993e) (w 0x12542d684cb1842 0x1b5c25e80190926 0x284a00cc4b70976 0x125635e8a0b01da)) (q (w 0x12de19d85a11309 0x271a17cc4ed05f1 0x5bc41144bb87ba 0x1e4425ec7a9114a) (w 0x1b5e57f882c8c67 0x22236ec1c915d5 0x22606280c904e6 0x6447e84611001))) (q (q (w 0x9ce00c8cc4818b 0x1c3e09581210dc5 0x118239eca090ea5 0x26fa3b5c01901b2) (w 0x643aa870505ca 0x1f9e17282728f23 0x202a136c26d0fb1 0x28ac06247ef825e)) (q (w 0x4bc3a940c58116 0x20de3f7875c9053 0x21be3a981210e69 0x2192456c1270e05) (w 0x25ec3af48d38032 0x32dc60948df9002 0x1af425349198032 0x247e25684db0732)))) (q (q (q (w 0x1282497c019147d 0x12d2499c3210646 0x1a7e34f894d9372 0x219427b88e514b9) (w 0x8224abc01913f2 0x25ee00c816f0c22 0x26e61db85431461 0x80a4e8c8290fed)) (q (w 0x80e25684db0732 0xdac0558a2b1381 0x1d3c3ae87910fce 0x36448c44ad8eaa) (w 0x12b617284ad0f23 0x36c2c289b90b51 0x1cf448c84ab11ca 0x1d743ab855f13f2))) (q (q (w 0x102c3aa87e78032 0x11dc256826d05ca 0x12b623b82e50f22 0x1dae06c88bf0ed5) (w 0x77427c858f1151 0xedc4538a23066a 0x262406d85850b52 0x12ac4e0864111ca)) (q (w 0x16ac4fc88c71232 0x1d343a2874f0eb6 0xb943b587550eae 0x13440d6858f8032) (w 0xe641ca85370a7a 0xf0c1fc84a1070a 0x12b429082030252 0x12b62d6893308ee)))))) (q (q (q (q (q (w 0x1d4c41482e512ad 0x11dc256876b8fee 0xb9448c44ad8b5a 0x26e6256875e917f) (w 0x162a491c92314b5 0x36445f49d584b2 0x200423b89b913b7 0x5ac14444ad895a)) (q (w 0x276c3a742a38546 0x22b609088ac9373 0x1f9a4edc4cb0959 0x255a3f3c75505ca) (w 0xb943ec874f04da 0x22fc06c87e693d7 0x11dc4f5840b0fcf 0x11dc3b589db0406))) (q (q (w 0x26e43eb476b93b6 0x1fdc4148864917f 0x102c45f87e71373 0x27da3f3c019085e) (w 0x1f643a7826d079e 0x1d521e7c01908ee 0x28c42c747918f22 0x36c2758585076e)) (q (w 0x157c3c889190956 0x13440d6840b05ca 0xf3c29085370a7a 0xe641c2842f08ee) (w 0x11dc3f389b9072a 0x12b41ff84a1085e 0x36e00c876b13b6 0x1c7a1e7c8df104d)))) (q (q (q (w 0x1e2c347880b13d2 0x2192256c01910ae 0x163e00c87f716d2 0x13b40ad84ef0c09) (w 0x1e463c588268ed7 0x4e439b81210ea9 0x1f9e11582108273 0x2c7245fc2a90b71)) (q (w 0x280c38848df89b6 0x277412886aa9233 0x26e62d684a28d57 0x273600c8c9b1399) (w 0xabc4e4879b0c75 0x1d04390875f1966 0x4cc39249db8032 0x1cfa099c8ad0e0a))) (q (q (w 0x118406987310f16 0x6439e89f911fa 0x22b665889cc88c3 0x27364ff829105f9) (w 0x94447a82dd13b5 0x36c4dc87bf115a 0x128a456c13308ee 0x3144de49db899a)) (q (w 0x9cc659801913f2 0x26aa062c4771962 0xa644f4c42b0a0a 0x114406282510156) (w 0xf0c23040c58946 0x11445c380c50252 0x26e406d87bf115a 0x1d7a062c4770946))))) (q (q (q (q (w 0x314230c7410242 0x340c08a40c59372 0x3c42f782150dd6 0x1d2c06985ab1072) (w 0x6439682f10f5e 0x3c4090874a81e3 0x36c39684a70736 0xe6e1fc8a1a81e3)) (q (w 0x247c1cd89db01e1 0x3c65c384a3018a 0x3c4456c1cf0a79 0xe6c2538399072a) (w 0x3145c384a3123e 0x3144dc8800818b 0x3c62d68800818b 0xe6e49983ff08b1))) (q (q (w 0x30c222ccc7316c1 0x11dc22c814118e6 0x16b407c811b01b6 0x24456d44a3818a) (w 0xc34698811515be 0x132434986410bde 0x255c68d82af05da 0x1d2c09b87b50e1a)) (q (w 0x643b387b70f5a 0x1f646898918894f 0x2d410a89669233 0x2eb40b1491f8032) (w 0x1dac48f81c30aa6 0xb540d6824f04a2 0x36c0258b6105ae 0x3142d680f501f2)))) (q (q (q (w 0x12b248fc019016a 0x9445c489190786 0x247c0a084a705aa 0x3e408d80db08ee) (w 0x2d406285ad01ea 0x1bca253c0190946 0x163c15081410d2e 0x129c3d98a850f3a)) (q (w 0x36c23b84a3016a 0x16b407a80f90236 0x1162251c019018a 0xe6c0a080f901b6) (w 0x116625180c50b5a 0x1bd2253c0190c21 0x6b4102821b1156 0x10bc5b084a705ae))) (q (q (w 0x1fda253c019016a 0x2d402584a710ca 0x10bc1cd814108b2 0x46c06d84770946) (w 0x3142d680f501f2 0x35c25a40f58032 0x110c34083b51462 0x22ac5e0878b087a)) (q (w 0x11dc205874b01f3 0x1ed41cdc7b70abe 0x1d2a22cc7bd0b5a 0x1ed422c84a3825e) (w 0x116606d85ad0f5e 0xf0c32e808b0851 0x1243c586db1932 0x202c3aa86f506d6)))))))) (q (q (q (q (q (q (q (w 0x319a214c0190fb2 0xbbc10f843d0886 0x255c4a588ab05da 0x1da43a787990dde) (w 0x129e00c87db0f86 0xee437e86f701f1 0x12d207cc4a71732 0x23f404f858718e2)) (q (w 0x10bc430821d043e 0x10a44a589f91932 0x1d5437a879f11ce 0x1f243b787d91016) (w 0x6420580f9100a 0x16b42af847701f3 0x2ac0ae8be08853 0x9440bf829914da))) (q (q (w 0x31ca0aec4590852 0x217c31c830905ba 0x2a1a214c01911ce 0x1cf419b84a7887a) (w 0xb744ab43378eae 0x23f419b84ad98e6 0x22ac4fc83b5076e 0x6423b84290abe)) (q (w 0x163e0bd8bb28853 0x163c67c8957186d 0xbd417982dd08ee 0x574308c22b18e6) (w 0x57606284590b5a 0x163c0b183d3186d 0x8ac63982f305ea 0x16b422c815d1142)))) (q (q (q (w 0x18445c1415d818a 0x5743d987f71052 0x57606280db0b5a 0x1a7a22cc5ad16c1) (w 0x86c128860b019a 0x202c37a875501f2 0x163e025855f0fb2 0x347c05589e9134d)) (q (w 0x219442f842f0d12 0x163c07c801904a2 0x16b400c855f016a 0x57406d847708b2) (w 0x644a6811481f3 0x1ebc1cd87bc88b3 0xe6e06d85ad0f6a 0x1ec04f8ad718f5))) (q (q (w 0x2cdc22c88e50c72 0x252c4fc885f0f16 0x202c3aa879f00a6 0x20143e4876f0fb2) (w 0x35c685458f8032 0xbb46bc836915b2 0x13dc4a5843d0886 0x1d3c67d879910ca)) (q (w 0x1f6c3e187690fc2 0x2d42c7855f0816 0x23f419b43698032 0xed41db886513f2) (w 0xf0c21243378032 0x641b5878b0752 0x182e21e8a30884b 0x10943ba88150f9a))))) (q (q (q (q (w 0x171c045811501ae 0x10bc1a883b50cba 0x1b6c42b8b37091a 0x14c2af840b10ca) (w 0xda419b84258032 0x2d42c7855f0816 0x6423b815d0b5a 0x8bc0d28062866f)) (q (w 0xb6c0b1802717c6 0x3dc17980fd05ea 0xcdc12888f114ce 0xe6c07c80f5018a) (w 0x18e456b8cfe80c7 0x10f422183b511ca 0x27e442f8219042e 0x643ce894b10ca))) (q (q (w 0xb744ab875281f3 0x1e143d980f914ce 0x18c3eb85ad0fee 0x18e0ae80db08ee) (w 0x275207cc4a30f69 0x108c2ba8c8107fe 0xa24195823502da 0x14c08583a913e2)) (q (w 0x19741e184b50eaa 0x1b6c3c588fd0b86 0x239c1b589f9118e 0x1f243ec880b0f3e) (w 0x2d42d6855f08ee 0x2406e40fd8032 0x22c19582890752 0x1d143a684270846)))) (q (q (q (w 0xe1431b40dd8032 0x374217885110c2 0xf0c25a83b700f6 0x1e2c47e85c30cba) (w 0xa844fc88c70db6 0x1d743ab874906d6 0x64686840b025e 0x157c23b876b01fa)) (q (w 0x36c2d6826d01d6 0x376062815d00c6 0x67c45081a51269 0xbd416d816317c6) (w 0x23c453380f705e6 0x3d407c80dd04a2 0x36c06285ad00c6 0x18e03185ad13a2))) (q (q (w 0x3763d7878b0f79 0x12b43a740f588ee 0x1e2c40540fd8fb2 0x3f4205842882bb) (w 0x36c2d680c501ea 0x137435e8a0b0786 0x148a07ec47700c6 0x31407a80fd01c2)) (q (w 0x1af406d8a0b0786 0x1fba07ac06309ba 0x3f6136873d0f16 0xf0c23b85ad01ea) (w 0x18c26e86bd1416 0xda4212815c81eb 0x137450583c30e7a 0x13743558019016a)))))) (q (q (q (q (q (w 0x3d406e85ad01fa 0x36c23b8a0b0786 0x37603184dd0d7a 0x16b43fb88290959) (w 0x232207ac4770ea6 0x169c124851303be 0x15e412c85971402 0x8d403a8573160e)) (q (w 0x1afc2e188a50512 0x231c150816f11ca 0x1aac3ce89f910be 0x157c23b80f50f0a) (w 0x1ecc3b687f90d7a 0x137406e80190ffa 0x18e06280db00c6 0xf0c23b87910fc5))) (q (q (w 0x1274265892301bb 0x31403185af093e 0x3f607b836c81eb 0x32820aec1c30d99) (w 0x1ea43af87210126 0x3d440041a58032 0x37450540f580c6 0x18c07a84dd0d7a)) (q (w 0x299a031c0631002 0x1b4a06ec25101fa 0x1fb432785f907ea 0x13dc43283b5087a) (w 0x26241db874b025e 0x11dc3ca82a1118e 0x1ebc3b385210abe 0x1eec3da87ad0f6e)))) (q (q (q (w 0x6406d80630406 0x15600c805481eb 0x16b410187b501ea 0x36c3df80db00c6) (w 0xfe41ff812881b7 0x85416e8b5081eb 0x5c06540fd8612 0x306406e856f1712)) (q (w 0xbd459082db17d6 0x31cc07b82f301f6 0xbe44ca8329099a 0x31424e849f0b5a) (w 0x23e200bc0630396 0x1282065c399072a 0x24cc10180cb01ea 0x5e06d8063002e))) (q (q (w 0x136c3b588df0929 0xb6c07b82d28197 0x14c11a8209035a 0x1ea43af84bd02de) (w 0x2d406d87e31046 0x1b6c2e288c70b86 0x18c00b85ad0196 0x269200bc019018a)) (q (w 0x26d46af40cb8542 0x36c03180c5002e 0xe641ca88ac802f 0x24cc06d80f50942) (w 0x5e03180170406 0x18e0b78c350eb5 0x1ea2062c04b0409 0x328206dc82302de))))) (q (q (q (q (w 0x1b9206ec01911aa 0xc3209ac725026a 0x191c35740fd81fa 0xbe655c879e8407) (w 0x4d2167c019059d 0x3d45cf41358e1e 0x2f9c5324337802e 0x64361436995ba)) (q (w 0xa6c11a8944870b 0xe6e0bf895b0532 0x45a089c0190225 0x6420941178032) (w 0xfe600c84c887eb 0x46208ac0190229 0x6423141198032 0x109600c845e8827))) (q (q (w 0x106220bc019082d 0x6420a44198032 0x10a600c8464882b 0x1a121d4c0190751) (w 0x6442e445f8032 0x119600c884488c7 0x23da246c0191221 0x644dd44958032)) (q (w 0x128e00c89d28943 0x217a256c01913e1 0x6443044bd8032 0x148e00c85aa8993) (w 0x27e22c7c019118d 0x6442b45ab8032 0x184600c86da8bf3 0x2942164c0190591)))) (q (q (q (w 0x644de46378032 0x1a1600c89be8c8f 0x2a6a05ac0190169 0x645a346978032) (w 0x1aae00c8abe8d3f 0x29fa2abc0190aad 0x6417d46af8032 0x1b0e00c8abc85f7)) (q (w 0x30aa366c0191401 0x6460846db8032 0x18be00c862e8e1f 0x1fa23b5c0191295) (w 0x6441c47858032 0x1e6e00c879a8f23 0x328a3e6c019161d 0x6446e47e98032))) (q (q (w 0x14ce00c85329053 0x333241cc01918fd 0x644cf48458032 0x217600c8c7c90af) (w 0x20f242fc0191915 0x6465e483d8032 0x219600c8cf290c3 0x31e2456c0191a59)) (q (w 0x6469d48c78032 0x235600c8b429193 0x348235bc0190d6d 0x6469848dd8032) (w 0x23de00c89fa91bf 0x2762092c0190249 0x6445a49118032 0x29e00c80a6916b))))))) (q (q (q (q (q (q (w 0x27d248cc01914bd 0x64650491f8032 0x6600c867e9247 0xcda33fc6810bf1) (w 0x19dc20b4337933a 0x1c4c36c87489267 0x18361b5860c8db3 0x832389c8d90831)) (q (w 0x1b5461948d995e2 0x12408b49458226 0x25360e5895c9297 0xda24aec0350201) (w 0x11143274369892e 0x16b4415443f887e 0x25c44178114888b 0x153c01d496781a2))) (q (q (w 0x25c606881148077 0x251a4cfc0e517fd 0x24524d2c3ed00f6 0x814039800d0316) (w 0x184c08b8115040e 0x6aa0c5c2610bde 0x6ae0be85190566 0x1904186818b0615)) (q (w 0x2dc03881128317 0x184c6604071811a 0x4bc3b049158c82 0x26e62e385f8936b) (w 0x111440749bb8232 0xa403249b5936a 0xe740148068937b 0x274e47285aa937f)))) (q (q (q (w 0x275608080c100d9 0x12f441849d9807e 0x276e0ac851e9063 0x10a24f4c47d0849) (w 0x5fc28649eb91fa 0x27c6234820e93df 0x10a24fac3cb059d 0x8fc3df49f78796)) (q (w 0x77c0eb82c693f3 0x1e2625e878893f7 0x311c3dd88290f29 0x27fe1e5841893fb) (w 0x232646489450f65 0x28624a2c6bb0b1d 0x72c07e4a01846a 0x178609385e09407))) (q (q (w 0xea2504c6770831 0x104632f81190822 0xf2c50dcb0d0b55 0x120466484289457) (w 0xccc19688fd0906 0xdac34385ab0f16 0x13ac27286ae9463 0x5340a88530947f)) (q (w 0x28fc1878a3094a3 0x25e452883cb0d0e 0x462343c36b0b56 0xe9c20c4a3180a6) (w 0x148a1d3c4290232 0x127c67049c39386 0x28fe23e83f8893f 0xca2528c82f0225))))) (q (q (q (q (w 0x14c08a4a578ba2 0x296e356861094b3 0x16ea0c2c1850419 0x9742dd4a5d80ea) (w 0x289e0c98a2694bf 0x10a2532c07901bd 0x29f61e58a7586d6 0x29fe3ce87990f4e)) (q (w 0x1d4c3ae8a7d0ec1 0x274c2d44a7d8e9e 0x1c0d98948950f 0x171c3238115058e) (w 0x2a6e2d588c10bf2 0x10c621884350c9d 0xcc4499c9330bf1 0x7641328948953f))) (q (q (w 0x1c405b8191000a 0x1608b80b9061a 0x1b32038c2e5150d 0x1b6423240b78af6) (w 0xef43f640b99936 0xd5c55441918776 0x1a42132c3af0762 0x9c414946918242)) (q (w 0x5e440d8bed1a1e 0x45402186b48d9b 0xa6c4e486390bca 0xb2c3af81210526) (w 0x1b3417a8741019a 0xa4c11a8b328597 0x1aec32083090536 0x118416e858f0a46)))) (q (q (q (w 0xb2c4d484df0a72 0x1b340f881e505ea 0x1ad655b82cb82fe 0xb3c1958aa30fe5) (w 0x209c242855713ea 0x384400894d0e82 0x334411816501ce 0x5fc26f882b0d6a)) (q (w 0x1b360de82cb111a 0x206c3668bed11e5 0xb2e35a82cb02f2 0x7ac68746b5852e) (w 0xb2c138820d16ba 0x2ada35ac6b50392 0x72435a8213004a 0x1418442cb8596))) (q (q (w 0x1ad65288308800b 0x8540908a510615 0x3343af82dd169a 0x22c16d80e10e82) (w 0x4ac22f46cd8596 0x15c10a86ff0ebe 0xa3c109820d0086 0xb2c04582dd0d9a)) (q (w 0xb5c14788e88d9b 0x72416586cd05a6 0x2b7400a8cd08597 0x20c24f8455099e) (w 0xdfc5c346cd82c6 0x9f616d827c91d3 0x9f414789650161 0x19fc212427d818e)))))) (q (q (q (q (q (w 0x5a44da886f0796 0xac413489650aea 0x58c017821304fa 0x3b41948403080a) (w 0xe5413288e9133a 0x16c420836308ee 0x19dc2fc40ed8d9a 0x1152366c3f504cb)) (q (w 0x3b426788e986ea 0x296c29840ed9082 0x23ce22a84ce8a63 0x12cc20b8cc70ea5) (w 0x3b643f80ec9293 0x1e22474c8e91081 0x100c202827d0536 0x19400a8add0652))) (q (q (w 0x3b45e780230426 0x2104267839510fe 0x88c10a88e902c6 0x1cb2076c22700b6) (w 0x9f63928735106a 0x20d63d9886f1121 0x9f4420c0d30825 0x16ac32088fd106a)) (q (w 0x20d63af829b0a46 0x232413e884110dd 0x148c2d585ef11fa 0x1d7c41a80c70116) (w 0x101411881eb17e2 0x133c56e832908ee 0x19422a80150b5a 0xa4017802306ea)))) (q (q (q (w 0x218c1bf836301da 0x200406c87be81db 0x9f61c884c28463 0x7c42a944058b4a) (w 0x154e2bd856688ab 0x2bca164c23f0591 0x233c53c48358452 0x14ac3e74841982e)) (q (w 0xf5a448c311062a 0x23a620b841907d6 0x2e5a4a6c1dd04f9 0x65c44449658282) (w 0x3452528c1cb041e 0xea252dc2b30562 0x92c1494a8780a6 0x1c4c4894aa38562))) (q (q (w 0xb743c847138146 0x26b463a820c9563 0x25fc06249ad8496 0x1c5c0938754818b) (w 0x246c4044ab39a1a 0xc2c45c8c889237 0x234c5e184149173 0x27fa55cc58f11ae)) (q (w 0x7244d649ff8662 0x2afe5d18754957b 0x24164918905150d 0x4e445080e112b9) (w 0xf4c4034acb8236 0x2b361a0816887a7 0x24b607380e11259 0x2bec4c6838109c1))))) (q (q (q (q (w 0x2bc60e58538931b 0x225242ac85507f1 0x11f43f44af59372 0x6644a081628fd3) (w 0x2c2604c841695ff 0x58a586cbcf1351 0x224c3174b0f9aaa 0x140c28d48938c8e)) (q (w 0x2c1c07389de8a07 0xbc00c451b84a2 0x2a8c179808b19fa 0x16b43ec87d5086e) (w 0x660738a851352 0x645f582b317c5 0x136c4d48a8503ca 0x16b43ec805501ce))) (q (q (w 0xbd453340198a36 0xacc2998beb0e62 0x9b4469451b8536 0x11f43ec87d5086e) (w 0x16b43ec80190fae 0x2c6e1e183f48033 0x225c46d8c4b0656 0x272c61286390af2)) (q (w 0xb7417a82f31472 0x4f4128805514ce 0x1c4415785330e62 0x1f643ea84370032) (w 0xf7c5ce40198b5a 0x1a1423b847d0fae 0x14cc3988a6705ba 0x2c92342c447055e)))) (q (q (q (w 0x2c1c14c851b0a0a 0x1c446758bdf0156 0x1f6400c80550d0a 0x2c3200cc5ad04a2) (w 0x6600c851b90fe 0x1f8a2b0c5610e9d 0x2fac47740198032 0x9444d481e515fe)) (q (w 0x620ccc2710332 0x66454240198a36 0x66612882930532 0xfe20f2c2cd1699) (w 0xcc458d42cd886e 0x7a627881e88a37 0x23441ef8d2509b9 0x225e0e28b448d0b))) (q (q (w 0x127a0d5c22f0355 0x51c076449f828a 0x3d619180f481db 0x259a0dcc14d0371) (w 0x139c51348ef8242 0x269618989a492cf 0x25224ecc14113b1 0xc4c1e349498816)) (q (w 0xf9e0a083e6878f 0x11c10d883b0229 0xe1621b83849077 0x1d221b6c0e706d9) (w 0x85c4b34a278542 0x22de45b82cc9473 0x1b02467c8cf1149 0xb9c4404a859072))))))))) (q (q (q (q (q (q (q (q (w 0x1094066899885cf 0xd6428148818852 0x140e2aa8a1c86b3 0x266638a80930f39) (w 0x7e074801f0211 0x1eba074c2af0e19 0x2bfe3a787d701b2 0x45253ac0d914e9)) (q (w 0x19f236dc6db1a6e 0xd8443e467d832e 0x21f612d8c8086c3 0x2c3608d81050271) (w 0x1ea258dc2a10f29 0x19c5c24b1d8542 0x2c7e34785f880cf 0x29e2200c4010b15))) (q (q (w 0x17046764b218542 0x2ca66218754964b 0x1d7c5a1c0530fc5 0xb94178872c968f) (w 0x740128106969f 0x7e00f8102803b 0x259a083c47d0fad 0x8a463a4b5b8d2a)) (q (w 0x2dd619883f496e3 0x2cae2398b2b08e9 0x2e0e0bf81cd0bf5 0x7a629b81e90a7d) (w 0x1f8a29fc37f1ac9 0x28c3ad4b859a22 0xe0c2e54b898f4a 0x2e5602183a88b97)))) (q (q (q (w 0x2e225cbc38310e9 0x10541fa8b3916f2 0x1e425bcc3f5182a 0x33b41fc4b899302) (w 0x6e60e981b8973f 0x170404081db01e5 0x20618f864f0ba6 0x1242079cb6f0a59)) (q (w 0x18ac29141db8722 0x2eb62d6875e8ba7 0x2ece5c5822b0ebd 0x34da33fc67f0969) (w 0xb8c3984bb99852 0x2f660da87e09797 0x215a208c5c70821 0xe2c2124bf1836a))) (q (q (w 0x300609586f297ff 0x27aa608ccdf0f39 0xdac2d585f90822 0x10ec38249eb80a6) (w 0x7bc0f3888c9827 0x7be4c3801683cf 0x22361c3838d0a55 0x109a60ac5ad1141)) (q (w 0x1eea60bc3db089a 0x1e9a60dc7bd09a6 0x197c1d44b7b96f6 0x30a632e86109843) (w 0x163c2948989191d 0xcc461483a912f6 0x181e30381ba9857 0x215a619c9b90229))))) (q (q (q (q (w 0x1d7a11ec62f047a 0x21da61ac6ff0256 0x2e941944c37867a 0x9dc08247818f02) (w 0x256601a895884ef 0x62a5d2c9450ad5 0x1faa621c21b008e 0x13943fc881d17ca)) (q (w 0x10dc1fa47eb89d6 0x3006600875297cb 0x11e37f80470ebd 0x311e0d682150f99) (w 0x1c82621cc430a45 0x17863af82310bc2 0x20be53c882f0da9 0xc34184821519b9))) (q (q (w 0x315e1588ce89897 0x1040fa83990209 0x7d602e86dc8083 0x1cea1ccc3990ab9) (w 0xc236ec7590242 0x21fc1ba8037179e 0x8c1d74c5d80b2 0x46c02c80ed00d2)) (q (w 0x1b7409a81330272 0x11dc2398b728dbb 0x31ae021846298cf 0x148a119c1590465) (w 0x8d40128213175e 0x2d3c0e488f505ae 0x2d3a5d7c72b05ba 0x2d2638c2dd14ce)))) (q (q (q (w 0x1cb439f8c7597e2 0x940738ac31212 0x154066802d0056 0x1d0463885ad0e6e) (w 0x270c54a85ce98f3 0x2d43968349125e 0xf7448489a90652 0x2ef4017802906f2)) (q (w 0x11dc5b98c7908e6 0x1cbc39387390e76 0x31c42d6873700aa 0x23045db45cf8e82) (w 0x16ac49789c30a8a 0x2d439681b500e2 0xe0c48489a90e7e 0x9fc39c802f0052))) (q (q (w 0x157c2d6873700aa 0x31e42e7874118e2 0x2ef621b88d2976f 0x31e45db89870e66) (w 0x173c3a085ad0e6e 0x270c65388d28e67 0x31c42d68737176f 0x1ccc39a85cf0e82)) (q (w 0x2af44e688f48b9f 0x218c37149cd82fe 0x218e59b885f0e62 0xbf45e6808b0e4a) (w 0x168a55ec0b505ba 0xb5c2a086cb125a 0x159c0e7853d126e 0x2fb44f284d109c2)))))) (q (q (q (q (q (w 0x1d0c55e88f5046a 0x1544e685cf18da 0x1cec3a085ad0e6e 0xf0c0458d748e77) (w 0x286c32389f5085e 0x24b46b7873511a6 0xb5c11a80cd01ce 0x1cdc636874311ea)) (q (w 0x173c39d81c30b5a 0x24b4633473b8e82 0x1b2c39d82dd153a 0x1d042d68737097a) (w 0x296239dc5cf0e86 0x2ab423f87310b8e 0x20ec43186e30116 0x943928909016a))) (q (q (w 0x1545b98c67019a 0x2d3c39685ad0e6e 0x1d0c38787410e76 0x11fe39d8b4f0b9e) (w 0x17240b48cc30585 0x1b4421b8b670536 0x319c2d388b51276 0x2d3c23f81ad0056)) (q (w 0x1d0c636873b0e5a 0x1d042d687370b9e 0x1ccc5db873488ff 0x16b439b870f0e86) (w 0xb5c5a745cf8e82 0xaa4592473385ba 0x1e444e18219042e 0x173c5b9837f0e62)))) (q (q (q (w 0xa448480b50e66 0x15423f802d005e 0x1cdc39787270e72 0x270a23fc7410b5a) (w 0x25522e7c47f18de 0x2d3c32c892d0d8e 0x11dc5b985cf05ba 0x173e3a085ad0e6e)) (q (w 0x1bc432683670e61 0x25e410a8adf075e 0x10f422185ab0ed6 0x73c05a873f11a6) (w 0x6b40e48027005e 0x1cdc39787270e72 0x11fc637872b0b5a 0x1d045a782ed0b9e))) (q (q (w 0x12b42ea80b486cf 0x1c9c39c8baf0ed6 0x11fc637872b0e5e 0x35bc47a823505da) (w 0x2d3c16e836705ae 0x4e423f8c6f1386 0x14221b3c7410b5a 0x69c5e9447f8ab6)) (q (w 0x2a1448941a78a12 0x19042f7862b061a 0x173e56683b08ab7 0x2a6a2eacbd70a71) (w 0x1d414087a10f2e 0x191c10f825b029a 0x24bc4e188570c5e 0x199416b421f85ca))))) (q (q (q (q (w 0xf7c23886a317ea 0x199643d80168cb3 0x1a642c084d50d5d 0x16061b585bd114e) (w 0x1dd2363c24d0f05 0x1cee0a6815117b6 0x19fe405867f0fb1 0x45c08980450961)) (q (w 0x12041e2878a808b 0x1cfe21b88d4878b 0x7641f9835316b5 0x1e2426486b704ce) (w 0x2c7c1fc838b1386 0xabc09e87d30ef2 0x279a09ec723088e 0xed421f88d308f2))) (q (q (w 0x864155878887e7 0x1c8e2d6880e8557 0x10a209ec82b027a 0x1a0406b864700ee) (w 0x2ab440148638bf2 0x1543d548d590c6 0x203c3fa83410542 0x203c26082cd088a)) (q (w 0x17e43478445136a 0x19dc23e8636925b 0x17e4347880f07f2 0x14ba4e6c445136a) (w 0x7fc52284d903be 0xd0441284fd09f2 0xc641a989cd0fea 0x24b41fc838b077e)))) (q (q (q (w 0xc34c86610cd6 0x17c407885b0b62 0x163c4c485f90d1e 0xd8c1cf86110d5a) (w 0x9841d8832b075e 0x62c02687890f22 0x11144da85230fa6 0x23543c9881d0ef2)) (q (w 0x77e1d78363136a 0x203a0ffc9a307ad 0x34a2130c44508fa 0x104c06987430282) (w 0x854556880304c2 0x4f41d7836303be 0x270a0efc5f90d02 0x1640ef426185ba))) (q (q (w 0xd40a089d483bf 0x148c3e9818b042a 0x454066881d0ef2 0x4f42e3879300a6) (w 0xfe423b81df0fca 0x26d42fc868f101e 0xa6c1304319888a 0xe72081c0c70206)) (q (w 0x4c1948b4b0a9e 0x1a40368029002a 0x40c0428083006a 0x207c1fc84770632) (w 0x22c347882b101e 0x1f4c0c58215166e 0x33440e87790a46 0x77c3f28053022a))))))) (q (q (q (q (q (q (w 0x171c22289b50f26 0x98609e81410bf2 0x2d2c02080fb0075 0xa400a80130652) (w 0xd4034806d004e 0x50440f80850106 0x31141f4864e8077 0xedc16e83b50da6)) (q (w 0x40c14d8a711386 0x10bc01d8965018e 0x4f440f814104c2 0x2cdc045882b101e) (w 0x1f4c0c58219042a 0x33440e87790a46 0x77c3f28053022a 0x171c22289b50f26))) (q (q (w 0xbac019403b8bf2 0x122456f85cd00fe 0x33c2de85b10c9e 0x2a1c1a5800f076a) (w 0x202019c073042e 0x2b5c17885a707e2 0x11dc46983b7076a 0x200c019836308e6)) (q (w 0x1cc01d874301a6 0x62c08a8219019a 0x77c3f28053166e 0x171c32f88e50c72) (w 0x16ac25e85230bc6 0x20743e987790bf2 0x26d440780b30f26 0xce02f813d088a)))) (q (q (q (w 0x310a01dc9670b2d 0x1e4c40e87d30ef2 0x1d840198701136a 0x22c4da86468067) (w 0x1d82020c761019a 0x31a438087e51296 0x1fe01981c91716 0x8d4147828b0f55)) (q (w 0xb42040c1650116 0x10c10980811562 0x1fc10a876108c6 0x17e429185c70c56) (w 0x10401981c90116 0xa7c4e14041936a 0x206152828880ff 0x20e4142825d0d65))) (q (q (w 0x191c08a809f0136 0x18ac2f787d30ef2 0x230c4b840cf8a46 0x2c22081cd4b01f7) (w 0x2741d3413d8876 0x9a447041df879a 0x1b4c15089c284c3 0xbae4ad805485a3)) (q (w 0xa6c019876b0f56 0x29ec3e080410f12 0x1064da84bd0c72 0xd4421e826710cd) (w 0xc2435b859703b2 0x12f431c858f1092 0xe9e02b80328633 0x2a54326843d11a5))))) (q (q (q (q (w 0x8741de83bb02aa 0x12f431c8ad50b6e 0xf360bf8054843b 0xb743b08a2d019d) (w 0x229453c83090f82 0x5941e687ab0542 0x163c2e183a70422 0x12f431c8033042a)) (q (w 0x26d4020821d0e02 0xce3bc87d3103a 0x1061088bc90761 0xb9424a84870321) (w 0xce0198722819f 0x65e0d181970a15 0x3062019c0331055 0xaf425643a783d6))) (q (q (w 0x23a21f4c6471386 0xe9c16943f18cde 0xe9e0bf820d181a 0x303462a824d16e1) (w 0x122606c8118888b 0xb0a21dc43b1265 0x18ac2e48b11185e 0x2d5c01942c3847e)) (q (w 0x215c18187cc892b 0x11e423d87ec8a5f 0x11ee2a0807088f3 0x286a2a7c8d10065) (w 0xb2611f82c91362 0x59c360818f040d 0x17ac2e285e90b86 0x178e0498c1e8b9b)))) (q (q (q (w 0xca137c4f304dd 0x14c24445778aee 0x1e2c2ce86ae8913 0xdac30886ad0a56) (w 0x19366bb83f88b3b 0x1182330c12106cd 0x1c0609c86b38b5a 0x1eba391c0531865)) (q (w 0x1d0e39187d710c2 0x1d2a3b0c12b0df5 0x1a1c40047799152 0x130a3c9c75f104e) (w 0x49c37047ab83ba 0x4ac38246e18dca 0x183a09dc6e10276 0x183e0a6814f0296))) (q (q (w 0xf2c370c57b0d5d 0x36417282c48f83 0x77e06b81de8fa7 0x162651b85891a89) (w 0x27820e0c2250381 0x29c469547e580ae 0x308c44147f586fe 0x203e47d80329007)) (q (w 0xca1efc3df0065 0x93c019424d849a 0x15ce2b98032849f 0xca2b8c5710065) (w 0x136c01945758aea 0x13862af84e089b7 0xf922b7c56f0065 0xf6c01943e58abe)))))) (q (q (q (q (q (w 0xf761ee803287b7 0xca1f1c55f07c5 0x261c019425184a2 0x137e2af84de903b) (w 0xca40fca0b0065 0x269c019482593c6 0x219e51b80329057 0xca441c55f1479)) (q (w 0x213c01948c39492 0x1af635e8032909f 0xca1fdc3fb0065 0x20b401948d19496) (w 0x23562af8a6a905b 0xca474ca890065 0x283401948fb9366 0x24ae4958032925b))) (q (q (w 0x2c12476c8ed0065 0x157c53949658abe 0x268e50f8032930f 0xca48ec55f1239) (w 0x2c1c01946c58d8a 0x26c65e28032934f 0x2fba4d9cbf50065 0x157c5f449b58abe)) (q (w 0x27564ee8032939b 0xca4eeca6d0065 0x1a8c01949e197c6 0x278e60e80328d47) (w 0xca4efc9df0065 0xd7401944a5894a 0x279e61d803286bb 0xca505cbe10065)))) (q (q (q (w 0x1e6c01947838f06 0x283656180328f37 0xca4d5c9ab0065 0x34640194a1f99d6) (w 0x22b62af88ac945b 0xca394c55f0e51 0x157c5da4a379a8a 0x29262af8b32947b)) (q (w 0xca32bc55f0cad 0x157c339498b9316 0x292e5be80328ce7 0x176a345c55f0d15) (w 0x5c01945db8abe 0x12ee25d8032802f 0xca43ac8750065 0x1b5c0194a5994ce))) (q (q (w 0x32e06580328daf 0xca533c55f16ed 0x240401949a99352 0x29ae5ac80329203) (w 0xca536c55f14f9 0x66401940198032 0x9562af82548333 0x2632342c6850065)) (q (w 0x23c4019498d8abe 0x29ce2af8b2a91e3 0xca53ecb970065 0x172c01941ef83de) (w 0x79e0f380328b97 0xca332c6650065 0x1b1c0194a8598e2 0x1e063c080328d8f))))) (q (q (q (q (w 0xca3f5c55f0fd5 0x19640194a89982e 0xda62af83688cb3 0xca222c4450065) (w 0x1624019455f9482 0x89c11181628067 0x29060158c868b13 0x2af630884d318c9)) (q (w 0x148a561c4370fed 0x8fc2564acd98a2 0x4660278118960b 0x16923bec3410ef9) (w 0x76e2bd8a9d03b6 0xf8a3c3c2650f0d 0x3040324b0787ee 0xbe655d82f89613))) (q (q (w 0xad217bc1eb05ed 0xfc47942b584e2 0x15d2479c01515ba 0x326c0024b1f846a) (w 0xbe464d8a78964b 0x2cce07184709657 0x2fe25a5ca3b0c09 0x2f742ae4b5786ee)) (q (w 0x10602d83af0082 0x31a25acc0431051 0x6f40c241bf837e 0x212c2cb418582ae) (w 0x5d414241bd8542 0x8b401e4175850e 0x8b61ab8af6807b 0x19621abc0e711d9)))) (q (q (q (w 0x21d21abc35713c6 0x2c7a32cc3df1452 0x2464162884b8af2 0x1cac17c879505d2) (w 0x44c04589910936 0x17bc1ef80cd0e92 0x1e7c1fc86930b92 0x10bc17c87a3131e)) (q (w 0x2caa514c65908ee 0x1e54514839310a2 0xfe4349864107be 0xbe43d1898f0f3e) (w 0x28a632c8477085e 0x21440458b250e15 0x1e84235839513ce 0x17bc32087970eca))) (q (q (w 0x1e7c1fc86930bb2 0x10bc17c87a3131e 0x285c3a4865908ee 0x25f21cac3df1452) (w 0xf7c33a84dd10fe 0x2b222ecc39506ae 0x128c2a085e711ca 0x1e543a4872b0a7a)) (q (w 0x11ac5fd85cb13c6 0x22c32c847705f2 0x11ae1ef8395094a 0x11ae23583831039) (w 0x1b442f784a30e91 0x22c23b82f90b4e 0x29c439582e9094a 0x20b41ab84dd067e)))))))) (q (q (q (q (q (q (q (w 0x128e32c87a3072a 0x15d411a806f0e91 0x1e843ca84a30af2 0x1cac1ef87970eca) (w 0xcfc4ce879f14e2 0xe54416835709ba 0x1be23586590f46 0xa448282130ef5)) (q (w 0x1d2450b89e306c6 0x11ac26e850500de 0xcac1ab83df05f2 0xe54252808b105a) (w 0x251a037c5d90f32 0x121c1abc09d0142 0x1e8416683b70716 0x5a417c87970eca))) (q (q (w 0xc8c4d8439580de 0x15e42ca881f0a1e 0x21241fa83c3146e 0xe54344868d11b6) (w 0x1bc0b484db11c6 0xd5a1cac4bf073e 0x1d943d083b7076a 0xd5e03781690f2e)) (q (w 0xd5c16683ed16e9 0x1bc0b482f911c6 0x17e43478677097e 0xd5e56283950f4a) (w 0x28dc1378b8f12d5 0x145c19483dd07f6 0x213c0ce87a914a6 0xcc43d284db092a)))) (q (q (q (w 0x5a43d183570656 0x1a9c0ca435780de 0xd4c19784f8872b 0x11ae1e5869687bb) (w 0x1e8454a857b0729 0x17cc16143958f2e 0xb9425e85230c72 0x128e04589148587)) (q (w 0x17e225fc2a10611 0x80c2a445d99412 0x10e44b3420389aa 0xe361c686948a93) (w 0x165a2f9c8b7097d 0x16b440d46598a26 0x14c51982068ceb 0x26ea368c4ef09da))) (q (q (w 0x2e723bdc8a91072 0x125c267482d892e 0x22de02987589073 0x181461c816f1599) (w 0x56c27784ed016a 0x251e3d1815f02c2 0x2b8c2e98a190eb1 0x26cc2fb88f1046a)) (q (w 0x1e8c0ad816102be 0x1d6627684f313aa 0x128446983010e1d 0x73c29c497d88ee) (w 0x1aec2b384d3102e 0x273427884ed0b1e 0x8d40ad815f02c2 0x271c6bb897c9413))))) (q (q (q (q (w 0x14241478a1b0786 0x13b411a8a091026 0x19d44e6880709de 0x5840af815b0eb2) (w 0x2ac20b85f692fb 0xabc149871b0116 0x5840ad84a10536 0x17de2c788d702be)) (q (w 0x39c45b8ccb05b5 0x17dc0988a910fba 0x13b40b086110b8a 0x19d4277815f02b6) (w 0x2ac14c81650306 0x17dc09884470e36 0x201c0af815b02c2 0x29a0c1c0b50cea))) (q (q (w 0x13b40c1832b0a0e 0x25f433a880709de 0x8d41b641838eb2 0x134c2c786bb0ace) (w 0x19245788c39102e 0x13bc27689cd0306 0x57c0ad875909e2 0x1bc455e418382c2)) (q (w 0x6b4177821512ce 0x3f41848ad50f12 0x18e4221859707a6 0x163c25e84a11092) (w 0x1d6433a88070ee2 0x13c42768af1102e 0x5845718759139a 0xf4e0af818302b6)))) (q (q (q (w 0x205c29c8c470ab9 0x22c215832b0aae 0x170c21781310512 0x30e42c784a102de) (w 0x2b8c1e980b50c0a 0x19d427884ef09da 0x56c3ac81830f46 0x1e220c1c16102be)) (q (w 0x85411586f9027e 0x13bc2ae8675100e 0x56c13f8ae309e2 0x201a09fc15f02c2) (w 0x1e8c324867500aa 0x4fe27784ed027e 0x1f744b386d116a5 0xbb44248b130b2e))) (q (q (w 0x184c098844305de 0x148c250870f0b1e 0x57c0b0815b0ee2 0x204c33a880708fa) (w 0xe342cb4131816a 0x10f417782ed1092 0x128438780b70b1e 0x1f2c3b889cd0262)) (q (w 0x201c0c187fb08fa 0x5840af815b0cea 0x13d40534131827e 0x23d4147864c814f) (w 0x1c3c34482dd0602 0x29c4098509097a 0xc9c2768ae307ca 0x57c0b0815b09de)))))) (q (q (q (q (q (w 0x19d440387fb08fa 0x29e0c1813f0262 0x1e2c3ee8a9103e9 0xf0c4a38af1102e) (w 0x32a44ea88e9046a 0x1fec23e80a711e2 0xc9c27984ed0306 0x19d440384f109de)) (q (w 0x23c402a8252814f 0x29c33a880702c2 0x1543d1413189ea 0x11dc27a82c9027f) (w 0xb9425587fb0e1e 0x4fa0c1c675100e 0x205c2698567047e 0x1aec0c181ad0a72))) (q (q (w 0x13b409889cd0b1e 0x1ee433a880709e2 0x5840af815b014e 0x110c537413189ea) (w 0x17dc387823b087a 0x8d410c82170ae6 0x13cc27687850f9a 0x201c3e5877109c6)) (q (w 0x205c0da82e50cea 0x13c405a8a1d0c0a 0x5940ad80a70f72 0x204c283832b0a12) (w 0x4fe27684ef0262 0xb0c0b0825311e1 0x4fc32487a315c6 0x13bc27681311026)))) (q (q (q (w 0x57c0ad80a70f72 0x2282053c81b02c2 0x2bbc20a413180b2 0x2ad443c83ac827f) (w 0xb4080415b814e 0x5044ae402d8046 0x5861e185d882bf 0x1084195808b02d2)) (q (w 0x283c2b9418390ee 0x46c01681388587 0xdd40118a56805b 0x8e05380590766) (w 0x1b0a164c46716bd 0xf9400b43278436 0xe4691810486eb 0xe362bd85968073))) (q (q (w 0x2142194c0a70651 0x29c4ca43b3814e 0x138e053886687a7 0x29c20b1c0a702c5) (w 0x29c49644ed814e 0x13c6053892089df 0x2fb2279c0a71551 0x29c4c84507814e)) (q (w 0x14e60538c0e8a13 0x2a622fbc0a713cd 0x29c36b464d814e 0x1b0e053899c8ceb) (w 0x2b72368c0a717cd 0x29c19b46d7814e 0x1bc6053899e866f 0x3b237cc0a715a1))))) (q (q (q (q (w 0x29c25c40ed814e 0x1c6e0538b0e8973 0xd823acc0a71359 0x29c29f4361814e) (w 0x1dc60538b708a7f 0xda23c0c0a70f01 0x29c0194369814e 0x111605384448067)) (q (w 0x200a3d1c0a70fe9 0x29c2c447b9814e 0x1f2e05388f28b13 0x3fa053c0a7131d) (w 0x26404047dd8106 0x14b426885728103 0xfac03d81fe8133 0x13c1988a9f0bb2))) (q (q (w 0xb520ffc4630c8e 0xfae16e83011402 0x2282296c8e71431 0xa0c3c447f59766) (w 0xc4c18a8ae48507 0x6b407783a88ff7 0xc3c2fc85310cbe 0x1daa077c3150622)) (q (w 0x17e432f83a900c2 0x8ac3768311061e 0x1d32030c0ef042a 0xc3c2fc865f150e) (w 0x1f0c03080b50622 0x2c645f287c480c3 0x19dc31588a502ca 0xc4c18785f90a46)))) (q (q (q (w 0x14642d687c901df 0x6fa401c23500c2 0x151c18348078ee2 0xa8407781f90a1e) (w 0x25e43e488a51122 0x16b431c86bf0c56 0x12f429185ab0a62 0x18429083150622)) (q (w 0x21ec3e240ef816a 0x58c40380ee8a8f 0x18411a824f1006 0xb4c6b887c881df) (w 0x6b43a682a10b5a 0x200e18883150a62 0x200a403c9c10f91 0x10dc2a340ef81de))) (q (q (w 0x1fec49b86bf0b32 0x16b43e482a10af6 0x16b43e4480380c2 0xc3c051885908fa) (w 0x3ba409c3130622 0xaf418440ef9006 0x16b43e4812f0cda 0x17bc31582a11432)) (q (w 0x28c42e86790c82 0x3bc3d6874d1007 0x2fca030c0610a8e 0x2a3413740ef8df2) (w 0x136c51b8901171e 0x29e43d6481787be 0x27a43e3481b9406 0x19ec49b87fb102e))))))) (q (q (q (q (w 0xc44150881b0c72 0x1f2403087cf0626 0x2c843d6467b8b5a 0x1904376822b12d2) (w 0x1c4c33c80430092 0x19ec3e280a310ba 0xc3c2d687c9025e 0x205e03087cf0626)) (q (w 0x200e43d88030f89 0x3ba428c8170f86 0x21443d681cb106a 0x1f12077c0610f9e) (w 0x25a402187130cf6 0x1843e78313061e 0x19ec40187ac8cf7 0x1f0c077872f0242))) (q (q (w 0x24e440d40ef902e 0x156440782a10ff6 0x4ac03087cf0396 0x3be077822b0dda) (w 0x3be07788510f59 0x1566189831512d9 0x28c21488ff0249 0x21ec3e387c501b2)) (q (w 0x136c1898311071e 0x2a1a092c0610f9e 0x4943e1867b9852 0x3bc3bf8311061e) (w 0x4944a28558824b 0x1cbc09187c8824b 0x1f1427686c30e26 0x10c1d68871067a)))) (w 0xc3c1be896108e6 0x18603087cf0626 0x26cc194840314f9 0x48e26d88c314a6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805979736741134342),(2,3568508561317665567577733999289327619426951190),(11,995415378846400626),(12,102816619053134),(14,990895282651824271),(15,66498963705999737239085204),(17,7822351841238105399441),(22,1008927276434358305),(25,1058472920119418994),(28,61964384996721368115658894),(29,7626473243892407271177770934566946),(30,8892109854235006476424),(32,596757828733772546724802691217),(34,7890565457472423925014783756255249),(35,131951059394575),(37,113259361722383),(42,15436537953),(48,596756922482242271410758541343),(49,8486186851289478258711),(51,72543814246061062153666696),(55,986406528108871734),(56,7248511035),(63,32989040082969),(64,1396163716931960857),(68,65289816399338940839149704),(76,109416789487935323655462954),(83,1013431426891849943),(84,118477903405421912725274630),(90,1425454),(91,7718404188),(92,64684246648799024910688270),(97,55616786528941771532173456),(98,11142914397690499817514),(101,15532671977602480005158),(103,7869822543544403250428257912487953),(109,1080990366620311591),(110,195611453197918226425913270294),(116,102264782405689),(118,1013423727491358865),(119,8892371071253690638367),(120,15101280346),(121,896303953507817708089764036648),(122,1035949424760234190),(124,123157785034785),(125,11621714496409299034126),(126,11806758476523107713056),(129,2176940998273362272270),(131,981897974974750798),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,10551893411576601034759),(142,85772108693537),(143,123155772473377),(145,8892389116448727556210),(146,8892371011879525867551),(148,8486475169637500305608),(150,109412029908202684592807978),(152,123159195017249),(153,10470228001),(154,10470162465),(155,927843781712404495),(156,15033663521),(157,10201727009),(158,1540278906014588953),(159,3837319131933054533654),(169,155186539809360768382819225098628385595426),(170,14905419600110310195234),(173,118211728761030),(174,103366643785885),(175,8117274542246364086417),(176,116004315774998),(177,12081004712),(180,1753174),(186,767611684168065468537604784168),(187,10847144912192706764806),(192,8855477611151536537768),(193,14161666199),(194,8486344547104082747565),(197,8782530966338077492384473463119886),(200,14315123814493300736017),(202,13873572903073956429896),(203,127006882013353),(204,842273745968218226),(210,86447051359340066943393824),(211,1080990919330046118),(213,8892371075658583056529),(219,1342104577880981547),(220,32040223802816536785543208),(221,1342130966965354539),(222,522474735406604320),(223,113811266068653),(224,1085496714558021798),(237,63140662524504949302568670600498741276),(239,856757880895007686586643243027),(240,1020092818874275429120720756765),(242,851283145722814619),(243,842273747243212914),(244,1058470170803470504),(247,8154429267762761384050),(249,1067448230181216398),(250,1035941726299537583),(255,18943588250979731433760804757630607382),(257,4021867645710920941612),(261,100067437764751),(270,30226724455980544743964689),(271,55010072661427373574668305),(272,14698537135),(278,127008157278374),(280,1080983769818849307),(281,131953543487632),(286,247607957346974727824092749850),(290,11289668611578937106450),(291,11289920813158069854226),(292,11289920815357093109778),(294,100617462112370),(295,102816485367922),(296,102816619585650),(298,842273197286178931),(299,1085463727195299873),(304,8523229028602338467990),(306,343),(309,104580717400684026562592794),(310,123159127375905),(311,134702188298408),(313,100059584921630),(315,66497598520821549844570252),(318,32947139713105627036581922),(321,247724370401951767),(326,102266997989527),(328,103916131229862),(330,1085481321395208337),(337,1396172513025007638),(341,25841274978329),(346,103916265455784),(351,91276150149420264703877134),(353,72544293951498766519779442),(356,121510397894859),(357,131953946189999),(358,1585320401323089952),(359,50583642456090),(360,15089887042496404668448),(371,1711431637256331309),(373,828762948495392865),(379,103916332548273),(380,12214255649),(381,53330005327897),(396,17281992426347611161950784043035672608),(399,14794739153262386675778),(403,265738218685833233),(404,14228750536),(411,69521536658088626178605256),(412,12027736546106405347334),(427,581898013867880926772034002967),(428,131957033328807),(430,1049459124130234482),(431,11745411121),(432,4787223137138912663617736597930120),(435,1277980),(436,8523409193480435769459),(438,120409074057391),(439,32040223946947669793529928),(440,1486246157188956235),(441,163425616602537183590800834566),(442,8154442783510117376206),(450,4280081524847844720672),(452,1630361895557636173),(454,206715904393272),(455,129207784661199),(457,120410617782426),(458,7626636655907708844436152337891382),(460,1085495068377850032),(461,571983612963129055019895357466),(467,69823841746828046554751146),(468,1504245711217672206),(469,103915862720668),(473,119311441690777),(482,481935193746874447),(483,284756435391235138336973930502),(486,100617059360865),(487,104580938887782969943646267),(489,123709622509772),(490,12470512451469814947858),(491,12470512453668838203410),(493,118211795902578),(494,1612345298024849481),(495,120410953375858),(497,117661972979827),(498,119860996235379),(499,1085463728001065105),(500,2176968032515577339926),(501,767579347320991775760293568543),(504,1010262439420710375717817466898),(505,1010189298781438891347935494169),(506,1540279456911474758),(508,1585320401323098144),(509,124259109585010),(512,16443449524),(514,7707602883516714553753683089489954),(515,127001244287006),(516,73752592532275843088703636),(520,1062178850905948235338357096462),(521,1558296054712582170),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,6863017556719449718934),(527,119310837670039),(530,1558296054712647754),(532,1558295504352788506),(536,123314123386405015691821122),(541,47833453633558),(543,123314123386405014953541657),(546,8892371076209278574706),(554,130307833176253),(555,32342344752912628957028366),(556,264946977058585738679398121486),(559,2213825479221526577166),(560,16107405345),(561,17594266599438),(562,2066251526631850164238),(564,103915862761628),(565,6937391256114866212516770131591240),(572,117269494288334069109948482),(573,15905554491),(575,1085494518957351078),(580,86441553765684210439544854),(582,3221487645),(584,2028478672963555933725056765018140),(586,1058472919313989746),(591,8301958157414907936913),(592,7718240312),(593,130872971697813208642543630),(594,986407080079573106),(595,2312442312143882537840047045541915),(597,63778184716348),(598,30790016974870),(599,206723823337560),(600,117570471193471488694116358),(601,12618090910408166268998),(602,12765628834750780792858),(603,1013428677844263113),(604,98967926169768),(605,120960977641586),(606,413),(607,175925887426592),(609,32947139636544433371283490),(612,7785349176),(618,194620672491619),(619,194621209362531),(620,194621209395299),(621,129208120270962),(622,15705358563),(623,15436898419),(624,15705333875),(625,1058472920253874290),(630,121510733349021),(631,8855495628300033245298),(632,8523382168583801094294),(633,121510599155912),(635,53330340937759),(637,13873037007704587870264),(640,23879015370781403396653070),(641,1080993118353457324),(643,842273747646120104),(644,995413729243398294),(650,1621353597059530792),(653,12618523262569463603279),(654,128108541313192),(655,131957033337000),(657,432),(662,767590530917881425898192125983),(663,2176927492972508094490),(664,58830449360938),(665,53332219985949),(668,8523238036351483216022),(671,120410416414877),(675,127007485247555),(676,259998239142242317651243532322),(679,1017933926738837618),(680,131957302050988),(681,203417369460786),(682,131957301805228),(683,517972787932479526),(685,15975272211790069760031),(687,8671010163818981802098),(688,113259898847265),(690,2312442299146564760276648040136722),(692,123709823844385),(694,8892398125847945208020),(695,124808731189362),(696,134155586912370),(697,134155586650226),(698,134154512908402),(699,124258908258418),(703,67133518563449852033142546417290903586),(704,1282431700738410423162823065898940926821285894),(708,98967926202513),(709,16443408564),(711,420),(713,132506923163803),(718,4243233075995502854223),(720,972895730905170071),(725,416),(728,1751936541212688390),(729,14698537102),(730,1769950939722170374),(731,175924612169745),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(734,1823994135250616326),(735,1842008533760098310),(736,15089887040847405711394),(737,3449143),(738,3481903),(739,3514655),(740,3547451),(741,1058466323385000050),(742,86743637538542289527496718),(743,127007485706326),(744,7416311777693990502540),(745,311),(746,1080993118353334442),(747,3514649),(748,47834259308566),(749,986405980031377523),(750,3318043),(751,3350811),(752,10552618593931683364951),(753,1013393482733314071),(754,3383583),(758,129207784669403),(759,3547423),(760,91282533294896190184472590),(761,3579082729298153889824),(762,14499591248083033849922),(763,986406526230118514),(764,428),(765,113811198918822),(766,3186983),(769,3186987),(770,8560329705972183711912),(771,1819512527466627115),(772,3350827),(773,2312442312143882537840047045541906),(774,267427390608980068933149515790),(775,247723820377620494),(776,424),(777,3547439),(778,247603725700719154157431570448),(779,1711497066184605756),(780,3186995),(783,3350835),(784,1035945575932575944),(786,14832607381),(788,2810167),(789,3547447),(790,14351864157160289329175),(791,32989308665882),(792,32644945066126123295170586),(793,11438062316066543353906),(794,13208332681418425950255),(795,846853145309220565352855535686),(800,3547457),(801,3187015),(802,15052993577442286829634),(803,17594266632214),(804,1044962122311065775),(805,3285329),(806,986399382491603098),(807,15052993570294320398402),(808,3318091),(810,252563344724350999822212415494),(811,8302016736099458162803),(812,1693417238478389289),(814,3481935),(815,3514703),(816,10469253151),(818,1040453024588947570),(820,3187027),(822,10551929453568162258970),(824,396364600662482975),(825,8486484176836486152307),(826,69823546729544850863652978),(827,3514711),(829,355825057190502431),(830,100617193595030),(831,70730425516595134570651674),(832,3514715),(833,1080992565912002603),(834,70730241089731879131857010),(835,4243233072146943696927),(837,8523413677836462268531),(839,3514721),(840,1441184320109928477),(842,259998541189180248672323338274),(843,846849518089030855946956030024),(846,2029358041783033077782),(847,3959832618),(848,3481959),(849,1017928976990388338),(850,127008761258150),(853,53332219920413),(854,3481963),(855,63779392733266),(856,16443408573),(857,15100772385),(858,2213861508018545573910),(859,6980042808),(860,109411771653782901061181479),(861,3449203),(862,124259646742642),(864,11437373169657520111647),(865,123709890977992),(866,124257230536818),(867,8338910223695510675570),(868,1012721393541574235948188950542),(870,48384350765126),(871,8560329705974331457736),(872,1013431426757615773),(873,1842027227269890082),(874,10551947470165694996502),(875,123709890822301),(876,117659959230487),(877,86446239720617418101612558),(878,13892812833),(879,13892698187),(880,7718322258),(888,8080516178031825715357),(892,103916399558813),(896,1277985),(900,1630397080533745738),(903,7718273084),(905,26297162157928485549760526),(909,824257699667894444),(913,355810211233259546),(916,8855477611153751400563),(921,93468958605373),(925,1630431714076123171),(926,8634058124470709272606),(927,1585320400987095069),(929,65894058065251029718655002),(931,963870386016690230),(940,72844680538322124993282214),(944,1035907085977788447),(945,129205234262173),(949,3691380768),(952,132503232192687),(956,1441254139098431518),(957,96716242537194053393661974),(958,127008023109777),(960,1058472920589369458),(961,1017933376915914866),(962,481918149437308975),(963,517963990832963606),(964,3758489632),(965,481935743771099215),(966,517962339686219808),(967,1612345298024587305),(968,4026925088),(969,8855491117547875131471),(973,126037084249176273226006554),(977,986403781008228509),(981,32947139636544433706827810),(984,1008923976758140986),(988,123709756727503),(992,63228496011351),(997,68007981018575742002372745),(998,26391433527334),(1001,1414180314733232159),(1006,56826191963904516446953612),(1010,7453272829182474403985),(1011,1085463728604979342),(1012,3579078225698459222047),(1013,1666451723256750181),(1014,14315123807345938333762),(1015,1053965465220816927),(1016,213862125977699),(1018,1008909132612509726),(1027,1008856349813588035),(1031,1062978720179241074),(1033,8891740518927347146783),(1037,11806974649298309283872),(1038,986406529451376754),(1039,124259042738290),(1042,1058448729051447410),(1044,463901001410535438),(1045,842273746773524594),(1046,1013430326775996573),(1047,3357573164581626568726),(1048,4026990640),(1049,14462706747891402465286),(1050,1085494515534741673),(1051,128657893703713),(1052,1013430327178428573),(1053,2213820975621899239441),(1054,12987588775371487281184),(1055,282280554095039643588122443794),(1056,4243016880121228558358),(1057,2941215),(1058,53332421484570),(1059,102816283074587),(1060,3449209),(1061,115456573587507),(1062,8264979067335235330075),(1063,1058473471284658290),(1065,3383599),(1066,1292586425544015904),(1067,32989308600346),(1069,122406174417886809864421391),(1071,270241818246037521),(1072,409860004838113311),(1073,409868250168680467),(1074,517946946456313882),(1076,123159664853081),(1077,1058466873409683663),(1078,13893189703),(1079,119857237147681),(1080,127008023109834),(1081,8855477611153751400598),(1082,990912328974811250),(1083,1695942),(1085,15503909071),(1086,34456821090474779031592966),(1087,1695899),(1088,856711332602670283501880361034),(1089,8043753311868605218931),(1090,15839617231),(1091,129206509478030),(1092,1058448728514674830),(1093,11142297321521979711530),(1094,199018786078797),(1095,2482463),(1097,55617339480852335115362330),(1098,10551947470165694996494),(1099,1085496717980688557),(1100,1035946125889749142),(1101,11142315338119512449038),(1102,91280762051611474205589518),(1103,131956429471833),(1104,15033565217),(1105,2170465435547780508135207559380998),(1106,170427993702438),(1107,2028466290842674116885172300431366),(1108,175925820325936),(1109,53332421574688),(1110,131949113573432),(1111,2028456387322359838346025126608914),(1112,2629947),(1113,3578934093467349237791),(1114,4243188036700492759072),(1116,4280081524296276901920),(1117,517963988148158493),(1118,247615514129579597174357114886),(1119,14315123792500383612962),(1120,3416379),(1122,86322065391674),(1123,14206428078128464511811598),(1124,86446239720617418101612566),(1125,3383607),(1126,176479401607224),(1127,176475307655206),(1128,1062978720179503218),(1129,53332488683552),(1130,990912328907784307),(1131,3449175),(1132,8597218666330316988586),(1133,3383639),(1134,62266542601536204991356950),(1135,708167596529302768272017711126),(1136,1040432131183337622),(1137,1008923976489705526),(1138,3416445),(1139,123157516910649),(1141,120960977592474),(1142,8338914727845095194738),(1143,2176931990524217401358),(1147,53332219789341),(1148,1062978718233223343),(1149,69520134538887693346340978),(1150,3416411),(1153,127008023109774),(1154,23879015370789649801011222),(1155,13893157039),(1156,1040432130981970062),(1157,1040443126635159694),(1158,963884133134033071),(1159,8486484121853924925523),(1160,126034796857422979273547858),(1161,10551929453568162258958),(1162,130872972157180921396854798),(1163,1053905541636317214),(1164,4280081524847911862304),(1165,8634112177563386011744),(1166,842273197621723251),(1167,409860003831472150),(1169,10551893420373096783894),(1170,113812004274351),(1171,23878056036510077672480790),(1172,1085495067303870637),(1173,8080646800015688802418),(1175,3959816224),(1176,11585037195888474431514),(1177,48384350666774),(1178,792727553399988360),(1179,3383667),(1181,522468138336845856),(1182,3039543),(1183,129207784661167),(1184,102816753819802),(1185,226503422312480),(1188,103371201177185291808202822),(1189,10551893412126692392977),(1190,32947139713105627372126242),(1191,3416435),(1192,11142315338119445266446),(1193,203417369329714),(1194,8265127745504016564378),(1195,436899745416609823),(1196,544757696257672149703024877713),(1197,1040432681274695830),(1199,15772434587),(1200,129207314800782),(1201,15772434575),(1202,8486340044054076768371),(1203,31738066224962816346259490),(1205,1040455772025569454),(1207,118211393175753),(1208,10551803340134145040398),(1209,131957301944492),(1210,96218677321870),(1211,11585073225236054728730),(1212,3416427),(1213,463901001343385614),(1215,131951059410991),(1216,131953073455153),(1217,972895730905194646),(1218,1013428127551529110),(1219,837770147146154099),(1220,3449191),(1221,8486344547653704138866),(1222,8523364149784292212851),(1225,118211594494102),(1227,15772434607),(1228,8043600154838469697559),(1229,1040432130981044275),(1232,1035928531555958934),(1233,8855495628300301713522),(1234,247616118444883924500303011846),(1235,124256894992498),(1236,842273747041992818),(1237,1017914133046280306),(1239,119311374598343),(1240,71032952232058840738758770),(1242,16107085939),(1243,124807925784691),(1244,287),(1245,17044175241230),(1246,914318695018365064),(1247,71334740847990244883177612),(1248,53332421525578),(1249,4026990624),(1250,11289920815357093109783),(1251,14765744338),(1252,175925618802717),(1253,522465939313590304),(1255,208914994790459),(1256,123159932780577),(1257,381),(1258,1099002566443196530),(1259,1040449725517127830),(1260,544759209075239204665674637457),(1261,131957033337013),(1262,842274297670320242),(1263,8338770595064497520754),(1264,8633918500793740501106),(1265,120410953048178),(1266,1085494518957400233),(1269,32342123373969347006685210),(1270,720662261774008456),(1271,1040455772025577647),(1272,6973675500414187045006),(1273,15772434639),(1274,517964540790104090),(1275,12765664862997775466522),(1276,1080966172868272179),(1277,1414190210337841178),(1278,747786514375157185341655736334),(1279,103367400792108542871592982),(1281,11806974655902626807840),(1282,1013430876934185105),(1283,1040455772025569327),(1285,1017916332539568242),(1286,1058472919582457970),(1288,52174511276858908223245567086349860904),(1289,1080993118353596618),(1290,927841588460920886),(1291,120410617757883),(1292,11437373169657520209951),(1293,63779392602162),(1294,15839617250),(1295,968374537346556018),(1296,16617195862012337906097615151594356742),(1297,32947139672586426409041964),(1298,940869492616817987341735493698),(1299,12214280222),(1301,522480784801194034),(1302,1058472919582482546),(1303,129207382007965),(1304,10551893420373029634070),(1306,916177787583101432530488442964),(1307,1099007517198532722),(1308,31738066224962816346284066),(1309,1080993118353318063),(1310,6973707030560253460595),(1311,1585320401255989280),(1312,990895283591422100),(1313,136128068501605072126751667825461470355474),(1314,255045873673483133110347685906),(1315,1085494518957662409),(1316,13651671607113933545522),(1317,986406527706718322),(1318,972895730301067417),(1319,1044962121573015718),(1320,1058448728514699406),(1322,123709554950237),(1324,103366643867762),(1325,8043613682685285965914),(1326,2312442300355490579888528234397719),(1327,2312442301262406305528384630046738),(1328,193138595101796551330933891078),(1329,1013430876867133593),(1330,10404369013427910443035),(1331,113257550340174),(1332,118761684885527),(1333,1058473471284396146),(1334,856725237389638826925274415130),(1337,986405979695562867),(1338,104576031409769848825667615),(1339,12618090908207934595091),(1340,175925820325920),(1341,175925820260384),(1342,1058466873409724530),(1343,7018293144695921571928420030791706),(1344,65288746528717261354746001),(1345,4243215057748501389391),(1346,100615783858237),(1347,12322780866295170981919),(1348,968391028141899890),(1349,13097638680886774136866),(1351,127008291610831),(1353,1035947225669820618),(1354,14942313113000029519938),(1355,14698537158),(1357,1193225992035504769351963476334033625973735442),(1358,208914927550524),(1359,463919145969901590),(1360,127007486197961),(1361,842273747780182166),(1362,15772278926),(1363,13893156879),(1365,127006881923177),(1366,14698537105),(1367,15772278929),(1368,12683968544),(1369,15033630753),(1370,14430101705),(1371,103366643802266),(1372,66194370657973198062354454),(1373,15100985398),(1374,517973337956999210),(1375,123159932805150),(1376,1058448728716075162),(1377,1008926169338945623),(1379,126450683093025),(1381,1008927275360616481),(1383,13893189807),(1385,123615100291544634567647238),(1386,21475270688),(1387,1711543786435682336),(1388,14315123789751940145186),(1389,122407096840658888262115334),(1391,14905419600110645796898),(1392,102816485294234),(1394,203417369460818),(1395,132503365746742),(1396,208914927550523),(1397,1035927981598785678),(1398,411078048925814595148352666896638757109794),(1401,1040428282691272873),(1402,409860003831472142),(1404,132502896590993),(1405,1040455773166624934),(1406,1630433364417462314),(1407,981897980947316763),(1408,8523413693780991590574),(1409,1666447868322136114),(1410,517946396499173398),(1411,119311374639219),(1412,65590129361329886120231052),(1413,129204025663563),(1414,8265132240304329556001),(1416,11437499272096421175334),(1418,977399330801049742),(1419,3652689537967054798854),(1421,102266795671609),(1422,16107618361),(1424,175925820317728),(1425,1040450275608436886),(1427,1441184319505956881),(1428,1008919572671488015),(1430,8486511180284925698087),(1431,1040450824827379878),(1432,126458401571015),(1433,120960977617053),(1434,129207784546474),(1435,355810211233259542),(1436,12617969311018801094687),(1437,123155772080189),(1438,7563957791726800871560),(1439,927843788289327131),(1440,131953878859803),(1441,1080977163420950543),(1442,1085496717980573866),(1443,131955220144143),(1444,19949416053143706691321862),(1445,594282251809214597388112937128),(1446,96768768688283),(1447,12483526717),(1448,846779546095444138),(1450,1040455773099507878),(1451,8670960626971792859293),(1452,644071375254192175),(1454,101716571013289),(1455,121510666354899),(1456,1008919578712080442),(1457,131955220553745),(1458,842269349196808334),(1460,981868288160776281),(1461,15101018170),(1462,12483035194),(1463,526977238139502632),(1466,12618036865563303231567),(1468,103371644007166285533864018),(1469,8634112154473641828406),(1471,127008760971369),(1472,1040432130981740587),(1473,1058472919918108847),(1474,1080990368231252039),(1475,121510666248348),(1476,1080959577744703520),(1478,8892109854235006476430),(1480,120960977551517),(1481,12416573609),(1482,1504280895925338182),(1484,79171347406878),(1485,53332421566496),(1487,1010265461218782103974638534688),(1488,13355929156955920621615),(1489,119853277749278),(1490,63228495937586),(1491,8523233530552564129959),(1492,16174022686),(1493,3367548648892260790728930442054176270729756678),(1494,1843230),(1496,72544072590563283458965672),(1497,102816082436126),(1499,436899747497213984),(1500,981886983817388059),(1501,129208119345182),(1502,53332488675360),(1503,927841582420713487),(1504,28723388447),(1505,120406858768467),(1507,13208386729564038815782),(1509,927827290380279867),(1511,1695915),(1512,11812593819),(1513,1080990919329906854),(1514,129208053096635),(1516,8634004010904221769771),(1517,13355924648408021327914),(1519,968375087236792473),(1522,1540284404713799750),(1525,124806650757288),(1528,481918149437284378),(1531,123615100178952994213257234),(1533,129207314825403),(1534,1085463728873414798),(1535,1558295504352813130),(1536,119856431841313),(1537,123150604156945),(1538,1040432130981970075),(1539,1695815),(1540,132503433502889),(1541,1080990919330029743),(1542,1040432681274720431),(1544,8043618185727237677083),(1545,83568857112606),(1546,16174415905),(1548,8375664084311025746090),(1549,8634112156672665083962),(1551,15100739608),(1552,1932087675817869326),(1554,927840490828922958),(1555,8486430115490425069607),(1557,32342566095827116572925966),(1558,8265123242997524987979),(1560,8264979098121628237856),(1562,16107307041),(1563,15503843529),(1564,1035926881885814886),(1566,247616118481759394950677676038),(1567,828762948696719399),(1568,1441184869798633497),(1569,30225580672271335360290833),(1572,126454038577185),(1573,96722773211589328304013344),(1574,6863017558368784269427),(1575,1396146124410445865),(1577,8117414155484147163281),(1578,127005875372207),(1579,55315034689386229911437448),(1580,86441553765684210439553055),(1581,1085494518957400239),(1582,13893214353),(1583,206715971371081),(1584,747804643539490373091471999016),(1585,2028404384168196360188290884845583),(1589,78617229123606),(1591,100066027577372),(1593,103366643802269),(1594,783685163061567514),(1595,222849156487367541195838472198),(1600,34456821090472030252523526),(1606,113260167282749),(1608,14955417426364607916704153666395979791),(1609,203417369329699),(1613,12215058489),(1614,65889777844154731103141894),(1621,100065222270992),(1623,12765583798203945533455),(1625,1080983767805583387),(1631,25233760344),(1641,6235720156976579199116),(1643,1441283832623333408),(1644,770203506942509192),(1645,247617327739620402908436430882),(1649,720655664368648241),(1650,71334740847996841953042572),(1651,66196547657538609962229900),(1655,16949685320931284633034605010952142854),(1656,8892389092256384262289),(1658,1693410641006223415),(1659,13208332681419566997542),(1660,851283145185796126),(1661,113261912113209),(1663,539769061058762446553242501160),(1664,72538648572195291275821096),(1668,108203104088588605979025455),(1673,927825092632322126),(1677,837753100084912186),(1678,927827291655610446),(1684,792721505884709006),(1687,129207784521915),(1689,8265109735504090431638),(1690,8855477611151603654824),(1695,1040455771018895529),(1696,8855504637145870639246),(1702,15975362285431414972430),(1710,16106922017),(1717,1966177),(1723,115458788040793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100e188830f0cf5 0x100c3e180e700c1 0x4943d680ef0efe 0x18440987c680c3) (w 0x100c3e140618a8e 0x3bc3bf8061024b 0xc5437040618e9a 0x2d3c4ab40ef8626)) (q (w 0x29f423b85cb17f6 0x4bc4e087c707be 0x1f2418983110e9a 0x1af44e344038b5a) (w 0x1f1c2a3c3df103e 0xc4420184dd1382 0x100e2d687c90626 0x100c3e284370d99))) (q (q (w 0xc3c2d687c901de 0x1863e880610626 0x3be189830f17c9 0x1f42201c47b11a1) (w 0x21fc40e45598b5a 0x2ff43bf467b86fe 0x1bb428080530d7b 0xc3c06680250772)) (q (w 0x1d3409787d10622 0x1af2280c5590f92 0xa41dc86ed120a 0x14042fb881d0116) (w 0xc44187874d025e 0x278c3e885590f92 0x3ba280c67b0f86 0x1404077c7c504ca)))) (q (q (q (w 0x201a280c5590f92 0x1f1c18983110b5a 0x2e92280c7d10a02 0x19ee2808313062a) (w 0x1543cb46bd846a 0x21ec366c7c900c2 0xc4c18785d88dc3 0x1f2437080ee861f)) (q (w 0x31aa077c74d024a 0x6b447089090116 0xc4433d8531046a 0x1e5c3a6812f062a) (w 0x1dfc36687c900c2 0x252c376412581de 0x256c62a808b0456 0x1843cb874d025e))) (q (q (w 0x206a188c6cd0f92 0x4bc3e883110536 0x3bc3bf87c90e9a 0x17bc32081250f9e) (w 0x1af447041258a46 0x1e5c36680ef0efe 0x10c4c6431180c2 0x22c18781170f8a)) (q (w 0x17bc09287c30622 0x3bc3bf817f0a46 0x1e5c3a6812f0a02 0x156436687c900c2) (w 0x136c4cb896a80c3 0x13bc19184e281df 0x15c42bb826f168a 0x1254427819d09b6))))) (q (q (q (q (w 0x58c5a284ee824b 0x136c19183db0d8e 0x49424a884f033a 0xa3c161426f81de) (w 0x9bc1f0856d0856 0x203c59a8781024a 0x3bc427849509b6 0x147c19089a2824b)) (q (w 0x7a412683fb0ada 0x136c092802f11a2 0x3bc24a884f033a 0xcfc1f084e281df) (w 0x3bc26d8b350652 0x147c1c089b0824b 0x16b40cec55502ae 0x2cd4506880f07b6))) (q (q (w 0x9be26d81250646 0x147c1478b4b0d45 0x6740ab842717a6 0x283440785ad0aaa) (w 0xfec1918b350f02 0x49613784db024a 0x676092802f11a1 0xc94137c5ad1345)) (q (w 0xb0e092819d0a6a 0x136c0ac824d0c09 0xc3c5d381e8861f 0x106a187c4db14d6) (w 0xd6428f81a702b2 0x2ec20d3c4db061e 0x69c4d389ab02b2 0xd0c2108997039e)))) (q (q (q (w 0x136c194854b09c6 0x4940ce853501de 0xc8413740ef8586 0x496092819d0a6a) (w 0x49407784db13e5 0x4960ac858a81df 0x676030808d17ed 0x69e10b82190b81)) (q (w 0x9be1ec80f508e1 0x58a161c3d90651 0x72c5288b6515c2 0xc461be881c8397) (w 0xc4e21383ff1a65 0x1052161c2c30a11 0x21f43604315934a 0x17bc315866d0516))) (q (q (w 0x256424f435980c2 0xb746398b3a87c3 0xe961d2841687ff 0xcac1a0867102d1) (w 0xca43c08b228837 0x1ea459087be892b 0x94c4ed830e89df 0x269c0ac818084a7)) (q (w 0x2cd41cb81cd04a6 0x1a8c1ed84950642 0xf6c213418189b6 0x602129c781092a) (w 0x136c2a583971a5e 0x6a4033418184a6 0x269c0b1830f1a7e 0x19e26d896301de)))))) (q (q (q (q (q (w 0x14c104888f0db5 0x9ec5868a410fc6 0x2f4c2b981650d62 0x2eec0338159049a) (w 0x7bc05a854b0302 0x73c46889f30042 0xac01781cd038e 0x94c59a81ad064a)) (q (w 0x2cd44f180ef09b6 0x270a010c4db04a6 0x1e840c54067963a 0x14c103814b0506) (w 0x18442e28523166e 0x1442d8418180c2 0x18431641a980c2 0xaec16987be838f))) (q (q (w 0x6a41048253835a 0x8d403a825d15b2 0x2c7414482850ed6 0x20643bb87a901b6) (w 0x17142c785c30fc6 0x6a603382dd0c22 0x94e11a82dd04a5 0x94c4bd80070b61)) (q (w 0x2c7414480751046 0x18cc12e8ad901b6 0x2064033858f0b86 0x1ddc3d481f70ed6) (w 0x1df40b4425380c2 0x17e42e387a91226 0x18b412e85b884f7 0x9ec0fe8289050a)))) (q (q (q (w 0x170c10b897f0432 0x20642c780670ed6 0x94c58e87a90eee 0x7f41ac406780c2) (w 0x118c2918789009a 0x99c515427b8146 0x2c32a430f84ba 0x191c2ec843501ae)) (q (w 0x1841e5878708c6 0x13e41a68594864b 0x30f421243978a22 0xf2c21c8433114e) (w 0x33dc3b9449580c2 0x22d2280c14b02a2 0x11e2174c48f05d2 0x18446983b70c5a))) (q (q (w 0x144603088ae8a13 0x19b402180cd0395 0x7dc4d041cb9226 0xc240c78a108a6b) (w 0x155632085c90616 0x11603080450321 0x1d7a0c8c6a90a29 0x20b440645598126)) (q (w 0x11863af8461025e 0x17144a88c630f99 0x209a2b6c0610c22 0x5bc040457189a6) (w 0x1efc118877a8b17 0x1a22cac4bd0c72 0x1ae076806b0f96 0x19b42f28689147d))))) (q (q (q (q (w 0x227c3d4812f01db 0x18b603088a28c0b 0xa0f0c06103c1 0x1842de400380c2) (w 0x16fe03085be8b7b 0xc7a319c0610d91 0x1843f6431f80c2 0x193e030864e8cab)) (q (w 0x16c22fac0610be9 0x1842da45b180c2 0x124603084908b6b 0x2b4a33dc06115b5) (w 0x1845a446a380c2 0x1b260308a448d7b 0x54a34ac0610d29 0x184511415380c2))) (q (q (w 0x1b6e0308a948d9b 0x1912370c0611755 0x18442d464580c2 0x12c603084b08ddb) (w 0x2892397c06118ed 0x184640474d80c2 0x1df60308c908ef7 0x10fa0c5c0610315)) (q (w 0x18454d443f80c2 0x1603080048eff 0x2982218c0610861 0x1845cf479780c2) (w 0x1f0e0308c428f5b 0xfca11ec0610479 0x1842c043f380c2 0xdce03083728b03)))) (q (q (q (w 0xc62067c061019d 0x18410e431980c2 0x1f160308cda843b 0x76a23cc06108f1) (w 0x1840ff41db80c2 0x7fe4e2828880c3 0x36c291862b0511 0x18523e3c7a9016a)) (q (w 0x31043c4825d03b2 0x5ac3af81271296 0x2064144828702de 0x171c3f188230eee) (w 0x18ac25e86390bf2 0x15643d4829f0a46 0x3844d447c98f52 0x231c17e81ad0f97))) (q (q (w 0x5640ab808b14b2 0x277447d898b02ca 0x49c16580b50536 0xb742f289428f9f) (w 0x1f460458a591246 0x49c5a387cf1342 0x1f241658251016a 0x4523e4c75f0fc6)) (q (w 0x66431c80cd0bca 0x2cda3e7c7d10612 0x1f3c14d82930116 0x29643af82dd024e) (w 0xb2c12880b5168e 0x39c2fb47cf8fc6 0x1fb611a84ac8fa3 0x2d457085891495))))))) (q (q (q (q (q (q (w 0x1bfc211832b120a 0x118405683b90766 0xdfc4d487e30ebe 0xe4c04589e306c6) (w 0x203407387d108ea 0x27c455b446187be 0x278c01480b506da 0x24ac19587e3120a)) (q (w 0xd8c05386c30846 0x1d04090847508e2 0xdb61ef8461105a 0x4841b680cd0c8d) (w 0xf7c230882d0e82 0xdb63e8875f0116 0x1c84230c1270ebd 0x296404987a88fa3))) (q (q (w 0x171c32082dd000a 0x17e429189c30bae 0x10bc3af87771032 0x11443e88721055e) (w 0xa7c2ac87c6800b 0xe7c00c87a903ea 0x12f431c45598f92 0x6922ebc1c901fa)) (q (w 0x175c05a85f90b8e 0x1f3c3f187a9053e 0x696390855910f6 0xdc0a3888119ad) (w 0x2604340864105ba 0x17e429189c30bae 0xde3d48b1d0ed6 0x287c14c8505134d)))) (q (q (q (w 0xca41b5803704a2 0x2004010833f104e 0x109c1ed83c30856 0xdb43f181a5000a) (w 0x1d7c0f08740806f 0xd242678143097a 0x206400b8037068a 0x10ac1b688010eee)) (q (w 0x2d201bc1a5000a 0x21ec00c81f504a6 0x1c0201bc037073e 0x5c4c281478dae) (w 0xdb400280370ad2 0xde6ae880c800b 0x140d2cd6b1019 0x15660fa80b4800b))) (q (q (w 0x7d61cf801903e9 0x22c0fa8b1d0f8d 0x21ec1cf8019000a 0x132442584ac83eb) (w 0x1076045842f083a 0x5c08d84cf006d 0x270a1b6c36d03ea 0x8d41b68113108e)) (q (w 0x10742fc84ad0b8e 0x1ea4002808b163a 0x49c231436d8ebe 0x2d4390875f168e) (w 0x7d41b682cb0156 0x2d7a002c0050116 0x2b5c56f41f586ea 0xdd601285b286db))))) (q (q (q (q (w 0x86c1fa84370de9 0x5a42c7879111ae 0x1b0c3808b4f016a 0xe7c00c833d0a7e) (w 0x2ab41e1881d08e6 0x17423a83ad0656 0x25c220ec37f075e 0x1c9c3e145699372)) (q (w 0x1f0a2ebc6e30e72 0x1c9e37587b70ece 0x1c922b4c5d70ad2 0x15a4372874b064e) (w 0x24ba193c0b50e02 0x2d4372874b0436 0xafe15f830a8ad3 0x175e10d80550de9))) (q (q (w 0x190430982bf0229 0x1f1e2fc85230b8e 0x642b485d70e4e 0x125c09880b5073e) (w 0x10c02e841d064e 0xe7c00c8aad075e 0xc9e1ba837f08e6 0x1d2a20ec12b0e95)) (q (w 0x1d9c3db80b50f86 0x2b3c55686eb083a 0x2bec539441d86fe 0x10c012895102ca) (w 0x184c05a83270b66 0x15a61bf8acf0a46 0x33c160840f0ad5 0x13540b2880b0402)))) (q (q (q (w 0x12c434d89870b5a 0x1dd40b480a10c66 0x22c10d883b102a 0x214c2f282e510be) (w 0x4ac5938639126e 0x275c1ec815a819f 0x217c04580cf0682 0xb941d780430eba)) (q (w 0x2b3c05a84f50ad2 0x10741bf832709c2 0x5a40b087a2819f 0x1a943718011001a) (w 0x59406885bd15f6 0x226c4a886e515be 0x2ab437b86e70086 0x90c1d785230c26))) (q (q (w 0xb943c28bf10476 0x2d455680cf0dfa 0xdfc19384e1159e 0xc9c54785db083a) (w 0x33e43f8a728023 0x2d4372821b0be1 0x45c045896482b7 0x171c309815b182a)) (q (w 0x10c02e85f90a46 0x16cc0088aad064e 0x55c28e892882b7 0xb5c16d83ab08d2) (w 0x60c27680270586 0x285c239896f075e 0x440ad85db01ce 0x33a008c32706fe)))))) (q (q (q (q (q (w 0x444f984df151e 0x1bfa008c32706fe 0x1d7c3df874111de 0x16402e80b512fe) (w 0x33e2d980110086 0x56e1bf896f0f45 0xc9c0ad818312c9 0x38c193837f14e6)) (q (w 0xc9c1bf8a7282b7 0x56c43880cf01c6 0x33e1bf80cf0442 0x4c416b82dd1711) (w 0xebc3dc8059004e 0xdfc19385db0022 0xdfc56780cf01ce 0x1e9c59087bc8023))) (q (q (w 0x56e09885b2819f 0x47608d80890239 0xd6c08e883902b5 0x1641a38b310646) (w 0x16cc00880b10236 0x30dc361411d952e 0x14fa0adc37f08e6 0x4740ad811f1542)) (q (w 0x4762d9805906fe 0x47c2398ab509d9 0xdfc08e85b300b2 0x2e208ec11d0f72) (w 0x1d7c4bf835b0112 0x16b426584cd10ee 0x88405a80110162 0x125c08e80590086)))) (q (q (q (w 0x16cc47584930d86 0xdfc47586c312de 0x2e65a7870e8113 0x14fc12a811f88ee) (w 0x442398a970676 0xdfc40e85b3004e 0x1e7c47188d282b7 0xeb4195871302c3)) (q (w 0x22408e85b30086 0xf0c0ad801102d2 0xdfc23a847308ee 0x445de87548023) (w 0x56c0b48089023a 0xdd41bf847308ee 0x226120828a8023 0x259a08ec08b022d))) (q (q (w 0x1e241db826703b2 0x4bc26486b709ee 0x60e1ef847082b7 0x1af2100c5b10ca9) (w 0xdac5ed852b03ae 0x8860c5852283af 0x99e1a5838b1349 0xa842cc8563050d)) (q (w 0xc9e08d87908587 0xd1e0bf805b0fcd 0x1e2417782ad0b71 0x12f431c8ad50f22) (w 0xdfe132841486eb 0xa0631782810c8d 0xfe21d5c0430425 0x236c34784151786))))) (q (q (q (q (w 0x16e21d6c6390c7e 0x8d43cd440f8b62 0x7a65f581e8883b 0xf02234c47713e9) (w 0x322266c5f50cc6 0x30842fc451d8162 0x2e1409e452b8662 0x27e43d4453f8e42)) (q (w 0x986130895a8ac7 0x15a64bb88b1097d 0x191c02780d70b7d 0x1e841f9819d08c6) (w 0x190c32a419d8eca 0x16ce62a80b487e7 0x2a22ebc21515be 0x1b5402780a98b6a))) (q (q (w 0x10f432a45db912a 0x1852284c1c70a12 0x229416f82e10312 0x15d22f8c4bf0ed6) (w 0x1c5a134c27504d2 0x16d43294275983e 0x12c40e389ba8beb 0x6bc0b3816d0b72)) (q (w 0x148c3098205040e 0x194e19f8328835f 0x202c3da8d4d0a45 0xfc13b849e8cc7) (w 0x127e563880884ef 0x844109819f0971 0x12e65c881388427 0x98c18281af0169)))) (q (q (q (w 0x6b42d38b050fca 0x1a7c365810d0216 0xb9411f84bd0c5e 0x4e43b788050eaa) (w 0x293a0d7c8a101f2 0x82c414849f0a2e 0x1b405a8043042a 0xd408d825700ca)) (q (w 0x228455980150272 0x6be0d78d5d04fe 0x14f46b586630169 0xf40218057042a) (w 0x19403681e303da 0x2ac62b8a8102c6 0x11dc08d81af05f2 0x5401a849b0766))) (q (q (w 0x7bc4508ab309da 0x4e407184b90022 0x6be2e88328807b 0x57c082808305ed) (w 0x339c0d741e3806a 0x46c01a802906f2 0x38c45081391566 0x298a01ec139007a)) (q (w 0x6be01e84970236 0x4044ac83fd138d 0x38c0d7813b006a 0x1c0401e811b092e) (w 0x184c6718206807b 0x68400d41af8a46 0x1c3a00dc06500d2 0xf6c21141ef85ca)))))))) (q (q (q (q (q (q (q (w 0x133c25b86d68417 0x228409a845104af 0x51a131c11b0276 0x51e08d84cf096e) (w 0x20c410a81311a51 0xde609c82630236 0xf6e14d8bdf11cd 0x15ec2b98aaf09b9)) (q (w 0x16921fec2630af2 0x20c410a83fd09f6 0xb943e9823507b6 0x2394460812f101a) (w 0xff625e86bf0b56 0x15451382e506f1 0x274407c83fd0eaa 0xca21bcc147007a))) (q (q (w 0x98c229844d18ba 0xf4c12b437986f2 0xde4559813318ba 0x1282131c11b04c6) (w 0x11dc1e74379855e 0xde421784cf0f7e 0x16b408d85f90d02 0x40413b8086879f)) (q (w 0xf4c01f801b004a 0x5c267844b089e 0x158401e83cf010f 0x4ec099811b183e) (w 0x40213bc2631566 0xfc00d802512b2 0x98c01e8086879f 0x2acc09d81330236)))) (q (q (q (w 0x11dc2a080b6810f 0xde421784cf143a 0x307c13b808709be 0x7ca043c11b1566) (w 0x287450985030052 0x15c05a41f3899e 0xd4036821513fa 0x184c0f989ed0086)) (q (w 0x19cc0558c350a46 0xc845c3888306b6 0x133c2d6833701ea 0x98c01e811b08a2) (w 0x273a07ac4df010e 0x137c50e41f38af6 0x12f436581f30a82 0x165a13bc0f501f2))) (q (q (w 0xaec34a84ab07b6 0x159c1e482350476 0x150c2a2812d0b3a 0x25e441b873b09a6) (w 0x9dc2bd85ab129e 0x12f435f86cb03e6 0x2744131826d093e 0x21c07a80f9007a)) (q (w 0x9de2e0864e81eb 0xdec1ce854b0b5d 0x289c10a88308577 0xb74066805513b2) (w 0x29d444084290eaa 0xecc15d883706d6 0xd42fc86810236 0x940f142bb9142))))) (q (q (q (q (w 0xd6c19bc06d00ca 0xf0c15d842b068a 0x3e400b811b1132 0xd4136803d13a2) (w 0x3d43808263010e 0x20a405a42bb9142 0x19410a85890086 0xd404180bb00da)) (q (w 0x2afc1d189ba868b 0x27441e18429059e 0x4a21adc5f90d02 0x19400a835b017e) (w 0xd1408080cd004a 0xaec04580ab05f2 0x2284136849f006a 0xf400b87010236))) (q (q (w 0x298c131808701ea 0x98c04380f5002e 0x1a2043c03d0236 0x7c0af82f7004a) (w 0xd419b40f5806a 0x5c1b486b28253 0x21ec01e811b099e 0x2be405a4263810e)) (q (w 0xcde23b870e8577 0x21c01e887b002e 0xd1613180f905ca 0x3d21adc1ef01f1) (w 0x214063801f04e2 0x46c055842707ca 0x98c4508139007a 0xb7443240f5868a)))) (q (q (q (w 0xde6080801f019a 0x109c05dc0bb0251 0x4e408d808507ca 0xf41a282631142) (w 0x46c07a82f906f2 0x4e401a80f9007a 0x3d61a282631142 0x2d2094c4090415)) (q (w 0xde6318820b8456 0xca41ce85411a82 0x9e413880c70252 0x7ac41b816306d6) (w 0x1a45068013002a 0x9401582dd00ca 0x404016801f019a 0xf44e880f90236))) (q (q (w 0xd4043887b04da 0xd1413188a10272 0x46c05d401f81ea 0x4e400f83451142) (w 0x67c06440bb84c6 0x26fa063c01300da 0x31c0b182f703e2 0x2ec215833f0652)) (q (w 0x228401a80870236 0x7c0428083068a 0x339205dc2630272 0x540b1832903da) (w 0x9403280690026 0x20c04280bb161a 0x228401a8345003e 0x7e08d82630272)))))) (q (q (q (q (q (w 0x2c3408480251611 0x2ee45081390236 0x13cc43881ef002d 0x114c04380bb08ee) (w 0x4e401a803d01f2 0x2ee00f84511142 0x2762063c4771539 0x16ac47280c703c6)) (q (w 0x31e45081390236 0x20dc2a082150c19 0x5c506839d13b2 0x9413680b5018e) (w 0x4c4014802700ae 0x274407c80870086 0x11342298329007a 0x11444508139006a))) (q (q (w 0x32605d82dd003e 0xdac2a083790aa1 0xb441b80cd073a 0x274400b802102be) (w 0x9b44508139006a 0x15044e981f281eb 0xd4016839c8203 0x31a016c8a10272)) (q (w 0x3d4080802d01ee 0x1a405f80c103d6 0xb74064890300ca 0x3e419480350176) (w 0x113422981391142 0xf408d801f08a2 0x1b441e7401f810e 0x98c1e9844b089e)))) (q (q (q (w 0x7c55981330276 0xa44f6401f8236 0x60c40e84ed002a 0x4e4559811b01ca) (w 0x412016c01f1142 0x3845578035002e 0x6ba01ec01f0236 0x2d4021849f02de)) (q (w 0x46c3f28031141a 0x26f44508139006a 0xbd417981630026 0xb4559811b007a) (w 0xbe40e788a1006a 0x7c09c80e1104a 0xd8419f849e807b 0x68c1d983291052))) (q (q (w 0x46c036839d042a 0x1f9405a87cb05f2 0x4c56580850086 0x2c3417a82f302c6) (w 0xb40188131002e 0x7c09c803501c2 0xf42a888a11566 0x4c400b8b0d05ea)) (q (w 0xd4070802d0062 0xf609c801f1142 0x4c01e822f00d9 0x2c3417a82f302c6) (w 0x46c0188131002e 0x7c070802d1566 0xc64508139006a 0xf604182f301fd))))) (q (q (q (q (w 0x70c0138cd302c5 0x3844508035007a 0x46c00f8ab30272 0x8c19d832880db) (w 0x3fc01c8017010a 0x334c0b182f5020a 0xf403680310052 0x46c01680e1006a)) (q (w 0x228409c8ab3003e 0x7c17a815c8047 0x8bc59e402d8272 0x4c08d83b3006e) (w 0x2284559802d02c6 0x95401140318272 0x8e00f813901c2 0x58c01180ab1501))) (q (q (w 0x46c55988a1005a 0x4e4070803d0062 0x336408d801f1566 0x38401e81630026) (w 0x4e4559801f0236 0x228401a802d1142 0x12dc0fa40138272 0x133c36b8497093a)) (q (w 0x5c01382548047 0x1b5c00a84b700ca 0x20b421380ab099e 0x46c07080350046) (w 0x560098451003e 0x4ea011c1470025 0x132c1e9813307c2 0x46c01184510896)))) (q (q (q (w 0x2d2011c87f0026 0x9e0d681c9018a 0xb6655812b144d 0x184c11a802705b5) (w 0xbe40168523095a 0xda4339808b0156 0x114441c84cf002e 0x16b4011811b0276)) (q (w 0x5e00f80e10026 0x5c00a8461183d 0x4e38080130b5a 0x562158b150859) (w 0x5e3238a69059d 0x191a00fc0cd1571 0x2c2ab402381ae 0x19ec56f40098012))) (q (q (w 0xc611280b4804f 0x1ff201ccb650169 0x2d2032c76d00c2 0x2d2036c5ef1246) (w 0x3f405a40858396 0x118c33b83a4810f 0xb0c20a40bb8bf2 0x2fe42485c311ae)) (q (w 0xd2c005838b0629 0x191c23188d30cee 0x1fe43fb85f91266 0x99a060c7870eda) (w 0x2ec46987db0ed2 0x105432384630016 0x1f6420b85f90cee 0x3162fc8a9f0cee))))))) (q (q (q (q (q (q (w 0x31606280bb0fbd 0x1e5a063ca030169 0x190c23c400b8016 0x19dc259834b08d6) (w 0x1952064c5f911a6 0x121c1db86370cd2 0x163c46988d70716 0x3de2de860081eb)) (q (w 0x34d207ec84d0fed 0x1ec445540ff8d16 0x10dc51f41018f66 0x27405085be820b) (w 0x32419288450862 0x42611281848193 0x10bc0858469099d 0x19dc08d84b30bb2))) (q (q (w 0x822094c3cb0bf2 0x322098c14d0296 0x253c649879f1822 0x3f2064c3cb0b56) (w 0x324051866d064a 0x171c4a787eb1926 0x5a41e585f90b56 0x4ce3368a7e8193)) (q (w 0x30a0a3c21312b5 0x28c32340c38292 0x28c1ab87988293 0x57e21b80c482bb) (w 0x2b620c2c2170aa9 0x83c05a419f95aa 0x6be34182088347 0x1b020e5c2e517e1)))) (q (q (q (w 0x9840a341e3860a 0x2d3c4e1414782fe 0x22c021814683db 0x17e42e38647022a) (w 0x30c4055898683df 0x5fc06c810108fa 0x3152080c1ef01fa 0x4043d9892f042a)) (q (w 0x1e541db85088203 0xea0fac3b50f6e 0x1e241db803b85de 0x2c6c25f857b15aa) (w 0x3f406c8c110ece 0x12f435f85230c82 0x171c6578114841f 0x2c843cf42138bf2))) (q (q (w 0x83c10987b5044b 0x19042d588fd09ea 0x17c2107c1010a46 0x1ecc3ce823f0772) (w 0x83c3b687f90fee 0x148c31586410202 0x27ec101410183ee 0x10a41b281f30f82)) (q (w 0x3e41e580d914ea 0x404009816913a2 0x239447e88c109ea 0x10f432741018b56) (w 0x11f44558bb70da6 0xed41db818b0432 0x1c8c44a80fd0f6e 0x14c09885f90b8e))))) (q (q (q (q (w 0x148c3098101016a 0x1a6c26a87c083e7 0x122453a80a10b7e 0x5a407c83cb03be) (w 0x23f427a81f30026 0x17e433b85c70b56 0x40405a80530262 0x5da0f9c5230c26)) (q (w 0x14542be82df037a 0x1aa43278ad90bfe 0x342df85b10b6a 0x3c54342038432) (w 0x15fc32885bd06e2 0x2544107c2090582 0x35410c82170406 0xed439188df057e))) (q (q (w 0x1fdc4e887b3076e 0x14c09881f30ff2 0x19043098101016a 0x148c4a785c70cbe) (w 0xe7c27a85ab0bf2 0x8414686c48203 0x27bc352834309b6 0x7ce26d817f088a)) (q (w 0x265a0fac1f50f69 0x1e2a117c10109b6 0x1ef416683b70c16 0xed423e8a3f0f6e) (w 0x98607e80d901ae 0x7bc109822503e9 0x8bc39d82610c8e 0x16ac4bc88fd0202)))) (q (q (q (w 0x148c32085f90d1e 0x22ac01087b08427 0x316407e82610116 0x84c05a8723166e) (w 0x4042fc85c70d1e 0x20c441982888427 0x1dbc47385b505ca 0x28c4dd8119195e)) (q (w 0x148c31580d905f2 0x171c2d588fd03be 0x4c0b485f90cee 0xb940d68856845f) (w 0x8ac117817f041a 0x36460a84f503ee 0x1f4c11a8782845f 0x2d44f5883709b6))) (q (q (w 0x3642d588c1045e 0x84c009816901f2 0x1b6c2eb41018202 0xedc56a879d0427) (w 0xb9432084bf12ae 0x27443d98523125e 0x4043b687f90fee 0xbbc22489668203)) (q (w 0x270c3c484a10b2e 0x1afc3b3870d01d2 0x6e2074c57b097a 0x22c1cd41b98f42) (w 0x9865dc88c9045f 0x1f4a080c5ad0201 0x179c460882f1336 0xb942b442638daa)))))) (q (q (q (q (q (w 0x9c61158c5484cf 0x364172822f04c5 0x2da4157878c84c7 0xeac22f428d8e2a) (w 0x256c10a808b039a 0xb060bf8a5b18aa 0x23940ed80eb04c1 0x18ec22484410bca)) (q (w 0xabc53c89cb0c72 0xb941608715051a 0x1fe40bf81c10af6 0x16b44e841c18f66) (w 0x5a436f89f684c3 0x2bd447e80431206 0x2d2160c0d90b56 0x40457f81ef0e86))) (q (q (w 0xb3e43d81688587 0x1a3c16087b5020a 0x4162d682c30bf2 0xb063d78b210f31) (w 0x322161cb1b0941 0x1904160887b0b5a 0x40427a81050a46 0x218413180b48193)) (q (w 0x98e2d687d8820b 0xb940828cfb1385 0x7a217bc1010f5e 0x136c1c086c7145a) (w 0x7a626d89e510f6 0xc3217bc87b05ed 0xc560bf864106be 0xc963da87b1147d)))) (q (q (q (w 0xbdc25e86890b5a 0x64c2dd4345820a 0xbbc1868a1919ea 0x161c320862b1092) (w 0x1a4c34685f301ae 0xc9423e80ed070a 0x1edc0b487b50f62 0x1e5458d85ad0ece)) (q (w 0x1e7a064c3450192 0x28c41740ed8fd2 0x5a42d680ed0542 0x32617b80c9068a) (w 0xec40b2804312a1 0x138462d42f78a1a 0x7455241c18382 0x7651e8c4d0106))) (q (q (w 0x21dc00e89b713e5 0x11dc1748735051a 0x1e3414d87f7116a 0xb9443d81691586) (w 0x45a00ec5ad0f66 0x15b437684b1001a 0x8ec2f78adf15b2 0x148c4978bf10486)) (q (w 0x743ff81b50f0a 0x1fe43b681c1016a 0x241a00ec7b305ca 0xf5c34b40838682) (w 0x1143218669013a 0xeec1de84870caa 0x1db43fb8ac3059a 0x20c0b485ad0ff2))))) (q (q (q (q (w 0x19e434986390bca 0x1bcc14d83150612 0xb9427a8347088a 0x1163eb801d0f66) (w 0x6162918185125d 0x1ffc02280b5036a 0x9fc172801d03d2 0x1ecc08087d70ff2)) (q (w 0xb944e1401d8192 0x743ce82a1008b 0x9b200ec0c90f66 0x16b407c40c98b5a) (w 0x2abc5f888368383 0x16b41a380b505ca 0x305413081c101b2 0x7a600e81010192))) (q (q (w 0x72e05a81cb106d 0x16c1158b8d0081 0x1c0408d8aaf0396 0x16b407c80d903d2) (w 0x98460a81010192 0x734484401d803a 0x1c8c0f780b480b7 0x7a600e87be8203)) (q (w 0x99c3d44105820a 0x7408287bf01b2 0xb3a115c01d1002 0x134430b428d886e) (w 0xb3e25e87c10d96 0x20044da879305ca 0x5a400e87e30f7e 0x30fa174c22b0026)))) (q (q (q (w 0x2ca451882070116 0x18bc11a8c0d016a 0x4bc14d8301060a 0xc5629185ef0c26) (w 0x2032192c2a11609 0xd1600e8341825e 0x16403543478456 0x46c61a872106af)) (q (w 0x1bac1ab870c86bf 0x4a21b0c6dd0236 0x1a04214836310da 0x4c0b483cb0bf2) (w 0xba41a3836101b2 0xd86115812b024e 0x21bc60083570e29 0x49c174834706c2))) (q (q (w 0x173a115c22b0236 0x2bd448f80430146 0x148c32084ee85d3 0x1f8c1188101068f) (w 0x51c05a4361803a 0xda62de861c86cb 0x41600e81051001 0x203443d860502d1)) (q (w 0x3640828361003a 0xba455d437983d2 0x4141b081e906f2 0x2032082c01d1002) (w 0x215a174c12f01de 0x104417280431702 0xdac4f58a75016a 0x4c0b487e3104e))))))))) (q (q (q (q (q (q (q (q (w 0xd862fc868101b2 0xd405782910fb9 0x24240a385890056 0x15e02b817f0422) (w 0x740f482e906c1 0x7440081050456 0x7a62688b54828f 0x28c58e85950d81)) (q (w 0x148c315816905f2 0x7408281470026 0xd7c1a28104828f 0x4140938701003a) (w 0x5fc4c3401d828e 0x118c021805a820b 0x83a02dc1050116 0x17e432f80d50406))) (q (q (w 0x148c309813108c6 0xed439182170432 0x1bd437786f7076e 0x2d402587c70436) (w 0x16ac4a78b6100b6 0x74290845b09ea 0x16e21f87ac8097 0x4161da82a70b82)) (q (w 0x1cb45a7848f0e1d 0x130c36d80b6828f 0x86410b8ad515be 0x2d409b818b076a) (w 0x1ebc3da83b704e2 0x190429087b70ece 0x7ec42b420f8a46 0x12c40cf892e83f7)))) (q (q (q (w 0x14c02687db0ed2 0x2b54202870e833f 0x86410b82e50af6 0x19040cf8131057e) (w 0x12f436585230c26 0xb940fd892e8423 0x9c405a8211022a 0x12c29185ef041e)) (q (w 0x135451a404b8a42 0x169c56a827c83f7 0x179447286390b4a 0x24f40ba420f8bce) (w 0x2852115c6010afe 0x1b6c115427d8096 0x64c1aa814d03a6 0x22cc3c6893b09ce))) (q (q (w 0x9f411f82a1037a 0x24bc27a82e50af6 0x76a0c9c52116c2 0x18ec1f7835511ca) (w 0x1e3449d81bd0457 0x15ec11f8b210206 0x1e7c473804905ca 0x12640287d90dea)) (q (w 0x1bba081c2110e45 0x40c3ed87690f86 0x116c5b080490326 0x1260258521003a) (w 0x1afc22182ed0075 0x1d9c25e82c31386 0x1ed43b5857b1636 0x12c27a803b8f2a))))) (q (q (q (q (w 0x1a6433581fa8327 0xe5436d831f086e 0x2a741da83b7090e 0x18f449b88e51092) (w 0x15ec3d086390c76 0x7744e985a483f7 0x29ec53c818f0c2a 0xb942bd81fb15aa)) (q (w 0x116c27a87a10eca 0x16fc32241fb8a42 0x53404f844309ce 0x1e340de893b01aa) (w 0x15ec13388b31082 0x7ec11f82a105ca 0x17c0c985210206 0x12600e804b0092))) (q (q (w 0x254c221848b1349 0x24dc3c6893b013e 0x8fc17282671082 0x1e6467d8a670c72) (w 0x1243ed87690582 0x8aa024c04b0326 0x1e340de893b01a2 0xb942bd82671642)) (q (w 0x124402879f11ce 0x7422d804b0326 0xaa410940498b5e 0x56c46983b70316) (w 0x4dc025c4f50a46 0x1d9c3db81f3016a 0x17c58d815a80bf 0x7427a81230f62)))) (q (q (q (w 0x1efc3da87670092 0x4de066810080bf 0x4c40ad84b1117d 0x85c35f8613197e) (w 0x12f429180a10432 0x14c05d87230f8e 0x7cc05a815b886e 0x48c0b4805f09ea)) (q (w 0x2ea0c9c049003a 0x5a40c9815d086e 0x16bc024801d0246 0x12c41548ad88327) (w 0x1c8c3e389c30142 0x270a0dec053166e 0x2d40f981fb91ce 0x48c0b482e5037a))) (q (q (w 0x1dbc02f8049003a 0x64c4068193100a 0x1b6c1a5863680bf 0x121c56c8adf0cd2) (w 0x24bc4ab82a90cee 0x10dc17284f71782 0x116c0c9c7db0ed2 0xe2c1f986968423)) (q (w 0x166c16683c306a6 0x236c424868f146e 0x18f431f85790b0a 0x13d453c89cb0c72) (w 0x2d2109c43705ca 0x84c67d821103e6 0x1f6c00e812302d2 0x257c1ae41238f5e)))))) (q (q (q (q (q (w 0x842a7828f14d6 0x48c3f141f389b6 0x126024805f0fb2 0x12202fc0a3017d) (w 0x2e2024c01d0022 0x11ca05cc477092e 0x2e63d780b9026e 0x402091c5ad0091)) (q (w 0x125c3f1836701a2 0xac6024137803a 0x2d439187e28057 0x4dc23980cd0056) (w 0x7402481230172 0x1efa015c01d0706 0x22c32340b98246 0xcfc1b3842b01a2))) (q (q (w 0x743618497014e 0x3442b487a8814f 0x745178367169e 0x48c02480b9014e) (w 0x9043be40a78056 0x191c23184ad01d6 0x1e5458d80a303da 0x2e622d87670f5e)) (q (w 0x2e455d80a30649 0x7401580a702d2 0xb24271402b8092 0x17b426d84931426) (w 0x7402481f30246 0xfa2053c02b09b6 0x16b43df8abb0542 0x136c476816902ba)))) (q (q (q (w 0x12400e802b014e 0x2ba2015c01d0022 0x10cc288404988ee 0x11c41e185d9082a) (w 0x171c51880cd01aa 0x1522053c5f90cee 0x128418385970476 0x42c18a82c513f6)) (q (w 0x1c3c2d28391014e 0x172402482e50af6 0x148c31c86bf0d96 0x13d413880b5097a) (w 0x228407c8169003a 0x4bc402876f0026 0x4bc406802b04da 0x28c58240498056))) (q (q (w 0x12405cc2f911ce 0x4bc00980f902d2 0x12600e80110056 0x126427184670805) (w 0x74517813908ee 0x124015813901f2 0xd9c24b8a2e8093 0x7401581210092)) (q (w 0x12f4365874c8057 0xc5c18d848b0af6 0x48e0a387b48093 0x1ed209bcb410201) (w 0x2ca44a84147859a 0x184c0a382cd1016 0x2d425e85230d12 0x1a940b4864902ca))))) (q (q (q (q (w 0x51e2708a470a2e 0x8920aec7b10585 0x12f431c8689059a 0x51c0b4815d03db) (w 0x51e01584e1148e 0x203441e84531499 0xb3440641f3867e 0x12f434481f302d2)) (q (w 0x47c2768147068e 0x11dc1ad8477003a 0x4c439c8202823f 0x34406a8951076a) (w 0x40c0808053076e 0x148c30984f51a3a 0x1cdc0688bf0828f 0x2d446e81471016))) (q (q (w 0x1c3c3c8821518aa 0x48e0158123169e 0x51e1918a4711a9 0x1c3c37582dd18a5) (w 0x40406687b50772 0xf0c532895283e7 0x177c35381951aee 0x2ac0f986450db6)) (q (w 0x1edc075845b09ea 0x1afc080857b0f6a 0x6562c786bb097a 0x6543d884af0d9d) (w 0x1afc56a83b701d2 0x148c2bd84bd0c82 0x138427a87af0f6a 0x656210898681d3)))) (q (q (q (w 0x27bc1e680cd08e2 0x5da0f9c4e103de 0x4c40c4800d01ee 0x2cdc4a880d51136) (w 0x13d4081810100a6 0x3de291861304fe 0x12c42b6800d08c5 0x215c56c8243033e)) (q (w 0xb944978ad50d3e 0x1f6c3b487e1036a 0x3de25e863901ee 0x11bc1b18b951215) (w 0x33419581950fb2 0x7bc4f7817f03e6 0x47c27080f7016a 0xac2fc865f003a))) (q (q (w 0x2d41a189ee8207 0x3a4270810301ee 0x74015811f0246 0xac270801d028e) (w 0xab430a40e9823e 0x2b5417387a10eca 0x3de2bd8b2114f2 0x13ac272831d1469)) (q (w 0x35400182030cd6 0x1c8c09883b5001a 0x3dc0298b3712a2 0x1b2c31c83b70772) (w 0x184c2c786bb097a 0x894497840b0a46 0x13d416080cf0076 0x12f431c801d08b6))))))) (q (q (q (q (q (q (w 0x3da01dc02b01d2 0x1b2c31c815b0772 0x574112892f097a 0xec0b482c1019e) (w 0x13d407484bd0c72 0x80c4a8403b8056 0xed406a8819104e 0x2cdc1db87c70262)) (q (w 0x184c27a80530202 0x1efc40687e30a46 0xac27080ff016a 0x1c8c0ba40e98076) (w 0x6242dc85fd0962 0x2c4417082df013e 0x158c3b584bf07d2 0x1ddc40c87a9163a))) (q (q (w 0x170c25e86390fc6 0xec07487bf0b1e 0x2dfc1c6403b89ea 0x198c4a8830502ca) (w 0x138413880b500a6 0x184c25e86bf025e 0x2e40b440e98a46 0x203205cc01301f2)) (q (w 0x9b409780b901d2 0xec07c88a1106e 0x10f43d6403b8056 0x2e61da83b70c9e) (w 0x1bb4370860102ed 0x3a63e38791009a 0xaa40748cef0ad9 0xe52074c1b5055a)))) (q (q (q (w 0x4401d40f798be 0xa04348403b803a 0x12f431c80d105c6 0x2d3c24789568207) (w 0x1a4a08fc7b50e5a 0x346c1fc890900da 0x2ac23b89e30052 0x20742fb81830116)) (q (w 0x1b63d7845b118a 0x9c4088804b0169 0x1ec45b081010176 0xec08f806d02d2) (w 0x1ebc3b387b7003a 0x1ad2025c7bf0f6a 0x111414d836701a2 0x2ac07185f680db))) (q (q (w 0x11145c98269056e 0x2154491411f87be 0x264c33a808b085e 0x11dc27684990936) (w 0x1c0a091c3df138e 0x34415785f70156 0x2d3c08089c3019a 0x406025803b003a)) (q (w 0x2cfc5e581ef18e9 0x12c01581010fc2 0x11dc68983f88203 0x17dc0c186890156) (w 0x2d409180e3097a 0xec00e8101023e 0x1b6117806c81c7 0x2d459480fb1261))))) (q (q (q (q (w 0xb9439b80d100da 0x22c0b288c680db 0x145c19f89930a16 0x2d42768b29036a) (w 0x202c036811f138e 0x7401583df01c6 0x2d2036c04b0076 0xb9427b40d184e2)) (q (w 0x3ee222829b01c7 0x3ec05a815b0325 0xec00e845b09ea 0x3ee03681690096) (w 0x24bc0de82150b65 0x1dbc40287d905ca 0x12c036816901f6 0xe24248404b8b5e))) (q (q (w 0x10e44d385a709a2 0x96412f84c90866 0x85c3c282350002 0x254418183050432) (w 0x9c405a8b290cc6 0x20140b4827f09ea 0x148c30984bd0d96 0x16ac4bc880d0026)) (q (w 0x228441b812f0242 0xac22d804b01f2 0x2292000c01d0076 0x2e40c4861f03fe) (w 0x76434785c30c2a 0x2f042c783b905da 0x1d9c3db876b09ee 0x458d87950f5e)))) (q (q (q (w 0x38a025c1f70076 0x45a036c06f0542 0x1a8c3bf40e3813e 0x2b543228765055a) (w 0x27405082e514f2 0x32fc05d83b70146 0x18e435f82c1019e 0x10dc00081ed097a)) (q (w 0x1b6036802b02d2 0x401d801d0096 0x2ee2fb81688097 0x1c8c13d808b019a) (w 0x1ebc3ca8b1b166e 0x7402580b500da 0x112025c0010076 0x402587b511ce))) (q (q (w 0x15142bc8098808b 0x12c2025c1b305ce 0x18542dc823d02da 0xb9445481890096) (w 0x4bc402876f0256 0x25e425e86cb0c72 0x12b411b82350b56 0x163c2e186c10146)) (q (w 0xbe4009816901f2 0x11441b812f11ce 0x601d802b0002 0x7e21b801f0c8d) (w 0x600e80110001 0x67c323403b8b5a 0x171c25e8639022e 0x344a840458bf2)))))) (q (q (q (q (q (w 0x20644138a7901d2 0x2d0c08a813101aa 0x3fc05a87bf008a 0x18e42e386130076) (w 0x13d425e85f90a46 0x11601584e104fe 0x12e24b81370fc5 0x10c470808b08c5)) (q (w 0x11cc238890b0ade 0x1b60f78c0b019a 0x206434182e50aa9 0x1efc5a187c7042e) (w 0x16b4025806d016a 0x9fc000802b0a46 0x14ba022c01d008a 0x6bc086805317b2))) (q (q (w 0x12e29186130f7e 0x4c08d80571869 0x42c05340578e02 0x2e8417282c70a86) (w 0x1f8c40c88270d06 0x12c0a5801302d2 0x16ac4bc85230b92 0x16b402b80b50f7e)) (q (w 0x400e8701092e 0x5940f4802b008a 0x4c02b80b50096 0xac00080450b5a) (w 0xac008801c8057 0xac01d83468057 0x1162ad85228077 0x1c34161842f1409)))) (q (q (q (w 0xd9c24b8b050dd6 0x4ac0908127163a 0xbe400981690146 0x401d85ad0056) (w 0x49428f404b803a 0xcac1e1850b0aea 0x10bc11686711672 0x8d436081651072)) (q (w 0x163c25686770b86 0x2c7405184bb0bf2 0x12c38084970b5a 0x46c009816905f2) (w 0xac00e80010076 0x15d40ac84008003 0x2ce428583c30a3e 0x1b040b28b2f0836))) (q (q (w 0x12b433b85c3046a 0x10bc05185f90b1e 0xae33f87f6803b 0x24fa01dc2150f21) (w 0xb42025c0b509be 0x1543ca8b1b0cb2 0x1eec3d7857b0172 0x1afc34487b70ece)) (q (w 0x169202bc001097a 0x71c56c406d8f56 0x1d9415687aa8133 0xb9453c8ad50b4a) (w 0x24bc2bd8b21076a 0x18e402b80550582 0x429084bd0d96 0x1694156894c80af))))) (q (q (q (q (w 0x29e44978ad50b4e 0x1ed43b7857b05ca 0x18e43658057014f 0x1d3202bc521097a) (w 0x11f4455843d0886 0x1f12074c4bd0d96 0x12fc2cb80b70a26 0x1e5458d85410886)) (q (w 0xdf402a85370586 0x1eec2bd80e90f66 0x148426f87b70ece 0x3e625e86bf0c72) (w 0x122c0ee876d0985 0x255c2d284ab055a 0xb944978a7915aa 0x12f436586390af6))) (q (q (w 0x148426f80f9071e 0x18e436580a70002 0x15e02b8521097a 0x2dc2a1821d077d) (w 0x192c36d80b906ea 0x186c30e861f0c32 0x10f44468694814f 0x12fc161859705de)) (q (w 0x29c122827f0542 0x2b541cb856700fa 0x1afc4c486bb12f2 0x163c2d586410d1e) (w 0x15ec2fc86af097a 0x1ef43dd8c1b0a46 0x1b2053c7b70ece 0x1b2c24582a9055a)))) (q (q (q (w 0x12f449789571386 0x3e63ba806d85ca 0x1e843b2839704ed 0xab41738b7b0f4a) (w 0x122c24382a10552 0x3e435f86cb1312 0x12f42c789571386 0x29c02a857b05ca)) (q (w 0x9da053c00100ae 0xb9c0c7838907da 0x270c3878ad5072e 0x1afc365898912f2) (w 0xb9449786af0c72 0x15ec25e858f0b56 0x1ed43b788051012 0x15c053891b1016))) (q (q (w 0x2d202bc5ad0002 0x1ddc26140a7932e 0xe444e182a9031e 0x1b2c2d281dd0e1e) (w 0x24bc2bd82e5097a 0xe5c1f68d0081f3 0x3e441184d30d5e 0xaa42d2839103ba)) (q (w 0x1afc3658989031e 0x163c49789c30e1e 0x1efc172857b097a 0x11c202bc00100ae) (w 0x159c1e182bd066e 0x163c35d857b0d5e 0xd443a640f9819a 0x5ac45240fb87f2)))))))) (q (q (q (q (q (w 0x4062d6880881ff 0x239c3cf80a307d1 0x22c05180ba823f 0x48e44383288177) (w 0x19ba092c29b1125 0x2a9209bc3d50b7e 0x16b411841478086 0x56e02a80fd0297)) (q (w 0x49617281251385 0x4940aec05516d9 0xc62092c00102b6 0x3a41da82a30b1a) (w 0x170c07e81f51156 0x1edc150876b0b1e 0x304459087b30ece 0x14840a584bd0c72))) (q (q (w 0x18e46088b210f76 0x2abc375415b897a 0x1d9c3db80fd043a 0x2c840ad8aff0296) (w 0x12f431c8c110ed6 0x1ecc5b581f48297 0xab40dc415b8ece 0x24bc53c8b2110ae)) (q (w 0x1484391815b05ca 0x191c25e863915aa 0x56e00081250296 0x24c3868a890245) (w 0x22c00a833b0f2a 0x1d9403a80a88247 0x29e4590862f055e 0x56c160812305ca)))) (q (q (q (w 0x191c08a8043000e 0x17e431c85c70296 0x42058125097a 0xbbc3c840a980ae) (w 0x28640b9877a8247 0x1e5458d866d0d82 0x52e02b80010f76 0x18bc42b809d0ac9)) (q (w 0xab460887a10c8e 0xb944978a791642 0x170c56a81250296 0x17e42c786390b8e) (w 0x15c0548169097a 0x10a424081368153 0x1a041b584b510c6 0x17e42e38115000e))) (q (q (w 0x40ae41378c8e 0xa8c52f828682b7 0x1dec07f85b882bb 0x35c0ae809f038e) (w 0x22ac217801681ff 0x50c12b401788fa 0x1c3400b87b508a2 0x191c09b80930582)) (q (w 0x12fc5a782ef01fe 0x1ecc3ca8b1b15aa 0x170c3db87670f76 0x12f431c80cf0b1e) (w 0x102c09280a90002 0x2c84608414380ae 0x1e5c2ed879c82d7 0xa040a78075000e))))) (q (q (q (w 0x191c317811517e2 0x326c059816b043e 0x102c0a182e514f2 0x18e406785f90b8e) (w 0x2a609280a9097a 0x3b2059cad50295 0x5ac336879d1576 0x170c05481690166)) (q (w 0x17e42c786390b8e 0xdd2054c125097a 0x2b5437685b115be 0x270a059c4bd0c72) (w 0x2ac02a8275055e 0x2022067c0cd0bee 0x2624280806102be 0x1b440240ed8b1e))) (q (q (w 0x1a7c0e9815509d6 0xc2de861b048e 0x63c28080ed0142 0xaa42c78989125e) (w 0x1f62036c2e51386 0x9fc036812580aa 0x554175880480db 0x1a7c3c281d3016a)) (q (w 0xc2de861b048e 0x1404076808b0142 0x2624497818f04fe 0x270c154829b0b1e) (w 0x44092806d05ca 0x33c0b480d508b6 0x385ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503671327),(1,4665508872172924693545742875484187),(2,131955825270898),(4,517972787932028935),(5,23576673127328011427905551),(8,1794255),(9,1761313),(10,968387732626915470),(11,7932536850888888934426),(12,102816619053134),(13,7379418288996815585420),(14,4868350298766413927032682220806175),(15,8080110801279542091798),(16,1058472920454709362),(17,409845160357314579),(19,2028466281170160629202035841130502),(21,70730425570698803507068954),(22,100065222271009),(24,132503030833198),(25,1058472920119418994),(27,16107962401),(28,842268248410013742),(29,11878760480),(30,56523960509000859153277068),(32,596757828733772546724802691217),(34,391843957598060575),(35,131951059394575),(36,517972237975560269),(37,1058472370967044142),(42,15436537953),(43,102262299164703),(45,1010265461218782099026634604569),(47,15532676472404940611615),(48,2312449737668424247267662166745110),(49,8486186851289478258711),(50,4665493985154719288114523450630166),(51,8855369500562162974751),(53,68009715026031669142495374),(55,986406528108871734),(56,7248511035),(63,32989040082969),(64,1396163716931960857),(65,127008023109807),(66,708172733762614003680923615263),(67,11806758473766678151200),(68,11437499269896189689875),(76,247604632505777842019316785175),(83,15772434478),(84,119859249938463),(89,247602213989979256116591321094),(90,1425454),(91,7718404188),(92,15054128486197920129056),(93,8080367521303252688919),(95,15532676472404940611606),(96,554663028300166861996138160150),(97,554652754386361290527830343824),(98,569520125517628268653828104214),(99,11806974655894640771104),(100,132504976212001),(101,15532671977602480005158),(103,569518614692823000504017879067),(104,1085494516071407662),(109,1080990366620311591),(110,195611453197918226425913270294),(113,10551785325735635435527),(116,4280122061643208941600),(119,1058472921126355058),(120,15101280346),(121,896303953507817708089764036648),(122,2312442312143919440337592943951904),(123,7626636656210419937205923575693366),(124,986351546889887771),(125,7708187194238051597794652189261856),(126,8265123232001669980187),(127,231979954224951399652882347734848739412110256556466203),(128,132506587021408),(129,265742616732360733),(130,58488060295680909584238072413102014489),(131,981897974974750798),(132,8892366574258851537069),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,10551893411576601034759),(142,1288112508703596558),(143,67706560945655461003395103),(145,3221594144),(148,68006320514335243818508319),(150,109412029908202684592807978),(152,166029410197518),(153,470998320466051795553780915749505871372314),(154,10470162465),(155,2312459641490933091725371234312218),(156,15033663521),(157,10201727009),(158,1540278906014588953),(159,3837319131933054533654),(163,15772278799),(164,391843406298734618),(169,18943669410320545996094440448819847202),(170,14905419600110310195234),(173,102266862780447),(174,3456770691647401372614748945244259633208672274),(176,8265105215403868995616),(177,12081004712),(180,1753174),(187,10847144912192706764806),(192,6714970653592272502815),(193,990912328974418034),(194,282280554316432099319497441312),(197,1072086298937728802744458010638),(200,1837526379173314600),(203,127006882013353),(204,842273745968218226),(206,450639494108667310295430193177),(209,96768432914478),(210,1966304),(211,15089887040847741313058),(212,8855473096556791848992),(213,8892371075658583056529),(219,1342104577880981547),(221,1342130966965354539),(222,2028456385810501510978547742933023),(223,113811266068653),(224,132503633870881),(229,8634085128474072457242),(235,7342497225312352008643822783447046),(237,7707600405823358069161214672863260),(239,856757880895007686586643243027),(240,124523049178988697696329757),(241,93694961001327506592374815),(242,851283145722814619),(243,842273747243212914),(253,1008906378532061216),(256,30226244885683268952932358),(261,132503030603822),(263,710612645309557085834171400224),(272,30224916589484681816432654),(281,131953543487632),(290,11289668611578937106450),(292,11289920815357093109778),(294,100617462112370),(295,102816485367922),(296,102816619585650),(297,1080990366620311584),(298,842273197286178931),(304,132505781616673),(305,132504976359502),(306,343),(309,104580717400684026562592794),(310,123159127375905),(311,8486488680436583743642),(313,100059584921630),(314,10201333784),(317,282276625233717865230715060255),(320,18136064266755552825303066),(321,247724370401951767),(326,127007485337689),(330,1085481321395208337),(337,1396172513025007638),(341,25841274978329),(346,103916265455784),(349,132502560841774),(357,131953946189999),(358,1585320401323089952),(359,8670492195428290453564),(379,747785607533313106172325617711),(380,12214255649),(381,53330005327897),(391,517963990765641781),(392,8670956121173276180594),(393,8265136758751122096278),(396,2109618216106886083127975149322272),(399,1805998431794724936),(403,10805018672),(404,14228750536),(412,12027736546106405347334),(416,131956427989023),(427,8301967166263631487121),(428,71946777681972486200700469567958466566),(434,1040432129304018990),(435,1277980),(436,168777316712454),(438,8195034411022887072626795648139296),(439,32040223946947669793529928),(440,1486246157188956235),(441,17531416866987304116436998),(447,48384350765078),(454,206715904393272),(457,120410617782426),(459,13873563895874768879689),(460,1085495068377850032),(467,69823841746828046554751146),(468,1504245711217672206),(470,794823699591872109683300106262),(473,119311441690777),(482,481935193746874447),(483,284756435391235138336973930502),(486,100617059360865),(494,1612345298024849481),(495,120410953375858),(497,117661972979827),(499,1085463728001065105),(501,767579347320991775760293568543),(504,1010262439420710375717817466898),(506,1540279456911474758),(509,124259109585010),(511,1008909132613025853),(515,127001244287006),(519,30225064149929771279728646),(521,1558296054712582170),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(526,126034722966855094764986394),(527,119310837670039),(530,1558296054712647754),(532,1558295504352788506),(541,47833453633558),(546,8892371076209278574706),(554,130307833176253),(555,32342344752912628957028366),(556,264946977058585738679398121486),(561,17594266599438),(562,2066251526631850164238),(573,15905554491),(575,1085494518957351078),(582,3221487645),(586,57491443542417545648572998805444771846),(591,126458870415393),(592,7718240312),(593,130872971697813208642543630),(594,986407080079573106),(595,2312442312143882537840047045541915),(597,63778184716348),(598,30790016974870),(600,14351832620417824284678),(601,12618090910408166268998),(602,12765628834750780792858),(606,413),(607,175925887426592),(609,32947139636544433371283490),(612,7785349176),(614,3689781206490727120912),(619,194621209362531),(620,194621209395299),(621,129208120270962),(622,15705358563),(623,15436898419),(624,15705333875),(632,8523382168583801094294),(640,1612415116274950179),(643,842273747646120104),(644,136129065503719168921065051837188958052375),(648,247614305093061503704348508178),(653,12618523262569463603279),(654,65289890294415920855195784),(657,432),(661,463918595677175822),(662,767590530917881425898192125983),(664,58830449360938),(665,53332219985949),(666,1035928531555762223),(668,8523238036351483216022),(671,103372013050147349216288823),(675,124259512541298),(681,203417369460786),(683,517972787932479526),(684,1035941726299537454),(687,8671010163818981802098),(688,113259898847265),(690,2312442299146564760276648040136722),(696,1080992561147732067),(698,134154512908402),(699,124258908258418),(704,156546838469044241108743050036489664741382),(709,11437445244293988343833),(711,420),(713,132506923163803),(720,972895730905170071),(725,416),(728,213857293451270),(731,175924612169745),(732,14315123789751604543522),(733,2312442300355490579888528234397714),(734,222653386473478),(735,224852409729030),(736,15089887040847405711394),(737,3449143),(738,3481903),(739,3514655),(740,3547451),(741,1058466323385000050),(742,86743637538542289527496718),(743,127007485706326),(745,311),(746,1080993118353334442),(748,47834259308566),(750,3318043),(752,10552618593931683364951),(753,1013393482733314071),(754,3383583),(759,3547423),(762,179772432990214),(763,986406526230118514),(764,428),(765,113811198918822),(766,3186983),(769,3186987),(771,1819512527466627115),(772,3350827),(773,2312442312143882537840047045541906),(775,247723820377620494),(776,424),(777,3547439),(780,3186995),(784,1035945575932575944),(786,14832607381),(788,2810167),(789,3547447),(790,264949393471234821048244518918),(791,32989308665882),(793,123623216985037856403873806),(794,13208332681418425950255),(800,3547457),(802,1837523630058872904),(803,17594266632214),(806,986399382491603098),(807,1837523629186318408),(809,1040449725651321031),(811,8302016736099458162803),(814,3481935),(815,3514703),(816,10469253151),(818,1040453024588947570),(822,10551929453568162258970),(824,396364600662482975),(827,3514711),(829,14942272545964605792262),(830,100617193595030),(832,3514715),(834,70730241089731879131857010),(835,4243233072146943696927),(839,3514721),(846,2029358041783033077782),(847,3959832618),(848,3481959),(850,127008761258150),(853,53332219920413),(854,3481963),(855,63779392733266),(856,16443408573),(859,6980042808),(860,109411771653782901061181479),(861,3449203),(862,2140029502325308669958),(864,11437373169657520111647),(868,31133529438104465258635282),(870,4021867635813772754988),(873,1842027227269890082),(875,123709890822301),(876,117659959230487),(877,1824012831176761416),(886,14942074387581001416719),(888,8080516178031825715357),(892,103916399558813),(896,1277985),(900,1630397080533745738),(903,7718273084),(909,824257699667894444),(913,355810211233259546),(916,8855477611153751400563),(919,27202970916779489044348934),(921,93468958605373),(926,8634058124470709272606),(927,1585320400987095069),(931,963870386016690230),(934,114852232985451414470426696),(940,72844680538322124993282214),(944,1035907085977788447),(945,129205234262173),(949,3691380768),(952,132503232192687),(956,1441254139098431518),(957,4206118886174890352646),(958,1825612476385536330874805383479311),(960,1058472920589369458),(961,1017933376915914866),(962,481918149437308975),(963,517963990832963606),(964,3758489632),(965,481935743771099215),(967,1612345298024587305),(968,4026925088),(992,63228496011351),(993,3689560502618242146321),(997,842273747042017394),(998,26391433527334),(1000,16107372577),(1001,1414180314733232159),(1013,1666451723256750181),(1014,98410049232918),(1015,1053965465220816927),(1016,213862125977699),(1018,1008909132612509726),(1031,1062978720179241074),(1044,463901001410535438),(1045,842273746773524594),(1046,1013430326775996573),(1048,4026990640),(1050,1085494515534741673),(1051,128657893703713),(1052,1013430327178428573),(1055,282280554095039643588122443794),(1057,2941215),(1060,3449209),(1067,32989308600346),(1073,409868250168680467),(1076,123159664853081),(1077,1058466873409683663),(1081,8855477611153751400598),(1082,990912328974811250),(1083,1695942),(1085,15503909071),(1090,15839617231),(1092,1058448728514674830),(1093,11142297321521979711530),(1094,199018786078797),(1099,1085496717980688557),(1102,91280762051611474205589518),(1104,15033565217),(1106,170427993702438),(1109,53332421574688),(1110,131949113573432),(1114,4243188036700492759072),(1116,4280081524296276901920),(1117,517963988148158493),(1118,247615514129579597174357114886),(1123,14206428078128464511811598),(1125,3383607),(1126,176479401607224),(1127,176475307655206),(1129,53332488683552),(1131,3449175),(1132,8597218666330316988586),(1137,1008923976489705526),(1138,3416445),(1139,123157516910649),(1142,8338914727845095194738),(1147,53332219789341),(1148,1062978718233223343),(1149,69520134538887693346340978),(1150,3416411),(1153,127008023109774),(1158,963884133134033071),(1159,8486484121853924925523),(1160,126034796857422979273547858),(1161,10551929453568162258958),(1162,130872972157180921396854798),(1163,1053905541636317214),(1164,4280081524847911862304),(1165,8634112177563386011744),(1166,842273197621723251),(1169,10551893420373096783894),(1170,113812004274351),(1171,23878056036510077672480790),(1175,3959816224),(1178,792727553399988360),(1179,3383667),(1181,522468138336845856),(1184,102816753819802),(1188,103371201177185291808202822),(1193,203417369329714),(1194,8265127745504016564378),(1195,436899745416609823),(1199,15772434587),(1200,129207314800782),(1209,131957301944492),(1210,96218677321870),(1212,3416427),(1213,463901001343385614),(1215,131951059410991),(1217,972895730905194646),(1220,3449191),(1228,8043600154838469697559),(1234,247616118444883924500303011846),(1235,124256894992498),(1236,842273747041992818),(1239,119311374598343),(1244,287),(1245,17044175241230),(1248,53332421525578),(1249,4026990624),(1252,175925618802717),(1256,123159932780577),(1258,1099002566443196530),(1259,1040449725517127830),(1262,842274297670320242),(1263,8338770595064497520754),(1264,8633918500793740501106),(1269,32342123373969347006685210),(1273,15772434639),(1274,517964540790104090),(1275,12765664862997775466522),(1277,1414190210337841178),(1279,103367400792108542871592982),(1283,1040455772025569327),(1285,1017916332539568242),(1292,11437373169657520209951),(1293,63779392602162),(1294,15839617250),(1296,16617195862012337906097615151594356742),(1299,12214280222),(1304,10551893420373029634070),(1307,1099007517198532722),(1308,31738066224962816346284066),(1309,1080993118353318063),(1311,1585320401255989280),(1313,136128068501605072126751667825461470355474),(1316,13651671607113933545522),(1317,986406527706718322),(1322,123709554950237),(1324,103366643867762),(1326,2312442300355490579888528234397719),(1327,2312442301262406305528384630046738),(1331,113257550340174),(1333,1058473471284396146),(1334,856725237389638826925274415130),(1337,986405979695562867),(1338,104576031409769848825667615),(1339,12618090908207934595091),(1345,4243215057748501389391),(1346,100615783858237),(1347,12322780866295170981919),(1348,968391028141899890),(1349,13097638680886774136866),(1353,1035947225669820618),(1358,208914927550524),(1359,463919145969901590),(1361,842273747780182166),(1363,13893156879),(1365,127006881923177),(1367,15772278929),(1368,12683968544),(1369,15033630753),(1372,66194370657973198062354454),(1373,15100985398),(1374,517973337956999210),(1375,123159932805150),(1376,1058448728716075162),(1377,1008926169338945623),(1379,126450683093025),(1386,21475270688),(1388,14315123789751940145186),(1391,14905419600110645796898),(1392,102816485294234),(1394,203417369460818),(1395,132503365746742),(1397,1035927981598785678),(1398,411078048925814595148352666896638757109794),(1401,1040428282691272873),(1405,1040455773166624934),(1406,1630433364417462314),(1408,8523413693780991590574),(1409,1666447868322136114),(1411,119311374639219),(1413,129204025663563),(1419,3652689537967054798854),(1421,102266795671609),(1422,16107618361),(1424,175925820317728),(1430,8486511180284925698087),(1433,120960977617053),(1435,355810211233259542),(1442,1085496717980573866),(1443,131955220144143),(1446,96768768688283),(1448,846779546095444138),(1450,1040455773099507878),(1451,8670960626971792859293),(1452,644071375254192175),(1454,101716571013289),(1457,131955220553745),(1461,15101018170),(1463,526977238139502632),(1466,12618036865563303231567),(1468,103371644007166285533864018),(1469,8634112154473641828406),(1473,1058472919918108847),(1474,1080990368231252039),(1480,120960977551517),(1484,79171347406878),(1485,53332421566496),(1489,119853277749278),(1492,16174022686),(1494,1843230),(1497,102816082436126),(1501,129208119345182),(1503,927841582420713487),(1507,13208386729564038815782),(1511,1695915),(1512,11812593819),(1514,129208053096635),(1517,13355924648408021327914),(1519,968375087236792473),(1525,124806650757288),(1528,481918149437284378),(1533,129207314825403),(1535,1558295504352813130),(1537,123150604156945),(1539,1695815),(1540,132503433502889),(1541,1080990919330029743),(1542,1040432681274720431),(1545,83568857112606),(1546,16174415905),(1548,8375664084311025746090),(1554,927840490828922958),(1555,8486430115490425069607),(1557,32342566095827116572925966),(1558,8265123242997524987979),(1562,16107307041),(1564,1035926881885814886),(1572,126454038577185),(1573,96722773211589328304013344),(1575,1396146124410445865),(1577,8117414155484147163281),(1584,747804643539490373091471999016),(1591,100066027577372),(1606,113260167282749),(1609,203417369329699),(1613,12215058489),(1614,65889777844154731103141894),(1625,1080983767805583387),(1656,8892389092256384262289),(1658,1693410641006223415),(1660,851283145185796126),(1661,113261912113209),(1663,539769061058762446553242501160),(1668,108203104088588605979025455),(1673,927825092632322126),(1678,927827291655610446),(1687,129207784521915),(1717,1966177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b627584e90b49 0x140422d80611045 0x58a030c58f1312 0x5e412685b903a2) (w 0x28414b82930962 0x2d42d680610116 0x24bc0c78501037a 0xaa414d858f1312)) (q (w 0x12f4365806d1386 0x16b43f1406185ca 0xc030801101ab 0x15c00080cf02d2) (w 0xe0ad82e50152 0x1d40e9806d107d 0x215c0c786cb0552 0x12f44e186470c5e))) (q (q (w 0xc172827f125e 0x1df2001c05702b6 0x3ac256846300f2 0x22c3ca87670952) (w 0xc441378b6b0f5e 0x17dc0c1839309ba 0x116c00083df11da 0xc58d80570152)) (q (w 0xa8c52f4061819a 0x12b42e182ef00f2 0x5a4051858f1386 0x1d9c3db805700c2) (w 0x2c6c3ca80010f76 0x33e32380618006 0x14cc43a849b0e59 0x11441d987b506ee)))) (q (q (q (w 0x24c252870d085e 0x23b426e80cf0116 0x1e5405480570002 0x5a2067c0031636) (w 0x1e5403080cf0292 0x172c63740618006 0x1bc476810309ba 0xfd2067c2e51386)) (q (w 0x18cc1e186450696 0x2ae423b811108e2 0x2aec08f88e3059a 0x18e40668b210eca) (w 0x17e433b85c70d12 0x5a425e86cb00da 0xc03082e5019e 0xe00080570152))) (q (q (w 0x191c15480750ac9 0xc140862f10ae 0x270c0c786cb00da 0x184172892f097a) (w 0x260c194400380ae 0x28424a40578766 0x171c54181df13fe 0x1862fc86810cee)) (q (w 0x1f02054caaf1141 0x18413680a91236 0x20143b78001093e 0xc0098169025e) (w 0xb3a067c00313a2 0x29d441082e50af6 0x5a43dd87fd121e 0xc00985f90d02))))) (q (q (q (q (w 0x18407840ed8002 0x26240b4850101da 0x4c2c786bb0fd6 0x3b60008003019e) (w 0xc07680c90fc5 0x40e0e087be81db 0x33c08180d901e1 0x2a4c267411f8006)) (q (w 0x11dc1b180130236 0x4c0b489f513ee 0x47c07885f90d02 0x33c001800101da) (w 0x104c58585a8819f 0x2a7c21c88bc81db 0x10a4295810f009e 0x290a08fc01302d2))) (q (q (w 0x11745ba85d90872 0x77c2418481023e 0x17e434085c70cee 0x49600981690662) (w 0x6b409280ed0055 0x1dbc4e882e510ae 0x1a0425e86cb100a 0xae09787d90bf2)) (q (w 0x12d41b5838b023d 0xe5c4fd86cc823f 0x15dc2bc84d10b4a 0x262435f83c30aea) (w 0x148429185c90b1e 0x6b407684810906 0x1b2c2fc868110ae 0xd241b74143897a)))) (q (q (q (w 0x50c21483630c42 0x148407684830902 0x1a0425e86cb0026 0x215c0d6839f0bf2) (w 0x3b414a81ca81db 0x1f4c42b8235035a 0x201445089d105ca 0xac29185c9025e)) (q (w 0x4067880d093e 0xc09780fd0f6a 0x42d688228057 0x40a07ec02b01db) (w 0x1f4a06cc00301b2 0x206409282e5083a 0x16ac3f187bf0eee 0x3642d685230b92))) (q (q (w 0xc067802b01fa 0x17841ab8c34819f 0x1c0400981690236 0x171c01585ad019e) (w 0xac07880030bf2 0x33e008826c8057 0x10e421983870999 0x4c0b48a9f0a56)) (q (w 0x4ac085810d019e 0x3660978805093e 0x46420c8439078d 0x20da078c331153e) (w 0x14ac1b185270a76 0xe442a080f1021e 0x137c2bd870f0b4a 0x12f4365801302d2)))))) (q (q (q (q (q (w 0x127c2fc86770b8e 0x16fc1f840f1835a 0x171c08c841900fa 0x14a41ee40fd8cee) (w 0x196c33383710782 0x27429583870b7e 0x3c407e810f0142 0x4ac00981690662)) (q (w 0x127c2c789890bf2 0x18bc09788050ede 0x36406782e510ae 0xac22d812f0f6a) (w 0x20e2000c0010006 0x3b400040d9885e 0x3c606c841481db 0x33408584710786))) (q (q (w 0x125c00981690236 0x36606c841681fb 0x20e4236842f0a35 0x364087852b06c6) (w 0x4c0b4811b0662 0x1f8c24b85f90cee 0x4841b385ad01da 0x4401580030002)) (q (w 0x4c40c540018056 0x13c07140038c26 0x13e260874c8057 0x194a06cca4b0169) (w 0x38e213842b07b2 0x3b60b28aab0d6d 0x1ff2071c3b301c5 0x96c3bd4103802e)))) (q (q (q (w 0x5bc026828b0512 0x74c2de8606821f 0x27c088897b1052 0x168402b41198136) (w 0x15e194833b0766 0x18ac089810f022d 0x15ec074410f8bde 0x3ee21e80fa824b)) (q (w 0xcc434c84d70a61 0xb3407a86db0742 0x17e434783b7086e 0x50e2c5872081eb) (w 0x2d20a4c1cd0169 0x8a405a414b841a 0x57e0e480b482b7 0x2d20b5c17f0169))) (q (q (w 0x5ec05a405d80ba 0x5d611380b482e7 0x2d20bcc2230169 0x243405a417b924a) (w 0x60e4ba80b482ff 0x2d20c4c1f711f5 0x2bac05a418f91f2 0x65648e80b48327)) (q (w 0x2d20cfc1f71601 0x2d4405a41af95e6 0x6e65a680b48367 0x2d20decb5d0169) (w 0x306405a41c19112 0x72660580b4838f 0x2d20e5c5930169 0xf9c05a41cd9812))))) (q (q (q (q (w 0x77646c80b483a3 0x2d20f4cbd10169 0xb2c05a41ed9582 0x7ce41a80b483df) (w 0x2d20f2c1e50169 0x303405a41f58e36 0x7fe3ac80b483ef 0x2d2101cbb30169)) (q (w 0x17ec05a420d9706 0x84e3b880b48423 0x2d210eca3b0169 0x111405a421f874e) (w 0x8961e680b48447 0x2d2084c1090169 0x6fc05a40418082 0x89e3fa80b4837f))) (q (q (w 0x2d2114c3ff0169 0x4c0b440838106 0x3b619580ec816b 0x1572115c0010ebd) (w 0x33d428784c508f6 0x20c435f80b5042a 0xb943af84bd1386 0x9fc3a58755144e)) (q (w 0x18a429f422d8002 0x8020a1c8230286 0x2a2402b42018872 0xbbc10b883080af) (w 0x45d6822c845f 0x13ac2728566845b 0x8de21b84a08463 0x24ea11dc5bd15bd)))) (q (q (q (w 0x15c4411423d88ee 0x3b6076813c847f 0x4f60d882171115 0xa24176821914b9) (w 0x18e41848789050a 0x90e291862b097a 0x18ac15280ed0101 0x2062fc86770a46)) (q (w 0x1d52076c6d30321 0x6fc0fa419180aa 0x8b40008748837f 0x45d4805503eb) (w 0xc40df42478456 0x6fe11581cd02c6 0x7360fa820d048d 0x138457d86a502fd))) (q (q (w 0x7d4123816b039a 0xd9415880ae82ff 0x20c111805d037e 0x91c0fa822b02fe) (w 0x20e2d6819080bb 0xa3445580110ea5 0x4123817f8eaa 0x6fc0008bac837f)) (q (w 0x1d7c2d680a9037f 0xcac17b40a98002 0x443a984e10966 0x17e433b80b50e96) (w 0x2a43ae85230c26 0x1d5414681bf00ba 0x1de20dfc001048e 0x151441f82ad0432))))))) (q (q (q (q (q (q (w 0x2e8c255807104be 0x1e40df80110ea6 0x1d54172869f17e2 0x18e43a581b50eae) (w 0x174054875d097a 0x8ac2d68001045a 0x1c6172818480bb 0x1c82054c1650f99)) (q (w 0x1b6c56f4185855e 0x2b541728a9d037f 0x3443a441cd925e 0x7d6115822d0002) (w 0x18e436583b70399 0x1d143a581f5097a 0x1d5402e874f0eae 0x8ac00082470b5a))) (q (q (w 0x1d2c1168070839b 0x3440da80010eae 0x91c3a581cd080e 0x8ac11680010e92) (w 0x8ac2d68c0280e3 0x1c4372805d0e9e 0x34411540718002 0x1d3c11687491732)) (q (w 0x2ea4000824700ba 0x2d52068c0010456 0x20dc27081b50152 0x3e2054c01300ba) (w 0x15044fd8a1d09a2 0x1242d28abf0986 0x2a4290857b0e1e 0x8dc18282a9055a)))) (q (q (q (w 0x2d43ab87450e96 0x148c2e484bd0d96 0x8da024c0010eaa 0x2d43aa80490602) (w 0x86441f40498002 0x54c12f8079042e 0x1f32054c78517e2 0xb7c1818aed031a)) (q (w 0x132435b80a905c2 0x2a60da85230c26 0x14430080790b79 0x2274630878517e2) (w 0x2a41828301055a 0x10dc0248407036a 0x1d143a5822d0eaa 0x184c27a80b50eae))) (q (q (w 0x174000874f0a46 0x344038822b0b5a 0xed402d4001848e 0x1f6447b87308093) (w 0x17647188aa80a3 0x2038c2b90001 0x2f5400040a98ab2 0x3e60af800081a3)) (q (w 0x20a9c1950001 0x93c000415f8496 0x6561798000831b 0x20dac1c50001) (w 0x39c00041c5839e 0x396072800081cf 0x2070c0e10001 0xb5c00041cd85a6))))) (q (q (q (q (w 0x7d616c8000839f 0x2106c2d50001 0x1c40dd422385b6 0x8ae03882488377) (w 0x6da116c0710489 0x1c406f41b780e2 0x916128800081bf 0x20e1c1c30001)) (q (w 0x5ec000424785ea 0x926415800082f7 0x2125c7630001 0x63c00041898312) (w 0x93603886bc831f 0x20d9c1b30001 0xe400041c18382 0x93e4a080008073))) (q (q (w 0x2128c5070001 0x2754000425797f6 0x97e4ee800084b7 0x2133c9e10001) (w 0x277c00042698a72 0x9c6505800084df 0x32720e3c1c70001 0x1c4397427780e2)) (q (w 0xa06678800084fb 0x2143ccf90001 0x21c000428d94b2 0xa3e6978000810f) (w 0x2148c9a90001 0x1bc400041ed83da 0xa8e37c8000852b 0x20f7c1ef0001)))) (q (q (q (w 0x6400040c7818e 0x7960f280008033 0x20ffc1ff0001 0x95400041998332) (w 0xa9603885ba84ab 0x2153c8970001 0x80c00042b79546 0x79e0f380008407)) (q (w 0x215cc07106e5 0x87c000421d843a 0xaf65708000843f 0x2084c1090001) (w 0x2d5c00042bf905a 0xb0e1f580008583 0x2113c2270001 0x1c41ac42c58f96))) (q (q (w 0x8a61148000858f 0x213dc07104f5 0x140004085810a 0x75e03881d6800b) (w 0x572000c03d0001 0x1c408c403d80e2 0x3fe03880fe8233 0x43a0aec07114bd)) (q (w 0x1c4121410f80e2 0x60e0c1816280e3 0x1d403b8b7b0ad5 0xe40c142438136) (w 0x3941b34039857a 0xb2615084ac8307 0x952165cb7b15c9 0x792167c0f901ce)))))) (q (q (q (q (q (w 0x73411182dd0076 0x11cc22a855c8077 0x6cc0d181dd0052 0xec0c682130372) (w 0x16bc07c80d1059e 0x4e40e888a08077 0x82c02041a39566 0x16bc0d1803a8083)) (q (w 0x52402582908077 0x246c2a9404b81ce 0x88c0a58225046a 0x12c2c786bb01f2) (w 0x91413789a68367 0x944558820c8373 0x6cc10a803102b6 0x68c02584dd0372))) (q (q (w 0xee073803b0b5e 0x832025c4bf0f51 0x4b43cc415b846a 0x1f8a0d1c7a50f3a) (w 0x209c4118801025a 0x6e63b587488367 0x75a0e6c3cb1001 0x8fc3f188270056)) (q (w 0x137c10e801701ae 0x184435685230bde 0x10641d1800a83a3 0x28c48980d7084a) (w 0x7440b481330796 0x11f45b181b3029a 0x19dc34086ad1002 0x17e430887a90bde)))) (q (q (q (w 0x137c3af821d0a46 0xec05480050017 0x5a44dc80848267 0x1f5a042c7a90266) (w 0x22f43c5406580ca 0x209c01583b508fa 0x1943bb88190fc6 0x5a405180c5086a)) (q (w 0x1ea429185ef000a 0x2a4005875f010a 0x4bc113400b8076 0x31a005c80d0016) (w 0x148c15080658c82 0x19042c88086810b 0x1e7429188ab01d2 0x52429080850f42))) (q (q (w 0x19429140858076 0x2282032c08511ce 0x2c0a480650576 0x3e4150808680cb) (w 0x1b4a042c5230c82 0x255c32786410b6e 0xeec2918443087a 0x1e7437488ab08fa)) (q (w 0x2143b287a10e92 0x19400581090082 0x8a40fd40878076 0x42402088a1010e) (w 0x1b4a005c0650016 0x12fc26980b90f1e 0x1db43fc87fd0ffe 0x148c320879d0fae))))) (q (q (q (q (w 0x184435084bd0d12 0x75430481b68083 0x15ec0d180b90956 0x2143d087a70f32) (w 0x1ab425e86890082 0x194005803b0c22 0x270421b860a8083 0xed41db88ab10c6)) (q (w 0x1e9c3ce879906d6 0x129a042c0850f42 0x234c16683b7076a 0x2e8c3a7873d04d6) (w 0x10404287570ea6 0x12f42fc86890d02 0x106032800b0076 0x28c17680ff026d))) (q (q (w 0x764126812d007a 0x18ac356876b0056 0x184447388630bde 0x202c0fd8c2d0a46) (w 0x20143b787f70fb2 0x1043cf87551012 0xf6032800b0076 0x4342808805023d)) (q (w 0x14ac34086a1098e 0xdac2fc86110ce2 0x228413682030662 0xbe441b849f13a2) (w 0x194005803d016a 0x137c053400b8076 0xa440e585ae807b 0xf60058149007a)))) (q (q (q (w 0xc7c2418543016d 0xf241e8822d0c36 0x2b543578567072e 0x148c320827f0af6) (w 0x184435084bd0d7e 0x2014404858f0d76 0x10648d880b0fee 0x246c02087c10169)) (q (w 0xec01e80550fee 0x1ac4146403b8016 0xec122825b07f6 0x2e005803d09ba) (w 0x18e402582dd039d 0x16b401dc0f9097a 0xac67d403d8016 0x28c31586c1058e))) (q (q (w 0x171c08a875e8057 0x16b40c980430bf2 0x3e401e80cd0016 0x6840cd814a807b) (w 0x289c4e487248083 0x8d416482f88097 0x194051875e80cb 0x2d400581ed0b5a)) (q (w 0x1c02032c03d05f2 0x19401e808581c2 0x4d4090820280cb 0x1762043c0e506ce) (w 0x29b40e680a3170a 0x54c06685ad010e 0x2d400585f90d02 0x194054803d05f2)))))))) (q (q (q (q (q (q (q (w 0x10bc1328b78810f 0x125c15f83c3099e 0x1c0405a811b0016 0x2862053c03d0152) (w 0x1d7c3c182350542 0x16b405385230c56 0xbe405a80130016 0x21c03284dd007a)) (q (w 0x5d40bc8250807b 0x16b40f7803c80cb 0x1c323400b8016 0x1e2fc85c7022a) (w 0x176201ec0f90445 0x2b0c47183cb0146 0x17e433b81691292 0x29e2df80b8810f))) (q (q (w 0x1472054c52d0f3d 0x5d40cb813b135e 0x6bc0de80410422 0x1c04123816302e6) (w 0x73c01d811b0026 0xf407c8153031a 0x21a409f403b8016 0x30c2878c9b0db2)) (q (w 0x2c41e186250732 0x11d4239895502d2 0x12fa01ec2b501b2 0x115c3cf4041919e) (w 0x1043d387990f3a 0x5ec014803d04e6 0x1c041b381650576 0x7c4123814b101e)))) (q (q (q (w 0x58c10982350086 0xaf4111803905ba 0x16b407c81f3039e 0xe6005803b02a6) (w 0xee5ed84d10f05 0x123201ec1e90071 0x3841b3803d042a 0xe601c80850072)) (q (w 0x16bc4b98327099d 0x65c20f8029031e 0xb740f58beb0cfa 0x1941198215039e) (w 0x52410f82110296 0x5ac0e484e10382 0x704012800b0072 0xe40e4816b09c2))) (q (q (w 0x3e410f40258016 0xe40e48025048a 0x71c23f40258016 0x52c0ff803103ee) (w 0xe4012816b01f2 0x1214135400b8016 0x12b2012c7530e4a 0x163c2e1828500c6)) (q (w 0x36c58e86c08053 0x94c05a82f90ebe 0xc6005858f0b86 0xe623181190229) (w 0xf611c829d0509 0x1dac01e80990511 0x171c09880388083 0xe630885c50bf2))))) (q (q (q (q (w 0x13fc27381510165 0x26c00a832b09fa 0x5bc30886a10116 0xa84144804d0086) (w 0x170c0b785210072 0x10200ac00b0b1e 0x170c67d87db0ed2 0x1b02020c0530b1e)) (q (w 0x10400a81690542 0xe40b7858f0b86 0x3b200ac00b0a42 0x12842cb806386aa) (w 0x15ec15084bf030e 0x543b988111872 0xa9c25e86390d7e 0x166200ac4df0062))) (q (q (w 0x1afc25f859700c6 0x2292031c2a10c72 0x163c16e85c302b6 0x1d6c513816f1386) (w 0x1b2200ac00b002a 0x6ec10440658f42 0x2b643018065010b 0x4540018073042e)) (q (w 0x1e843b2852108c6 0x17142fc85c70a46 0xd8c43140658c22 0x2cc4b0879d075e) (w 0x194021804d177e 0x1d2425e863915aa 0x543b287a10f4a 0x139c0aa40158016)))) (q (q (q (w 0x134c68485bd0f1e 0xe4121809f0362 0x1714231813112f6 0xf435d86110d42) (w 0x2662c785c302de 0x2cc058c4e70b2d 0x12f435f82430542 0x1342bd858f0d76)) (q (w 0xa24142814f0132 0x5bc2c785c30542 0x1dac10c80628133 0x2643b988110af6) (w 0x103a04cc00b097a 0x25ec55e80090a8a 0x3c51382888013 0xf412080090c5a))) (q (q (w 0x5bc3c786350ace 0x1d6c2bd875d122e 0x1a8404c87450eae 0x163c35d85c30c22) (w 0x269201ec00b0013 0x97438785a50722 0x155a04cc07d0572 0x45404c8171001e)) (q (w 0x1b2c2fc85c708c6 0xe5c2c786bb0ace 0x12f435f86110d42 0x974322870e8133) (w 0x16b415c85bf0f3e 0xe5c03e8099009a 0x2dec2bd87a70ace 0x1e843d287490596)))))) (q (q (q (q (q (w 0x1a8435d803d0eca 0x12f4308858f0d7e 0x56018800b002a 0xa2203ecac70201) (w 0xbe4051816f0542 0x2c2c785c3016a 0x30e00a803100fa 0x289c062c2371751)) (q (w 0xc400a80c3016a 0xc60d682bc802b 0x812061c16f0f99 0x18a063c6110b8a) (w 0x15ec3b58219097a 0x36640887730016 0x102044c09b0111 0x2c5c27f832b154e))) (q (q (w 0x1dac10c82170112 0x5412c8039009a 0x1844350816f0a42 0x2c06c858f0b86) (w 0xc601880c28113 0x12c452819502b5 0x18e40b780150112 0x3642c785c3097a)) (q (w 0x25843ce404b8016 0x1e7c0218bbf024a 0x148412c8abb00ca 0x5400587490f42) (w 0xf4025c04b0f4a 0xd8c38482bc807b 0x1ab40218bbf075e 0x262032c7a70c22)))) (q (q (q (w 0x1aec03282cb0af6 0x1e943d087650b1e 0xf43d38b7b0e92 0xf600a800b0096) (w 0xbe4005803100f9 0x78a025c015007a 0x5bc2c780658b86 0xbe405a800b00fa)) (q (w 0xc140624089807a 0x12c01e80b50112 0xd9c01a80008097 0x1d6c3b081211892) (w 0x600a803d0236 0x5401e803105f1 0x2d200ac0010016 0x163c2e182f903c6))) (q (q (w 0x40b780150ebe 0x2c025803d05f2 0x11f407d8a3e8003 0x179434485e711ca) (w 0x426f895e802b 0xf62bd80628063 0x2600580310011 0x90c3d087650165)) (q (w 0x1d243238007022a 0x163c2f786bb0012 0x401880cd0a46 0x19b42e740078016) (w 0x1daa004c5230bde 0xa22018c04103fa 0xa0c103404183fa 0xe0c0e2853c8097))))) (q (q (q (q (w 0x30e31580408113 0xa842bd80b10079 0x12c09882190d7e 0x118c29184bd0c26) (w 0xf2025c4f50016 0x323411e403d8432 0xc841bb864d08e6 0x12c00340b181c6)) (q (w 0x1d1401e81b88097 0x12c01ec4bd0eae 0x31600384f50016 0xf406280310015) (w 0xc600384f50016 0xf656c829d1391 0xc2062c62d0411 0x36602180071206))) (q (q (w 0x3e601880670015 0x8c19c8c930be9 0x21c561834d081a 0x5a42c786bb0182) (w 0x16c401e848c810f 0x10641e5876d04ee 0xcac3f5816914ee 0x444553896101b2)) (q (w 0x2433b86410d76 0xc42fc85230b1e 0x12c0268043000e 0xe7c04340098016) (w 0x16b402681690146 0x3e427a84630022 0x13840cf81690146 0x2c00380310012)))) (q (q (q (w 0xc201ec75f0013 0x21ec00340438022 0x2e6c3aa40318062 0x10c3a980310ea2) (w 0x2601e85ad0012 0x19040c08ad5034d 0xf605c80318a46 0x1a3c3a487a10eca)) (q (w 0x1ea457387990bf2 0x1ea2021c0090016 0x3dc166404b8012 0x15ec0b4879f11c6) (w 0x12f434486bf0b5a 0x24021887b0096 0x1cc2003c00709ea 0x2cda004c2dd0496))) (q (q (w 0x10e02985230946 0x93c0be81b502c5 0x12e14982990446 0x92a013cad5004d) (w 0x1b4c02d408785ba 0x2b540d380b880b7 0x17e411086410d1e 0x2d1c3f1880d0a46)) (q (w 0x30600588190eee 0x3662f7811d1229 0x10bc22881851159 0x2842de40f7884e) (w 0x254c1e180f70fe6 0x2b7c56c8619045a 0x1aec045807315aa 0x88423187230c82))))))) (q (q (q (q (q (q (w 0x2c13f85230b1e 0x3de3f187771032 0x3da04cc0990d5d 0x2c00380c1168e) (w 0x16c4e140c18ebe 0x17e434783b5020a 0x414369830880b7 0x3de02482170432)) (q (w 0x31207cc6390d12 0x86456c85fd02ee 0x254c1e184f0818b 0x159a07dc04b046a) (w 0x2b542bd8ad90fe2 0x4c402582350462 0x184c35d808b019a 0x2cdc39180430c82))) (q (q (w 0x14c27a85230b1e 0x4c411d40ff8a42 0x3fe07f800a8203 0xbfc387806d037d) (w 0x1afc1db8a390b2e 0x190456a84bd0d96 0x159a036c57b0a46 0x8b454382090a52)) (q (w 0x31430c800f001a 0x2014405800f95b2 0x9fc56a857b00da 0x19042fc865f09ea) (w 0x1c8c039858f0d76 0x148c3098131166e 0x2c07f804300a6 0x340424043800e)))) (q (q (q (w 0x1cc56c81010c06 0x1414153406d842e 0xa6c2158269052e 0xbb448c893b085e) (w 0x123c06f40ff8b06 0x197c00740df88fa 0x4c42c786bb0bf2 0x3e02985230c26)) (q (w 0x10e06085ad0085 0x1664221843d009d 0x83c472884905fe 0x254a027c5e70bd2) (w 0x163c03d80790d76 0x45c089804d0166 0x41610b8219009e 0x3ec2cc80ab1a25))) (q (q (w 0x18e431e89371092 0x152c0444109861a 0xabc38880ab01c6 0xd9a044c57b0212) (w 0x1aac1858087810e 0x2243ea8437075a 0x34c04388b881c7 0x41406680e30fae)) (q (w 0x1f6c3b4857b0a42 0x39c07140878016 0x21c08980150fae 0x1da43ed800b020a) (w 0x30429080430af6 0x2c46894015800e 0xa0468e40878b32 0xa6c17f8269153a))))) (q (q (q (q (w 0x24dc35f86cb010e 0x86c377857b01f6 0x347445a40878016 0x30940da82810e66) (w 0x10dc38881ab056e 0x1c4204ac08b012a 0x24413481630566 0x2b7c1b3867b0502)) (q (w 0x41c3eb80ff01a6 0x5a4025808702be 0x1da43ed80cd012a 0x2c10d86ef0116) (w 0x1d403b8952810f 0x1342c780b30d76 0x8640278087022a 0x1da43ed800b042e))) (q (q (w 0xc32027c5210af6 0x39c0444087919a 0x9a4123824a8113 0x1aac04383670536) (w 0x15ec04487d5086e 0x22ec00488b8810f 0x22c02780870fae 0x304021857b002a)) (q (w 0x1e44a94009800e 0x118c02680b300f6 0x562c786bb0c8e 0x37c1048525016d) (w 0x314116800d0ace 0x163c35d811100e6 0x2b6430c8adf0bba 0x1d403b8a1a801b)))) (q (q (q (w 0x343768114809f 0x3600a804f15be 0x88403bc04d0165 0x2b5400a804f001a) (w 0x148c32086130bde 0x9fc00580090fc2 0x15ec3b487db09ea 0x10c13180070086)) (q (w 0x2b5403640098182 0x4c432088110316 0x180c042400d8c26 0x62c10b8ad90d92) (w 0xae2021c6130262 0x139411884f9066a 0x3456a804309ce 0x2cdc391813100e6))) (q (q (w 0x184c320827f00a6 0x163c35d89890a46 0x10a006c5210016 0x13c291864115aa) (w 0x13c03b806d802a 0x1f6c3b48a67002a 0x2c290800d0fbe 0x2084007818a801b)) (q (w 0x184c02981311022 0x2cdc39180730a46 0x1b42698098801f 0x15ec29186130262) (w 0x2f1c0b882b880db 0x1b427388150462 0x1cc2bd8ad5001e 0x14c59b87230262)))))) (q (q (q (q (q (w 0x262429186130c82 0x1da007c58f0d76 0x299c0368015009e 0x3c3ef87db0ed2) (w 0x9fc0058009001a 0x2e45d44009800e 0x85c10c800d8b82 0x32007c7570e8a)) (q (w 0x1e443c482ef055a 0x1a3c3208ad5001e 0x1d1406085f90a46 0x24005874f0eae) (w 0x134411a8b028013 0x36439804b13ae 0x1fac06c8ad50201 0x340b480a10022))) (q (q (w 0x22c08a80cd00e6 0x171c32086130d76 0x17e4291858f08c6 0x51c00480070016) (w 0xc3c4e1400d8012 0x28433d81550552 0x1fcc40082170432 0x45400887eb0442)) (q (w 0x1aec2fc85c708c6 0x12e00587770b1e 0x15ec00a804f0165 0x12c00887eb009a) (w 0x1ca42c786bb0eee 0x24005800d09c2 0x12e26f89f2801b 0x51401a806b0035)))) (q (q (q (w 0x14d411a8a488037 0x6c65986470116 0x203432b86ff00b2 0x163c35d88190f86) (w 0x446b5800b0eee 0x8fc3e0401b8096 0x4400d87f31002 0x1c004800d0096)) (q (w 0x2cc0808220801b 0x184c00a809d0142 0x6e291864115aa 0x6c0a781510aa5) (w 0x21ec0b480110fd6 0x24005858f0d76 0xd6004804b0037 0x13402782b90acd))) (q (q (w 0x1b456a857b002a 0x1dbc48d8809100a 0x148c320827f00aa 0x2c2d6858f0d76) (w 0xd4003801b001a 0x5fa00ac75f001b 0x2400680150b5a 0x2404180148013)) (q (w 0x1092003c007001a 0xd34199858114aa 0x20041e581df0bb2 0x1a0433b85c70236) (w 0x10bc40c87770bf2 0x2d4051858f017e 0x952004c5af0fc6 0x16bc24b8b91005e))))) (q (q (q (q (w 0x1c090836701ca 0x13d400382f90012 0x59c07681da8013 0xe3436084330872) (w 0x13d440288e700be 0x28c3078121025e 0x32402980b505f2 0x18ac35f86cb0b5a)) (q (w 0x116c29184bd0b1e 0x360058009000e 0xccc2888a2117fd 0x17643f58433002b) (w 0x1e1c34086bb01ae 0x17e42c789bb0796 0x14c307800d04c2 0x4c00580090192))) (q (q (w 0x1c05a82f90146 0x309c67d86c08013 0x148c4dd862b00a6 0x1c05a82f90146) (w 0x2400080cd0016 0xf0c08d80f08003 0x2d42fc8677057e 0x46c58384ce8013)) (q (w 0xd9c15f84970026 0x3600381210682 0x109200dc661000d 0xccc00a858107de) (w 0x1a043c385d9069a 0x4a200ac3cb0bf2 0x2842148581065a 0xf2c0ef80150216)))) (q (q (q (w 0x19dc2e384f51002 0x1fac3bb85f90d02 0x4c05a858f0d76 0x1f8c003800d0682) (w 0x8340e18250801b 0x3940d582a3052a 0xbe2d681391566 0x22c14082b702c5)) (q (w 0x6ac34380150fde 0x77c27a81391566 0x1a0413080c90b8e 0x1aec3f585f90cee) (w 0x305401780b50b1e 0x184c09885ad0026 0x3406480530a46 0x600080070016))) (q (q (w 0x14c295836314e5 0x127c09c826d01ca 0x20e2006c0b50026 0x6c15f83e307ee) (w 0x1c009811b001a 0x2742006c00b0002 0x1fac24f826d00c2 0x4c05a858f0d76)) (q (w 0x20040308822802b 0x4c2c786bb0fd6 0x400680b50eee 0x5200dc7e3000e) (w 0x148c30981310252 0xcc4029800d04c2 0x400d807d0192 0x600380b50016))))))))) (q (q (q (q (q (q (q (w 0xdc003400d8022 0x2d41958128802b 0x344008877000e 0x80200ac001002a) (w 0x176453b83f50142 0x120c60385f90cee 0x54427289110902 0x2d41e585ab0f82)) (q (w 0x98455787ef0af6 0x540008c15001a 0x600a85ad000e 0x15ec255400d8ebe) (w 0x289c180802f0ea6 0x228405a84370942 0x43aa8007001a 0x64451384a0802b))) (q (q (w 0x2d43aa8015086e 0x32000c001000e 0x31a000c0010b5a 0x2b4010400792fe) (w 0xac5df8116801b 0xcac20b86790bde 0x2eec2af8a0702ca 0x5a4000800b09b6)) (q (w 0x22c0668198802b 0x640058923022a 0x6400580530002 0xae4dc801b8002) (w 0xbe388829f0f31 0x1b6455988690029 0x2a00ac001001a 0x2eec3f18035966e)))) (q (q (q (w 0x1e0426740378002 0x46c38084970582 0xda025c00101de 0x1b6400a804b0b5a) (w 0x12006c001001a 0xa7c3a440158002 0x204407b404b8e0a 0x374596816f0e3a)) (q (w 0x1a2431c805308ca 0x1c2a027c9230bca 0x17e3d0879f01ee 0x18e43448131009e) (w 0x248c2f585e50b8a 0x1c72027c05308ca 0xe600580930072 0x1c2c037819d1331))) (q (q (w 0x14c00080390f3e 0xe6290800b009e 0x24c030c10f0a45 0xe438887990fbe) (w 0x3e201cc00b0002 0x1b634e82891196 0x1d1410b821900b5 0x12203ec00b0eae)) (q (w 0xc3431f868f0b7e 0x1b4047809700fa 0x1d543a4875b02de 0x1d143ab87050e9e) (w 0x2acc64d800b0072 0x9ec3cc4039801a 0x1260058001009e 0x1d243ad816f00d9))))) (q (q (q (q (w 0x1d5c382874f0eaa 0x12600580490e8a 0x12401780350095 0x2acc01c81690db2) (w 0x16b406d4035801a 0x2aea01ccabb01ba 0x35400580390bc6 0x1c201cc00d006a)) (q (w 0x5bc3c48049842e 0x1d143ab87490eb6 0x3400580010072 0x16b40a140399936) (w 0xd401c80b505f2 0x58a006c00b001a 0x5f413c85d5168a 0x9c412f828d038a))) (q (q (w 0xd600084db04b6 0x82401cc1ad0589 0x5640ab816505fa 0x40c4825f051a) (w 0xd402a404b8016 0x34559802b0eaa 0x1560158bac809f 0x16b43e8800d009e)) (q (w 0x604005400d809e 0x1c4417d8798809f 0x29a027c04f0fb2 0x24c04f87170e32) (w 0x184c039813100be 0x1c8c59b868f0c82 0x2c02985f90a46 0x1c40fe846280bf)))) (q (q (q (w 0x1da438887990126 0x85c64d805f0fb6 0x2acc0058001009e 0x1e64017827a809f) (w 0x1b640058001166e 0xbbc038402f82d2 0x3e417d405f80fe 0x1d243ab8745097a)) (q (w 0x13c382874f0eaa 0x12027c00b1566 0x13c002c0010b5a 0x135c446402f805e) (w 0xea4036c6990a22 0x5b41e2836b0cf6 0x1e407e86c10e2a 0x197c33b862b12f2))) (q (q (w 0x16ac61589bb095a 0x1c6438f85f90a46 0x14c64d860f024e 0x1c0417c85610db2) (w 0x40178013016a 0x2eb4027800b001a 0x48c02d402f809e 0x1c143aa82ab01f2)) (q (w 0x171c00d87450eae 0x6400585f9097a 0x14559802f0002 0x40578198809f) (w 0x64391800a80b7 0x27ac38a40738002 0x49c09081830e3e 0x640058073016a)))))) (q (q (q (q (q (w 0x13c02d80cd0002 0x92039c00d005e 0x17e434080e101ce 0x13c02d80cd00e6) (w 0x95a006c00d005e 0xa7c02f402587be 0x201438b879f165a 0xbe000800b0ede)) (q (w 0x426d8383051d 0x16e0768830809f 0x3202fc87b0019 0x46400b40738022) (w 0x24c13a87070e3a 0x270c1a780ec80fb 0x1d1c35b82ab0876 0x1143b287a10e16))) (q (q (w 0x2c02f81690db2 0x341cf80191936 0x1ae202fc4f50002 0x25e4038859f16de) (w 0x12f42d5821700c6 0x101c0dc82730556 0x1d143ab87050e92 0x326c00584f500be)) (q (w 0x4006839f0032 0x1e24061846280bf 0x1da038c00b0a46 0x1e843ce84630046) (w 0x2c03980710eca 0x341cf80191936 0xc4c43540238002 0x6403783df0bc6)))) (q (q (q (w 0x10a039c08b073e 0x2cc29189c305da 0x1c2c3d28091011a 0x266403e87650f42) (w 0x2c290802300e6 0xe7c00c805f1936 0x22aa011c001001a 0x1c2c3ce8073888e)) (q (w 0x7f42d68289005e 0x2c033878908c6 0xe7c00c85230c56 0x1c1c0ae40678002) (w 0x24c04d80290e32 0xba014c0010016 0xa43858abb00e6 0x85c10c80671332))) (q (q (w 0x13742a387891386 0x17c64d800b0046 0x4006839f0032 0x13403d80b28047) (w 0x1d1c231864706fe 0x1b6402287650f42 0x326c005802302d2 0x4006839f0032)) (q (w 0x1d1402481b88047 0x1d24000800b0eae 0xbe3ad816f0053 0x326c02f80230e92) (w 0x341cf80190016 0xcf436b40238002 0x16b400e84cf10ee 0xbe438080b50236))))) (q (q (q (q (w 0xe7c00c8ab31936 0x760118001001a 0x5bc022c5d30d81 0x2d4005801d1892) (w 0x640118c9b05f2 0x76000800d073e 0x20462485d30b15 0xbe400e87051826)) (q (w 0x640058023016a 0x36000800d073e 0x148c59b810f0fbd 0x2a00ec00b0002) (w 0x92011c00100c2 0x210c31a40258002 0x2d1c5c288231226 0xa7454540498ebe))) (q (q (w 0x249c06e84d903a6 0x28c48985cd118e 0x1f8c06d88190092 0x43af8b470eee) (w 0x13c06840498016 0xde0518036809b 0x1763cf805d0f39 0x17e58e827b02d1)) (q (w 0x2a1c3ec81070b45 0x189c311865d11ca 0x146453581650516 0x15e40b182350a82) (w 0xcc2bb880f06c6 0x10840e2828f146e 0x840458a070656 0x426d82a70016)))) (q (q (q (w 0x1f645cd87d68043 0x840b480a3166e 0x862d7804d0016 0x16442c682190631) (w 0x3a44558181076a 0x1e843cf879d0f32 0x148400580210eca 0x426d89f3009a)) (q (w 0x202401e87de8043 0x572019c8110ee6 0x32c45284e7029e 0x864019803d82de) (w 0x1a3c2e1809b042e 0x163c00e876b1386 0x400582a10bf2 0xc434780b8803b))) (q (q (w 0x1e843cf87990bf2 0x2c00e80318eca 0x152c442401d8042 0xa84038808b00ae) (w 0x10a019c001001a 0x148c2c380d700ee 0x1e743d280e9002e 0xcc3b287a10f3e)) (q (w 0x16bc02685210016 0x1ff200ec01d0042 0x28c01188091736 0x740b4805d0067) (w 0xba00ec04d0042 0x863a48a271776 0x76000800b003a 0x79c0da854d1895))))))) (q (q (q (q (q (q (w 0xacc158827117d6 0x171431c804b0536 0x6c02985eb0bca 0xd400c800d0016) (w 0x6e00e85af0002 0x161c2c8800f0619 0x3a446986390d12 0x1d545d18753097a)) (q (w 0x7400c801b0eae 0x4005804d0b5e 0xdc3d4400f8a42 0x940b485ad0022) (w 0x16b4024401b801e 0x940b480111576 0x6e00785210036 0x3bc00585ad0351))) (q (q (w 0x6e00780010036 0x3a00ec2a108c9 0x11c00e4005800a 0x6c0058aaf12fe) (w 0x16b400281690146 0x840078abb001e 0x3c02a80010016 0x426d8782800b)) (q (w 0x4c473804f0fda 0x4bc17c80b50146 0x239c022400f800a 0x2c097800f165a) (w 0x3e00280b505f2 0xa2403a822f0549 0x170c2898587114a 0x10dc2c786b70992)))) (q (q (q (w 0x1d543ad816f144e 0x3c3a287571776 0x2d4000800b05f2 0x714162400f800a) (w 0x3bc411401b8002 0x6c00785ad009a 0x7600280010e02 0x14c2c780651051)) (q (w 0x743f1816f016a 0xbe400785ad0016 0x7600287010036 0x40778aaf0df5) (w 0x2d6403540218256 0x170c360802d060a 0x74010816f0b1e 0x2d417c800b009a))) (q (q (w 0x1c0408d801b001e 0x16b43af800d000a 0x14380801b001e 0x2c00a805e800b) (w 0x1043b5400f8002 0x170c59b846319f6 0x1c8c02840158b1e 0x129406680e5085e)) (q (w 0x400a808b0176 0x2a00dc87b0016 0x5a40518011002a 0x31400140118036) (w 0x28404e8ad500ee 0x148c00f86390b8a 0x1bc0b484bd0c22 0x1d943d0879f0f4e))))) (q (q (q (q (w 0x14000800b0022 0x142467f401189ea 0x1adc2cb843d09d6 0xed41db8ad51472) (w 0xa8425e86bf0c72 0x4c43b58219042e 0xdb200dc6110b8a 0x1f5c08387db0cf6)) (q (w 0x18e409881150036 0x27c30885c5097a 0x5c3eb401b8ed6 0x6e00d80530222) (w 0x1fdc3ec8027026d 0x6c402876f1016 0x171c00a809f0ed6 0x12f42fc88e50c72))) (q (q (w 0x427a800b0b56 0x21ec20580050022 0x2c150827a802b 0x5600a81690002) (w 0x116437480cd18a5 0x2c5df87990772 0x199443d847d001a 0x1cac0b0879d0002)) (q (w 0x11f44ab82dd05e2 0x543cf87a70f3a 0x7a008c0050022 0x8c40440158146) (w 0x1b6a00ac0a3002a 0xf0c56f83f5065e 0x2b5403b8b330006 0x18e404e84770e56)))) (q (q (q (w 0x148c46988f70cee 0x238c2fc84bd003e 0x1d943d0879f0f4a 0x42a38169002a) (w 0x44002800b09ba 0x6e0208462802b 0x1dcc3fe80270205 0x7625e86391022)) (q (w 0x170c000803d0015 0x7c00e8808803f 0x86400d809b013e 0xa843b584bf042e) (w 0x12f431c803302d2 0x2c00a858f0b86 0xfc02b40118022 0x118c10a808b00d2))) (q (q (w 0x35c0a080770006 0x78402c80170e56 0x22ac37488e30886 0x1e7c3ce80310f86) (w 0x148c00887650f42 0x40058015097a 0x167c0794003801a 0x7e410b897900c6)) (q (w 0x16ac25e816702de 0x1d1401481b904e6 0x289c3a4800b0eae 0xc008c0050eba) (w 0x2ac34282488007 0x560008245001a 0xa6c0708a850611 0x340558bdf0332)))))) (q (q (q (q (q (w 0xa00bc001048a 0xe4392401b8056 0x12f4344873f01ea 0x6422d80150ea2) (w 0x563ae87570002 0x18e421b80170ea1 0x543a984bd1156 0x14001801b0eaa)) (q (w 0x28c403c827c8007 0x2a4360816d019e 0x116c09782a10ede 0x170c051870101d6) (w 0x2c2fc85c70b1e 0x5600180b505f2 0x77c543867b00d9 0x9b461689eb078a))) (q (q (w 0x23f441b80b50002 0x163c46b85ab12f2 0x17e42e386110cba 0xc4e880050016) (w 0x7d200bc76f100a 0x2bf42ae401b979e 0x8540fc84d10a32 0x65418389a702c6)) (q (w 0x38400d82dd048e 0x5bc59681a5002e 0x2a4360823502da 0x170c00a812f0542) (w 0x12f42c789790c72 0x20dc00087010b56 0x2d417c80050016 0x2941b440158006)))) (q (q (q (w 0x313c14480750456 0x170c000800b02ce 0x28e402d40178b1e 0x5c35b875706a6) (w 0x1d5421b84c90b0e 0xbe400a8745144e 0x6e00180b50016 0x229414480750549)) (q (w 0x5c00d816f027a 0x13242e185c50b0e 0x289c21b858f0c22 0x543a287570eaa) (w 0x20dc05a800105f2 0x56002800b0006 0x92412f80bd1269 0x8240638165042a))) (q (q (w 0x6b400680010016 0x99a00bc6110b8a 0x6e00680010566 0x5200ec0010519) (w 0x7200dc0050036 0x6c00b8053050e 0x228400a8019058a 0x2c001811b0e02)) (q (w 0x16b400740038002 0x440018abb0006 0x3c0048700801f 0x7e401d40098006) (w 0x12b43608831046a 0x4c58e88270fc6 0x163c2e185ab12f2 0x24002800b0b5a))))) (q (q (q (w 0x3c05a82f90146 0xb0c40080010006 0x163c2e189bb019a 0xbe405a80a30012) (w 0x2d1c001800f0b5a 0xd5c00580030b5a 0x34007811b0e02 0xc2d68c350006)) (q (w 0xc2d6875f001e 0x1a004c02b000b 0x6b40058005002e 0x2408d8701058a) (w 0x2c02980030b5a 0x600080050032 0x8bad0005 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h32 h40 h55 h56 h59 h60 h61 h62 h67 h69 h79 h95 h96 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4129 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1150 u31 31),(R u98 Z2157 98),Z3505⟩,⟨(R Z483 u2 2),Z1344,(R u62 Z2335 62),Z3739⟩,⟨Z719,(R u32 Z1618 32),Z2623,Z3915⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1894 69),(R u62 Z2971 62),Z4022⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4153,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R Z1205 u56 56),Z2211,Z3572⟩,⟨Z530,(R u60 (R u32 Z1401 32) 60),(R Z2376 u126 126),Z3789⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),Z2700,(R Z3936 u56 56)⟩,⟨(R u82 Z1008 82),(R u40 Z1959 40),(R u62 Z3196 62),Z4042⟩⟩,⟨⟨Z293,Z1251,(R u60 Z2239 60),Z3619⟩,⟨Z606,Z1464,(R u40 Z2446 40),Z3859⟩,⟨Z814,Z1789,Z2753,(R Z3957 u56 56)⟩,⟨Z1053,(R (R u40 Z2037 40) u56 56),Z3328,Z4062⟩⟩,⟨⟨(R u40 Z362 40),(R u18 Z1299 18),(R Z2299 u61 61),Z3689⟩,⟨(R u69 Z652 69),(R u32 Z1502 32),(R (R Z2539 u81 81) u97 97),Z3895⟩,⟨(R u82 Z914 82),(R Z1850 u104 104),Z2920,(R Z3978 u79 79)⟩,⟨(R u18 Z1095 18),(R (R Z2112 u73 73) u97 97),Z3451,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2166,Z3525⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1366 u31 31) u59 59),Z2342,Z3758⟩,⟨Z723,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3001,Z4026⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4159,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1215,(R Z2220 u123 123),Z3578⟩,⟨Z536,(R u60 (R u32 Z1407 32) 60),(R Z2381 u126 126),Z3800⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z3943⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4046 u56 56)⟩⟩,⟨⟨Z309,Z1260,(R u60 Z2243 60),Z3635⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R Z2458 u64 64),Z3868⟩,⟨(R (R Z827 u79 79) u96 96),Z1799,(R Z2776 u56 56),(R Z3964 u79 79)⟩,⟨(R u69 Z1063 69),Z2070,Z3339,Z4085⟩⟩,⟨⟨(R Z403 u104 104),(R u82 Z1316 82),Z2309,Z3697⟩,⟨(R (R Z667 u73 73) u79 79),(R u62 Z1510 62),(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨Z924,Z1860,(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨(R u82 Z1109 82),Z2117,Z3463,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),Z2185,Z3540⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2351,Z3763⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R u60 Z2655 60),Z3928⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R u60 Z3087 60),(R Z4030 u56 56)⟩⟩,⟨⟨(R u69 Z244 69),(R Z1230 u96 96),Z2224,Z3594⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1423,(R u63 Z2392 63),Z3816⟩,⟨Z788,Z1763,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z1027,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3317,Z4054⟩⟩,⟨⟨Z319,Z1274,Z2256,Z3642⟩,⟨Z621,(R Z1494 u95 95),Z2488,Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1810 34) 40),(R Z2801 u126 126),(R Z3970 u79 79)⟩,⟨Z1076,Z2083,Z3385,(R Z4095 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3716⟩,⟨Z695,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z936,(R Z1877 u5 5),(R (R Z2959 u123 123) u125 125),Z4002⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3488,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4145 u56 56),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1187 32),(R Z2196 u59 59),Z3553⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2362,Z3773⟩,⟨(R Z750 u31 31),(R u34 Z1720 34),Z2680,Z3932⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4038⟩⟩,⟨⟨(R u69 Z282 69),Z1239,(R u60 Z2231 60),Z3614⟩,⟨Z590,Z1447,(R u63 Z2399 63),Z3835⟩,⟨(R u32 Z793 32),Z1769,(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R Z1046 u5 5),(R u40 Z2020 40),Z3323,Z4058⟩⟩,⟨⟨(R u69 Z330 69),Z1288,(R Z2275 u124 124),Z3668⟩,⟨Z634,(R Z1498 u125 125),Z2513,Z3883⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u128 Z2900 128),(R Z3974 u79 79)⟩,⟨(R u18 Z1087 18),Z2091,Z3439,Z4105⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),Z2330,Z3724⟩,⟨Z713,(R (R Z1549 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨Z948,(R u69 Z1887 69),Z2965,Z4011⟩,⟨Z1130,(R u98 Z2148 98),Z3495,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4130,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3517⟩,⟨Z497,Z1349,(R u62 Z2337 62),Z3741⟩,⟨Z720,(R u32 Z1620 32),Z2630,Z3918⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1898 69),(R u62 Z2972 62),Z4023⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4154 u56 56),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z531,(R u60 Z1403 60),(R Z2378 u126 126),Z3792⟩,⟨Z781,(R u98 Z1736 98),Z2706,Z3937⟩,⟨(R u82 Z1009 82),(R u40 Z1962 40),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨Z300,Z1254,(R u60 Z2240 60),Z3620⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),Z2448,Z3860⟩,⟨Z816,(R (R Z1794 u67 67) u97 97),(R u62 Z2761 62),Z3958⟩,⟨(R u69 Z1057 69),Z2064,Z3333,Z4079⟩⟩,⟨⟨Z400,(R u18 Z1303 18),(R Z2300 u61 61),Z3690⟩,⟨(R u69 Z653 69),(R u32 Z1503 32),Z2541,Z3896⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,Z2922,Z3981⟩,⟨(R u82 Z1103 82),(R (R Z2114 u73 73) u97 97),Z3456,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2170,Z3536⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u62 Z2343 62),Z3759⟩,⟨Z725,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1916 34) 40),(R (R Z3017 u124 124) u126 126),Z4027⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4162 u56 56),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1218,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z548,(R u32 Z1411 32),(R u63 Z2385 63),Z3803⟩,⟨(R u32 Z785 32),Z1746,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z1021,Z1997,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4047⟩⟩,⟨⟨Z310,Z1262,Z2250,Z3637⟩,⟨Z617,Z1479,(R u128 Z2473 128),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1800 34) 40),Z2782,(R Z3965 u79 79)⟩,⟨Z1064,Z2076,Z3341,Z4088⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1319 82),Z2311,Z3703⟩,⟨Z671,(R u32 Z1512 32),(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨Z926,Z1866,(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3464,Z4116⟩⟩⟩,⟨⟨⟨⟨Z184,Z4142,Z184,Z184⟩,(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),Z3543⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),Z2356,Z3764⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1668 1) 34),(R u60 Z2656 60),Z3929⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),(R u60 Z3091 60),Z4031⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R Z1234 u96 96),(R u60 Z2226 60),Z3595⟩,⟨Z565,Z1428,(R u63 Z2394 63),Z3823⟩,⟨(R u32 Z789 32),Z1764,Z2732,Z3950⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z3318,Z4055⟩⟩,⟨⟨Z320,(R (R Z1282 u73 73) u81 81),Z2258,Z3644⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),Z2499,Z3880⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1811 34) 40),(R Z2804 u126 126),(R Z3971 u79 79)⟩,⟨(R u18 Z1077 18),Z2086,Z3417,Z4097⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3718⟩,⟨Z697,Z1532,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z937,Z1881,(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3489,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4146 u56 56),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1190 32),Z2198,Z3559⟩,⟨Z524,Z1394,Z2364,Z3774⟩,⟨Z777,(R u34 Z1723 34),Z2696,Z3933⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4039⟩⟩,⟨⟨(R u69 Z283 69),Z1242,(R u60 Z2233 60),Z3615⟩,⟨Z593,Z1452,(R u63 Z2401 63),Z3837⟩,⟨(R u32 Z794 32),Z1777,(R Z2749 u119 119),Z3954⟩,⟨(R Z1048 u5 5),(R u40 Z2026 40),Z3324,Z4059⟩⟩,⟨⟨Z336,(R u18 Z1290 18),Z2276,Z3670⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),Z2525,Z3884⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R u128 Z2903 128),(R Z3975 u79 79)⟩,⟨(R u18 Z1088 18),Z2093,Z3445,Z4106⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1334 82),Z2331,Z3733⟩,⟨Z716,(R (R Z1550 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨Z950,(R u69 Z1888 69),(R u62 (R u60 Z2966 60) 62),Z4017⟩,⟨Z1132,(R u98 Z2151 98),Z3496,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4133,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3521⟩,⟨Z498,(R (R Z1363 u31 31) u59 59),(R u62 Z2339 62),Z3745⟩,⟨Z721,(R u32 Z1623 32),Z2636,(R Z3919 u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),Z1905,(R u62 (R u60 Z2977 60) 62),Z4024⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4155,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1212,(R Z2218 u111 111),Z3575⟩,⟨Z532,(R u60 Z1404 60),(R Z2379 u126 126),Z3794⟩,⟨Z782,(R u98 Z1739 98),Z2707,(R Z3940 u79 79)⟩,⟨(R u82 Z1010 82),(R u40 Z1965 40),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨Z305,Z1256,Z2241,Z3632⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R u40 Z2450 40),Z3861⟩,⟨Z818,(R (R Z1795 u67 67) u97 97),(R u62 Z2762 62),(R Z3961 u79 79)⟩,⟨Z1058,Z2065,Z3335,Z4081⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1305 18),(R Z2302 u61 61),Z3692⟩,⟨Z654,(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2551 18) 34),(R Z3897 u79 79)⟩,⟨Z917,Z1854,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u82 Z1107 82),(R (R Z2115 u73 73) u97 97),Z3460,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4137 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2172,Z3538⟩,⟨Z513,Z1370,Z2344,Z3760⟩,⟨Z726,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1917 34) 40),(R u60 Z3085 60),Z4028⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1224,(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u60 (R u32 Z1412 32) 60),(R u63 Z2388 63),Z3806⟩,⟨Z786,Z1751,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨Z1023,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4051⟩⟩,⟨⟨Z317,Z1265,Z2253,Z3639⟩,⟨Z618,Z1481,(R u128 Z2477 128),Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2783,(R Z3967 u79 79)⟩,⟨(R u69 Z1065 69),Z2077,Z3372,Z4091⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3704⟩,⟨Z674,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨Z934,(R Z1874 u5 5),Z2948,Z3997⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3465,Z4117⟩⟩⟩,⟨⟨⟨⟨Z185,Z4143,Z185,Z185⟩,Z1182,(R Z2193 u59 59),Z3546⟩,⟨Z519,(R Z1391 u123 123),Z2357,Z3765⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1669 1) 34),(R Z2670 u56 56),Z3930⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4034⟩⟩,⟨⟨(R u69 Z275 69),Z1235,Z2228,Z3596⟩,⟨Z571,(R (R Z1442 u96 96) u124 124),(R u63 Z2396 63),Z3830⟩,⟨(R u32 Z791 32),Z1765,Z2736,Z3951⟩,⟨Z1038,(R u40 Z2013 40),Z3319,Z4056⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1285 u73 73) u81 81),Z2262,Z3651⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2511,Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R Z2805 u126 126),(R Z3972 u79 79)⟩,⟨(R u18 Z1081 18),Z2088,Z3424,Z4103⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z701,Z1534,Z2594,Z3909⟩,⟨Z940,(R u69 Z1882 69),(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨Z1126,(R u34 Z2137 34),Z3491,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4147,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u32 Z1196 32),Z2200,Z3560⟩,⟨Z525,(R u32 Z1395 32),Z2368,Z3786⟩,⟨Z778,(R u34 Z1726 34),(R Z2697 u124 124),Z3934⟩,⟨(R u82 Z1000 82),(R Z1955 u104 104),(R u62 Z3194 62),Z4040⟩⟩,⟨⟨Z287,Z1247,(R u60 Z2235 60),Z3616⟩,⟨Z599,Z1453,(R u63 Z2402 63),Z3854⟩,⟨(R u32 Z796 32),Z1778,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z1051,(R u40 Z2029 40),Z3325,Z4060⟩⟩,⟨⟨(R u69 Z342 69),(R u18 Z1293 18),Z2281,Z3684⟩,⟨(R Z639 u5 5),Z1500,(R (R Z2537 u81 81) u97 97),Z3885⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2908 u104 104) u119 119),(R Z3976 u79 79)⟩,⟨(R u18 Z1089 18),Z2096,Z3447,Z4107⟩⟩,⟨⟨(R u1 Z426 1),Z1337,(R u62 Z2332 62),Z3735⟩,⟨Z717,(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨Z952,Z1892,(R u60 Z2968 60),Z4018⟩,⟨Z1135,(R u98 Z2152 98),Z3498,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3524⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1364 u31 31) u59 59),(R u62 Z2341 62),Z3756⟩,⟨Z722,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z970,(R u40 (R u34 Z1906 34) 40),(R u62 (R u60 Z2978 60) 62),Z4025⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4158 u56 56),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z533,(R u32 Z1406 32),(R Z2380 u126 126),Z3799⟩,⟨(R u32 Z783 32),(R u98 Z1742 98),Z2710,Z3941⟩,⟨(R u82 Z1011 82),Z1971,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4045⟩⟩,⟨⟨Z308,Z1259,(R u60 Z2242 60),Z3633⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),(R u40 Z2453 40),Z3866⟩,⟨Z821,(R (R Z1796 u67 67) u97 97),(R u62 Z2773 62),(R Z3963 u79 79)⟩,⟨(R u69 Z1059 69),Z2067,Z3337,Z4083⟩⟩,⟨⟨(R Z402 u104 104),(R u18 Z1306 18),Z2307,Z3696⟩,⟨(R u69 Z664 69),(R u62 Z1509 62),(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨Z922,Z1855,(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1108 82),(R (R Z2116 u73 73) u97 97),Z3462,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1179 u95 95) u119 119),Z2174,Z3539⟩,⟨Z515,Z1381,(R u62 Z2345 62),Z3762⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),Z2647,Z3926⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1918 34) 40),(R u60 Z3086 60),Z4029⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1227,Z2223,Z3591⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u60 (R u32 Z1413 32) 60),(R u63 Z2390 63),Z3813⟩,⟨(R u32 Z787 32),Z1754,(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨Z1025,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z4053⟩⟩,⟨⟨Z318,Z1268,Z2254,Z3641⟩,⟨Z619,Z1490,(R (R Z2483 u104 104) u111 111),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2795,(R Z3969 u79 79)⟩,⟨(R u69 Z1069 69),Z2080,Z3382,Z4093⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1323 82),(R Z2324 u111 111),Z3706⟩,⟨Z694,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨Z935,(R Z1875 u5 5),Z2958,Z3999⟩,⟨(R u82 Z1119 82),(R u34 Z2128 34),Z3467,Z4118⟩⟩⟩,⟨⟨⟨⟨Z187,Z4144,Z187,Z187⟩,(R u32 Z1184 32),(R Z2195 u59 59),Z3547⟩,⟨Z520,(R (R Z1392 u95 95) u123 123),Z2359,Z3769⟩,⟨(R Z749 u31 31),(R u34 Z1719 34),Z2679,Z3931⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4036⟩⟩,⟨⟨(R u69 Z277 69),Z1236,(R u60 Z2229 60),Z3613⟩,⟨Z588,(R (R Z1446 u96 96) u124 124),(R u63 Z2398 63),Z3833⟩,⟨Z792,Z1766,(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨(R Z1044 u5 5),(R u40 Z2016 40),Z3321,Z4057⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1286 u73 73) u81 81),Z2267,Z3661⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2512,Z3882⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u128 Z2896 128),(R Z3973 u79 79)⟩,⟨(R u18 Z1083 18),Z2089,Z3437,Z4104⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1331 82),Z2329,Z3722⟩,⟨Z707,(R (R Z1548 u96 96) u126 126),Z2598,Z3910⟩,⟨Z941,Z1886,(R (R Z2964 u123 123) u125 125),(R Z4009 u56 56)⟩,⟨Z1129,(R u98 Z2145 98),Z3493,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4148,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u32 Z1199 32),Z2205,Z3561⟩,⟨Z529,(R u32 Z1400 32),Z2370,Z3787⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R Z2699 u124 124),Z3935⟩,⟨(R u82 Z1007 82),Z1958,(R u62 Z3195 62),Z4041⟩⟩,⟨⟨Z288,Z1248,Z2236,Z3618⟩,⟨Z600,Z1455,Z2435,Z3858⟩,⟨(R u32 Z797 32),Z1780,(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u69 Z1052 69),(R (R u40 Z2034 40) u56 56),Z3327,(R Z4061 u56 56)⟩⟩,⟨⟨Z353,(R u18 Z1297 18),(R Z2297 u61 61),Z3686⟩,⟨(R Z643 u5 5),(R u32 Z1501 32),(R (R Z2538 u81 81) u97 97),Z3886⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2912,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u18 Z1094 18),Z2102,Z3449,Z4108⟩⟩,⟨⟨Z478,Z1341,Z2333,Z3737⟩,⟨Z718,(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),(R Z3914 u56 56)⟩,⟨Z961,(R u69 Z1893 69),(R u60 Z2969 60),Z4020⟩,⟨Z1141,(R u98 Z2154 98),Z3500,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
