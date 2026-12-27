import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 11677491246) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288719405) (lf 63227757748243) (lf 7315628093)) (node (node (lf 5570224147) (lf 16107913306) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 136903762043093) (lf 3522863)) (node (lf 10478164998020038606860) (lf 21475328048) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 11879653543) (lf 14698520779) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 1663117) (lf 12214640694) (lf 1663117) (lf 1663117)) (lf 1080961228892078224) (lf 7852433491) (lf 3350935)) (node (node (lf 30238650327059) (lf 136354877866086) (lf 30238650327059) (lf 30238650327059)) (lf 94300641405253634983526424) (lf 12765570287955624935450) (lf 3391803)) (node (lf 87421510402190) (lf 125358554317000) (lf 57731273482279) (lf 3457387)) (node (lf 10994736881380184383522) (lf 14832738507) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 43431850270727) (lf 133053390143546) (lf 43431850270727) (lf 43431850270727)) (lf 102266796671155) (lf 1761367) (lf 3490073)) (node (lf 1253401) (lf 1414163272303001626) (lf 6241869853) (lf 3293509)) (node (lf 1417385) (lf 117661570236615) (lf 66527500754985) (lf 3424633)) (node (lf 7315234859) (lf 12322848423038629232654) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 13892837519) (lf 128656685744206) (lf 13892837519) (lf 13892837519)) (lf 12685090997) (lf 972895731106496662) (lf 3195173)) (node (lf 50031738740763) (lf 499771) (lf 778271) (lf 3293523)) (node (lf 100617059377319) (lf 14564335817) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 1433647) (lf 114912858316945) (lf 66528306077753) (lf 136350046027806)))) (node (node (node (node (lf 2617368583) (lf 11677769774) (lf 2617368583) (lf 2617368583)) (lf 3288670225) (lf 102158438020455122562727954) (lf 208914457788476)) (node (node (lf 46732801187861) (lf 15436914790) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 136903762043033) (lf 3162419)) (node (lf 12684861581) (lf 680003) (lf 133056343867619) (lf 3162467)) (node (lf 12416589993) (lf 15772278987) (lf 132507057627309) (lf 95667712540696))) (node (node (node (lf 1400987) (lf 16107618358) (lf 1400987) (lf 1400987)) (lf 63225878454323) (lf 7852499029) (lf 3547567)) (node (node (lf 47830836371463) (lf 16242311282) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297257) (lf 990912328639266970) (lf 3522875)) (node (lf 10537345169) (lf 56630687899719) (lf 1612345298024710182) (lf 3285391)) (node (lf 12550774955) (lf 15906611405) (lf 1666395641519816786) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 14630469699) (lf 25840603750407) (lf 25840603750407)) (lf 3825639475) (lf 47834326425623) (lf 3326235)) (node (lf 10268893333) (lf 103916399648923) (lf 6241755165) (lf 3342663)) (node (lf 1876141) (lf 5436416071) (lf 132506789404873) (lf 3219847)) (node (lf 7315365933) (lf 936862535504150670) (lf 7852679253) (lf 100066161770526))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 5973401685) (lf 3326245)) (node (lf 10671595675) (lf 4094074909) (lf 6376054863) (lf 3424599)) (node (lf 100067236446375) (lf 1663051) (lf 130307900334283) (lf 95667175669776)) (node (lf 1360113478899417126) (lf 132505178579089) (lf 1693419988130267192) (lf 548899)))) (node (node (node (node (lf 4765048839) (lf 16107552814) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 133605361377491) (lf 3162371)) (node (node (lf 116560313385109) (lf 1966309) (lf 116560313385109) (lf 116560313385109)) (lf 8120639543) (lf 977398781112287384) (lf 3359031)) (node (lf 1302559) (lf 827477) (lf 860261) (lf 3457383)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 1080994217999302828) (lf 113259898847256))) (node (node (node (lf 1207006484530069517) (lf 113262180548666) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 63225878437907) (lf 14832804051) (lf 3162383)) (node (lf 100615985504407) (lf 833265998702641304) (lf 120410617757850) (lf 3440961)) (node (lf 10604445840) (lf 56630687883271) (lf 127008828350631) (lf 3424627)) (node (lf 129205167055019) (lf 1695823) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 9961593105863934074886) (lf 1966147) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3825639445) (lf 12617996333166656798742) (lf 3522845)) (node (lf 14563877013) (lf 103366643826858) (lf 121510666338508) (lf 3342667)) (node (lf 30239724216359) (lf 7047094345) (lf 8855486620552901755048) (lf 3539325)) (node (lf 11611234445) (lf 1712209) (lf 112434528969722038816768052) (lf 117658348077086))) (node (node (node (lf 14027202705) (lf 128657222615126) (lf 14027202705) (lf 14027202705)) (lf 30239992635415) (lf 66526426882073) (lf 3162411)) (node (lf 14698127515) (lf 499741) (lf 1585318752055656528) (lf 3359067)) (node (lf 1384489) (lf 58829979639883) (lf 129758144512170) (lf 113259361976336)) (node (lf 97318524477583) (lf 1080978823360086160) (lf 16712114361) (lf 1876003)))) (node (node (node (node (lf 109962438312073) (lf 12214362166) (lf 109962438312073) (lf 109962438312073)) (lf 132503030800529) (lf 133055538446547) (lf 3260675)) (node (node (lf 17044108140551) (lf 16644874360) (lf 17044108140551) (lf 17044108140551)) (lf 8120639541) (lf 1794139) (lf 3506487)) (node (lf 1288081172555022350) (lf 1876169) (lf 1908965) (lf 3342697)) (node (lf 58827831877675) (lf 5436448781) (lf 16175145169) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 15369453626) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 16443449557) (lf 3277077)) (node (lf 100066162573463) (lf 33539064487963) (lf 761947) (lf 3547567)) (node (lf 417827) (lf 118211393167559) (lf 127558852591782) (lf 3309941)) (node (lf 1417261) (lf 43435743043599) (lf 134156727894226) (lf 15369207836))) (node (node (node (lf 96217938927759) (lf 119860592590926) (lf 96217938927759) (lf 96217938927759)) (lf 12416622771) (lf 119311441649815) (lf 3473695)) (node (lf 50029859676187) (lf 1548349) (lf 121510263619740) (lf 3539279)) (node (lf 56628003266567) (lf 14027399367) (lf 59930565173323) (lf 3441023)) (node (lf 12684992653) (lf 5436448785) (lf 1103514964915290292) (lf 126454441230366))) (node (node (node (lf 3422724115) (lf 14630559834) (lf 3422724115) (lf 3422724115)) (lf 1396146124410372118) (lf 5973286937) (lf 3359023)) (node (lf 120409073901723) (lf 103915929829532) (lf 193520355442768) (lf 3539291)) (node (lf 3825606697) (lf 120410416455883) (lf 129207784521898) (lf 126453501706256)) (node (lf 96768768688270) (lf 63227757764691) (lf 1121530463204868280) (lf 16241279011))))) (node (node (node (node (node (lf 1006706695) (lf 113261375242286) (lf 1006706695) (lf 1006706695)) (lf 3288719401) (lf 63228026183699) (lf 208914994790492)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 119311441764505) (lf 3178801)) (node (lf 10478164998020038557708) (lf 21475295280) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 12416524455) (lf 15772262603) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 1269903) (lf 15369420854) (lf 1269903) (lf 1269903)) (lf 1466419) (lf 6241853525) (lf 3449251)) (node (node (lf 47830836371475) (lf 16108044394) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3440955)) (node (lf 10671595673) (lf 1630279) (lf 1612345848116297798) (lf 3539307)) (node (lf 102816082665643) (lf 15906480331) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 25840603766799) (lf 136351925076026) (lf 25840603766799) (lf 25840603766799)) (lf 133053122248883) (lf 48934106587207) (lf 3522841)) (node (lf 48932092846101) (lf 1414163272302936090) (lf 761941) (lf 3342661)) (node (lf 1482921) (lf 126457663258823) (lf 13282128667113555558440) (lf 3449251)) (node (lf 4094042157) (lf 114912858300615) (lf 8121131123) (lf 136349911810076))) (node (node (node (lf 13892968591) (lf 16107814990) (lf 13892968591) (lf 13892968591)) (lf 16443187381) (lf 118761685827734) (lf 3227941)) (node (lf 50031738707987) (lf 4094124085) (lf 6376087639) (lf 3342675)) (node (lf 127005338443943) (lf 15638077641) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 26941189349415) (lf 132505178595529) (lf 66528305946681) (lf 11677319203)))) (node (node (node (node (lf 4764852231) (lf 15369355310) (lf 4764852231) (lf 4764852231)) (lf 11215841098488869093392) (lf 120410953392339) (lf 3129438)) (node (node (lf 10182981059645284720658) (lf 15704342629) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825655861) (lf 136903762026649) (lf 3277107)) (node (lf 14832345229) (lf 811075) (lf 133056612303075) (lf 3309923)) (node (lf 15637815465) (lf 15772377291) (lf 1080994218402152652) (lf 100065759117336))) (node (node (node (lf 1663131) (lf 133053121708086) (lf 1663131) (lf 1663131)) (lf 32439284424723) (lf 6241820693) (lf 3383707)) (node (node (lf 47832447049751) (lf 16644964472) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 120960977617050) (lf 3350935)) (node (lf 86871888822416) (lf 56630687948871) (lf 128108608643271) (lf 3482023)) (node (lf 129205167038635) (lf 14832738445) (lf 1666395641519816754) (lf 100066027552796))) (node (node (node (lf 43432789794823) (lf 1876035) (lf 43432789794823) (lf 43432789794823)) (lf 4094074931) (lf 12617996333166656897094) (lf 3375389)) (node (lf 10268893321) (lf 103916399583387) (lf 761885) (lf 3162443)) (node (lf 1876149) (lf 5973286983) (lf 132506789404841) (lf 3375485)) (node (lf 7315234829) (lf 114363102478478) (lf 7852679221) (lf 102265185058846))) (node (node (node (lf 10035389090457605750796) (lf 14362124374) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 31339772796967) (lf 5973401673) (lf 3162407)) (node (lf 102815008792731) (lf 499765) (lf 6376054815) (lf 3490135)) (node (lf 126455515512999) (lf 50033081294923) (lf 130307900137643) (lf 100065222246416)) (node (lf 1360113478899417102) (lf 132505178546321) (lf 1693419988130136120) (lf 13825064995)))) (node (node (node (node (lf 9740205152083657170950) (lf 133052584837166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849705) (lf 119861130461395) (lf 3187075)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 1117012018962530456) (lf 3408183)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 893029) (lf 3178857)) (node (lf 1400875) (lf 6241755211) (lf 16175177937) (lf 117657945423896))) (node (node (node (lf 10537279629) (lf 117660227125306) (lf 10537279629) (lf 10537279629)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3244303)) (node (lf 118208171548823) (lf 1116994424494424216) (lf 1810525) (lf 3473729)) (node (lf 10470228112) (lf 98530627489893313900199942) (lf 127558852821190) (lf 3506547)) (node (lf 15772016811) (lf 44535523139655) (lf 134706483716275) (lf 117658213859356))) (node (node (node (lf 10671497359) (lf 16241279043) (lf 10671497359) (lf 10671497359)) (lf 7852204085) (lf 12617996332616565440534) (lf 3359007)) (node (lf 1269787) (lf 103366643826842) (lf 995415378645057692) (lf 3359055)) (node (lf 56628003282983) (lf 5436416009) (lf 9150634525732254580904) (lf 3359103)) (node (lf 15906218155) (lf 5436465229) (lf 136905641320661) (lf 119857371365406))) (node (node (node (lf 7674638247921714299016) (lf 16107880534) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501828646) (lf 8120901717) (lf 3244331)) (node (lf 120409073885339) (lf 103916399665309) (lf 1585318752055656528) (lf 3391835)) (node (lf 3288670247) (lf 12175256455500821782594) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 96218744414351) (lf 1080978823225868432) (lf 136905641238745) (lf 15435874339)))) (node (node (node (node (lf 1171597) (lf 113261912113206) (lf 1171597) (lf 1171597)) (lf 1080961229026328744) (lf 1744981) (lf 3285391)) (node (node (lf 30238650343447) (lf 128658296356966) (lf 30238650343447) (lf 30238650343447)) (lf 3825541145) (lf 51133398278171) (lf 3522871)) (node (lf 10671579287) (lf 1745101) (lf 1941733) (lf 3359083)) (node (lf 58827831894059) (lf 7315628109) (lf 16175145137) (lf 126454038577176))) (node (node (node (lf 918828892453732493) (lf 126456320278586) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945179827) (lf 14564368533) (lf 3211543)) (node (lf 117658348617879) (lf 33539064422427) (lf 6241869853) (lf 3178821)) (node (lf 811043) (lf 127007486189767) (lf 127008761233574) (lf 3252619)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 113810124972175) (lf 13825253454) (lf 113810124972175) (lf 113810124972175)) (lf 12685058227) (lf 118211661586583) (lf 3490079)) (node (lf 50031738724379) (lf 4094124085) (lf 778331) (lf 3260753)) (node (lf 56628540137479) (lf 14564270279) (lf 59930565173291) (lf 3473791)) (node (lf 15906349229) (lf 5436416017) (lf 1117027413064843444) (lf 128653464518686))) (node (node (node (lf 5570207763) (lf 15369715802) (lf 5570207763) (lf 5570207763)) (lf 101717107957911) (lf 8120901657) (lf 3408175)) (node (lf 14698373275) (lf 4094107697) (lf 1859683) (lf 3318163)) (node (lf 3288670217) (lf 129206509478091) (lf 1941613) (lf 128652524994576)) (node (lf 96768768655502) (lf 63228026200147) (lf 7852630109) (lf 16643981347))))) (node (node (node (node (node (lf 2617319431) (lf 117659421818926) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 102157552558725185994768402) (lf 208914994790460)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 136903762043081) (lf 3211569)) (node (lf 12684861595) (lf 581699) (lf 133606435250403) (lf 3514795)) (node (lf 11342766217) (lf 129207314800843) (lf 132507057873069) (lf 86871619387416))) (node (node (node (lf 1400975) (lf 126456051843126) (lf 1400975) (lf 1400975)) (lf 32439284441139) (lf 7852466261) (lf 3482023)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 121510733373595) (lf 3473723)) (node (lf 10671595665) (lf 47834058006599) (lf 1612345848116297766) (lf 3244397)) (node (lf 11745468587) (lf 14832771277) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 13825065027) (lf 43432789811215) (lf 43432789811215)) (lf 133053390684339) (lf 48934106587159) (lf 3244315)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 6241820701) (lf 3162439)) (node (lf 1876137) (lf 126458200129735) (lf 13282196222757233557544) (lf 3506553)) (node (lf 3288702989) (lf 113813078204559) (lf 66528306159701) (lf 10603487262))) (node (node (node (lf 113811198828687) (lf 133054732320846) (lf 113811198828687) (lf 113811198828687)) (lf 16443220149) (lf 118211594469526) (lf 3260709)) (node (lf 10404224882845128286226) (lf 4094124077) (lf 6376087631) (lf 3359063)) (node (lf 127005875314855) (lf 15638143177) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 26941189349391) (lf 114912858284177) (lf 66527500640313) (lf 12214255651)))) (node (node (node (node (lf 2617434119) (lf 126455514972206) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 133605092925651) (lf 2040049)) (node (node (lf 10182981059645553156114) (lf 15705350250) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825655849) (lf 136903761928345) (lf 3309875)) (node (lf 14832607389) (lf 598083) (lf 1876069) (lf 3342691)) (node (lf 15637881001) (lf 1053962173398221003) (lf 1080994218402152620) (lf 102264782405656))) (node (node (node (lf 1663147) (lf 136351656640566) (lf 1663147) (lf 1663147)) (lf 63225878470707) (lf 7852433429) (lf 3293449)) (node (node (lf 47832446984199) (lf 136355683172466) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280857) (lf 120960977551514) (lf 3375425)) (node (lf 10604478616) (lf 47834057990151) (lf 128108608643239) (lf 3359091)) (node (lf 15772000427) (lf 15906480269) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 43433863536647) (lf 15435874371) (lf 43433863536647) (lf 43433863536647)) (lf 7852171315) (lf 103366625961301253300994070) (lf 3391773)) (node (lf 12416393367) (lf 102816351084699) (lf 121510733455517) (lf 3244363)) (node (lf 125356406571176) (lf 7047028807) (lf 136904835915977) (lf 3391869)) (node (lf 11879686315) (lf 114363102445710) (lf 8121131093) (lf 10603749406))) (node (node (node (lf 10035389090457605750792) (lf 15369683030) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772796951) (lf 8120901719) (lf 3211559)) (node (lf 120407194837147) (lf 4094009373) (lf 6375989279) (lf 3539287)) (node (lf 126456052383911) (lf 58829174317131) (lf 129207851638955) (lf 102264245534736)) (node (lf 1360113478899384334) (lf 941365585509941392) (lf 1693419987324829752) (lf 14362001443)))) (node (node (node (node (lf 92919001391241) (lf 136351119769646) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 133055269994707) (lf 3195139)) (node (node (lf 17044108140563) (lf 16242221170) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136281) (lf 1117012018962432152) (lf 3424567)) (node (lf 1288081172555055126) (lf 1679561) (lf 958565) (lf 3211625)) (node (lf 32438747504683) (lf 6241787981) (lf 16175177905) (lf 119856968712216))) (node (node (node (lf 13758603405) (lf 119859250413626) (lf 13758603405) (lf 13758603405)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3490065)) (node (lf 118209782161559) (lf 1531963) (lf 6241869909) (lf 3506497)) (node (lf 319523) (lf 98531217785703672605851654) (lf 127558852821158) (lf 3539315)) (node (lf 15772115115) (lf 44535523139599) (lf 134706483585203) (lf 119857237147676))) (node (node (node (lf 11745239183) (lf 16643981379) (lf 11745239183) (lf 11745239183)) (lf 4094074901) (lf 119311441748167) (lf 3408159)) (node (lf 17044376608787) (lf 103366643761306) (lf 121510666338460) (lf 3457359)) (node (lf 56628540153895) (lf 7047159881) (lf 9150666052578913616040) (lf 3383707)) (node (lf 12685025453) (lf 5436465225) (lf 136905641320629) (lf 10604027934))) (node (node (node (lf 1543675923) (lf 133055269191766) (lf 1543675923) (lf 1543675923)) (lf 1396146674501828630) (lf 5973385241) (lf 3309867)) (node (lf 12550660251) (lf 103916399599773) (lf 193520355475544) (lf 3473755)) (node (lf 3825541159) (lf 12175328513094859710530) (lf 129758144315562) (lf 119856431841296)) (node (lf 792729753094504590) (lf 1728595) (lf 16712016057) (lf 15704342563)))) (node (node (node (node (lf 1269901) (lf 117659958689846) (lf 1269901) (lf 1269901)) (lf 1080961229026328720) (lf 5973385299) (lf 3293443)) (node (node (lf 47830836387863) (lf 16108011622) (lf 47830836387863) (lf 47830836387863)) (lf 8120639529) (lf 12765570287955625001034) (lf 3211577)) (node (lf 10671579279) (lf 1876173) (lf 2007269) (lf 3391851)) (node (lf 10994520702001000833058) (lf 7315496973) (lf 132506789224625) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 16443482325) (lf 3277079)) (node (lf 117659959230615) (lf 32439015923739) (lf 6241869909) (lf 3195205)) (node (lf 434221) (lf 127008023060679) (lf 1908841) (lf 3375481)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 113811198713999) (lf 15369617486) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 118761685926086) (lf 3522847)) (node (lf 32437673615379) (lf 4094124077) (lf 778327) (lf 3162451)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 59930564976683) (lf 3506559)) (node (lf 15906218125) (lf 12396576851988690042896) (lf 2039929) (lf 16107421726))) (node (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 66526426767385) (lf 3457327)) (node (lf 1286173) (lf 175925887434800) (lf 63229100089443) (lf 3375457)) (node (lf 7046832169) (lf 13893214411) (lf 7315742797) (lf 16107307024)) (node (lf 96218677297294) (lf 63228026216531) (lf 7852630077) (lf 100067235512366))))) (node (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 3288702993) (lf 102158438002440724053245970) (lf 208914994659388)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 100617260679318) (lf 119311441666201) (lf 3244337)) (node (lf 14832345243) (lf 614467) (lf 128658297356515) (lf 3539297)) (node (lf 15637749927) (lf 14698537163) (lf 130307900154029) (lf 10200834072))) (node (node (node (lf 1663119) (lf 128655075131446) (lf 1663119) (lf 1663119)) (lf 63225610018867) (lf 5973385237) (lf 3514795)) (node (node (lf 30238650327047) (lf 136355146301546) (lf 30238650327047) (lf 30238650327047)) (lf 101717107875993) (lf 120960977617098) (lf 3506491)) (node (lf 10671562897) (lf 56630151028807) (lf 1612345848116068390) (lf 3309933)) (node (lf 129204361732267) (lf 15906513101) (lf 63228563054643) (lf 10469269532))) (node (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 48934106488855) (lf 3293467)) (node (lf 10330573028832560988168) (lf 103916399648939) (lf 761933) (lf 3211591)) (node (lf 1482925) (lf 1646665) (lf 136905372803303) (lf 3187075)) (node (lf 7315267629) (lf 114363102478534) (lf 66528306159669) (lf 95668115193886))) (node (node (node (lf 927837191354318991) (lf 136353267253326) (lf 927837191354318991) (lf 927837191354318991)) (lf 16443154581) (lf 1777753) (lf 3309861)) (node (lf 10404369013426366930962) (lf 4094124061) (lf 6376087583) (lf 3408215)) (node (lf 127005875364007) (lf 15638012041) (lf 1630361895557480490) (lf 9663963152)) (node (lf 26941189316623) (lf 132505178595473) (lf 1693419988130267224) (lf 12482723875)))) (node (node (node (node (lf 4764917767) (lf 128654538260526) (lf 4764917767) (lf 4764917767)) (lf 132503030849709) (lf 133605361361107) (lf 2031856)) (node (node (lf 99516339658901) (lf 1966181) (lf 99516339658901) (lf 99516339658901)) (lf 3825655833) (lf 1117012018962530504) (lf 3326259)) (node (lf 8117414155484147122316) (lf 630857) (lf 827491) (lf 3424615)) (node (lf 15637749897) (lf 1679437) (lf 1067481769849749676) (lf 10201096216))) (node (node (node (lf 909820593553129612) (lf 12482797626) (lf 909820593553129612) (lf 909820593553129612)) (lf 63225610002451) (lf 14564368595) (lf 3178765)) (node (lf 84023517546404981246148614) (lf 136901614182553) (lf 990912328639266970) (lf 3408193)) (node (lf 10604478608) (lf 56630151012359) (lf 128108608413863) (lf 3391859)) (node (lf 12550791339) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 10469531676))) (node (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 4094107701) (lf 12617996333166656897046) (lf 3490077)) (node (lf 14563877015) (lf 846779546229620890) (lf 121510733389981) (lf 3293515)) (node (lf 1368103) (lf 5973352521) (lf 136904835915945) (lf 3416479)) (node (lf 12684992683) (lf 113813011087502) (lf 8121131061) (lf 113260301500446))) (node (node (node (lf 14026940559) (lf 126458199326806) (lf 14026940559) (lf 14026940559)) (lf 31339772698647) (lf 5973401625) (lf 3309863)) (node (lf 12550643867) (lf 499757) (lf 6241853521) (lf 3211609)) (node (lf 126456052433063) (lf 58829979623499) (lf 129758144512202) (lf 9664225296)) (node (lf 1360112928808026126) (lf 1080978823360118928) (lf 16712114393) (lf 14630469667)))) (node (node (node (node (lf 109961364504713) (lf 102266795671606) (lf 109961364504713) (lf 109961364504713)) (lf 132503030833297) (lf 133055538430163) (lf 3227907)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 3825639449) (lf 1117012018828214424) (lf 3473719)) (node (lf 1288081172555055118) (lf 1745097) (lf 1876195) (lf 3309929)) (node (lf 58827026571307) (lf 7315529805) (lf 132507057660081) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 92487031319405306755432466) (lf 14832836821) (lf 3178773)) (node (lf 118209782210711) (lf 33539064487979) (lf 6241869901) (lf 3522881)) (node (lf 352291) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3277173)) (node (lf 1053944579064430763) (lf 44535523106831) (lf 133605898215603) (lf 10469810204))) (node (node (node (lf 13892722831) (lf 117661569302606) (lf 13892722831) (lf 13892722831)) (lf 7852236853) (lf 119311441748119) (lf 3440927)) (node (lf 32437673631771) (lf 102816283967642) (lf 121510666272924) (lf 3490127)) (node (lf 56628540203047) (lf 5973286921) (lf 1925227) (lf 3408255)) (node (lf 15906250925) (lf 5436465169) (lf 134706483601589) (lf 15369224222))) (node (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 1396146674501730326) (lf 8120901705) (lf 3326251)) (node (lf 14698143899) (lf 103916332548268) (lf 193520355475536) (lf 3490139)) (node (lf 7046766631) (lf 12175328519691929477186) (lf 1062978719843958954) (lf 9664503824)) (node (lf 96768768688294) (lf 50033618231379) (lf 16711884985) (lf 1966115)))) (node (node (node (node (lf 1400973) (lf 119858981978166) (lf 1400973) (lf 1400973)) (lf 1080961229026295952) (lf 6241820755) (lf 3326211)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 8120639513) (lf 12765570287955625000986) (lf 3359035)) (node (lf 10671546511) (lf 1876181) (lf 1892455) (lf 3441003)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 16174948529) (lf 16107372568))) (node (node (node (lf 17043571204103) (lf 16107651130) (lf 17043571204103) (lf 17043571204103)) (lf 133603213631667) (lf 16443416725) (lf 3375385)) (node (lf 117659959279767) (lf 1414163272303001642) (lf 6241869901) (lf 3260741)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 66527500755017) (lf 3408249)) (node (lf 3020251149) (lf 12322848423588720590862) (lf 133605831098546) (lf 16107405340))) (node (node (node (lf 11745353871) (lf 126457662455886) (lf 11745353871) (lf 11745353871)) (lf 16443154611) (lf 118761685926038) (lf 3178789)) (node (lf 50029859659795) (lf 4094124061) (lf 778319) (lf 3277139)) (node (lf 88859811120682653817520134) (lf 13490512009) (lf 58830516477995) (lf 3539327)) (node (lf 8707709976289488486540) (lf 132505178595533) (lf 66528306077785) (lf 133051511095326))) (node (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 10478164998020038606868) (lf 21475328056) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 7046897705) (lf 129207314784459) (lf 7315742765) (lf 133050571571216)) (node (lf 1450033) (lf 50033618214931) (lf 7852499005) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc82457c41108b9 0xd641e548b186c2 0x1d5432948b3879e 0x1e6a45bc6ad116b) (w 0x1d5435648b988f6 0x22f645b83009177 0x22fe455847b0f3d 0x136c460c0e10229)) (q (w 0x22143f088431187 0x231e1f083ca918b 0x228235bc6290d6d 0x189c35a48b99172) (w 0x1d02464c65b0606 0x233635888cb8e86 0x141429948cf8bd2 0x234e243832091a3))) (q (q (w 0x1c0246ac7550cf1 0x13e446bc7410e86 0x22d437e48d98bd6 0x23763ae860a91b7) (w 0x238632d88df8c4e 0x1d4c30548e38232 0x239e39e88e58c56 0x1d4a474c7550df9)) (q (w 0x23ae30586fd0eaa 0x1d5434f48ed89f2 0x1b0437d866691df 0x23ce18988f1827e) (w 0x1c4247ac8e70bd5 0x23e629488f78c4a 0x19e247dc1830505 0xe1425346799176)))) (q (q (q (w 0x23fe144828291fb 0x129a480c1870aa9 0xe7c45849038822 0xc82483c3cd120b) (w 0xc821f0c3e107ca 0x22cc1a243e586fa 0x18a432e4909879e 0x18d638286349217)) (q (w 0x7a2486c1b103f9 0x8fc168490f82ae 0x220425d87be9223 0x19f439586589227) (w 0x245e16f87be922b 0x2466294814f050d 0x246e26d84dd10d1 0xf3a48ec0e1022d))) (q (q (w 0x6341404907920e 0x1f4a48fc1650a72 0x7aa490c4db09c2 0x1f1c3e589238336) (w 0x1dcc19f8778924b 0x21a419f887c924f 0x1a263a386889253 0x8d609f82350cbe)) (q (w 0x9ca495c0b70241 0x14bc2a9492d8522 0xb8417e492f86ba 0x24ce13185da9263) (w 0x24d61ac836108c5 0xd641a183df0641 0x7e40138574926f 0x24e60d3820f0b0a))))) (q (q (q (q (w 0x46249dc915022d 0x964120493d8136 0x250647786ac927f 0x250e17082ff057e) (w 0x2516312867d03d9 0x14d24a3c1190cb2 0x22dc08c494982ce 0x1d3c37f494b8602)) (q (w 0x253e27b894d8e9a 0x25463fe80651035 0x1d2a4a9c05f0ff9 0x1c1438149558c56) (w 0x13dc4acc6b512af 0x257639586d492b7 0x19fc36bc7050dad 0x188e31186948cff))) (q (q (w 0x13da329c9550ca5 0x1d3c357469591b6 0x2586180895f8e9a 0x1bc24b1c4e30fa5) (w 0x259e37e89658eaa 0x1a824b4c6270d4d 0x25b632a896b8e9e 0x20d24b4c9690ded)) (q (w 0x1d2a4b7c0ef01e2 0x1ca4332497192ca 0x25ce045813f0c72 0x182a4bac33f078d) (w 0x120c46949778eb2 0x25e6312867c91a7 0x17a2359c9450d65 0x137440249458a22)))) (q (q (q (w 0x1f3c275885692f7 0x13b427487d092fb 0x1d54348497d92fa 0x260646685ea92ff) (w 0x9dc4c1c97f0d59 0x261e11182c0930b 0x9dc4c4c6270d31 0x1d0c374498b8cb6)) (q (w 0x1b924c7c657131b 0x188c32b49918eaa 0x196c4c482789327 0x265647286ac9313) (w 0x1cac3ad49978602 0x7b433ec60b0cfa 0x1a0631486809333 0x21da4cdc1a503f1))) (q (q (w 0xa1a4cec81d0522 0x11b4416499f82ce 0x264437e49a1903a 0x269627b84511347) (w 0x196a4d3c74f0e99 0x1a7c160465b8c4e 0xc0434fc6ad0c56 0x1a743a486609353)) (q (w 0xaac141469d827e 0x189c38184f69357 0x26b603281f88c4f 0x199411b861b0d15) (w 0x26be436814c8c37 0x19a24d8c6bb0625 0x23c2310c13f0c42 0x7f2334c31304a2)))))) (q (q (q (q (q (w 0x14742dd48f18046 0xf3a4dac5171367 0xb424dbc4b108b6 0x26ee16989b98052) (w 0xb5a4dec8eb09ed 0x235437e49bf804a 0x270e4ac83009383 0x7da4e2c4dd1065)) (q (w 0x17c09049c78362 0x4824e5c0f51393 0x88c16949cd80ca 0x27462828570939f) (w 0x1b4a359c6b30601 0x274e37e86d38eaa 0x1b9c4eac74f0de5 0x27664ae865893af))) (q (q (w 0xf1a4edc0630799 0x1f424eec3cd004e 0x139c434496392c6 0x129a4b1c96309d6) (w 0x59c29c49df870e 0x278e0b381fc93c3 0xf2c1a289e5805a 0x265a4f3c063079a)) (q (w 0x232408c49e985e2 0x225c34e82a09193 0x137427087d08543 0x27ae27e87da8d3b) (w 0x13843eb49ed8fbe 0x145c28e85b893df 0x27ce0d781f893e3 0x16242d049f580c6)))) (q (q (q (w 0x1c143ae458987be 0xac2ba850a8ebb 0x2014236881493ef 0x73c0ed857493f3) (w 0x146c1d3859093f7 0xc5c18d83f293fb 0x28062e185ea93ff 0xb0a38dc7550e35)) (q (w 0xc0a501c2e70336 0x1d0c3984a05840a 0x281e3aa872c8e63 0xbfa39ac6290e69) (w 0x1a4a504c60712be 0x1cb2505c72f0e9e 0xf441e6472d92aa 0x283628d858e92ab))) (q (q (w 0x283e12c826105a5 0xbfa39fc9a70e7d 0x1a7c17f4a118d5a 0x284e3a386108d3f) (w 0x285609f80010cbe 0x14f42f44a17832e 0x286e2e285ea9433 0x1f8250ec47b0bd5)) (q (w 0x1d3c3974a1f8b86 0x28860cd81ee8e5f 0x19e60f586790601 0x184630986110001) (w 0x2842309c5c30b59 0x9dc315c6910c56 0x1a843a7867a9447 0x289608684d88cf7))))) (q (q (q (q (w 0x1e8a513c43109b1 0xb0a514c28f0522 0x28b617f8a2b9282 0x28be421819b1029) (w 0x2192518c2910ff9 0x137c40d4a3389be 0x28de26f8866946b 0x216251cc0f90955)) (q (w 0x9da51dc4db09be 0xf8c1904a3d82ae 0x29060ab81ee947f 0x1822314c6290d51) (w 0x181a354c56f0af6 0xb9c3034a438b86 0xe142b74a458996 0x287614a8a1c948f))) (q (q (w 0x1422524c1570a51 0x23bc3a545098a2e 0x1a5a526c2c11497 0xac2bc46258c4a) (w 0x29343034a4f8052 0x294e2bd857094a3 0x15e252ac385079d 0x29660128a57804e)) (q (w 0x215a52dc10d05a5 0x246c1c28a5d89ba 0x13843e74a5f89be 0x24841c28a6189be) (w 0x299616f869e94c7 0x1f22533c1230f69 0x3dc2584a6989c2 0x297626f8a5c94d7)))) (q (q (q (w 0x29b617f898304e9 0x1f6a537c4e10f8d 0x1cac3904a7189c2 0x73c0ea81f88e43) (w 0x29d60c081f894e7 0xb02312c6250e21 0x1d3c38e4711845a 0x1e4c09387728e3b)) (q (w 0xafa53bc29f040a 0x18451a4a798c52 0x29f626f883094f7 0x20d253fc0f905ad) (w 0x136c43e4a8189b6 0x2a1626f885e9507 0x1b72543c291146d 0x2a2635d86dd8e8e))) (q (q (w 0x12c2365c7470d95 0x8143be4a8b870a 0x118a547c811151b 0x10442584a918672) (w 0x2a563a1870e9527 0xf3a47dc8fb02d5 0x8c1e54a97867e 0x2a6e21b83209533)) (q (w 0x2a761d2893508be 0x16ba54fc0650795 0x9e427e869b0e6a 0x2a8619c83c68e6b) (w 0x12aa551c35b08bd 0x51c1104aa58742 0xc8421b84aa954f 0x2aae11182869553))))))) (q (q (q (q (q (q (w 0x872556c4710bd5 0x7f210ec21f0282 0x1941e7421f8366 0x2ac60c1816a955f) (w 0x1aea559c8fb050d 0x284e18980011426 0x2ad6112822b1429 0xa1a55bc4fb0b75)) (q (w 0x8fc16b4ab9847e 0x201427188069577 0x141e28b8506957b 0x200a55fc4df10c1) (w 0xd6c1a04ac189be 0x2b164e184f49587 0x135626a831b09ad 0x16e226bc41108bd))) (q (q (w 0x103c2558ac7887a 0x26a616f89a89593 0x1192565c385078d 0x260c1814aa39546) (w 0x10c3b54acd84ea 0x4fa568c7fd159f 0xeac039461b8c36 0x72c47943ab874a)) (q (w 0xa6414e842d073a 0x3fc08086070c12 0x1ab4325874b05fe 0x192e55284b08397) (w 0x1422552c23f0b7d 0x1d3c32a4ad38a62 0xb044b6811695ab 0x170c47a4ad785c2)))) (q (q (q (w 0x23ae47584f495b3 0x127456dc9d50ead 0x136c25c8add8c16 0x2b861b58a1295bf) (w 0x2b8e17880d90395 0x2b961b183590a71 0x129a573c5050b71 0x2bae2558ae98056)) (q (w 0x264e13a89930231 0xbfa576c2f105fd 0xea42c74aef9302 0x2bc607c82d28b1f) (w 0x13e2579c35f0031 0x1bca57ac4511346 0x128446086f395aa 0xfdc5094ad581c2))) (q (q (w 0x36425043f787fe 0x99416843ff86e2 0x236c27c4af784be 0x2be602283d7022e) (w 0x119257dc0d70229 0x12e42504afd867e 0x29d653a81fc95ff 0x13d254cc02b1531)) (q (w 0x1b424b3c49f12ce 0x41ba861f0d56 0x2c0e02d83cc9603 0xeea582c23f0b75) (w 0x452583c4f913a6 0x11447148e191c2 0x2c2e25d88ea9613 0x14d2586c1b51575))))) (q (q (q (q (w 0x13e2587c1650a96 0x11ec27a4b1187aa 0x2c5625c88ea9627 0x238258bc4b311d5) (w 0x43c3d44b1981c2 0x180c30284c105b2 0x182c3ae86ea9637 0x2c76195875d88a2)) (q (w 0x1d343a786ff09e9 0x2c8625c8603163f 0x23aa591c7570c15 0x2c643ff4b258996) (w 0x17045904b278f8e 0x1d343a787569643 0x180c594c60b0eaf 0x2cb62e084b91657))) (q (q (w 0x13d2361c6c30625 0x2cbe3aa86fd0972 0x1542590c9f91641 0x17e430685910282) (w 0x12042de845f04f6 0x2042598c31b0ba6 0xb5c54c8b338b26 0x2c9a59ac1b5047e)) (q (w 0x2cd4593c7c709ce 0x10e422f8093016e 0x128c46f86f6966b 0x101c4b384b71602) (w 0x430f86ab0dc6 0x1e245938099012a 0x1f8c400845f0906 0x136c220841b0aae)))) (q (q (q (w 0x237e3ff87c701c2 0x237e46f8093164d 0x237c0308b330795 0x2d43c448df8762) (w 0x119c23d845f164f 0x2cd42de823f11be 0x168c4058b31102a 0x17e4306855091bf)) (q (w 0x2cc6120893f0286 0x15442fc80cd0561 0x8f430685910282 0x12042de845f1662) (w 0x2cb2066c31b0ba6 0x1a42596c57b09b6 0x9d427a88e991d2 0x48259ac09b1663))) (q (q (w 0x2ce607a8b3780c2 0xbfc59dc95f0c11 0x1f1c59c87ff05c2 0x88c2bd84b9166a) (w 0xf3a59ac29509b6 0x2cd422c80b900c2 0x1ff423384830f12 0x182a59acb2d0b7a)) (q (w 0x2cf63958b398eb6 0x12e43fe8a311661 0x117c049822309b6 0x1bf41e884f69663) (w 0xf43aa8b3f8796 0x28c413a89930d22 0x1f1c25c86918ffa 0x2cc423d87890166)))))) (q (q (q (q (q (w 0x136c59a845f0126 0x205459685bd0446 0x201c46f880b019a 0x1be03783f2819b) (w 0x1ba46fc2e10ffd 0xf1c1e7831b0b26 0x2c52037c0cd068a 0x117423380cd89ca)) (q (w 0x1d5437e84f6965b 0x18344084b318ea6 0x1bae38286ea966b 0x3323aec0ab0eb9) (w 0xd0c5968b3513f2 0x1be403806f1006 0x182c16286290ebd 0xb045258608819b))) (q (q (w 0x88c07d87ff05ce 0x16f407887a901a6 0x12c425384b3087a 0xd0a037c57b00de) (w 0x2c8a525c45d0712 0x2ca458d4b2d8e9e 0x201c55e80210056 0x10f421f85c10af6)) (q (w 0x292c1c585690b72 0x1bc2b485b90872 0x1c1c35b8aec80df 0x1a6e35c869a9637) (w 0x2d0630582750ebe 0x18125a1c09f052a 0xb023abc60b0eae 0x9e43fe4b4585ce)))) (q (q (q (w 0x152c29a814f02ca 0x1a4c4088585029a 0x12e4301874d0e9e 0x117c049857b1016) (w 0x88c21c85d70b82 0x1bc28285b90b7e 0x1d3455e8b208e9b 0x16e42e9857b100e)) (q (w 0x2b223a6c06f0a0a 0x16e421e874d15d2 0x1172037c06f0a0a 0xd141e3474d8686) (w 0xc842c18810957b 0x1be405806f15d3 0x5aa590c16b0501 0x18225a3c2810286))) (q (q (w 0x2cbc372494f929e 0x2af4401832b0896 0x201430689f90b26 0x20442c18321081a) (w 0x203403783f51016 0x27e427a46e589b6 0x1bc43aa86fd0c1a 0x103440884b9093a)) (q (w 0x1b941b483a30642 0x1bc1fa880b09b6 0x2cbe05581148dcb 0x1b94403840f15d1) (w 0x1aea372c06f1016 0x1aee18987090e8e 0x2ba6380898d089d 0x153c5a4c1650a69))))) (q (q (q (q (w 0x175411d85ba9697 0x2d3e1a08532969b 0x240629989010a75 0xb0c350cb2d0d41) (w 0x2d4613282d2965b 0x15e45a9c0250795 0x2d5e2828b558712 0x8ec1a081690a75)) (q (w 0x14145a7854b029a 0x2d642c98b5696b3 0xc8420684330b76 0x202c40885850b06) (w 0x1be372850500de 0x2c52372c2e1057d 0x3841624b5989b6 0x11861918460858b))) (q (q (w 0x15425adc46711d5 0x8ec2de4b5d830e 0x3842504b5f8baa 0x1b06360831296c3) (w 0x182a5b1c37f094d 0x97c2ed4b6589ce 0xbfa5b3c5b90b7e 0x28c417f4b69853e)) (q (w 0x14a40bb854496d7 0x2d4c2ba41778a46 0xdec5b6c3df16a7 0x2044405832100de) (w 0x2dc65ad874c96df 0x2dc44fc84db11d5 0x2cd426d84b916de 0xef44e984f696df)))) (q (q (q (w 0x192a5b8c3d7008a 0xdfc03785750052 0x2dbc403880b0642 0x2a26544831296df) (w 0x9d43fe4b738812 0x1bde38286f696eb 0x1ffa5bbc0fb0961 0x34c5bcc2cd019a)) (q (w 0x88c2ba84b10326 0x2cf659e86d496f7 0x9d2378c8bb0de1 0x6d43ff48bb8156) (w 0x1c1c35c865d1182 0xb0232ec4b909ee 0x2c6c27a46a18d42 0x2cd44fc8b149183))) (q (q (w 0x2df6016856e9637 0x1c0427a4b7f8ae2 0x1a443e34b818972 0x1a4604980b3016a) (w 0x1c0c38286a70dc9 0x1a443c4847b09e2 0x943ff83cb07a2 0x292c2ba8193036a)) (q (w 0x2054037874d08be 0x1a462de8223166a 0x12e434884671629 0xf4432e46919636) (w 0x1f1c2ba80250796 0x11ec3c480b30712 0xa7c593465d8126 0x1d0c5c046e59462)))))))) (q (q (q (q (q (q (q (w 0x197437285eb0e82 0x170421c874d08be 0x20545b7806f0d22 0xbfa32ecb1b166a) (w 0x2dca348c5ed119a 0xeec040853f07a6 0x1b54228844b0a46 0x1d0c39586e90e1e)) (q (w 0x182c19587590eb6 0x20045bd83690dab 0x201c20d85a31012 0x1c0e1c28b7a8dd3) (w 0x13ec4fc86e91006 0x2dbc03785b90b7a 0x201c4068b35102a 0x1b52374c8050cba))) (q (q (w 0x106c2d188091002 0xda459a881516de 0x2de236ac65d101a 0x16fc2b882230326) (w 0x200c4fc86d509f6 0x129c25588fd01a6 0x2dbc03786e9087a 0x201432e8807166a)) (q (w 0x1ba647e874c8dab 0x1ab407988df05fd 0x1d4c26587550f52 0x1e2414f860b11d6) (w 0x119c21b88d30956 0x1c0c18d880b0e9a 0x2cd440a806f0b7a 0x2dbc32e88070daa)))) (q (q (q (w 0x10e421e86e88e07 0x197440386d50e06 0xe14535465d96de 0x2b0453784db100e) (w 0x2cc45b2465d8cba 0x12cc4de46d58972 0x182c56d849e8dd3 0x27442828b7c8e07)) (q (w 0x1976037865d0e1f 0x1172395c53d0bcd 0xa7c5774741867e 0x1d4e02281168e87) (w 0x17623aac323077d 0x146449745d98a3a 0x1d6e28e89328eb3 0x15422edc51d0bb5))) (q (q (w 0x14642aa45518a32 0x164628d85908aab 0x16322c5c51b0b15 0x14642a9458d8a36) (w 0x67e09b819e8aa7 0xcda2a1c5110a85 0xc1c1bb4337860a 0xdd6183837486ef)) (q (w 0x6821b9c30706e5 0x14442a241a1826e 0x174628a85d08a8b 0x8ca11bc139046d) (w 0x144c2c042338272 0x102618484088b03 0x101a202c3090809 0x4dc0ce44078612))))) (q (q (q (q (w 0x57e09a815e833b 0xcd20aec13502b9 0xc141994335860a 0x140609d85008667) (w 0x140a27fc13b09fd 0x138449e45038276 0x24be53d8a68919b 0x2bfa10fc05f043d)) (q (w 0x138448e493389b6 0x8d609c8234927b 0x2c02150c7fb0541 0x4dc50b4a4b860e) (w 0x29a626e8af4942f 0x2c1a535c30715c1 0x13b457c4a7b89be 0xfde18483f695b7))) (q (q (w 0x259a4d2c4dd1349 0x138436a496789b6 0x187630e80008dab 0x230fc61f0001) (w 0x185c00046158c2a 0x630c80008c2f 0x4fa30cc65f027d 0x198c09f465f8cc2)) (q (w 0x198e332813e8cc3 0xc4a09fc667027d 0x1afc18946658d7a 0x182e3af860a8627) (w 0x1902326c74f0c99 0x1c1432746418e0a 0x190e35c86428c9f 0x1c22328c6b90ca1)))) (q (q (q (w 0x1d1c36246678e8e 0x18c63a386308d73 0x19c2335c7470cd5 0x1d2430a46718e8e) (w 0x197e3a4865e8c2b 0x185a332c7490cc9 0x1cec33046178e76 0x1af639486da8cc3)) (q (w 0x198a000c7290001 0x1ca418946638e52 0x18b637d862c8627 0x1b3a323c6fb0c8d) (w 0x1bec37046bf8df6 0x187637d861c8d8b 0x1922360c6fb0d81 0x1aac33b46498d56))) (q (q (w 0x1a3e355868e8cef 0x140230fc6ab0c3d 0xc2c27f45018616 0x140e185850289ff) (w 0x13fa280c50f0a01 0x143c28144ff8a1e 0x142e28b850a8a07 0x2cba355c1870eb1)) (q (w 0x139c56a46cf89d6 0x1b8601489f68db7 0xf0237dc4eb0eb9 0x257425184530226) (w 0x25dc59c89d5131a 0x36c5a247059646 0x1ca613d893e8e13 0x2b7239dc2df05fd)))))) (q (q (q (q (q (w 0xd3c479474786e2 0x14fc2a088f28e93 0x1d6630e868c8e9f 0x2af23aec14f0509) (w 0x10c4563475f86f2 0x16ec21985be93ef 0xf044ec8116958f 0x2a4051861e95ab)) (q (w 0xbbc3104add8232 0x18244b884a095c3 0x25c617384c101b6 0xef257ac9950605) (w 0x187c3714af9967a 0x2c061fa85bc95ff 0x23fa55bc223156d 0x3cc3ff48ff8446))) (q (q (w 0x2bb417f87a905c2 0x2c6e07687c6960f 0x2c9e06983f50955 0xcbc1df4b2f889e) (w 0x100c5354b318082 0x2cf6272849f0942 0xbfa5a2c8e10f8d 0x25741e04b65932a)) (q (w 0x2dce2d2860696df 0x130417889610c0d 0x4543e349618b86 0x2dee16c899696f3) (w 0x2df62bc81d30b21 0x24c2314b818ade 0x2e1604f844e9707 0x1c9a5c3c6c10e2d)))) (q (q (q (w 0x7245c4c5810d82 0x197c38a85429717 0x2e3e1c284ac971b 0x2d125c8c02b0955) (w 0x28c414180930162 0x23943568b070512 0x88c2d54b0781a6 0x187c3648334968b)) (q (w 0x2e5606984ac9727 0xfd422f4b9786d2 0x2e6e17089969733 0x5324e7c0d3139d) (w 0x2a242034b9d9016 0xcde0058336973f 0x150a5d0c14f0a69 0x23d42f38ba382fe))) (q (q (w 0x2e9e059845e974b 0x12725d4c4fb0b5d 0x14141fa856f06d2 0x1b1c19b4bab8cba) (w 0x13bc33283bd0776 0x269c301433788ee 0x2ebe2e18b2a975b 0x16025d8c41708b9)) (q (w 0x2ece30186070392 0x238408b80071679 0x49c3d487c701b2 0x13dc1eb87690252) (w 0x16023b4c7e31012 0x152429945818e4a 0x1da43c44725867a 0x196c23b847308f6))))) (q (q (q (q (w 0x205446e89570dee 0x101a3b4c4b911d6 0xc4c3e380df0dbe 0x27541e98ba70942) (w 0x1d1c59189bd07ea 0x2cf6400880906e2 0x101a5dac5050e49 0x2b7c4998bb7810a)) (q (w 0x1c2c28185230766 0xf4c18986c10dbe 0x255c30185df09ee 0x237454a89d5134e) (w 0x4fa5dcc9771646 0x2ed40374bbb85de 0x24cc5db849c977b 0x2ef45dc880c976f))) (q (q (w 0x204c40088090af6 0x11ec3c48b3d101e 0x119c23b846d08e6 0x16840ff83029773) (w 0xecc291853d0bca 0x13dc40683d1177b 0x2a544ea89571756 0x2c8c46e8adf0d6e)) (q (w 0x19741fa860b12ee 0xe3c360870b0a06 0x202c32e840d0642 0x203c40988011012) (w 0x11cc23d8789167a 0x2ee4233847708da 0x1b7c5de8bb69757 0x13dc1e883d30626)))) (q (q (q (w 0x1adc54a89d512ae 0x182c4bb8b2311ba 0x2ed45bf880d09f6 0x2cf44078bb91756) (w 0x119c40988011012 0x1e24239846d08ee 0x20544fc881108f6 0x2d9a3b4c8eb0ed2)) (q (w 0x14142b74b3d8a0a 0x1da625c87689757 0x201a5dbc0b508c5 0x112c1fa84b315d6) (w 0x2ee61958977131a 0x2ef61ca83930775 0x2efe1df80070c3d 0x27e440287691771))) (q (q (w 0x114404084089773 0x2efc3714bc18896 0x112c22880810812 0x1bc2a488d0977f) (w 0x2f0c2b0880e9787 0x14045e083230766 0x1b044d8870b0dba 0x2034400880907aa)) (q (w 0x2f0e27c88130af6 0x13e409f83d50d81 0x181414e829905de 0x130c5e185c315b2) (w 0x2004404857b098e 0x20143b488150fc6 0x25dc4c68bb913f2 0x255c59189a70e3a))))))) (q (q (q (q (q (q (w 0xc945df4bc391ba 0x238c58d4bbf87aa 0x11261fa84490956 0x2c6e4bb88cb1749) (w 0x152c0dc823b1739 0x28c42d0813f0506 0xbfc0ff81790512 0x2c6c2e785ff0602)) (q (w 0xedc224844f0126 0x12cc3f1880907a2 0x25dc4c6860b0d6e 0x13e426587a9101a) (w 0x26c438a86dd1782 0x255c40486650d82 0x1b5c5df88071026 0x1f8c4bb898d11ba))) (q (q (w 0xe5427c44499002 0x112646e89570892 0x28c633287151635 0x112426385c31622) (w 0x1da440a88011012 0x255c5dc89f9100a 0x11262618bc311ba 0x2c6e2f38ba30bd5)) (q (w 0x2c6a5cec26d0465 0x20425d1c6650e2a 0x21c20244498892 0x15ba5d2c5ab0b52) (w 0x12b25dcc58306fe 0x71c1804bbf81e2 0xa6409f82ef0c0a 0xeea5e1c7e31012)))) (q (q (q (w 0x1b045e14bc586ee 0x170c2f385410a7e 0x1adc400880915b2 0x269c4bb88cb0c16) (w 0x2f0e26184c71646 0x12cc5e3c41115d5 0xf545e18a309793 0x130c26388011012)) (q (w 0x2f2440984f90b86 0x11243b48807102a 0x2efa518c8dd12ae 0x2004404833706d2) (w 0xcde25984730882 0x203c5dfc38b177d 0x201c259833709fa 0x2e9426587a9098e))) (q (q (w 0x25dc46e87310dae 0x131c2e189b10dba 0x11dc22088011012 0x2cc5bc433788e6) (w 0xcdc5184b798126 0xcde3b48449102a 0x1582518c32308c5 0x204a5e1c39b0726)) (q (w 0x12cc2248bc7066e 0x1c6219bc769100e 0xcdc47544498c42 0x2a4c07884d89793) (w 0x2c7e58f86069797 0x2f3617f895909e9 0x1ffc173822d14a1 0x34c07880fb0f52))))) (q (q (q (q (w 0x2d41c587fd0962 0x11ec3c4846708be 0x1cb45d24a518b86 0x1c9c36e84ff1766) (w 0x1cb636089b10e16 0x13ec2d486270e65 0xe3c1e983210e4a 0x29441fa840b0e5a)) (q (w 0x2004404880b0aae 0x201c239846d08ee 0x1ea2313c51f0b86 0xc8430884cd01aa) (w 0xf04255864b0096 0x2de419187c701a6 0x202c22f845d174e 0x1e2423387e31002))) (q (q (w 0xb4c46f472d88f6 0xfd42d68223160e 0x170c23d87890e5a 0x25dc398860b1216) (w 0x156416c88dd0dae 0x15f44d886dd174a 0x1cc44d386030c0e 0x142c39289771646)) (q (w 0x20044048627101e 0x11cc2368477100e 0x2eca313c8130b86 0x13da393c6c10e4e) (w 0x20242ab872707a6 0x170c23984771002 0x15f45448ba48e4f 0x180c393880f09fa)))) (q (q (q (w 0x237439889a712ae 0x189c40689771646 0x200440488130b86 0x189e239846d08ee) (w 0xe2c18a83171795 0x1cb2393c4110cba 0x24c27b8119076a 0x119c5d387c708be)) (q (w 0x15f44d8847b0f12 0x11dc40088090c06 0x269c305890b08e6 0x23744ab86d71646) (w 0x1cb6233845d067a 0x178c2de82231681 0x27dc5b347338b82 0x203c399872d0a0e))) (q (q (w 0x24c05a87fd0e4e 0x189c2088bc708be 0x27e423383371016 0x11ec3c48769100e) (w 0x2a4a19bc8151792 0xcdc408462781e2 0x1c9e1c584ac866f 0x540c8472d81f6)) (q (w 0x14ec1ae85348e67 0x1f8e57484f48ed3 0x20262ed875b168d 0x13d246fc2650bb5) (w 0x96c1214a518996 0x452544c2d705aa 0xb416a4ae98d2a 0x233e46782fe960f)))))) (q (q (q (q (q (w 0xb525bcc6ad0605 0x2f1e0da8bb381de 0x112a5e4cb290c0d 0xfd42254bcb8656) (w 0x2f462f18606979f 0x2ec2571c4c115c5 0x2e625e9c317067a 0x10545754bd58126)) (q (w 0x2f6611f828097af 0xc825edc4c70d85 0x67a5eec4cf099a 0x15825efc6610ce6) (w 0xb9c4a74be18bf6 0x5a429a494f8996 0xa1412c824497c7 0x12142314be5850e))) (q (q (w 0xf43aa4be7867a 0x24123aac12108c6 0x28c2294905885e 0x160c2b74be98802) (w 0x1214240832097d7 0x1234245832097db 0x10dc1d288b08917 0x22c620a84a6891b)) (q (w 0xa125f7c2e105fd 0xc025f8c4630a5e 0x2f845d24bf385c2 0x5de0bb832b0766) (w 0x16a25f0c0b50259 0x2e9a5fac9770e62 0x9942ec4ba787ea 0x2fe61b484a297ef)))) (q (q (q (w 0x2f2a5fdc2e11589 0xe941904bcb87fa 0x2e562598b9497fb 0x16f25ffc23f05a5) (w 0xb52600c5d5047a 0xbac17f4c0381f2 0xcde59a8336980b 0x16e2603c6bb0a05)) (q (w 0x8fc5904c098826 0x140c33386189817 0x303e0c58550981b 0x2af2608c33f0a65) (w 0x23f2609c3c706b6 0xde44584c15885e 0x1b2418783349163 0x3c03e861f1496))) (q (q (w 0x113c225849d093e 0x292e0b988f2861f 0x1a16105865f0d09 0x15ca60bc3d11379) (w 0x12741b483cf004a 0x15ba60cc45d07ea 0x1bf44b28c190786 0xf4419b880309ee)) (q (w 0x1bfc2bd8bac8787 0xf0e1e884f70786 0xdd64d886cb06e9 0x2eb621e843311f9) (w 0x22c25c2c46f1709 0x9c1e648b18636 0xcfc60dc9751833 0x307e5ee84ac983b))))) (q (q (q (q (w 0x30862e582270b55 0x113c225800f0669 0xc3e1fe830e9847 0xf0a4fcc9f911d5) (w 0x10dc60a43c38b86 0xcdc60e8802982b 0xdec5f54c25982e 0x119c1e18b5497d7)) (q (w 0x201c612850911d6 0x205440983371006 0x30543a043c3966a 0xf7c1f183210816) (w 0xe1440589751022 0x309619b88030786 0x14242b78b3316a9 0x200c1e18385184a))) (q (q (w 0xf0e59a89f9066e 0x2402599c38712e9 0x304460e859906c6 0x13d2612c80b067e) (w 0x30944fc4c2791ae 0x142c59a83371006 0xfd42324c258786 0x88c4dd87fe9853)) (q (w 0x181c2d582d905c2 0x1cc4472874b0b86 0x309440684fd12ee 0x2cd440a83c3101e) (w 0x55429243c39026 0x2ac08c480d8a82 0x2cd61248234901f 0xf2a612c4570bf1)))) (q (q (q (w 0xce432e4c2b86d2 0x1b0439c85d0985b 0x30be1d08a9a8e73 0x30c612b84250e71) (w 0x16e2619c3890795 0x30c43014c358ba6 0x30b422e4c318c12 0x231e1bd88c6985b)) (q (w 0xf4030891d0f8d 0xf1a48ec37d0796 0xf7c51f4c3786f6 0x24761ef891c947f) (w 0x202c0378b6d0641 0x2a82037cc2d081a 0x183440a4aa187c6 0x103432e4b6d9022))) (q (q (w 0x123a32ec80b0642 0x1682247c3150636 0x103451f4c2d8af6 0x202c61cc741183a) (w 0x30f619c89dc9877 0x1be037837b0cb9 0x1bc1f1c3e31879 0x1b941118b7480df)) (q (w 0x117c2df8093016a 0xb6411f8b6a8cbb 0xf2c01282d505ae 0x247454c837d0ffe) (w 0x10342088321100e 0x11ec1e887890cba 0x141c40584f509ee 0x242c35b89770c46))))))))) (q (q (q (q (q (q (q (q (w 0x1bc47286fd0c16 0xf8c19b88031876 0x27e2037c3371006 0x96c12043e38bba) (w 0x2d6c03783e28cbb 0x1be5b688110786 0x1bf44c88965061d 0x1a2c119430f89ea)) (q (w 0xf8e0c985668787 0x2e8a372c46d09f1 0x12b23c4c5e706a2 0x200c07887ff870e) (w 0x201c26587a9066e 0x1be03784b30972 0x240219bc42f082d 0xb0a3d4c53306ca))) (q (q (w 0x6040b4480385be 0x24761d383209017 0x112a4fcc3fd089d 0x170c5774b5b87fa) (w 0x12744eb845296d7 0x25a64b482c293af 0x2db6208833908b9 0x2dd6119868f0d85)) (q (w 0x264a473c8e70bd9 0x36c24f49938136 0x1eac585881e9747 0x1eaa61dc0e901ee) (w 0xf5c3b581250996 0x12b41c3881b11da 0x30ee4758c3b0966 0x30fe16c82d5102d)))) (q (q (q (w 0x30ec620cb59103d 0xe1c4db81209877 0x207c40e80f7136f 0x24bc51a84db09ba) (w 0x15d42ca81f89887 0x2fee25c8bfa988b 0xb5261dcc431875 0x1ec4b94c47835e)) (q (w 0x714061842704a2 0x40407f849f02f2 0x19444b282ff0602 0xb7c38386fd0d6e) (w 0x1e2c5d3849e80f7 0x26840e5847b12ca 0xd3c414860d105a 0x30ec233807b09ee))) (q (q (w 0x205c40f82df0976 0x3a407a80f70f56 0x20843f2881901a6 0x109c334407b9886) (w 0x3fc0bc81c50732 0x2fcc61f40c38202 0x183441441cb8602 0x72c0c981ea84a3)) (q (w 0x207a0e5c6b70d02 0x109e25984b9095a 0x2302328c2df132d 0x132c56246698996) (w 0xa7c41648c185e2 0x2b16128882c92e7 0x72c383842709ed 0x109e059878a8397))))) (q (q (q (q (w 0x9c497803d0395 0x206c1eb82050046 0x72e029876b00c2 0x254a497c1b105ad) (w 0xb7c18041cb8396 0x12e44ad8bf292a7 0x268423d842692b7 0x14142bc4427905a)) (q (w 0x30fe4ca8930974f 0x2fca621c2e70c11 0x6d416b4b3b9676 0x312e12884269893) (w 0x30ea626c1250f55 0x1ec0e58121084e 0x11ec475407b84a2 0x15c1f383ca8397))) (q (q (w 0x313e04182349877 0x2f32628c0630795 0x187a5e6c47b053e 0xa646024c5381ba) (w 0xbfc1298606980b 0x80c30c4c5585d6 0x28ac5f94c578402 0x37c30e4a2b85c2)) (q (w 0xb6c14b82fe98b3 0x804101813e98b7 0x317e16c830098bb 0xb54630c25b05ad) (w 0x3196411814c98c7 0x1daa633c5c30b51 0x7c44054c6987ae 0x202e25d896683e3)))) (q (q (q (w 0x31ae21c842f0b71 0x7e2636c1b105a9 0x14146354c6f8b2e 0x31c610781f898d7) (w 0x104a639c063079d 0x5b40fe4c75885e 0x168c5694c7794ea 0x31e60b1853495a7)) (q (w 0x125263dc0650799 0x5b2249c493062e 0x14145be4495830e 0x17542dd4b7d9756) (w 0xdb42b24c7d847a 0x31fe0b181f686db 0x1ff44a8805918d1 0x31a606d8a0292a3))) (q (q (w 0x320606c84e7022d 0x8c2568bdd025d 0xce449089ef00ae 0xf1634e8a61078a) (w 0x1a7419f8023079d 0x88c5264c8394c2 0x1f72526c5bd0c12 0xf2a642ca6107ce)) (q (w 0x32166428a6100ae 0x3212643c4b11241 0x32165308921070e 0x12a2644c14f03d9) (w 0xf1c1e7848d0046 0x27bc22e8c8b870e 0x32364908a610d3a 0x29bc3a886291405)))))) (q (q (q (q (q (w 0x167c50f81f9148a 0xfcc4fb87df0c1a 0x8c1d287cb0642 0x34c54c80fb0052) (w 0x27bc5ee87a5190e 0x141c5388c851242 0x298464683390a3e 0x248453089df0d3a)) (q (w 0x29165308921070e 0xf2a537c22d0b55 0xdf428f8937078a 0x291420583390642) (w 0x29844f789210d3a 0x24841c383c6878b 0x27bc1e28a3f14c2 0x2484522840b14c2))) (q (q (w 0x1a0464443c58d3a 0xf161e287dc948b 0xc84538c3a716a9 0x15bc34e89ef0672) (w 0xc82642ca6314c2 0x2b2c1d389fd1542 0x15bc2bc81d3190a 0x27bc208840b0a12)) (q (w 0x298c4908a610d3a 0x2b2c246845c990b 0xb9c5264c8791fa 0x15d43e585090af6) (w 0x2eb401480fb0af2 0x34c25983a50642 0x2f743d28a630962 0x23f434e8c870672)))) (q (q (q (w 0x2a644f7892114c2 0xf145318c850962 0xf1628f892114c2 0x29361908aa10fb9) (w 0x298e53083871241 0x25d425683a51499 0x298c4908c8313de 0x29841e287d90d3a)) (q (w 0x102c6458740949b 0xf143ec833f149a 0x2484530869d13de 0x1a761d28a98878b) (w 0x158a312c6250a51 0x1a040f5492183c6 0xf1627083c493df 0x26a2526c64b1551))) (q (q (w 0x3dc51d49a983fe 0xa3c5364a61878a 0x29b612d82f894c7 0xb845314aa983aa) (w 0xb641118a62975b 0x2b32531c2d505ae 0x26141814acd851e 0x12b42188bfc930b)) (q (w 0x320e1ac8bfd8962 0x902642c1ff17e5 0x321e2df85b904be 0x7f2644c0f70241) (w 0x24142314c8d8052 0x15fc3024905879a 0x25fc3568bee991f 0xb7c1478a229923))))) (q (q (q (q (w 0x117c1ad83429927 0x10442df4c9588ca 0x16e412f85be992f 0x6f450a4c998822) (w 0x326412085be9937 0x6bc5444c9d8822 0x2cc5668790993f 0x7fc01481210126)) (q (w 0x215c1e281fb03fa 0x8b402f84dd09be 0x327a650ca33078a 0xf14650883101f2) (w 0x32861348a3b09be 0x2a4c013802d03f9 0x137c42b8a3b1942 0x2a1c5004ca189ba))) (q (q (w 0x260c5f94a01946e 0x7e454381ff04ee 0x12c4325802d17da 0x137c42b885d08ae) (w 0x32840a78a3b09ba 0xf1402f81210126 0x14c4283498394c2 0x2fba651cc9d115e)) (q (w 0x2802652c60d150e 0x3292500ca3708f6 0x8b413c897f0d5a 0x28ec4c18ca31466) (w 0x24c650814f04d2 0x215c530805f0242 0x137c41883c509ba 0x1ec24c1c4df10c6)))) (q (q (q (w 0xea649c1251926 0xbc1d481d70216 0x6cc2ba81f9095a 0x20c464989830716) (w 0x24c650814f1476 0x17c09080b30f22 0xf1426e885714c2 0x6bc531403b89be)) (q (w 0x24c05987910076 0xf14530805f0242 0xee26e84df10ae 0x29844c1c05f1255) (w 0x215c1e2803b146a 0xa1201dc4dd09be 0x21b45fe4a6182ce 0x288e5148a229927))) (q (q (w 0x194090845b0961 0xd646498387155e 0x13741c38aaf153e 0xf1407b83c50076) (w 0x19401581209927 0x2202650c3c50076 0x88c4d44ca38b26 0x1ed407a883501a6)) (q (w 0x48401481f901d2 0x324c1e2803b00ca 0x83c44049a989b6 0xa0c09982a3029a) (w 0x31dc0fc80711352 0xcfc074802914ea 0x4846508aaf153e 0x21ec26e886900ca))))))) (q (q (q (q (q (q (w 0xf1401d84db1926 0xcfc0168c769353 0x220a54fc3cd0796 0x2b34111822d0b7e) (w 0x207c05987950126 0x6cc28381af106a 0x31dc0168aaf08b6 0xf1401d8065016e)) (q (w 0x136c64988691352 0x2612566c1ff09ba 0x32860a78985851e 0xcfc557802d03fa) (w 0x24c03281ff159a 0x2dc40f80b30f2a 0x324c26e88691352 0x2b361e2803b09b6))) (q (q (w 0x189627e862504f1 0x9042df8883045a 0x116c0b685070286 0x2abc1918929067e) (w 0x53c0d9802d10fe 0x27d40fd81f9106a 0x207c0498065159a 0x137443489a9016e)) (q (w 0xf1401d84db1926 0x14ec0c381688077 0xf9c3ba49a98a66 0x159a557c2051102) (w 0xea42c84acd89f6 0x19ee33d82be9927 0x28b2652c33f0a75 0x3e44e2819b05be)))) (q (q (q (w 0xf2a516c3c501a6 0xc82641c3cf1906 0xcfc4d44ca7867a 0x60c12282829953) (w 0x32ae5f2816b0286 0x1a944bc8aaf03d1 0x200c26d803b100e 0x201c069887f0336)) (q (w 0x15d2557c03b09b6 0x55c5578ca39946 0x110454c83cf1252 0x1ed4403802b0052) (w 0x3dc26d883501d2 0x32b61e280f50076 0xa14111828914c9 0x328c557814f050e))) (q (q (w 0xac01480d31532 0x3d441a80e90f6a 0x46c07b8cad103e 0x15d2532c4db078a) (w 0x54c50a4aaf8b26 0x13f42d44ca382b2 0x32be2bd8574995b 0x32c653281210789)) (q (w 0x16b2659c3a507e5 0x1a040f44cb58e5e 0x32e626d8774996f 0x201a65dc4db0f29) (w 0x8b41394cbd89b6 0x14646088888997f 0x136c40f4cc18a2e 0x32f601d8cbc9987))))) (q (q (q (q (w 0xcfc54b890515f9 0x10bc22a8906920b 0x331626d888088ab 0x331e185850f1429) (w 0x2a0c664c33f0a71 0x332e65e814f02ae 0x32e466582051309 0x166665e83e70b32)) (q (w 0xb6417082d51501 0xb454181571446 0x16641e683cb067e 0x24c0598cbb0c1a) (w 0x330c65e8cc51962 0x16661e28a651256 0x16641e28a65136d 0x261626f885c8b33))) (q (q (w 0x26de1b2835d08c5 0x166451d8c890789 0x299626f88629447 0xc84233833d115d) (w 0x16f42e0843d0bd6 0x28dc54382750446 0x2dc51a8093130a 0x166451d864b0956)) (q (w 0x2a061e28a230236 0x10f42de893f0bf1 0x22bc295833d0642 0x1a6c4658a8117da) (w 0x141c2b387230e3e 0x2dc4c28c9d09f6 0xad41b4864b0956 0x2afc01d8ac10336)))) (q (q (q (w 0x288c08d84b10716 0x1c7e2cc8a3b078a 0xafa391c4df0f21 0x9d4349896b122e) (w 0xcf45ee860d051e 0x2cc39180931476 0x8b401d8ac10336 0x288c05b8a351466)) (q (w 0x26145f6845d078a 0x55c312493f8b32 0x1174191893f150a 0x261401d8ac117da) (w 0x28d4519822d0126 0x16641e28a23016e 0x25fc39e8a008c4b 0x8b43128a8704ea))) (q (q (w 0x28d4049871f1466 0x12ac0598723016e 0x12c41c58abf0c96 0x28ec1e28a230236) (w 0x298c53e46258b32 0x28ec258802d0c4a 0x2dc51a811b0126 0xf1451180b30e46)) (q (w 0x55c39a46258b32 0x1c7c4d48a848e3f 0xb540da8abf0a16 0x2b04111824304b6) (w 0x28d408d80930076 0x116c1fa83c5016e 0x18942088a331446 0x18aa121c5991476)))))) (q (q (q (q (q (w 0x1cfc2f4462b85b2 0x14dc29e85c31486 0x2a1c3158277029e 0x14de25982d9146e) (w 0x14dc3158a3d1509 0x14de01d8ac1150e 0x50c13085510bf1 0x14dc30689a905f2)) (q (w 0x4345fb84d9062a 0xb40d4850b095a 0x90c16b82d3036a 0x28d408d80930076) (w 0x116c22b83c5016e 0x1044519840b1446 0x46e2cc8a3b0c4a 0x46c53e822d1759))) (q (q (w 0x28ec31284111466 0x1c8c05b8a350126 0x16641e28a230166 0x117c2fb8a368237) (w 0x53c1fa85c3050a 0x1cc40f785af0b56 0xafc35286a312f2 0xf1408d811f007a)) (q (w 0xb8401d8ac10336 0x90c1118ab28487 0xf1408d811f0076 0x19ea121ca8509fa) (w 0x90c51a8a41045a 0x46c01e819b05c2 0x90e542803b1582 0x290c51b860d14c9)))) (q (q (q (w 0x47401384ad0966 0xb6451d811b078a 0x90c53e811d05aa 0xfd42d78a070e96) (w 0x46c1e2811f192a 0x945198a8509fa 0x88c4df45378236 0x90c53e85370b33)) (q (w 0xf1408d811d1466 0xf1408e85988487 0x9408d45378236 0x1d2c52986048b33) (w 0xfd42e185ad140e 0xb6429b85091466 0x90c55f859905aa 0x28ec08f8c950822))) (q (q (w 0x14de1e2811b023a 0xdfc25683a90aed 0x17de0ed85908aef 0x28dc30685770ae2) (w 0x4742cc82d50a6e 0x10441218abf0a12 0x46c1e2811f192a 0x295c55f45379476)) (q (w 0x325420885090486 0xf1408d811f1476 0x64c33d81ee8487 0x28d40ab822d0486) (w 0x14dc53e82e11956 0x2a1401d8ac1007a 0x47c64a84111466 0x90e51d811b078a))))) (q (q (q (q (w 0x29f229bc4df0ee1 0xc0416c8bf305aa 0x14dc1028025023a 0xec56083c500a6) (w 0xfd411186128aef 0x2ddc16b8a370b33 0x66c29a8a7d0a8e 0x281c0f681eb029e)) (q (w 0x8142bb86ad11aa 0x2a4c519850b0a6e 0xf40298027004a 0x90c01d8ac1023a) (w 0x2afc1e2811b1476 0x117c19e8a4c8487 0x170c301453788ca 0x28cc259857b134e))) (q (q (w 0x2a4c25685750d5e 0x28dc01380250aee 0x46c08e82430c1a 0x118a121ca3b078a) (w 0x90c5324547867a 0x15de23384628487 0x2fca312c9351879 0x184121462b840a)) (q (w 0x25ea08dc3c50236 0x320a01dc11b0076 0x10c42564243870e 0x30aa33dcb77082a) (w 0x10c420a46a387a2 0x46c26e8872882b 0x297c55783ca8d4b 0x1c7e08d8a5d0d4a)))) (q (q (q (w 0xf9c51582050ee5 0x297c38f83cb0326 0x297435284dd0076 0x3e44e2811d01a6) (w 0x47608d891b078a 0x66c5168a771455 0x27143d9811d10e2 0xf1406980f901da)) (q (w 0x137443b891b0076 0xee352811b0c1a 0xe1c43680611905 0xf1452e891b0076) (w 0xafa01dc11b09ba 0x2aaa08dc22505c6 0xd741a2411d829e 0x15c41d1857885c7))) (q (q (w 0x11c0278764878b 0x1f3c02187708d4b 0xcac1df46a58d4a 0x1c8e33e81ee8e3f) (w 0x266239ac04f11c5 0x35c3d8473f82ae 0x1efa436c8310f9e 0x246e41f87dd01ae)) (q (w 0xb5249ac5850ae1 0x17de1e285710bee 0x24fe1b083630bf1 0xb844bdca790c15) (w 0x67430e8674930b 0x271644a814c9333 0xb54500c02303f1 0x28b63eb814c9447)))))))) (q (q (q (q (q (q (q (w 0x1d6e2dd8ac70eb5 0xd02519cc270bd5 0x141429a4a358ed2 0x28ee13082d0946f) (w 0x28f60c4818303ed 0xb52520c4310825 0x28ea526c1a314e6 0xf5c4314a3b84b2)) (q (w 0x295e29f8c0694a7 0x29763e1847b0f05 0x297e442847b0f29 0x202a4dbc9b70aa5) (w 0x12ec3d6480b81b6 0x299636983bc94c7 0x29de310870d0a01 0x12741918b6f0de9))) (q (q (w 0x29e601384ac8deb 0x4ca53ec0f51255 0x940904a81821e 0x132c3da4a83816e) (w 0x170c4324a858972 0x2aae27e8824950f 0x15e2557c0271525 0x17045804abf8362)) (q (w 0x2c0605c845e9583 0x2dbe109820f1459 0xb4416b81d51401 0xd5c0028012975b) (w 0x4c316813e8027 0x4e035806d037e 0x1ae1f7831507e1 0x7ea036c31b07d9)))) (q (q (q (w 0x6240c18a3d004a 0x92403f8b9c837f 0x13941b88af886af 0xfbe01e81f887db) (w 0x23aa1f8c3911495 0xdc4250462d8076 0xfae1f583209497 0x2fea57cc0f30955)) (q (w 0x12e43e94b9d8076 0xd941ad88d097ef 0x301e0b2824097f7 0xe245d5850514e1) (w 0x309e2a7853494e3 0x30ae3d282d9021d 0x3344b580db057e 0xa400f87cb1646))) (q (q (w 0xe242bc8193036a 0x103c21a87d312c6 0x1414563822313ee 0x152c6038534987b) (w 0x2df40e981b5145a 0x32c62828bab0af2 0x24b265cc54b0b41 0x32f634d8cbb829e)) (q (w 0x16e42eb83891961 0x29c41908ac7187a 0x14143eb833f0676 0x30f60c6828494e3) (w 0xcf45b3838b0825 0x330e28287d7062e 0x180c30284c11855 0x170421f88e50e96))))) (q (q (q (q (w 0xac1a0840d0b72 0xe2c3e984e50042 0x15ec661832113ee 0x1f5c0168571078a) (w 0x30ae53887cf0a0a 0x10342dc85d71961 0x32c6282831b158e 0x2f8c11d875b0505)) (q (w 0x14d2661c1430aaa 0x16ec1208165187a 0x116c66185db145a 0x32c4190858316ce) (w 0x1f5c0d981b50682 0x15e45d581d314e2 0x1ca61ec5051856 0x7bc0f486a503fe))) (q (q (w 0x6cc00f87c70cfa 0x30ac2bc819314b2 0x29c44be835f06b2 0x30f43b4814f067a) (w 0x18343ee467d8a0a 0xc8233ec67d0f8f 0x2df24bec5830a92 0x17544be8555062a)) (q (w 0x28b411d85bb158e 0x6cc0d68bab1352 0x14ec0c387d7005a 0x29c633e88d10a0a) (w 0x43a5bec6890c31 0x25c43d280210056 0x103420787d312c6 0x96c12e85b90f96)))) (q (q (q (w 0x27dc56385d7047a 0x1f7449a897d145a 0x234429d81870fae 0x15ec2bc83690cfa) (w 0x19f62828a710ae2 0x2bd24b1c3850795 0x23e459c4971851e 0xff44eb48f989fa)) (q (w 0x20b4238878a92fb 0x29c61b1855493af 0x30ae236846f0f45 0x91261ec47b0f25) (w 0x7e2658c25f0b6a 0x15461b185510b3a 0x21da661c3f50b7d 0x215a662cc2b187a))) (q (q (w 0x1d32665c79108de 0x7da666c45d06ba 0x9141404ccf804a 0x334605a87d0848b) (w 0x7ea54fc063153d 0x19f43ef4ccf999e 0x62c0c381fa99a7 0xa42cf81f899ab)) (q (w 0x17c4f94cd79532 0x12cc2558a8499b3 0x3376027881a99b7 0x2d722c7c51b0b1d) (w 0x11b461e4b5d8a32 0x139e2738b60987b 0x1b824fcc4e313f1 0x13941ff46e18a2e)))))) (q (q (q (q (q (w 0x1d4e276875287ff 0x2fa25b0c4e51795 0x13ac4074bcb89d6 0x2fa627088dc901f) (w 0x2d9a663c13b198d 0xc245cf4b6793e2 0x1ce628a8738973f 0x26621bac30706e9)) (q (w 0xc543af4999826e 0x256e26d895a8ebf 0x1d3a651c1351945 0x13ac56e474f8a22) (w 0x1c16276870489d7 0x2e12187c4db061d 0x138c5ad4add89ba 0x1d1e272874696b7))) (q (q (w 0xefa271c4e312f9 0x137419583d7008e 0x185c319805092fb 0x2b1c2ed85ba970b) (w 0x337e25984aa8bb7 0x1492670c34111a1 0xf5c3d84ce389fa 0x96c1414ce58ec6)) (q (w 0x33a61a1846299cf 0x2422675c09314d1 0xa45004ced805a 0x14d43b4855499df) (w 0x33ce2db850899e3 0x164267ac0b71955 0x53267bc571078a 0x28d429d4cf99132)))) (q (q (q (w 0x33ee1c48908946b 0x33f628585b70961 0x159a67fc5c310e9 0x69c0fb4d0186e2) (w 0xd9e1b380189a07 0x1aae0fd86ab0799 0x1e12682c0b50505 0x8fc3ad4cd199a2)) (q (w 0x176c0b285069a0f 0x16a2684c23f17b2 0x170c44a4d0b87fa 0x532686c14d1132) (w 0x8e40a64d0f8a2e 0x344e21985d89a23 0xb5268ac5c31059 0x275c40e4d178056))) (q (q (w 0x34660d88a2293af 0x187a68dc4110b71 0x26430f40d581aa 0x347e54c82d69a3b) (w 0xb52690c38b16ed 0x7e2691cd1105ea 0x348c16b4d25842a 0xbcc11c82ce9a47)) (q (w 0xc601881029a4f 0x2a6a5edc62117b5 0x2a6e22f846506b6 0x176611f82390bb1) (w 0x1e12693c0ef1a4d 0x8e417c4d29816a 0x33dc0eb85709a57 0x34be3e387e09a5b))))) (q (q (q (q (w 0x337a698c1670501 0xb41e54cdf87ea 0x5946884d33804a 0x290a69ac283050a) (w 0x2b043034d379652 0x1bdc3a58ac1893e 0x290a69cc8dd11ca 0x16b24a6c4f5129a)) (q (w 0x19f43ed4d3b99be 0x8b413a467d8fbe 0x28ec51e8d0e9a7b 0xa941548d0e9a7f) (w 0x2d465a88b049a83 0x350e014802d1525 0x1ed26a2c85d0299 0x45c49e8d4781ae))) (q (q (w 0x2e1e5c385449a93 0x7da6a3c0e11a8d 0x1e4a6a5c14f0326 0x209a6a6c0ab0136) (w 0x1e326a7c8170336 0x1e826a8c03b0396 0x1e920e5c03b0396 0x1eb26a9c0db01c2)) (q (w 0x27440e4d5581b2 0x1e6a6a6cd4d0f16 0x5326abc1570136 0x19fc1de4d599112) (w 0x32dc305467f83d6 0x20b40ab88a0996f 0x3576021893c9ab7 0x10443258a9b0955)))) (q (q (q (w 0xd741b288ae9abf 0xd641b088ae86cb 0x14ac1c38ccc9ac3 0xc8461789f7115e) (w 0x12ac3258a9306ca 0x13b456a43658822 0x30be102830095ab 0x3336195804f0781)) (q (w 0xb5a6b1c0ab04ed 0x3ec0da857919e6 0x170455b4cf396ee 0x2a542f4892d0a4a) (w 0x2c1255bc8cb0c46 0x7a22f8cd070be2 0x1682683c2d50326 0x16546964d6587ce))) (q (q (w 0x8ac13c4d2d8ae2 0xeb61d685909acf 0xab615682a50171 0x4622c8c04f128d) (w 0xa4457a4947809e 0x35a611f85bc95eb 0x12826b5c0591a49 0xec4724d6d92d2)) (q (w 0x176c1238cc69adf 0x1c11182030402 0x24b40f481ef00fe 0x20744ce815704ee) (w 0x176a6b8c5dd09f6 0x20ca5a3c75b168e 0x2d1c111823f130a 0x182c340869b1ae2))))))) (q (q (q (q (q (q (w 0x157c27d85dd0076 0x13f443a851f03c2 0x35c634d892c968f 0x35ce2fe85e316c9) (w 0x1b042818397175d 0x13dc30c813f0cce 0x255c30586b7180a 0x2f6c23b847311ba)) (q (w 0x11cc23b8c05175f 0x21dc3f6886b108e 0x35d601d860b0d6e 0x199c2f385c30a05) (w 0x23d26bbc6190e9e 0x130c6bb82990b9e 0x232c6ba862d098e 0x211c101820112ee))) (q (q (w 0xec43b87ed10d6 0x1aac2b58d649aeb 0xf9c02e81f90796 0x33fc58288328ad7) (w 0xbfc2f482e10b82 0x182c4bb86b71196 0x16ec67f46ab8076 0x24b42f482230b82)) (q (w 0x182c4bb869b1196 0x1aac40e4d658076 0x15040b9829d1aca 0x173c6064d7990ee) (w 0x34644194c0d8b86 0x303268cc2d905c2 0x35ee3038609038e 0x178c6bec1c70c09)))) (q (q (q (w 0x1b0460282ff027e 0x1adc4d38d7b098e 0x11dc239860b1646 0x1fb443588471af2) (w 0x201468c803b10ee 0x13ec43881ff1aea 0x150414e86909af3 0x1a460ff8d1910ee)) (q (w 0x295a6bfc4c30d81 0x1aea52bc5ed15b2 0x170c42b850307aa 0x71c3b986050ad6) (w 0xa646bb88ed040e 0x35ec26384c314ae 0x2c8c4bb89a71196 0x1fb443588470d22))) (q (q (w 0x201468c803b10ee 0x35e443881ff1aea 0x34644cb456b90e6 0x1a46438856b0076) (w 0x34b40d88b9b1065 0xec43884fb0d22 0x244467f46918ad6 0xbf42f4819305b2)) (q (w 0x232c40e883303d2 0x359461f89790d6e 0xec59c860b12ee 0x13ec0a98541053a) (w 0x1a44402856b10ee 0xbac1778bae82a7 0x211c30586b70602 0x15ac01d87ed10d6))))) (q (q (q (q (w 0x21dc23b847302a6 0x295e1758ae08d77 0x21a429080f31a0d 0x20cc6068b590bce) (w 0xc0416c82e105de 0x232c35d88c10f66 0x182c4bb89790d6e 0x1a4440281531672)) (q (w 0xec43b87ed10d6 0x76c51141538ad6 0x6c42b88cf71a5a 0x17045828cfe8ad7) (w 0x1aee139881c8d23 0x2d4456380fb0825 0x20cc11f8aa50bb6 0xc0c4ce8bf315c3))) (q (q (w 0x26f41f88d64975f 0x35cc2ff881d0aca 0x17a4355847308ee 0x1fb443588470bda) (w 0x25dc4658b390e42 0x1adc17f81c3180a 0x16821f8c03b0c16 0xec2bd8601182e)) (q (w 0x11cc263874e8c03 0x2af2355c8ed137a 0x168442b8a0d062a 0xda435583d107ae) (w 0x1a1c10586010aca 0xfc429e85410cc2 0x70c51181930346 0x78460282ff05b2)))) (q (q (q (w 0x147c3f6886b108e 0x7fc59c87210aae 0x182c35b8bef1066 0x35921f8c8730076) (w 0x17a4348881d02ae 0x1aae01d89771196 0xb4448882230d75 0x18045a385650326)) (q (w 0x14f429082ff05b2 0x20cc1f888050d56 0x2ce4390887717de 0x1adc5d781ff0d36) (w 0x21d4439803b0c16 0xfc627d815309fa 0x71c4c28c4f0585 0xf6c10545218ab6))) (q (q (w 0x4fc34386c10336 0x88c4c281bb0cc2 0x178c26385bb09f2 0x181430485c10b9a) (w 0x182c31484fb0a42 0x2c8c4d388dd12ae 0xa6417d829d0522 0x2ebc1f8899d15c2)) (q (w 0x211c01d860b0d6e 0x21dc27d87ed10d6 0x54e0a984fd10ea 0x8fc2ed81af15ed) (w 0xec4ca43f1960a 0x131c26186c28a43 0x1aae30688728d0f 0xe2c2bc415382a6)))))) (q (q (q (q (q (w 0x28360d081e88d77 0x2c4255ec4b910d1 0x131c6bf4ae188ee 0x2d1e2908bf29623) (w 0x2f1c3d94baf9066 0x148418082d905e2 0x150a606c871175e 0x333a60bc5e908ee)) (q (w 0xbfc4ce8c3f82ce 0xb840ff886f100a 0x54c60685210d56 0x341e6028c56989f) (w 0x21ac3558877189e 0x54c27f86670fda 0x2672627c521181a 0x34640fb82ff02ce))) (q (q (w 0x301462b88050362 0x20cc439860d10ee 0x1fb44358521189e 0x13fc333887110de) (w 0x303660681ff02a6 0x21ba627c5a30489 0x29da6b2c153187e 0xbfa53bc5c30b9e)) (q (w 0x315c4028d65133a 0x170c2e785010cce 0x21dc0a987ed10d6 0x34c44ce4d6583fe) (w 0x179a6b9c2ff0512 0x4a43b94d7586a2 0x201426587b3040a 0x156c4c282231ae6)))) (q (q (q (w 0x54c43786050c0e 0x2fcc6b2803b181a 0x183443b8b690f26 0x148441982e110e6) (w 0x13e23c9c03b1652 0x181c58884771aea 0x239437e873d0e96 0x267461f880518ba)) (q (w 0x301417f81ff1aca 0x1aac43b803b0602 0x21bc3f6886b108e 0x183a594c52102a6) (w 0x166c61f4d658d56 0x21bc27d8d739292 0x240af4d7782a6 0x2af26bcc1e903d6))) (q (q (w 0x156c16a8b2b01e6 0x182c3408d790326 0x18643358d77100a 0x2674148829d0d22) (w 0x21ac6b2803b0606 0x1aac43b84fb0fda 0xbac17782f10f66 0x14843c98b2905b2)) (q (w 0x31e2348c153181a 0x6bc5114abd8a96 0x23d438c8c16981b 0x239453b86210e7a) (w 0xec60688050406 0x21dc34881ff05f6 0xb6417582ef0d56 0x1fb443587931652))))) (q (q (q (q (w 0x340ae415382a6 0x1aae03f82368d23 0x2e7a3c9c1af1759 0x3cc5c74b29810a) (w 0x2eb61fa85a8971f 0x132c4348b8f0f65 0x8ca5c7c4b30972 0xd2c5e24c0d96fa)) (q (w 0x131c5c7868710ae 0x211c27c84f70972 0x1b46368887110d6 0x30ca5e2c03d0799) (w 0x6cc0fc4c1780ae 0x2f626b2ca5918f3 0x35de144899d02ce 0x266a6bcc05513e5))) (q (q (w 0x1c842b1499b80aa 0x35fe03181f89af7 0xe2c6794d818366 0xbbc0438c0c9b07) (w 0xc0460285ab053a 0x2bd4356872f0606 0x21ac5fa88e51646 0x303601d81530fda)) (q (w 0xc0411f82d91375 0x239457a86ad103a 0x2ebc30688770076 0xad46064d8590e6) (w 0x361467f8875175e 0x2ebe439860d10ee 0x23b430283d11859 0x149429e85e50bc2)))) (q (q (q (w 0x30fc4378ccf029e 0x1d2c47b82ff133a 0x54c4728b390d5a 0x7fc30688770076) (w 0x21cc41982e1175e 0x1d2c5e888ea981b 0x15c67d4d8591ca 0x2d5c43882050ee6)) (q (w 0x2014102877307ce 0x21c44398baf181a 0x18843438d8496af 0x1bf460282ff15c2) (w 0xdcc2b34d8791ca 0x12e42638b570336 0x315c6c288570d96 0x1c8460282ff1b0e))) (q (w 0x21ac42385211672 0x21dc01d81530fda 0x80c41982e10c1a 0x2ebc60688050402) (w 0x37390e6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(9,24846642993039092099235815724867576662424989868046),(24,5760867891106229390704209010262032),(29,95),(53,131955422773392),(54,959381633421082768),(55,11677712430),(61,12215115830),(97,25942769225122153660684405521167855167062856146970),(102,423370803921633306),(106,123615100178952994481725446),(141,1414162722278776874),(142,100615380688935),(159,14905419600110310195234),(169,14362107990),(174,10847144907794660253702),(175,10847144912192706764806),(187,152227352245898735853383168924944594676844371489284072748893200456),(206,1342104577880981547),(207,1342130966160048171),(208,1342130966965354539),(223,12416573609),(229,1089954680828477532),(248,100067437764751),(270,131953275027600),(271,129204361674911),(281,11289668611578937106450),(282,282280554095039643588122443794),(283,11289920815357093109778),(289,1026941125456511118),(290,8929061902373466046630),(296,16711598134),(336,614054529363309102598229131288),(342,1121498024188821655),(354,11584965138294637936671),(369,128108541427911),(391,19109802627393729415829663466943692834),(393,14794739153262386675778),(409,12027664488512367419398),(410,12027736546106405347334),(411,133055538471123),(427,1378133375638200343),(434,8966167083895043580058),(435,128104380170377),(438,13355929156954645700650),(441,133605025595478),(442,32040223946947669793529928),(443,1486246157188956235),(469,8154384215269987958920),(470,131957301543053),(481,14757656497436332810258),(482,129207784546474),(496,1026937277300465809),(497,1630397080533745738),(498,1026937277166215368),(501,8892357580805304320145),(502,481935193277063182),(503,96768768688143),(504,9150679559526753427631),(507,247615514129579597174357114886),(511,104576031414278396255133725),(514,12470404365078758055954),(515,12470512451469814947858),(516,12470512453668838203410),(522,133055739773139),(531,9150404803113427607606),(548,13318999609771288756258),(554,8412692696942356586638),(560,972895731106103367),(581,1121521666105114777),(582,125359158403281),(583,136354006221005),(585,136354006220952),(586,128108541165735),(618,14832844956),(619,1094495120471548054),(625,34760011924705551143452694),(627,12765561280205473407007),(629,123623216985055448724135950),(639,194620672491619),(640,194621209362531),(641,194621209395299),(643,15705358563),(644,16242229475),(645,16242262243),(656,321),(667,69823878784448976383066262),(673,1621353597059530792),(674,1621361843598065704),(675,1040450275608436886),(680,70428415436174596618125454),(681,1117020816129196200),(682,1117024664621220008),(693,1080993118353318063),(699,118210788769881),(704,1783485382936592428),(708,8892375592454766067885),(709,131957302051020),(710,131957302050988),(711,130307833176236),(712,28412671562706054902177814),(716,1666447872617291891),(744,13724918087124272185396),(748,1103498469489172659),(749,1117026313418735794),(760,1094498966815842487),(763,8855495625550381531290),(768,1085495065357164605),(773,3539038),(776,1751936541212688390),(777,1666398390298755122),(778,1769950939722170374),(779,1787965338231652358),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,1823994135250616326),(783,1842008533760098310),(784,15089887040847405711394),(785,3449143),(786,118211393167510),(787,1094495120404332701),(788,3547451),(789,175925820252177),(790,753752),(792,3186959),(794,3514641),(800,3514649),(801,3547417),(803,3318043),(804,3350811),(805,120410617782426),(806,3416349),(807,3514653),(808,51681006321693),(809,3121439),(813,3514655),(814,103916332564659),(815,14499591230488700059682),(816,14647165183078376472610),(817,14794739135668052885538),(818,14499591248083033849922),(819,3187043),(820,51682952544285),(821,3186983),(824,3186987),(827,3350827),(828,270242369075757070),(829,8929210537655118815386),(830,1040418382992457758),(831,232756908816962640674497576974),(832,3547439),(834,247603725700719154157431570448),(835,1837523629790265410),(836,3186995),(839,3350835),(840,10847144907794660253719),(842,157786227572816),(845,3547447),(846,121509928083611),(847,270248416993755162),(848,423371354281492506),(849,113808983597131),(850,927828394320977935),(852,14020583966190061977660),(853,11289920815357093109783),(857,270242369075724302),(859,3547457),(860,3187015),(861,129207784661162),(862,3285329),(863,3318091),(864,14942313105852063088706),(865,15052993570294320398402),(866,3318099),(871,1288077325875011610),(872,8276094729030740427200502027698256),(873,3383631),(874,6107562015),(875,3514703),(877,3394610777814538117142),(878,3187027),(880,133056746512539),(882,1585333595596841040),(884,14831829072),(885,3514711),(888,2842945),(889,2842911),(890,492728548786953075409384194062),(891,3514715),(893,396364600662482975),(897,423388948615282714),(898,27506272499040244306853919),(900,1414180314733232157),(903,133606502392039),(904,11585073225236054728730),(909,3383659),(910,3416427),(911,100949106390486919353589774),(912,3481963),(913,423364206314962958),(914,1085494518957662409),(915,129207382007962),(916,102266997989527),(917,1693481561117065304),(918,129207382007995),(919,3416435),(920,3449203),(921,70124486732194071539032209),(922,423381798836494358),(924,297140974714950986839901093940),(925,175925820325917),(927,3800452647788931833870),(928,1040450275608510671),(929,544999332492312601),(931,481935743771099215),(932,16617155289764583561958767352223170594),(934,8486475169637500305608),(935,2454431560583041301546289728946210),(937,1288072926217846801),(938,6774859662702258768415708425093199),(939,63778922938428),(940,1382641371768307718),(941,1117026313418776754),(942,101167351906343),(943,8486488679886492393677),(948,127008761258150),(964,62476170260686008290953803965177364546),(969,102816284008621),(980,74962256293719262833090758),(995,16711401502),(1009,3468402265407464554518),(1023,120960977592474),(1025,1414162721406165018),(1028,74962440756647601322213550),(1029,409875950105747485),(1030,13208413748962376736809),(1031,1288077325875011598),(1078,7600896314770914394139),(1111,1094495120471548102),(1112,8929215044004330725581),(1113,113813011112078),(1114,3383583),(1115,2629919),(1116,1117019161626460249),(1117,11437373169657520209951),(1118,19260735536),(1119,136355549216857),(1120,51682952478749),(1121,1288079525166702614),(1122,86447346669393529881427990),(1123,1058459725644046478),(1124,3468240113826888073230),(1125,3449209),(1126,1288059732078305294),(1127,544999333566054456),(1128,1094503917638443206),(1129,1026940026482163865),(1130,3383599),(1131,3088737),(1132,4464634535077439209528),(1133,2892063),(1134,3506270),(1135,136355885252797),(1136,51679127093270),(1137,51679127060494),(1138,3383390),(1139,544992735825428536),(1140,2892087),(1141,6308986968),(1142,6308954192),(1143,3383611),(1144,96218677297307),(1145,2028448957264014187371642338213922),(1146,544999332895195192),(1147,3481959),(1148,4243233078744483151910),(1149,8486326530506415726742),(1150,1058466873409683663),(1151,100615380738099),(1152,74962256293719262832951494),(1153,1094495670428688586),(1154,8523422700980246069390),(1155,8412692695292820635790),(1156,1035945575932575886),(1157,3547423),(1158,1058448728514674830),(1159,11142297321521979711530),(1160,1094478076094898346),(1161,131956026343517),(1162,2482463),(1163,131951864815675),(1164,108205613165563492789141574),(1165,1080966175754780699),(1166,1067478470241165512),(1167,1040440377856114857),(1168,109411771653782901061181479),(1169,11142315338119512449038),(1170,747772005199160331514836926478),(1171,7637848342013284106256),(1172,8043712770668483002454),(1173,968374535870169230),(1174,1396182408629731366),(1175,1058448728716075162),(1176,175925820325936),(1177,190221619118106),(1178,1085496717980573866),(1179,8892366596800853450951),(1180,132506923163821),(1181,1364642366220353550),(1182,1288079525166702606),(1183,1121530461661241528),(1184,2629947),(1185,32439351525418),(1186,1693419988130242616),(1187,10551960991960700018710),(1188,1044962122311065775),(1189,3468258128225397555214),(1190,4464630031478080340028),(1191,486440442171711517),(1192,6715330993791546343470),(1193,175925820260381),(1194,113812742193233),(1195,3514721),(1196,2892097),(1197,50033148256304),(1198,3481935),(1199,3121473),(1200,544998782937727005),(1201,1058466322915647630),(1202,3383643),(1203,414381199403401242),(1204,1562782060006162458),(1205,3416379),(1206,2580767),(1207,86322065391674),(1208,51680737886233),(1209,1116992766971658265),(1210,1040449725382910154),(1211,3440734),(1212,3481903),(1213,423371354281492522),(1214,12322888959833657434129),(1215,3383607),(1216,1445722008624758840),(1217,968374536943952026),(1218,51681006338090),(1219,1414228693312036890),(1220,1292563332980850710),(1221,1292563883072208918),(1222,3449175),(1223,2810143),(1224,3383639),(1225,28411823044005510452027406),(1226,2629726),(1227,6308724784),(1228,19949416053143706691321862),(1229,96768768712849),(1230,1117010367546572857),(1231,1040432131183337622),(1232,1117010367546597430),(1233,2892119),(1234,3394597274163891191830),(1235,3416445),(1236,1040455772025569454),(1237,1121496924475826326),(1238,932341891634380959),(1239,963869287847886934),(1240,14315123807345938333762),(1241,133606032556210),(1242,16309330098),(1243,9150634525731381903510),(1244,103366643826843),(1245,12617998514),(1246,6308986960),(1247,102816283836559),(1248,2892079),(1249,23689920560),(1250,1089970077414260850),(1251,1058448728581857446),(1252,96217939001494),(1253,102816082550934),(1254,932341340804694166),(1255,103366642786331),(1256,1094504467595583658),(1257,2892111),(1258,3416411),(1259,9150548930945954291766),(1260,2744607),(1261,114363102445743),(1262,13960339654),(1263,120960977617103),(1264,1044962120432017583),(1265,1040432130981970062),(1266,1040443126635159694),(1267,7896143326083057901743),(1268,6308626461),(1269,8633787858466026315806),(1270,8929278060856559296542),(1271,1950085030084952078),(1272,16309330130),(1273,102816149790862),(1274,113812004274351),(1275,133605831188693),(1276,12618090910408166268950),(1277,129206173802669),(1278,131957301846188),(1279,131955691233424),(1280,96768768688283),(1281,11585037195888474431514),(1282,175925618925585),(1283,3383667),(1284,63777848918072),(1285,3039543),(1286,747805852612901954708832616486),(1287,102816753819802),(1288,27649343544),(1289,247613398103517356855681761286),(1290,247607957051759260403119570950),(1291,2170465435547780508135207559380998),(1292,1693481561117065272),(1293,13872496542212319518776),(1294,1693419988129865753),(1295,1116979576859156510),(1296,11142315338119445266446),(1297,846779546095444138),(1298,121510263619773),(1299,121510196510876),(1300,136349642858551),(1301,32438814588954),(1302,810742502202261534),(1303,9150422825756194070571),(1304,118761685434439),(1305,4464634535077707710520),(1306,1040455773099507878),(1307,1094503917638443174),(1308,990912328639144095),(1309,102816753819818),(1310,101716571013289),(1311,1085492868750647503),(1312,121510666354899),(1313,1711434386572542012),(1314,1950150451093954574),(1315,1062978719844098255),(1316,13208332681418425950255),(1317,104576031423286146071388186),(1318,842269349196808334),(1319,15772434587),(1320,193520355442717),(1321,131955220422673),(1322,1058466322848465038),(1323,1842027227269890082),(1324,15772434575),(1325,995398333932740762),(1326,1116978479696125980),(1327,1117012564556595289),(1328,1040432681274695830),(1329,837755298839748666),(1330,15237433987234829778958),(1331,981872140209569820),(1332,396364601333694486),(1333,2028466290842674116885172300431366),(1334,103915862720668),(1335,13651113095330338922551),(1336,1117024664621293736),(1337,103915594293390),(1338,96218677321870),(1339,299616854350871959857212489762),(1340,120960977158287),(1341,396360752975921222),(1342,968376736504078478),(1343,986391134678106271),(1344,66497856748214234832306316),(1345,968374536675516570),(1346,14631010397),(1347,1089984367642452046),(1348,1089973926376063130),(1349,1058466323049865370),(1350,131951059410991),(1351,131953073455153),(1352,972895730905194646),(1353,1094495120404332698),(1354,3449191),(1355,1040449725315760270),(1356,13960339611),(1357,8412710711340798935190),(1358,8412710711340798976150),(1359,968388282986971311),(1360,1085485721589465289),(1361,118211594494102),(1362,1094498968359362743),(1363,1080963428250878096),(1364,103915862761628),(1365,8486321992267675230262),(1366,13872496542762007986201),(1367,1094495120403939471),(1368,126456253759655),(1369,1035928531555958934),(1370,2028404386284037923462673126932486),(1371,1042418959786412277014991396902),(1372,1094477526070509718),(1373,1094477526070542490),(1374,1085494518957334697),(1375,1058470170803527855),(1376,7708172377343631250118097261527066),(1377,119311374598343),(1378,12214796342),(1379,133605831123122),(1380,1094498968963555482),(1381,1058466322915647686),(1382,1630427866859126826),(1383,6715263390866586460175),(1384,6715398548333900587023),(1385,124807925784691),(1386,2914918868503522131982),(1387,3468253625725281845262),(1388,544998783139381304),(1389,396360199998488593),(1390,1540278906819895321),(1391,6107578442),(1392,1585333595596775497),(1393,8356652368420498398775396960296989),(1394,127007620407462),(1395,1099011915513651410),(1396,3468402261005659488278),(1397,14765744338),(1398,21475295261),(1399,544999332492312632),(1400,986391685037965471),(1401,109412682498185),(1402,66526762164272),(1403,134702725243050),(1404,990912328639144093),(1405,10551960980964509982742),(1406,1040449725517127830),(1407,1526756559844163590),(1408,7969961829223346978968),(1409,936862535235395729),(1410,1099011914909311159),(1411,111613048217754),(1412,423381797762678801),(1413,51683154133021),(1414,1094503914618151066),(1415,1085494518957400233),(1416,1824012830908153922),(1417,1585333595596881945),(1418,6308978776),(1419,14831829080),(1420,423388396711567382),(1421,113652309244507546731610184),(1422,3800452665933491200022),(1423,522469239996219452),(1424,8486331036855090659496),(1425,3407966),(1426,6308954141),(1427,120960976576539),(1428,282280555275775397087943393307),(1429,63778922938460),(1430,423371354281426970),(1431,846817485871376203669716557846),(1432,100949106390483070995275783),(1433,1040451924875935951),(1434,282280554205729115229634494482),(1435,113810125045910),(1436,3473502),(1437,486439341317906480),(1438,74962366992199753001500882),(1439,15201049472919740858460),(1440,423369154989801494),(1441,4464535452035131523097),(1442,1666430276203339874),(1443,483376),(1444,1044962122311065769),(1445,1121523315976364201),(1446,1121529913046130869),(1447,8560329705974331457736),(1448,73450582312183786861117594),(1449,1062978718636040394),(1450,129207784571087),(1452,745560),(1453,12618090910408166268998),(1454,1080992019110232231),(1455,1121529911972389045),(1456,103367400792108542938767439),(1457,1058466873409683661),(1458,6308724792),(1459,1117026313418997970),(1460,175929981108249),(1461,544998782736498744),(1462,8966104026902922125513),(1463,8892141388779454971934),(1464,3468402260458789396497),(1465,14020043460559512240179),(1466,16617053857906804222975521130776256530),(1467,120410617757883),(1468,27649310768),(1469,12684345392),(1470,11326751249810657181730),(1471,15839617250),(1472,1080993118353457354),(1473,118761685827607),(1474,193138595101796551330933891078),(1475,297137347420983308888509530152),(1476,269902968788159846498022473772),(1477,269902968788159846498022473789),(1478,259998239548003133278107533346),(1479,8670933598775750139990),(1480,120960977617099),(1481,252563344724350999822212415494),(1482,120410079993883),(1483,120960976511003),(1484,118761685434451),(1485,6308716592),(1486,50033685127216),(1487,282280555275775397087943393298),(1488,127558852821031),(1489,104575551798932480008347677),(1490,916177787583101432530488442964),(1491,1094503917571096746),(1492,1666456664415027250),(1493,1094504467595583690),(1494,1666447868389384290),(1495,14362001456),(1496,8929206035155875692742),(1497,103366643761309),(1498,8966203116541158547657),(1499,972895730301067417),(1500,1085496717980950733),(1501,14905419605058649391138),(1502,12322848430735546228806),(1503,129207382007965),(1504,6937420966373282454330931436748870),(1505,1630361895557636173),(1506,114363102445583),(1507,129205234262173),(1508,63777983397948),(1509,12618090908207934595091),(1510,544987238132842521),(1511,12618523257621661278278),(1512,14020070482157679116345),(1513,8929264583050610270409),(1514,118761684885527),(1515,1089992070801309908),(1516,1094477526137757862),(1517,2028471242602572963445848871862306),(1518,1026942225773822109),(1519,262473513392659557448776220706),(1520,968374535803076759),(1521,8560329705972183711912),(1522,1089973376687325334),(1523,1121523315238314134),(1524,3506207),(1525,1085496717980852429),(1526,1121521666105204940),(1527,21475319864),(1528,70428452361209932601024662),(1529,21475319856),(1530,522480785271013458),(1531,119857371389982),(1532,12766061181414520012826),(1533,1094503917571219657),(1534,8412701700842472407194),(1535,1094478076094898330),(1536,1121529911972421813),(1537,986391685037899935),(1538,21475827765),(1539,8523233530552564129959),(1540,9003105606939157643476),(1541,73450729886136926427529384),(1542,117660227854422),(1543,1080992019110232241),(1544,1044962122311327951),(1545,8486479672687237652682),(1546,1058466323519676623),(1547,129206576603281),(1548,114363102486726),(1549,1040449725382910150),(1550,127008023118031),(1551,8412701696994047139994),(1552,1666395090622799925),(1553,6937391252185562137352696987500616),(1554,75264635327071961598066839),(1555,1121523315976249510),(1556,118210788769875),(1557,136349643120727),(1558,1085495067505197165),(1559,175925887361041),(1560,63140763971218915807341201539184787522),(1561,129206576603278),(1562,1121529913046376658),(1563,1058460275534569670),(1564,73451135912689123112706255),(1565,132505044336785),(1566,117657945710681),(1567,127005875372207),(1568,119858981961782),(1569,1711427238203187229),(1570,8892389100502855794830),(1571,103366643802266),(1572,129205167079578),(1573,819742553490006070),(1574,819742553087066140),(1575,6863017558368784269427),(1576,114363102478511),(1577,123615100291544634567647238),(1578,208928684867637),(1579,14315123789751940145186),(1580,122407096840658888262115334),(1581,175925820301337),(1582,14905419600110645796898),(1583,21476384816),(1584,851283146058317978),(1585,102816485294234),(1586,819754099772031030),(1587,1666398390298886226),(1588,11585037213481465929757),(1589,1094503917571219669),(1590,1058449279075868826),(1591,8892398111550401233038),(1592,1085463729074946190),(1593,113813011087535),(1594,119861331804371),(1595,1035927981598785678),(1596,129204428857486),(1597,936862535235526815),(1598,1121529913046163637),(1599,1040428282691272873),(1600,1288079523287638030),(1601,8412701699742960402574),(1602,21476286523),(1603,1094498968359354550),(1604,120407194779790),(1605,8412701705241055846598),(1606,96218408771726),(1607,1711431637256339501),(1608,20871340088),(1609,131957301944492),(1610,1035946125889749142),(1611,1094498968963571890),(1612,1094498968963571893),(1613,2028404386888390116774549011972102),(1614,8966135553749580988598),(1615,1089973926376104090),(1616,752131377562066966),(1617,255045873673483133110347685906),(1618,1040455773166624934),(1619,8523422700980582056135),(1620,8523413693780991590574),(1621,8929260061856581927062),(1622,13651113095330943262802),(1623,129206173646957),(1624,134704335896755),(1625,1080985420631179408),(1626,1878064824006098994),(1627,423364756406353958),(1628,8892393620047616409769),(1629,1396207701826396210),(1630,1950150455992967218),(1631,11437499272096421175334),(1632,125908511481958),(1633,133605830836307),(1634,136353804386393),(1635,3652689537967054798854),(1636,1044962121573064870),(1637,963883580156223566),(1638,826975079550868842794516340767),(1639,11812593830),(1640,6752219982737719935000),(1641,1058472916629209118),(1642,128104850071694),(1643,1085481321395085454),(1644,102816149790879),(1645,115459191160925),(1646,7600878243190485016591),(1647,120406858768467),(1648,73450914556265487358607560),(1649,13208386729564038815782),(1650,927827294809628700),(1651,851281496925184150),(1652,8486475169637231820950),(1653,680091928083693638),(1654,1035945575932321934),(1655,11812593819),(1656,9150666051479267508390),(1657,1058472370967756987),(1658,73148498557335158211854495),(1659,1080993118353195178),(1660,1116991675178483832),(1661,1058472370632253582),(1662,8634098664021563957402),(1663,1089988765688963158),(1664,13355924648408021327914),(1665,1058442681200779430),(1666,968375087236792473),(1667,117277610963816737841471522),(1668,614091710363008705866069606569),(1669,13651113095330339184727),(1670,9150675030637351862389),(1671,124806650757288),(1672,8412557571359201657000),(1673,134706416476340),(1674,1116992770998689846),(1675,111613048217770),(1676,8670933581732514545725),(1677,1099011914909573335),(1678,123615100178952994213257234),(1679,936862534497353898),(1680,129207314825403),(1681,68915671624569631903293594),(1682,1085463728873414798),(1683,842273747780321437),(1684,7932924197298468274200),(1685,6973711533609856630940),(1686,129207784317098),(1687,10604183582),(1688,1040432681274720431),(1689,13960339627),(1690,69823878640316744065187990),(1691,544998783139414076),(1692,73448811005867911578877978),(1693,111833718681875605451677746),(1694,11437499272096421175318),(1695,8375664084311025746090),(1696,1121521114201645228),(1697,133605361377451),(1698,927840490828922958),(1699,981870484633411611),(1700,86446239585475346231975950),(1701,96768767647783),(1702,963870386016215063),(1703,8633913996085943459883),(1704,837753101695549498),(1705,711654509138894875),(1706,6862891406993494630427),(1707,69518842685763405895426071),(1708,1035926881885814886),(1709,9150620988537844391975),(1710,10551947470166701629457),(1711,8966144560948835467414),(1712,1094495120404390089),(1713,11437373169657520111647),(1714,129207784308911),(1715,11437247068317056942099),(1716,1099011913835569335),(1717,1085463728873529489),(1718,232760536037143348928926007322),(1719,413),(1720,1950125162796302374),(1721,1085494518957400239),(1722,13872496542762075299913),(1723,614091710252449840262481100857),(1724,102816149790865),(1725,1914089222441812010),(1726,1711431634102132781),(1727,113811266068650),(1728,129206509240495),(1729,129208053096635),(1730,544987238132842553),(1731,53171574250575097296993413003867389986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9411486dd18ad 0x1cbc25c84c30b56 0x21d467f8b231a6e 0xb84606880506e6) (w 0x54c3f6886b1066 0x21cc30688770076 0x7fc6c04373975e 0x1b5443446cb975e)) (q (w 0x1f442828cf307ae 0x33646b280270ee6 0x7e436588571af2 0xdcc5d781ff0362) (w 0x267428383f08d97 0x239435682ff1aee 0xdcc306803b0d96 0x361450843f190e6))) (q (q (w 0x1ab46c346cb91ca 0x3cc3ff499d91ca 0x215c43487b30fff 0x267425984b90996) (w 0x201410182010d96 0x1fb4435884707e2 0x2ebc30688770076 0x33121f8c87306e6)) (q (w 0xec5c788eb0252 0xdcc17887b30c1a 0x346440282050ee6 0x21cc5d783f103fe) (w 0x1b0423988ea8d97 0x215c57083d31622 0x1bf44ae86d10d96 0xec42388e51672)))) (q (q (q (w 0x31741b9860d10ee 0x346440282030c42 0x21ac5d781ff10e2 0xfc417587ed05de) (w 0x286430046cb90e6 0xec472873d0bfa 0x88c0f182728c03 0x24441688805103a)) (q (w 0x18042b181931446 0x182c59c869b0e42 0xfc416c82fb0d96 0x183443b803b02a6) (w 0x21cc1b98baf03fe 0x21a457c87b287e3 0x12cc25c84cb07ea 0xec0a98bf51a6e))) (q (q (w 0x183443b8cff06e6 0x54e43983f110ea 0x2c442f4817d027d 0x180423b873d1656) (w 0xbbc17d88f511ca 0xfc467f815305d6 0x21ac4238baf03fe 0x183443b803b0fda)) (q (w 0xe1c1e5415390e6 0x58c613437380ae 0x1606330858087e3 0x24c2330c4e116c9) (w 0xdec2ba46cb83fe 0xdfc2ba46d18b06 0x2b1c20948058b06 0xf5c4de481d8b7e))))) (q (q (q (q (w 0x28663d984cb1423 0x12825abc3d70ee5 0x2b025c7c6090aba 0x4fa560c9a713aa) (w 0x53c0fa4baf9622 0x309e0538610981b 0x1d4003834f1425 0x13dc3038399085a)) (q (w 0x3fc08b811509ea 0x196c4ab874b0202 0xb0435388ef0c9e 0x138417380d70996) (w 0x3fe25d8ba280eb 0x1a821ccc66b0c31 0x32cc1e54ba3845a 0xd342a24cb39166))) (q (q (w 0x2032679c5250a52 0x3743084d198a06 0x309a6c2c6191aef 0x11dc2784c278142) (w 0x361e25c860689e3 0x13fa4bdc19b12f5 0x171c2d54d898cce 0x362e385813f09fe)) (q (w 0x7a26c6c0490c39 0x35343e84d8f832a 0x12e40708ac09b23 0x36562828a349b27) (w 0x15e452c80291905 0x36665888c5c9b2f 0x261e07089871b25 0x11fa273c37109cd)))) (q (q (q (w 0x15d223fc6650dde 0xfaa332c1cd03ae 0x66c15f43e987d2 0x1ce409e824d1712) (w 0x18243038397084a 0x1abc1a788ef134e 0xc044ad8b9d0d5a 0x2cd209ec4b905c2)) (q (w 0xfae16182bf0106 0x159a0c6c18d1691 0x1bbe27e8b230e3a 0x45c471800d1aed) (w 0x237432d804f03de 0x33ca477cb3912f2 0x2d263108b358e32 0x96e12d82610501))) (q (q (w 0x31726c9c04f1279 0x5841224d9b9b1a 0x199601386649b3b 0x1eaa6cfc5c30f81) (w 0x1d6411b4da18522 0x368e25c88848eb3 0x348a6d2c1af1765 0xf5c4334da781de)) (q (w 0x36a627a84f708da 0xb4c16b81cf05f1 0x185c32280e69b57 0x1b041cb86089b5b) (w 0x1b8a6d7c28b18ba 0x21420480e70c92 0xc1418484529b63 0x36d632d8be89b67)))))) (q (q (q (q (q (w 0x53c0f381fb00dd 0x1d626dbc1ff007a 0x182a6dcc1390106 0x82418149ef93de) (w 0x36f60318a749b77 0x252a6dfc01f021d 0x161c2ba4dc18086 0x370e17887b08b0f)) (q (w 0x18626e2c32b1491 0x12c6d64dc78516 0x11ac1ea8a689b93 0x6ac2c34a69864a) (w 0x37061028dc08b0f 0x1e026e5c0430ec5 0x36a66d484f508da 0x132c3e18ce50dc9))) (q (q (w 0x294c3be46e59b52 0x37362a785389b53 0x265a6e7c04918b1 0x41c1694dd183fe) (w 0x375621e85d89ba7 0x281647286ad1409 0x12e46ebc3d710b1 0x2f226ecc4f509f2)) (q (w 0x8340fc4bc98972 0x33743e44ddb8346 0x28a44b9878a99bb 0x37763f78dac92e7) (w 0x11046a6809f0f09 0x37860d589349bbf 0x111637b8445093d 0x10741c880491425)))) (q (q (q (w 0x127c2508c810806 0x23ac4ea834f1216 0x12ec59189bd0c16 0x378e43a8c8181b2) (w 0x379610b82190299 0x1fec3e18c811159 0x32026f3c855112e 0x1ef4445884f0fea)) (q (w 0x11144704de9914a 0x113a222c8eb11ba 0x23ac47086eb0936 0x27c444a449b91ba) (w 0x37b66d489bc9bd7 0x37be10280470cf1 0x8143c082910ed5 0x2d926f8c30105fe))) (q (q (w 0x12e43ba4df38522 0x37de17887be9beb 0x37e63df80d91101 0x1b0a36ac3d70da9) (w 0x213a6fdc4c9098a 0x37f618488490e8e 0x37ce3e48df30fc1 0x295a522ca450509)) (q (w 0xbc469b4dff853a 0x380e07084449c03 0x381639a886d11c1 0x238c30580931489) (w 0x381e11186a0948b 0x912522c0431489 0xd245e04e0982ca 0x196c0f2893c9c17))))) (q (q (q (q (w 0xb8446e8b9b165a 0xaec4f74e0d81c2 0x179a6dacdb5022e 0xa12707c5150a22) (w 0x7aa708c14f0512 0x38441814e138576 0x88c6824e1183da 0x21a4055881e9c2b)) (q (w 0x386606f8a129c2f 0x2e2a70dc19303dd 0x2e2e3018607072e 0x26f44ea83910941) (w 0x1eca70ec4b71646 0x21ac3f688691bc6 0x37dc17f4de3908e 0x388652b86869c3f))) (q (q (w 0x205a711c2d903bd 0x12e47014e2581c2 0x28bc4534e27910a 0x18ee31d80ae945f) (w 0x3412714cc2718ad 0x23ba715c2a30476 0x196c62b81170576 0xb6c0278be91b6a)) (q (w 0x6ac2c281de91df 0x60c29a4037806e 0x185c32280e49b6b 0x24c5a040e5810a) (w 0x38b64be88a08c8b 0x13c2717c4fb0a51 0x11b42f644f187aa 0xcac2944e318522)))) (q (q (q (w 0x36866d087c29c67 0x38d640d829110cd 0x3196632829119f1 0x38de23583d511d9) (w 0x21e43f7884911e5 0x223c42888f29c73 0x12e443f4e3b8fee 0x38fe1fc8a129c7b)) (q (w 0xffa162c19b0589 0x7340a643ff8976 0x390e0ab8ce29c83 0x229a3b9ca190ee5) (w 0x33c250cc8430336 0x31a44424e4582d2 0x31a642188a70f86 0x1f0c3f080d71405))) (q (q (w 0x2c946724e479086 0x66c4514e4991da 0x1dcc42b4e4b907e 0x32e06581908ee7) (w 0x1f2a257c369095d 0x101a726c831009e 0x53c0c84e4f8dba 0x11bc04e849a8323)) (q (w 0x3946448814c8937 0x219a729c32b1139 0x53272ac79108f6 0x11ec4214e5790f6) (w 0x1e0423d87609cb3 0x13d427b8e5507ae 0x2e9c0e98baa9cb7 0x397e021876c9cbb))))))) (q (q (q (q (q (q (w 0x1f0a72cce590f19 0x132c3d84e618996 0x399626587be9cc7 0x13d2733c4b91cb5) (w 0x96c12248bf917e 0x1e047168876848b 0x39a658685069c5b 0x25dc470898d165d)) (q (w 0x2cbe2378b17013a 0x3762735c9fd0ae9 0x396c7338df514be 0x39b629884649ccf) (w 0x39be72c8afb14b9 0x1342738c7a908c5 0x3843b64e73874a 0x46408a80430eea))) (q (q (w 0x391e72388a69ceb 0x1dfa73bc0f10951 0x1f0a73cc86507ae 0x21543fd889700ea) (w 0x33047384e7b9086 0x2efc4424e71867e 0x39f625984b91cc2 0x24045388b3317a5)) (q (w 0xcfc6608c110f52 0x147c73847a98a3e 0x29c60a18e089203 0x2992599c5c30c09) (w 0x118a532c6fd07ae 0x6d42bc4bd3867e 0x393407088589c13 0x39c608c8115009e)))) (q (q (q (w 0x117c232835b092d 0x3a0619f89069cff 0x20d2531ca631069 0x34da741c7ad01b2) (w 0x25ec4534e858972 0x230c3da4e879086 0x37a443f4e8995f6 0x5940c585349d17)) (q (w 0x1bf437287729d1b 0x24ec0f5477391ca 0xe1c03083ca9277 0x3a462658ce49d1f) (w 0x392472d84cb14b9 0x21ca749c8e50dfa 0x20ca74ac79f08de 0x1eca74bc78d08de))) (q (q (w 0x30ca74cc78308de 0x1844824e9b80c2 0x3a7e6a888429d3b 0x104407b89f11abd) (w 0x3a8637e8e6693e3 0x3a8e3c0804710cd 0xeb21b3c18f06cd 0x14641b241dd83ba)) (q (w 0xeb6106899a86cb 0x1c7a4cdc2691bbd 0x136c07f471f89d2 0x13a62748ccc81ff) (w 0x2d422c8c4ed0b21 0x137c5704b518472 0xde10b803695c3 0x2e2210bc26119cd))))) (q (q (q (q (w 0x4ec53b4b898a26 0x1606289858094ef 0x2ba2666c8491bb9 0x4e455a44e189c2) (w 0x13b62768734956b 0x1b9239ac1431a11 0x136c4c344dd89ba 0x4e09b80128dcb)) (q (w 0x335a4c3c4db1901 0x137c2784ae980c6 0xde17a803689bf 0x29da272c4e51495) (w 0x136c5e444f18a2a 0x292e716886689b7 0x19ea53bc3d70779 0xc5c0364bc9804e))) (q (q (w 0x214c5ad884680db 0x74c0a64c81860a 0x22744be886283a7 0x335e195886692fb) (w 0x33da673cdb3108d 0x11c43ce4cf783b6 0x5844e3447190e2 0x34260b38cf0938f)) (q (w 0x1f82419c46d1065 0x41e14ddd9cf6 0x377e0318cfa8787 0x2e0a716cb250f59) (w 0x50c6ce4b838646 0x32940c387a89b3b 0x119c5cc41879822 0x2bac4fb8b668f53)))) (q (q (q (w 0x24943ed4e7b8822 0x26bc2368cf8924b 0x22ac23688729d4b 0x20ce41988429d4f) (w 0xc8c2d7811d0a51 0x47622f846307ea 0x39ae1c48e6b1865 0x333a754c4fd0239)) (q (w 0x28045574eab82c2 0x31e2557cd4303f2 0xcc0964c7980aa 0x3dc256412d80e6) (w 0x176a757c3871d5b 0x2c34758c50716a2 0x23ec55c4eb3847e 0xb845b448fb847e))) (q (q (w 0x27f275ac83f0f3e 0x7e42ba83cb03ae 0x75e0d9838900c6 0x2c4452b8c5d132d) (w 0x14fc4fec8eb0d0e 0x3ae616c82ce9d6f 0x54a754c0b51d51 0xb844204ebb88a2)) (q (w 0x178c2e18ebd85fe 0x3b060788c1e9d7f 0x482761c27f03f9 0x261c3d04ec580a6) (w 0x1e3c3c287830f2a 0x227a763c7970f0e 0x1f643dd887d130e 0x261e3f9884d110e)))))) (q (q (q (q (q (w 0x1e926f1cde30fa1 0x1982764c0f501de 0x2c6443e4ecb85b2 0x1f8a766c83b0fb2) (w 0x12c425683f50966 0x3b3e09487788fc7 0x11b4768c45f02a5 0x49c3cf4ed388ce)) (q (w 0x2d473787849dab 0x230c52f4e6f8126 0x24c05a87851cb2 0x106c0608e7e9daf) (w 0x1b8c31e8407015e 0x1c040861f0002 0xfd448588c3127a 0x38427a89670e0e))) (q (q (w 0x101e0d986ba815f 0x106e04988e119a1 0x18cc71b83db00a1 0x28c30f86170d86) (w 0x9740874633800e 0x1c1c48588c48c7b 0x1fec05784f50126 0x1f84442884310aa)) (q (w 0x25941be8b3e815f 0x103419c849f0642 0x1aee22f846307ea 0x24c36d86a309c1) (w 0x226405784670d76 0x221442187e101c2 0x1a8e09487a2815f 0x1bdc47587a9093d)))) (q (q (q (w 0x238404986bb91ba 0x1a8404988fe8db7 0x21da371c8e10cc2 0xc8c75d4445888a) (w 0xf9c37e83cd1322 0x2c4662813309ea 0x1ea603081210126 0x331442b812716ad)) (q (w 0x1ea44de88eb08da 0x10fc08747a9950a 0x48c6628b14887f 0x395a462c60f0f52) (w 0x336453a8d27041e 0x201a4b3c1af00be 0x1dd414f8967140a 0x49409188c50f2a))) (q (q (w 0x23aa3d4c60f0f52 0x1ea43e8846d17ee 0xc5c2178ce88f53 0x23ec462cc95082e) (w 0x24ac4c180b700c2 0xfd450f85ac92cf 0x2d4559845f0446 0x1cc4233847b0f0a)) (q (w 0x2cfe3ef897711d6 0x119c23d8d290239 0x25dc4758a950e62 0x35925abc7df13da) (w 0x6bc5ab85710b2a 0x14243ec860f167e 0x1ea44b38bf70b2b 0x2d45b48784967f))))) (q (q (q (q (w 0xb6447288fb0d5a 0x8fc16b82d3035e 0x1ea63d48967167e 0xb5c16a89351a55) (w 0x4ec2d748fb836a 0x1b0c30f8b3f8272 0x2d6c05480a30652 0x54a5abc3fd13f2)) (q (w 0x1ed2668cb5908da 0x3344434846d164a 0x14fc0438b7499d3 0x170c2f385ab0b52) (w 0x1c745e18c050986 0x23ac356873d0e62 0x239427e89771646 0x212415a826910fe))) (q (q (w 0x21a4236887d10f2 0xb642e1875690d3 0x6d42b88bc70af6 0x33444418ce910d2) (w 0x1f023abceb30a12 0x11ec06c8ec71d52 0x2a1447586db08ce 0x261c6f48a950e62)) (q (w 0x21a6088806f12ee 0x1eec3e08ea90f79 0x119c23d80d90f06 0x1cc454288eb0db6) (w 0x142447d8977152a 0x261e3ab87a90c1e 0x159c0f18b7b05a9 0xf2c191836911f2)))) (q (q (q (w 0x13f4591871d079a 0x28141448a4496eb 0x34cc5ba4a45840a 0x39545e1c3e716f7) (w 0x238c2768761007a 0x13f408e8093016a 0x119c4bb8731152a 0x170c5c54ce9948a)) (q (w 0x222c4278e3d137a 0x11ec472874b19d2 0x1e82674c47708e6 0x22e2694c77f0252) (w 0x29146948ce91d9e 0x183c0378b5908f6 0x34a64c387570f52 0x532695c0551a49))) (q (q (w 0x7e40b08d65841e 0x238c3cc803d03fa 0x35926f4c093016a 0xc7c1a189f51b7a) (w 0x117c2318417062e 0x2d64233847b1bd2 0x349c3ab87a90c1e 0x349e4c38d29035e)) (q (w 0x136a00ac01500e5 0x2d643308d298bc6 0x349c4c38bc705b2 0x32524c3ceb30f52) (w 0x13b4049811d066e 0x349e43e888310b2 0x13f469380571785 0x142430788fb1d16)))))))) (q (q (q (q (q (q (q (w 0x25dc3988a951106 0x23ee43e8a450eea 0x349c1e8805716f5 0x21fc67484fd11da) (w 0x1cc454a88830c1e 0x21f4522877512ee 0x2dee3d48757130e 0x2f1c2bd82d91665)) (q (w 0x23ec5bd81b50ae2 0x1ea43ab88e50e96 0x1ea64c388830a12 0x23ee3da8a851c01) (w 0x34dc36284c30809 0xb3c11982d90d1a 0x16ac5fa8223010e 0x170c4bb8731056a))) (q (q (w 0x296469681f8880b 0x101427e887f1667 0x9a447286ad180a 0x220c3d48807035e) (w 0x21f43ab84410a12 0x3ac2202ceb3130e 0x1d5e11f82d70362 0x30142f3829d1d6d)) (q (w 0x25dc46585c315b2 0x1e423d4c8e50d5a 0x1ec43e789878246 0x2d845ab87ce96f7) (w 0x2f0e05b8ed696c3 0x349e23d8ce99956 0x1fe4198834907ed 0x227c4fc8451089e)))) (q (q (q (w 0x24c6554d2d93f2 0x12dc7078d2d1bd3 0x23ac47686eb1196 0x54c23688dd12ee) (w 0x196c6938b589c03 0x349e2028e0111ba 0x23e45b0832313b5 0x24f24edc7db0fbe)) (q (w 0x21043fc86338c66 0x2374375865b16ae 0x12dc25a89770e62 0x34cc0fe4b5791d6) (w 0x276c5b0814f00c6 0x1bac0f08b570fbe 0x12d44bb873111ba 0x276e1e888eb096e))) (q (q (w 0x1f643f986331075 0x34b404989c913b6 0x12d425b8c811c1e 0x23b432d86eb1196) (w 0x78446e897711d6 0x48c3ce463388da 0x18cc0a949db8fb6 0x26f425b874e8c67)) (q (w 0x34cc0a683d1048e 0x7fc0e181f9034a 0x27b42f286610606 0x14a4293813b0616) (w 0x23943568977152a 0x36ea4f6c06308e6 0x18840288b57853a 0x1b0c16e82db0c62))))) (q (q (q (q (w 0x387437180071362 0x1f6476680e1127a 0x1fcc42688871076 0x53c0b0831f13da) (w 0x2f9420b83230762 0x3b5c22f8463118a 0x119c23d847308ee 0x239432d86ad16b2)) (q (w 0x18cc4c181e111ba 0x2c52028cd27080a 0x15ca318c15308da 0xe2403183cb18de) (w 0xb8474245738366 0x2d6472c847b0f42 0x18c42b988c5016a 0x183c2848d2700a2))) (q (q (w 0x3343f34051880a 0x2d62318c1370272 0xa6462e463388da 0x265c6ff830293db) (w 0xdbc36186c118ba 0x23943568c0515be 0x20bc3f3883d06df 0x2d8623b8473106e)) (q (w 0x1ef2637c19b1309 0x38463789db93b6 0x237437b80ff0d76 0x1d1c4ed4c6f8972) (w 0x3fc35d80e116f6 0x2d824edc8dd0dee 0x2acc1fa822318de 0x334423d8bc31da6)))) (q (q (q (w 0x101403788dd0cb6 0x31444184b6196b2 0xfd456f874706d2 0x20cc05a83d108be) (w 0x2d646a889bd08ce 0x31425bdc83d0972 0xfd456f89db06d2 0x196c1e88bc31da6)) (q (w 0x12e423d88dd137a 0x2dec319815316b2 0xc0a4edc40516c2 0x2e2c36085e318ba) (w 0x301456f89bd0722 0x23943a586ad0972 0xfd45b0c47708e6 0x11ec4198bc31da6))) (q (q (w 0x1f9c46e865b16b2 0x1bc2ab8837105e 0x31be10183ea96f7 0x16dc2bc81931309) (w 0x2b7c1b48ab30446 0x196c5e18ed307ea 0x11b40a9847b11ba 0x1444ed8b7b16b2)) (q (w 0x165c2ba4b7b880a 0x6cc1c48d8118a2 0x20c425c8a108b2f 0x165c0d98d2b0eda) (w 0x28461098eaa8b2f 0x1b6a599c1b31665 0x38ac3c280e10972 0x11b423d81531306)))))) (q (q (q (q (q (w 0x2ccc6878597162a 0x276c5bd8a111272 0x146202860f00a2 0x1d3a2cbc4670239) (w 0x30142f38605038e 0x130c2e182e11736 0x23943a5873d0d5a 0x276e47688eb072a)) (q (w 0x20d443e87ef1092 0x2c560a9846d1106 0x2dee109816103ed 0x301469b84771b31) (w 0x1ab417087a91736 0xa7471c4c5191ca 0x71c2398477098e 0x301469b82ff0c0a))) (q (q (w 0x170c1708b9b13b6 0x1d2c35687ef1092 0x20d4441887d11ca 0x382a4edc40500a2) (w 0x80c62e89fd0d8a 0x23ac5cd84c3180a 0x2394356846d11da 0x2124362c8dd0dd6)) (q (w 0x168c41a87ef10f2 0x33461a485269903 0x1fbc424874f1c72 0x81c09487749a4f) (w 0x7fc667814f1a4e 0xbfc5b4829d0f2a 0x2a1426384c3180a 0x23b45cd86ad152a)))) (q (q (q (w 0xb84472897711d6 0x11b4640806f1a5b 0x320641a887d02a6 0x80c1f581e31a4d) (w 0x301426182ff0402 0x1ab443c82e11736 0x18a44bb8a9511ca 0x23ac47683950c16)) (q (w 0x349e43e85a304d2 0x31742f18b110c0d 0xb845cd8c0505fe 0x11dc472874b0d5a) (w 0x21240378d271b03 0x349e41a87ef10f2 0x15ec20689370b41 0x18147698463136e))) (q (q (w 0x11ec0ff85e31786 0x19843a5865b08ce 0x239446e8d2d1736 0x28444c187d305c2) (w 0x20d44ed8c811a4e 0x1014028887b10fa 0xb433d40518c1e 0x19ea49bcc03080b)) (q (w 0x1ea443a49b78716 0x113c673886f0fda 0x214c3fc899c90df 0x27f24edc5c3150e) (w 0x16b41a888530ff2 0x1cc447689db0bce 0x80439e8e0f12ee 0xbfc14c89970406))))) (q (q (q (q (w 0x7e24edc8e50d5a 0x14f461649fd9ba2 0xb52616c5e70c0a 0x88c4ed4405880a) (w 0xb416a82d705b2 0x12ac25683f5070e 0x14403788eb0966 0x6bc01389fc93b7)) (q (w 0xb6447584b3095a 0x276e02889db188e 0xb643038d99132d 0x211c4358cff180a) (w 0x11dc23684050fda 0x1016472874b0d5a 0x1dfc0e582190029 0xf445228613138a))) (q (q (w 0xfd425989bd0b2a 0x8e425884ad1256 0xb400f80250446 0x183c16a82d30352) (w 0x276c20289770e62 0x2674432401580a2 0x88c2d688530ff2 0xfd41c3802d05ae)) (q (w 0x12cc28984ab095a 0x1cc43a586070c0a 0x80c2f188e512ee 0xb644cb82ff0402) (w 0x1bc47286ad002a 0x39e200ac9db00a2 0x12b425989bd1a6e 0x34ac4fe8063004e)))) (q (q (q (w 0x5462382d9035e 0x21ba00ac0510c1e 0x383c46e86eb1bd2 0xfd403788e50e7a) (w 0x2da42ff88f48397 0x239435688eb053e 0x1e3c3c38c50880b 0x10143c6879b0f42)) (q (w 0x239439e8e0f016a 0x5403781cb1956 0x2fcc6028d988397 0x12aa202c7f31076) (w 0x14447584b30396 0x16b658b87268397 0x20ec4208cad1079 0x1c9e75f860705c2))) (q (q (w 0x12c425683f50966 0x1cc4472874b0d5a 0x314441e47ed92ee 0x4e4185850f09fa) (w 0x3602437c6130b52 0x210444988530ff2 0xc2c2878404938b 0x1c9c4e285a910de)) (q (w 0x1d2c35684771d7e 0x1c9e4bb873111ca 0x2d469b82e11cb1 0xfd42558ed30966) (w 0x11b40a989c50e4e 0x27161c584b090df 0x1d2c3568ebf0c05 0x15bc256857b0966))))))) (q (q (q (q (q (q (w 0x72c437838b11ca 0x14400a806f0a12 0x18846be89968397 0x4ec185868714ae) (w 0x12ac1a883f517ea 0xa6414e85e71c1e 0x2b6439e874b0966 0x170c47288eb11da)) (q (w 0x53c6688b1090df 0x64c0cc81f7027e 0x17ec2f083690aca 0xbfc61684ad053a) (w 0x1c7425983d1180a 0x1ab439e874b152a 0x2c8c47588ed03fe 0xb845cd88e512ee))) (q (q (w 0x224c42987f9114a 0x16b44378841113e 0xf2c2058a3e8acb 0x15940e545ad9212) (w 0x15963078051002a 0x20c43b6804514ed 0x7e40ff8b9b0f96 0x9c01683871a4a)) (q (w 0x2ccc3f6486f86d2 0x237436b886f0a12 0x159423681531306 0x183c02880150396) (w 0x54c1958404802b 0x1b1441841cb860a 0x72c1c383050fd6 0x1bac707844b0692)))) (q (q (q (w 0x23ac47686ad0e7a 0x11b424c88e511ba 0x21ba202c06f02a6 0x1bac22780931392) (w 0x3acc0a988dd0dae 0x54c23684050c1e 0x12b41fa84111d66 0x14400a85a30956)) (q (w 0x141c2668b66880b 0x117c4e280b71cde 0x11ec32d81530822 0x23ac46e846708da) (w 0x12cc02880151d66 0x28fc1e34015880a 0x378c20d845e80a3 0x23ac233846d08f6))) (q (q (w 0x3d40778a8500de 0x23ec441440581a6 0x10642ca88690acb 0x3d40778405150a) (w 0x2f0c0a94405802a 0x1b16236847b1da6 0x212443e87a91105 0x239439e8b591c1e)) (q (w 0x11ec67481528f53 0x237432d87a908da 0x34c202806f0c62 0x24247244405802a) (w 0x18c45f485948c63 0x34ac54284f512ae 0x8c01480f501de 0x183c20280150056))))) (q (q (q (q (w 0x11b44f487b28c63 0x1e844b08a5c8f53 0x1ea422f80b50f2a 0xa40778a0103fe) (w 0x11ec2338405002a 0x1b6c2b246318c62 0x3bc5428595150a 0x34c318841901ea)) (q (w 0x2d6458a4565802a 0x2d643e945958aca 0x399c383890b022a 0x231404980b7016a) (w 0x34ac069859515d2 0x183c00a8029080a 0x2d445a8ea08b2b 0x54c57488c51786))) (q (q (w 0x34ac2ca846d08f6 0x183c20280150052 0x2c943de44058aca 0x38b41708b2d0336) (w 0x16561e88a988acb 0x1bc69588ed1c92 0x34c01480f10aca 0x4ba318c0fb0acb)) (q (w 0xfd4393806f1a56 0x11ec069841b1da6 0x3dc078802908da 0x183c20280fb0c62) (w 0x293c00a4405802a 0x8d2202c4050a12 0x375c3ba441b8376 0xac01189088c63)))) (q (q (q (w 0xa457b85da8e4f 0x101400a823f160a 0x2d6464047a98a0e 0x1ea4202815308da) (w 0x21a65ac8d268fdb 0x1aea452c4050f52 0x242c5e186bb8972 0x1fb400a80d30c16)) (q (w 0x11ec3d484051a4e 0x2a646ec48a5914a 0x23ac37e83d11bea 0x20d247dc8e511da) (w 0x242c5e186bb1736 0x7fc47d847b0c16 0x8c0148d2b03f2 0x22943f6801501a6))) (q (q (w 0x159235dc7a90c1e 0x12cc253456588da 0x1ea42b281528fdb 0x39ec30780150d76) (w 0x159620285070d76 0xbe40a18a3b1815 0xa407789bb13f6 0x21a235dc23f0056)) (q (w 0x5435d815308da 0x2aca3d4c4050aca 0x242c3628bc30b6e 0x2d6423d8a4f0c16) (w 0x15943d486bb1a4e 0x3112362c015080a 0x1ea601580230052 0x159430780150d8a)))))) (q (q (q (q (q (w 0x38dc0e58bce8d8b 0x12cc7318e0f094e 0x23ac465898d0d6e 0x54c23689770c16) (w 0x164c4b141cb99f6 0x136418b84370e9a 0x160c0e58411094e 0x8c01480f10aea)) (q (w 0x5435d806f0056 0x1b1420285650c1e 0x10161e885a08397 0x542b287a90395) (w 0x13943e740158c1e 0xf9c60b41cb8fb6 0x164e27e8d008acb 0xf3235dc9f709a1))) (q (q (w 0x33144fc46c587ce 0x18409080930162 0x33d2434c8771496 0x26344ae886912ce) (w 0x221445689771672 0x210a434c015102a 0x21a42d18eb3027a 0x225c42a8781040a)) (q (w 0x4f600a8815110a 0x24ac3e18cc51615 0x4f40298125024e 0x2d6209ec015110a) (w 0x260c4e480b1198a 0x4f600a8885027a 0x21a6421862b1029 0x229649b8a831805)))) (q (q (q (w 0x19ec228838719ad 0x24ac662809310ee 0x1e0402981270242 0x23744cb86eb040a) (w 0x23ee40a88a505b2 0x184249bc8690f01 0x113c62b83310802 0x21dc3288c5b08a2)) (q (w 0x1f0c3d18cc50126 0x49409381211256 0x1ab4375893700a6 0x23ec42188e511ba) (w 0x225c42a87fb115a 0x544508815027a 0x1e041028b9a91f7 0x2dc6af4937802a))) (q (q (w 0x5449b884292cf 0xe1c58e8866926f 0x48466280930fc6 0x21dc49b8053024e) (w 0x205447d8eb312ce 0x5409e88a11132 0x24de2008e3e91f7 0x114422783310652)) (q (w 0x23b447586eb072a 0x21543fd88ad11ba 0x24c43b88a1112e 0x260c4e480b1198a) (w 0xb417089fc8663 0xcc43ab87e31086 0x21dc04980b1198a 0x23ec4c1805f1392))))) (q (q (q (q (w 0x1a8a09ec13d002a 0xcc66f388770936 0x219c4628093128d 0x34cc5ba88a68d47) (w 0x1a8c1f380570aca 0x183c52287810662 0x196c3f08885115a 0x5409e88a111ba)) (q (w 0xcc470688428663 0x205409e87e1110a 0x13a44334331802a 0x21dc33d8369070e) (w 0xdce1f3837289d3 0x16bc27e8d83114d 0x325455983f50446 0xdcc43389470126))) (q (q (w 0x22b4522878109d2 0x1cc446e86d70cb6 0x13a6450881512ee 0x3a1c0f782291945) (w 0x1a0444b8855145e 0x1a8e42188150c16 0x1a8c1c58e7d0d51 0x45c4cb80dd0402)) (q (w 0xdcc433804f11de 0x13a442188690f02 0x239432d86ad0e96 0x21543fd860f11ba) (w 0x205409e87e1112e 0x5445685091142 0x88c66143318662 0x229c1b482c50946)))) (q (q (q (w 0xf9c2b283cb0a0e 0x364c01e878110ce 0x210c070893d1aba 0x196c37b86291d66) (w 0x1f8430788dd0c16 0x22141988815027a 0xb8437242c5802a 0x384c4cb44e992d6)) (q (w 0x1e0401e8205022e 0x22641c383731906 0x182c34088dd0cb6 0xe2c71785788d47) (w 0x64c51781e30656 0x8046af83eb10ee 0x19844cb809302f2 0x1a8c43388ef128e))) (q (q (w 0x182c32d8a950c52 0x21543fd88dd12ee 0x168c40a8899112e 0xcc41628eb31086) (w 0x1f84450860f04d2 0x3ae2162c015027a 0x7fc10789971a22 0x6bc508889913ea)) (q (w 0xcc436a88668663 0x22140d78d2b0f02 0x24241fe8bf88d47 0xc8c47c46a990ee) (w 0x2f9422a814f08ca 0x2a5439886a9023a 0x23744bb80930dee 0x18c45384fd1632))))))))) (q (q (q (q (q (q (q (q (w 0x142445088990ae6 0x47642180e1115a 0x31e40c98593114d 0x1d4c3c082151a56) (w 0x2374591865b0e3a 0x210c070811d10ce 0x1f8445088850d46 0x22b430782c5027a)) (q (w 0x2d42cb411d802a 0x34ac74987731c92 0x22640d783311a46 0x1cc454a84fd1422) (w 0xcc620388a712ee 0x16b41e886e90951 0x15ce1c380630796 0x33cc1978d770e25))) (q (q (w 0x5e4667814f11f2 0x2e6c33086e303fe 0x210c2b9886705c2 0x13f44bb8a950662) (w 0x22b408e8407114e 0x226442a87fb0a12 0x5409e87e11142 0x2ba08ec60f058a)) (q (w 0x1e02057c5a300c6 0x242c0c987531a56 0x13941b886f91ada 0x38ac733433181c2) (w 0x13a46958cf90dfe 0xcc445381b31272 0x389c22280af10ce 0x9a444280e10972)))) (q (q (q (w 0x210c1708a110fc2 0xa82057c60f002a 0x2cbc3048c55038e 0x2abc25688770966) (w 0x1d2c0ff817910de 0x2e6c33086d70d5a 0xb843f088dd11ca 0x4743ab80af1086)) (q (w 0x543078269058a 0x23fc16040af827a 0x47635a86a705fe 0x24aa09ec3851905) (w 0x3dc59b42c581f2 0x11160d782d68663 0x43a274c1ff199d 0x3ec33d45738122))) (q (q (w 0x16b653c81208b2f 0x19ee1c080fb0959 0x29f411f80f5137d 0x6360c68a708d47) (w 0x3642354c3870b2d 0x89c49646e39336 0x24b40ab889c8dd3 0x22ba37cc8111052)) (q (w 0x6bc63b4757994e 0x20461d0838c8ee7 0xec4ea849f1101 0x21a601d8df2902b) (w 0x1f4c3e787470fb5 0xec070849e90df 0x23ee1708bcc91df 0x13da036c06d1ce5))))) (q (q (q (q (w 0x23ec3c249398076 0x21a247dc03b0fc2 0xb9c6b6496785c2 0x1f724cdc03b01b6) (w 0x1db2273c88109ce 0x381c69c49bf824a 0x276e06d89c58076 0x13424fec2e11389)) (q (w 0x261a522c315062e 0xb843068867179a 0x261e01d84d50966 0xf5c0238a6509ed) (w 0x26545f74a4b8076 0x48c4c1803b12e6 0x13524cac4d5020e 0x18344ca4a658246))) (q (q (w 0x1dbc4ce8780932b 0xec17087670eee 0x8141018201024a 0x13544ca806f168e) (w 0x261e01d860d130e 0x2d1a4cac0e11389 0x269c5e8499d83fe 0xec59188eb0cc2)) (q (w 0xec0ab872294e3 0x14141d486ba8e47 0x315439c46bb8e1e 0x269c21283d307aa) (w 0x136c5ac89bd0d6e 0x1c3e01d860b1646 0xec1eb86950ea5 0x2d45cc8ade8d2b)))) (q (q (q (w 0x1f6c47d896706e2 0x12cc17089950f9e 0x25a447748fb8c1a 0x178449848ef81c2) (w 0x2e2419781c70a46 0x173430484df14d6 0x269c4ab8a9501c6 0x271426d8adf0d6e)) (q (w 0x182c59188dd12ee 0x1f143e787e10fb2 0xb8447787d50f9a 0x15d427d81930076) (w 0xe3c1d483a10ade 0x1d341fa843109a2 0x12cc47d85570d76 0x38e3068987148a))) (q (q (w 0x1f4c44282e114e1 0x261c259860d01c6 0x23be1b888a281c7 0x276a47dc03b1bd9) (w 0x48c75a493185ce 0x271407082b50fba 0xb8401d860b0d6e 0x38c25984d51156)) (q (w 0x52c28b85da92d3 0xa4c0aa8276930f 0x25a407188808527 0x49427387da92d3) (w 0x275443187bf11f6 0x27f4591893101c2 0x1aec01d80e30966 0x1774387886289cf)))))) (q (q (q (q (q (w 0x1d341fa849d060e 0xb8401d8b2313aa 0x139c52285a30966 0x3412273c0e312d2) (w 0x25ac372470f8556 0x220247dc6550dcb 0x26f2071c0e309ce 0x119c5ac44e78076)) (q (w 0x25a62338b169263 0x18b2071c03b01c6 0x271623389958966 0x255c4538b130f39) (w 0x276e01d88dd0e8e 0x27f601d8a5f11d5 0x145c0a2851917c5 0x29e63a388a294d7))) (q (q (w 0x7ea53ec1230f31 0x262c08a4a83842a 0xa6430c498b8076 0x2c2e4b9830295ef) (w 0x265a589c03b09e9 0x8fc40449978076 0xec5b24809960a 0x1e7c1478828962b)) (q (w 0x1de40ab876a962f 0x2cbe02f802e963b 0x183459781af1d3d 0x1db41b88a4a965f) (w 0xec418883d00de 0x9432281209497 0xb4c03d82231452 0x292c351860d05aa)))) (q (q (q (w 0x27f2322c03b165e 0x48c09286450c1a 0x43440880e30966 0x42e26a810b020e) (w 0x20c43e586d50ed9 0x369474f46459b4a 0x38c25986450252 0x191608584d5021a)) (q (w 0x38c3228da51069 0x1b5626a860d021a 0x45c62e809918b1 0x1adc48583031ce2) (w 0xa7c17584f50e0e 0x1e344218a711cb2 0x20dc41787cb1c9a 0x18b2408c03b0fce))) (q (q (w 0x7fc4f74b2f9caa 0x5324f7c03b00de 0x27bc0d4858f1972 0x64c11e823f14d6) (w 0x1a9452582d505a6 0x43407184b300da 0x42c03784d5020e 0xfd44ed406d8076)) (q (w 0xb4c11f8b01165e 0x12cc03681291022 0x1834083810d01c6 0x1b54085806f09aa) (w 0x28143ba406d8076 0x207c4fe82910252 0x1b441a888517fe 0x12cc30686d500de))))) (q (q (q (q (w 0x1354083810d01c6 0x1b601d89690076 0x1274272804101c9 0x1bf43698965077a) (w 0xec1b883d709ee 0x39601d8b708083 0x1f343e280410ec9 0x11cc59440418fb6)) (q (w 0x315c06f8e4e820f 0x11dc17586db06de 0x23ac3308af508e6 0x21843e78e351036) (w 0x216c42287eb10ce 0xec03785a30882 0xf041fa84608217 0xdbe01d83710e8e))) (q (q (w 0x2d84230c473173d 0xdbc3fa888b114e 0x196c049811701be 0x119c1a783d312ba) (w 0x2ce446e84ed1bfa 0x168c22088eb137a 0x1bd21b7c03b009e 0xec22f846307ea)) (q (w 0x24440148bfe89ef 0x20c43a3883c8b1f 0x1b6e0868da48dab 0x1bd609189db165d) (w 0xfd4437836f0215 0xec037850716ce 0x20245b383f50dea 0xfd432286d50a0e)))) (q (q (q (w 0x135407184b316ce 0x1834036850713ee 0x15040e48b7c8217 0x17a45958607046e) (w 0x16ec2ed85c1048e 0x24b413b822300fe 0x55c4d3873d0c46 0x2c8c47289770522)) (q (w 0x1b6c4038809103e 0x27dc2d184b3110a 0x21f441a87ef10f2 0x141c085860d0076) (w 0x1b626a80e300da 0x1b6c41f410b8c1e 0xdbe0b18dcc8393 0x135403680e30391))) (q (q (w 0x1916023877c8393 0xc0c35688d503d6 0xabc5808125151a 0x26ec2d985f90512) (w 0x64c0378c011a1e 0x163c5d981a90076 0x20fc22e852b10c6 0x38c03684d50392)) (q (w 0x340445146d58216 0x64c27a86fd0e36 0x119c27d80ef05aa 0x23bc1e044f58076) (w 0x13d443146db8076 0x135441f86d50966 0x374a27ac0e300da 0x135441f84f50b6e))))))) (q (q (q (q (q (q (w 0x135408680e300da 0x7a4144819089eb 0x1c1c35b86810606 0x5342a78da91272) (w 0x2a3400b81930352 0x48c09282d5043a 0x5e01d806f01d6 0x2c042da8db50bf1)) (q (w 0x164402041918a9e 0x117c1d58093151a 0x16d40a78181030a 0x64415785f90a6a) (w 0x940d4814d0a9e 0x12cc07782d305aa 0x5c63e831d01fa 0x12cc41f886318fa))) (q (q (w 0x163c01d806f063a 0x13444e2810d107e 0x29140e484f513ee 0x1b426a80e30216) (w 0x29e200bc06d1102 0x6463a6804187ea 0x6442f780410b71 0x42c25988630a0e)) (q (w 0x22040368017148a 0x29946a8401780da 0x10607188430966 0x1b0c3338d1914ad) (w 0x23ac1e984731362 0x1043e58661137a 0x25dc4ab8a9509be 0x12cc40b829111ba)))) (q (q (q (w 0x20c43f385570b46 0x20ec421882f106e 0xec07180170d76 0x5601d80148083) (w 0x210c00b86bb0082 0x10dc3a6404181c6 0xb64511406d8862 0x2ada085c2ff03fe)) (q (w 0x34c52d41918522 0x1d341fa85b7093e 0xec59189d50966 0xea41d0856f1262) (w 0x10426a806d09a2 0x10600b86bb148a 0x7260ab8d570fb1 0x38c0f4c60d107d))) (q (q (w 0x55c41440418082 0x6d402042af913a 0x13441d483a10aea 0x5c35d8a4500da) (w 0xe840da85748083 0x1aec03684d10752 0x38c41a8017148a 0xec4bb40178082)) (q (w 0x38e01d8af48083 0x1bf2085c10b0605 0xec38143ab9ade 0x13d61b880e489ab) (w 0x28ca2c8ca8710cd 0x88c34f45b58076 0x59c53082870512 0x45601d81148b73))))) (q (q (q (q (w 0x112a08cc03b0231 0xec27c444b8076 0x45e01d811689f3 0x127a250c03b0941) (w 0xec24e449f8076 0x13ce01d84f2893b 0x114a228c03b08a1 0xec22744538076)) (q (w 0x128e01d84a2889f 0xef2226c03b0899 0xec1df43bd8076 0xeee01d83ba877f) (w 0x252a1e0c03b0781 0xec47145ef8076 0x1aee01d88c88d3f 0x2b5a36ac03b13d1))) (q (q (w 0xec56c46f58076 0x1c6e01d8afa8e07 0x2d0a403c03b1681 0xec47a48098076) (w 0x182e01d860a9023 0x2372464c03b1645 0xec59c48dd8076 0x33601d80cc91c7)) (q (w 0x2382472c03b1781 0xec59848e18076 0x23be01d8bbc91d7 0x253a3aac03b0ea9) (w 0xec5e648f58076 0x1be01d806e9263 0x23b24a5c03b1845 0xec4c248ed8076)))) (q (q (q (w 0x230601d88c0929f 0x2fd247cc03b11f1 0xec46c49698076 0x25c601d897091b3) (w 0x2caa33fc03b0cfd 0xec6a449778076 0x26f601d8d36930b 0x2e3a350c03b0d41)) (q (w 0xec4bd49c58076 0x276e01d8ac092f7 0x32da377c03b0ddd 0xec70149e98076) (w 0x1cfe01d873e93df 0x36da334c03b0cd1 0xec70e49fd8076 0x291601d8b2c9467))) (q (q (w 0x3702525c03b1b65 0xec5844a5b8076 0x29ae01d8e5a94cb 0x194245fc03b117d) (w 0xec70646518076 0x126e01d849a94f3 0x2e8a4c9c03b1325 0xec49d4a878076)) (q (w 0x29de01d8a769277 0x39d255bc03b1d11 0xec5284ac18076 0x2b5e01d8e6694a3) (w 0x3812473c03b11cd 0xec7384ad98076 0x2bee01d8b2495eb 0x28124a6c03b1299)))))) (q (q (q (q (q (w 0xec58f4a058076 0x2c2601d8b189603 0x1f8a4a3c03b128d 0xec05747e38076) (w 0x2be37b88dc8077 0x1f2258cc6eb08a1 0x114a371cd4d0dc6 0x12540fb498f931e)) (q (w 0x4544618d54892b 0x2c8e0a78cf2963f 0x15e2592c0450231 0x25d2594c1b11a2e) (w 0x2e0c1df4b2b86f2 0x2cbe46d8938965b 0x11e623a84790d85 0x19fe1b8819b0cfd))) (q (q (w 0x45a598c95909f1 0x254e06b8953116e 0x1f0259cc0570799 0x2d0e25d8b418252) (w 0x24e25a0c0d91681 0x344a5b0c3d3096e 0x97e141845f04be 0x187a5b2c0d7022d)) (q (w 0x3cc6914b71812a 0x2df60c48d9c96eb 0x2e0e20f80851425 0x10ae21580771425) (w 0x1f400681751935 0x46408b81ed03d6 0x93e127890b0d02 0x7b403e800d0c3d)))) (q (q (q (w 0x22d446a8947022e 0xa9c39948d5809e 0x24e2399c1650a96 0x93c18049d393a6) (w 0x452127c6b70606 0x1dc08a4b898cb6 0x384203bc095018a 0x17e25c7c6b70d02)) (q (w 0x2d74142425f84be 0xaac231825f06ba 0xc8c2284b998912 0x2e7e485860a9737) (w 0x31225d1c05f18e1 0x269c4644bb381ea 0x15560a18554977b 0x10ec12e80d10121))) (q (q (w 0xb54169801f021e 0x7fc4cb40d181de 0x10ee0cd80cc84bb 0x2b2a5e0c2d9132d) (w 0x12721adc36106b6 0x276c37f43618972 0x7dc33281fc93b7 0x19960d7827f1a22)) (q (w 0x5325e1c99108a1 0x2f360d78a75149a 0xfca5e7c1670a75 0x2aa40fc4bd180e2) (w 0x2fe61fe84d497eb 0x128a611c4fd114d 0x242c08b4c2d8de6 0x69c6384c458db2))))) (q (q (q (q (w 0x18c67641a7829a 0x34c24f4c49836e 0x31c60128cec98a3 0x20fa63ec6fd09e5) (w 0x8b441f4c8185a2 0x34cc031802e9937 0x20b2653c3871532 0xef2656c7a3013e)) (q (w 0x30b449e4c45988a 0x35bc5bc4cb781c2 0x32e6021811696f3 0x1a7a661c3fd093d) (w 0x25b41614cd1807a 0x335e06988e092db 0x139a673c04300dd 0x2c7c41a4ce987a2))) (q (q (w 0x1cc40204ab7956e 0x33d62598938963f 0x14ca67fc1b10215 0x148a1accb4f06b2) (w 0x1bac46e4d198652 0x2e265c486989a4f 0x182a696cd2708a5 0x2ac4704d378d36)) (q (w 0x237432d81169a73 0x23226a6c04f1a93 0x38642514cb5996a 0xc944ea84bf097a) (w 0x1c144648747065a 0x143c4b4432586e2 0x4ec2b3432d8a2a 0xc1419244bd826e)))) (q (q (q (w 0x12f41fe8705065a 0xc961b888c90e3a 0x2c4a196c95d11c5 0x22dc08a44bd8972) (w 0x50c0a3821a897f 0x86e0278116828f 0x139a382c72111c5 0x1fc30d4d558976)) (q (w 0x3576125861a9aaf 0x2e326b6c4bb0941 0x88c65d4b8d82fa 0x35f614a88109977) (w 0x23b26c0c2911629 0x8144cb4d9187a2 0x7c60f883cc9b33 0x2bb26cec2d91629))) (q (q (w 0x20c0734db38a42 0x36de25c84e69b6b 0x36ee17a82f30299 0x209c1fe83710945) (w 0x18226e0c81f1036 0x15f43a44dcd977a 0x139c31685c90afe 0x35bc3a586070c12)) (q (w 0x1c0cc8a148e93 0x196c47081170586 0x3746464896b11ba 0x374e234846b0d85) (w 0x139a6a4c03d1a91 0x36c6b64dd78996 0x376616f8a449adb 0x2c6446e4de381b6)))))))) (q (q (q (q (q (q (q (w 0x28526f3c32b1633 0x5ec00181c304aa 0x31c1818077018a 0xb846e640778232) (w 0x25de2e1897682f7 0xbfc103820915ed 0xf6c4d84dcd8602 0x9841414de987b2)) (q (w 0x5844488d111ca2 0xa0c1448db29bdb 0xbd43df82c91b67 0x336c3a44df39bda) (w 0x16bc2d583f50b96 0x5f414482830446 0x1cc435b852505fe 0x10430586d5152a))) (q (q (w 0x1fdc42888a309fa 0xb6444e814f111e 0x14242b888a90f7e 0x73c17a8df31576) (w 0x1d260b38ded03b6 0x30a44394ded988e 0x23e45fc84d50646 0x2ca43df88a30982)) (q (w 0x53c07d80ef1102 0x22a46f680d3113a 0x1d2448881670a12 0x34444dc4c298346) (w 0x1d240b088911852 0x26e614287499bda 0x7dc51e81d51ca1 0x6bc3a48c2984c2)))) (q (q (q (w 0x8c62349b99372 0x1d240d789b903fa 0x1de03b82fe8e93 0x7d24dcc0f50889) (w 0x1f7434f803d035e 0x6243a4827d0126 0x37b601182d683eb 0x1d2413d89b903e9)) (q (w 0x6bc51d41f59ca2 0x30a416841f583ea 0x9f413d81f50346 0x9fc47841a38e92) (w 0x1d2413f89b883eb 0x23c60d7805f03fa 0x7fc62382d90bdd 0x7f40fb81f5007a))) (q (q (w 0x68c3a480930502 0x68e47887dd035e 0x1d2413f81af1bd9 0x12fa0fac9f30346) (w 0x7fc16b830101a6 0x6bc04982d903ea 0x68c3a4827f0fba 0x9fc0d782d111e2)) (q (w 0x1c6a0d1c1a30e92 0x1c142b341f58126 0x114470b87d2897f 0xa44421470596b6) (w 0x2204070883e8e93 0x26e61cd858091e3 0x3324f9c5c30b55 0x4643ee40cd845a))))) (q (q (q (q (w 0x84c63f4a3b9216 0x32466488d3c9853 0xc1c1858561109d 0x37ce2908bee9bdb) (w 0x45a6fecb9f1279 0xa2c14682dd1b0a 0x2de44cb890b014e 0x1862700c60b0d3e)) (q (w 0x44c61382c105b6 0x201c6bb8dc69c07 0x18a455a8e0311c2 0x6cc2bc4ab58c16) (w 0x12c55a4e038712 0xc0c70082dd051a 0x2ad66b786ad0602 0x2da26cbc3851b2d))) (q (q (w 0x26c35d4b319662 0x6044864e01851e 0x264a702c1b103f2 0x28fc0334e07851e) (w 0xa8c72b406787d2 0x13c1e043e9854e 0x2e561b48b949c17 0x383615182390505)) (q (w 0x3846055898f101d 0x289e2568a270961 0x386614182230d41 0x333c0ff8bc1188d) (w 0x7da70ec27f0046 0x2dee11c8b7b1aca 0x257e180895f1b0d 0x113a713c46f0ec1)))) (q (q (q (w 0x1044c6862d19be 0x38de0d78b7a9c5b 0x122e5f6848b0175 0x10fe6ea843f0bb1) (w 0x265a2ecc0b11d29 0x3a544fc4dd5951e 0x220443988dd0dd6 0x1834049823f1152)) (q (w 0x218a71fc0b1016e 0x28d444e8e951bce 0x2c413f809302a6 0x26dc30686a90a16) (w 0x3d405b823f1c7e 0x38fe2198416936f 0x15d2724cdf70601 0x13b44314e4f8706))) (q (q (w 0x27647054e578fba 0x24c72b49d9928e 0x6bc70e81fc9cb7 0x183472d4e1d84fe) (w 0x396e4db8e1d00de 0x1ba733ca8d132d 0x23843ee4e579cae 0x13f44544e6f81a6)) (q (w 0x12e44944e718a46 0x10454a8e3d1ce2 0xb8c22084e70646 0x5341e783d10a9e) (w 0x6d40168d331906 0x8fc01282cd0352 0x14f472d860d0472 0x303c09642cd8a32)))))) (q (q (q (q (q (w 0x54c05a8ca506ce 0xda41c3888109c6 0x2ce41e5832306ba 0x1f7452d877d00ae) (w 0xb5416c80931152 0x142c27383d11532 0x3ec0778a84825b 0x22043ff87be85c7)) (q (w 0x4b425984b90996 0x76c16a412d80de 0x153c1e7814d0046 0x15d470485090a56) (w 0x1464166812d0712 0x183413f8239047e 0x4b670e8e5b136e 0x6d40498e6f05a9))) (q (q (w 0x15c10e80ca859b 0xb244fd802f029a 0x14e419f80bb059a 0x382428d81dd0a12) (w 0x8fc0da83890aea 0x183413f827b0472 0x4b44db8e1d1cb6 0x77602b8e668197)) (q (w 0xbc01a803307e5 0x1bc0ee88b30796 0x7640ee802e806b 0x1bc72d803514da) (w 0xb2416c860d1c3a 0x165c6898c24806b 0x12e444041dd96ee 0x17045de821d8c0e)))) (q (q (q (w 0xdf4448848b0bf2 0x9ec16c8035070e 0x18344db8e5b025a 0x2a641718ce8806b) (w 0x10fc54284e68593 0x7741e884590bf2 0xb469983cf1212 0x8e416a8025003e)) (q (w 0x4b4285853504f6 0x9fc72d80cb0592 0xb1c01a40cb847e 0xe2428540358196) (w 0x17da065cca5152e 0x1d8a096c1b5149e 0x7fc5bc41dd85e2 0xb1e0d8857084f7))) (q (q (w 0x3862164c4b909e9 0x12e44f742cd8126 0xd9e08a87dc86bb 0xfce0c18a0f0299) (w 0x278a21fc1671469 0x2dc6ef84e38366 0x278c39344f580ca 0x1c454c45978052)) (q (w 0x3aac0a647ff99de 0xf3c1cf83cc9253 0xb3616688e0873f 0x2d424dbc0350509) (w 0x27be11f85db01f6 0x3834049802d0fc5 0x1834433885708da 0x1cd2607c0fb1576))))) (q (q (q (q (w 0x73c6078d0f054e 0x3ec2828abb17fe 0x18344f78867002a 0x1ec417a858e8e6b) (w 0xa2415386691a1e 0x303e236862c93df 0x216425c886710ae 0x112a39ac60d0e6a)) (q (w 0x26446b4832307ea 0x351435685c1123e 0xbd41798b6915de 0x8fc00a858f05b2) (w 0x1e4414f86690f62 0x219c42b846d0e6a 0x104457c47358c1a 0x24c425984b910b2))) (q (q (w 0x19a43d8858f05b2 0x15da48fc47b053e 0x176c14389ef0a62 0x1e447158d05016a) (w 0x219c39a8015123e 0x2aca2bbc60d047e 0x2d4153814d0f26 0x543d18e2b1a0a)) (q (w 0x1cd611f89871872 0x24e248fc7270075 0x3ec1e8888513b6 0x276e0698a9905c6) (w 0x2f6412d82a70299 0x28fc1e78ac70a62 0x34cc0e78025005a 0x163c16c89db1576)))) (q (q (q (w 0x54c662846d123e 0x8fc4c384670e6a 0x33ac55c49ef8c1a 0x2b1c191853102a6) (w 0xf4451f83cf152e 0x261c6998025005a 0x26925b4c60d047e 0xc8c2988ab90126)) (q (w 0x2a5c1e78ac702a6 0xac01183d1147e 0x2da416b8a9905c6 0x27bc306823f130e) (w 0x141c0d886d0934b 0x2d446985db1566 0x1e8c48f87351c56 0x8fc4c389a5002a))) (q (q (w 0x34cc68f46d18c1a 0x10e42178d688e6b 0x261c39a8c39147e 0xf445984439847e) (w 0x8fc2c7873505b2 0x1adc61749a588f6 0x1e044fa870700de 0xf441f3859f09f2)) (q (w 0x26942c7873505b2 0x10e4662860d047e 0x10e636880c10c1a 0x28fc4ed8e69158d) (w 0x542c7873505b2 0x183411f89870872 0x15de43184398aee 0x2f642c782891b39))))))) (q (q (q (q (w 0xf4448989388b3f 0x22d41b346d18dfa 0x3d407780d30da2 0x24c11f873501f6) (w 0x141c22d8aa486cf 0x532368c3cf1212 0x14c42dd8b510a3a 0xb41e786d102ca)) (q (w 0x2aec58681cf004a 0x163c11f859f06ce 0xfcc68789b286cf 0x60c11f8abb039e) (w 0x1e4c55843f384c2 0xf3c2f885311a1e 0x9841f9802b0046 0xd9c14382830306))) (q (q (w 0x10e42bb823f0b1e 0xa1c1f98bfe84c3 0x28021b3c23f0506 0x11b458942cb8596) (w 0x10e623684f887e7 0x74a2bbc9b70501 0x39b428341d38a36 0x1cca2cfcc970822)) (q (w 0x6945d142198432 0x1cce0888af48da3 0x2f7a036c31700d9 0x14445c64735826e) (w 0x165e0118596930f 0x2e0a452c0f51149 0x3d45e649a58612 0x1c1622087049367)))) (q (q (q (w 0x36ba49bc309126d 0x177400a49b785f6 0x276e07d8bc8802b 0x2e624d9c05f1365) (w 0x22f408b49ef816a 0x16d245ec043040a 0x3ec22249f588da 0x2a9614887c8888b)) (q (w 0xfca558c201130d 0x28411b495992b2 0xa5614a85b495eb 0x2476459891d0795) (w 0x3a62172c2e5191d 0x1de2586c8ed1bae 0x3a443164b31824a 0x1ca42de4b5191da))) (q (q (w 0x2e0e1478b1496d3 0x45a5c6ca591c09 0x127a379c49f0de6 0x23ec49e449f87ea) (w 0x26c40f48fb85c2 0xa7c4214b998f2a 0x3844184ba38f1a 0x26125e4c7cf10b2)) (q (w 0x45a5e6cd4712da 0x139a4c2c9851d06 0x9246dc4bdf87ae 0x30be13c8277184b) (w 0x205a61ccaa50fc1 0xa4445547498e92 0xc8f9052 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(9,3033037474736217297269997036726999103628779534),(10,15436537977),(11,1094496220117393614),(24,5760867891106229390704209010262032),(26,1121499123834839191),(27,8892389092256384262289),(29,136354878382234),(32,420),(40,8892357580805170086086),(51,72846193301957050977468559),(53,131955422773392),(54,1035949424760234190),(55,1425454),(58,30225580726323327115976733),(59,435608955238972847604703857335122933260310),(61,12215115830),(87,347),(97,25942769225122153660684405521167855167062856146970),(101,8929264581400738447502),(102,517946396431958042),(104,990911227651121309),(106,123615100178952994481725446),(113,8120623152),(114,414374601393692689),(127,1558295504352665629),(131,2454453842597238586166346861051931),(133,1441254696841199672),(138,157232243359766),(139,157232243359758),(140,157232243326990),(141,1414162722278776874),(142,15791237168294584082458),(150,131957167767739),(158,8670996655768945770638),(159,14905419600110310195234),(163,131953543487662),(169,1753174),(174,10847144907794660253702),(175,10847144912192706764806),(187,152227352245898735853383168924944594676844371489284072748893200456),(189,7248511035),(195,74962330121229603585056975),(198,8929264587446643253417),(200,127248408177052279909048358),(206,1342104577880981547),(207,1342130966160048171),(208,1342130966965354539),(209,131953946189999),(211,72846451628415734097707150),(223,12416573609),(228,69519064483545852848431127),(229,856725236946700783730016108570),(233,130304208887976),(235,131957167612079),(238,85771571142672),(244,16711630906),(248,7674777888649905578151),(250,1288112510515535901),(267,103916131229846),(268,8892371075658583056529),(269,1288072927291629594),(270,1711499814426804284),(271,129204361674911),(281,11289668611578937106450),(282,282280554095039643588122443794),(283,11289920815357093109778),(289,1026941125456511118),(290,8929075414271926919334),(295,1072086299601816100144589037582),(296,16711598134),(301,103916131229862),(302,1450044),(303,616567288136468207895427080342),(304,133603213631566),(317,1450040),(329,11437526317883373985814),(330,4464634533977927376921),(336,614054529363309102598229131288),(342,1121498024188821655),(343,1080990366620311591),(354,8080642281021287686286),(355,1062978719843836079),(356,481935193209561105),(357,851283145722814619),(358,6789226010846232305690),(369,12550627421),(370,1711431637256331309),(391,19109802627393729415829663466943692834),(393,14794739153262386675778),(402,4243233072146943696927),(406,335),(408,120410416078998),(409,12027664488512367419398),(410,12027736546106405347334),(411,133055538471123),(427,1378133375638200343),(428,8560329705974331482318),(429,1058466323519627465),(430,50033618018335),(432,190221619183690),(434,1094502817254269082),(435,1094477526070411414),(438,13355929156954645700650),(439,1121523314097250473),(441,132505849684113),(442,32040223946947669793529928),(443,1486246157188956235),(460,10884029392041627942946),(463,113813212414094),(469,353),(470,11745468561),(477,1504246261309063238),(478,1504246261309063182),(479,1504246261309030414),(480,1504245711217672206),(481,163425616602537183590800834566),(482,129207784546474),(496,1026937277300465809),(497,1630397080533745738),(498,1026937277166215368),(500,8043613682685285965914),(501,52174511276858908223245567086349860904),(502,481935193277063182),(503,96768768688143),(504,1121523315976298665),(505,193522167414871),(507,247615514129579597174357114886),(511,12765628834200219279389),(514,1085497268139065425),(515,129207784661167),(516,12470512453668838203410),(522,133055739773139),(525,2312442299146564760276648040136722),(531,9150404803113427607606),(533,2028471240184721324206693776793606),(540,193522167373904),(541,481917599077490714),(543,8523413693231168676015),(546,120409074057391),(548,13318999609771288756258),(549,1540279456911474758),(550,12617969311018801217558),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(554,8412692696942356586638),(560,2454453842597238586166346861051922),(568,8634040080387332194393),(572,15052993573043099418649),(575,2434136767347830231678982132613144),(581,9187505488733100294295),(582,125359158403281),(583,136354006221005),(585,136354006220952),(586,8597218666330316988586),(589,50033617788953),(590,1558296054712647754),(591,1558361475721682970),(592,1558296054712582170),(593,1558295504352788506),(599,990912328638873675),(606,23623065688),(607,58830449360938),(618,50583642456090),(619,1094495120471548054),(621,7785373756),(622,12987624833859280044119),(623,1585333595462557769),(624,414375148263784470),(625,1058472918307430542),(626,12765628834750780792858),(627,753744),(628,11745411121),(629,123623216985055448724135950),(630,43433863667734),(632,4464639043075850993704),(633,193520221225040),(634,8670902060383414247575),(635,534855082268526168386226962446),(636,23623041104),(639,194620672491619),(640,194621209362531),(641,194621209395299),(643,15705358563),(644,16242229475),(645,16242262243),(656,321),(667,69823878784448976383066262),(673,1621353597059530792),(674,1621361843598065704),(675,1040450275608436886),(680,70428415436174596618125454),(681,1117020816129196200),(682,1117024664621220021),(690,132506923425937),(693,1080993118353318063),(697,544757697290793402271590973580),(699,1121499123901980838),(704,32947139636544433371283490),(707,1058458625931436205),(708,8892375592454766067885),(709,131957302051020),(710,131957302050988),(711,133603280773303),(712,1117025762320228430),(713,109412029908202684592807978),(714,13892804689),(715,963884131993116827),(716,1666447872617291891),(719,73450877604221746274427030),(726,990912325216321686),(730,544999332760977464),(732,69822218379288214724108314),(744,13724918087124272185396),(748,8855401026316827549785),(749,1117026313418735794),(759,270242368001851406),(760,1094498966815842487),(763,8855495625550381531290),(768,8892123343590189932600),(773,432),(776,1751936541212688390),(777,1666398390298755122),(778,1769950939722170374),(779,1787965338231652358),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,1823994135250616326),(783,1842008533760098310),(784,15089887040847405711394),(785,3449143),(786,118211393167510),(787,1094495120404332701),(788,3547451),(789,175925820252177),(790,753752),(792,981897978128842833),(793,8120918103),(794,3514641),(797,118477903405421912725274630),(798,66497856869826268782346380),(800,3514649),(801,3547417),(802,1080943080708104207),(803,3318043),(804,3350811),(805,120410617782426),(806,3416349),(807,3514653),(808,3959816221),(809,3121439),(813,3514655),(814,103916332564659),(815,14499591230488700059682),(816,4026990623),(817,14794739135668052885538),(818,581900734135753303782763856023),(819,3187043),(820,5906038813),(821,3186983),(824,3186987),(827,3350827),(828,270242369075757070),(829,120960977576123),(830,1040418382992457758),(831,264946674421302480245042307086),(832,3547439),(834,247603725700719154157431570448),(835,1837523629790265410),(836,3186995),(839,3350835),(840,10847144907794660253719),(842,414374598507970577),(845,3547447),(846,121509928083611),(847,2080555022),(848,32989308665882),(849,1094492919501873311),(850,927828394320977935),(852,1089991520709894331),(853,11289920815357093109783),(857,270242369075724302),(859,3547457),(860,3187015),(861,252227969492369422),(862,3285329),(863,3318091),(864,14942313105852063088706),(865,15052993570294320398402),(866,1085481322938507406),(869,175933739196472),(871,1288077325875011610),(872,132502896615583),(873,3383631),(874,393245),(875,3514703),(877,100954161428869262558674958),(878,3187027),(880,133056746512539),(881,963870386419859479),(882,15385678982215023157279),(884,11437526324480443850790),(885,3514711),(887,517972787932512298),(888,2842945),(889,3394610782210705539086),(890,265739867886141454),(891,3514715),(892,93700606493217123155779634),(893,396364600662482975),(897,66528171720760),(898,846816880043695580120248672326),(900,1414180314733232157),(903,1121514516997619865),(904,11585073225236054728730),(909,1288061931101593622),(910,3416427),(911,12322888959833724805134),(912,3481963),(913,463901001343385614),(914,1085494518957662409),(915,126458200187035),(916,102266997989527),(917,1693481561117065304),(918,129207382007995),(919,3416435),(920,3449203),(921,86446239810705904330072086),(922,32040223802814887383883816),(924,297140974714950986839901093940),(925,175925820325917),(927,463901001410535438),(928,1040450275608510671),(929,544999332492312601),(931,481935743771099215),(932,1116994974383554617),(934,8486475169637500305608),(935,2454431560583041301546289728946210),(937,1288072926217846801),(938,827009236169709322316370542671),(939,601708682971479263127449272524),(940,282270278373146871829142585350),(941,1117026313418776754),(942,101167351906343),(943,8486488679886492393677),(948,127008761258150),(953,1035930730847658126),(964,62476170260686008290953803965177364546),(969,102816284008621),(980,132506923163803),(995,16711401502),(1009,8080583716077814079510),(1014,120410617757789),(1023,113811198795921),(1025,1414162721406165018),(1026,1085496717511073962),(1027,30790016974870),(1028,544983387359035417),(1029,409875950105747485),(1030,13208413748962376736809),(1031,1288077325875011598),(1032,66528238829624),(1034,15385665541237277081626),(1038,1094498968896454834),(1049,1117010367815032890),(1076,1116992773749702686),(1078,7600896314770914394139),(1079,70730204155700334916419614),(1106,8929210523360460988575),(1111,1094495120471548102),(1112,8929215044004330725581),(1113,113813011112078),(1114,3383583),(1115,2629919),(1116,1117019161626460249),(1117,11437373169657520209951),(1118,270241818246070289),(1119,1585403424383631452),(1120,5905973277),(1121,1288079525166702614),(1122,8929260079450915717270),(1123,1058459725644046478),(1124,416),(1125,3449209),(1126,1288059732078305294),(1127,544999333566054456),(1128,1094503917638443206),(1129,1026940026482163865),(1130,1022662088029662530512739385375),(1131,3088737),(1132,544999332492476472),(1133,2892063),(1134,428),(1135,136355885252797),(1136,2080587798),(1137,424),(1138,846853145309220565352855535686),(1139,66527433523256),(1140,2892087),(1141,12322888955985366491143),(1142,720976),(1143,1504253408134668358),(1144,1080983769818849307),(1145,2028448957264014187371642338213922),(1146,59378997092381),(1147,3481959),(1148,517972787932479526),(1149,1094424741189771278),(1150,1058466873409683663),(1151,100615380738099),(1152,74962256293718162583183510),(1153,1094495670428688586),(1154,8523422700980246069390),(1155,8412692695292820635790),(1156,1035945575932575886),(1157,3547423),(1158,1058448728514674830),(1159,11142297321521979711530),(1160,1094478076094898346),(1161,131956026343517),(1162,2482463),(1163,131951864815675),(1164,108205613165563492789141574),(1165,1080966175754780699),(1166,8744783628215493673102),(1167,1117019165788070071),(1168,109411771653782901061181479),(1169,11142315338119512449038),(1170,747786512751789650465547075598),(1171,7637848342013284106256),(1172,8412539555311223431340),(1173,968374535870169230),(1174,1396182408629731366),(1175,1058448728716075162),(1176,66526627987481),(1177,190221619118106),(1178,1085496717980573866),(1179,284756435391235138336973930502),(1180,23623073872),(1181,1771099123350428139534),(1182,1288079525166702606),(1183,1121530461661241528),(1184,2629947),(1185,32439351525418),(1186,1693419988130242616),(1187,1288072927291629590),(1188,1044962122311065775),(1189,846849518089030855946956030024),(1190,544998783005163580),(1191,3959832618),(1192,6715330993791546343470),(1193,265738768374538254),(1194,113812742193233),(1195,3514721),(1196,176479737184343),(1197,50033148256304),(1198,3481935),(1199,63777781809200),(1200,544998782937727005),(1201,1058466322915647630),(1202,3383643),(1203,1116992773749694494),(1204,63779392733266),(1205,3416379),(1206,1292566082363932698),(1207,86322065391674),(1208,3691380761),(1209,136351656902713),(1210,1040449725382910154),(1211,66528171884636),(1212,3481903),(1213,481918149437308975),(1214,100954161410918086504472593),(1215,3383607),(1216,1445722008624758840),(1217,968374536943952026),(1218,10552519497145680912398),(1219,31738066224962816346259490),(1220,1292563332980850710),(1221,2066283055127776673814),(1222,3449175),(1223,1292580927314640918),(1224,3383639),(1225,2066283061724846432270),(1226,1810520),(1227,491568),(1228,19949416053143706691321862),(1229,3394610777814538207261),(1230,1450043),(1231,1040432131183337622),(1232,1117010367546597430),(1233,2892119),(1234,247616118444883924500303011846),(1235,3416445),(1236,1040455772025569454),(1237,1121496924475826326),(1238,932341891634380959),(1239,963869287847886934),(1240,14315123807345938333762),(1241,1026923531458699423),(1242,16309330098),(1243,4237277715955412646778460564567175162835099682),(1244,32947139713105627036581922),(1245,12617998514),(1246,66528171753532),(1247,837756952401887248),(1248,2892079),(1249,23689920560),(1250,940939005888303287318314573850),(1251,8670811988390934077609),(1252,96217939001494),(1253,102816082550934),(1254,932341340804694166),(1255,103366642786331),(1256,1094504467595583658),(1257,22482223184),(1258,3416411),(1259,9150548930945954291766),(1260,2914918868504595914774),(1261,1089991520709730447),(1262,13960339654),(1263,120960977617103),(1264,1044962120432017583),(1265,1040432130981970062),(1266,1040443126635159694),(1267,7896143326083057901743),(1268,26391433527334),(1269,8633787858466026315806),(1270,122105972343534686463975458),(1271,75264561576132710384459929),(1272,1094495120403980438),(1273,1666398390298886194),(1274,544999332760969272),(1275,133605831188693),(1276,12618090910408166268950),(1277,129206173802669),(1278,3288653839),(1279,131955691233424),(1280,96768768688283),(1281,11585037195888474431514),(1282,3758481425),(1283,3383667),(1284,63777848918072),(1285,3039543),(1286,747805852612901954708832616486),(1287,102816753819802),(1288,132503433502889),(1289,247613398103517356855681761286),(1290,247607957051759260403119570950),(1291,2170465435547780508135207559380998),(1292,9150639005135377129515),(1293,13872496542212319518776),(1294,1693419988129865753),(1295,1116979576859156510),(1296,11142315338119445266446),(1297,846779546095444138),(1298,121510263619773),(1299,986400482137440410),(1300,136349642858551),(1301,32438814588954),(1302,810742502202261534),(1303,9150639005139001606187),(1304,118761685434439),(1305,6107537434),(1306,1040455773099507878),(1307,1094503917638443174),(1308,990912328639144095),(1309,1950190590650138638),(1310,101716571013289),(1311,1085492868750647503),(1312,121510666354899),(1313,1711434386572542012),(1314,32989308600346),(1315,1062978719844098255),(1316,13208332681418425950255),(1317,188022327369750),(1318,842269349196808334),(1319,15772434587),(1320,23623041053),(1321,131955220422673),(1322,1058466322848465038),(1323,1842027227269890082),(1324,15772434575),(1325,270241818246037521),(1326,1116978479696125980),(1327,1117012564556595289),(1328,1040432681274695830),(1329,981886983817895994),(1330,43432789852177),(1331,981872140209569820),(1332,47834058006550),(1333,12987624833859011608668),(1334,103915862720668),(1335,13651113095330338922551),(1336,66526627987487),(1337,103915594293390),(1338,96218677321870),(1339,1504245711217238030),(1340,50031738871839),(1341,396360752975921222),(1342,125904752975896),(1343,986391134678106271),(1344,66497856748214234832306316),(1345,1085463728604979342),(1346,14631010397),(1347,517946946456313882),(1348,1089973926376063130),(1349,1058466323049865370),(1350,131951059410991),(1351,131953073455153),(1352,972895730905194646),(1353,1094495120404332698),(1354,3449191),(1355,1040449725315760270),(1356,13960339611),(1357,8412710711340798935190),(1358,8412710711340798976150),(1359,968388282986971311),(1360,1085485721589465289),(1361,118211594494102),(1362,819742001720664094),(1363,1080963428250878096),(1364,103915862761628),(1365,8486321992267675230262),(1366,13872496542762007986201),(1367,1094495120404119727),(1368,31738066224962816346284066),(1369,1035928531555958934),(1370,247611886577249404253492232223),(1371,10552519497145680912406),(1372,1094477526070509718),(1373,1094477526070542490),(1374,1085494518957334697),(1375,1058470170803527855),(1376,86446239720610822038478870),(1377,119311374598343),(1378,12214796342),(1379,133605831123122),(1380,1094498968963555482),(1381,1058466322915647686),(1382,1630427866859126826),(1383,6715263390866586460175),(1384,6715398548333900587023),(1385,124807925784691),(1386,2914918868503522131982),(1387,12987624840459705319568),(1388,62266542610603328636444694),(1389,396360199998488593),(1390,1540278906819895321),(1391,6107578442),(1392,193522167308361),(1393,8356652368420498398775396960296989),(1394,127007620407462),(1395,1099011915513651410),(1396,132505044115611),(1397,14765744338),(1398,21475295261),(1399,544999332492312632),(1400,986391685037965471),(1401,109412682498185),(1402,757653760568581784290281644055),(1403,117270269065076169429549090),(1404,990912328639144093),(1405,720925),(1406,1040449725517127830),(1407,1526756559844163590),(1408,63777849147452),(1409,936862535235395729),(1410,1099011914909311159),(1411,111613048217754),(1412,50031738740758),(1413,1441288232415461424),(1414,117658214400080),(1415,1085494518957400233),(1416,1824012830908153922),(1417,23623073880),(1418,491576),(1419,131953610391609),(1420,48384350666774),(1421,113652309244507546731610184),(1422,8486322008206566809616),(1423,371),(1424,8486331036855090659496),(1425,108816532386240517144068136),(1426,1288072926217814033),(1427,120960976576539),(1428,1058470169864003759),(1429,8523382168583667310797),(1430,100953275899579284265820174),(1431,19260997712),(1432,1035915336006549520),(1433,15772434607),(1434,123323642009937538569273382),(1435,113810125045910),(1436,114363102445713),(1437,486439341317906480),(1438,74962366992199753001500882),(1439,203417369329699),(1440,73145657443456244431183899),(1441,8928913262140654854235),(1442,1666430276203339874),(1443,483376),(1444,59485386955573298366970991795922845730),(1445,1121523315976364201),(1446,1121529913046130869),(1447,8560329705974331457736),(1448,113260167823448),(1449,1062978718636040394),(1450,129207784571087),(1451,175929980952593),(1452,745560),(1453,12618090910408166268998),(1454,1080992019110232231),(1455,1121529911972389045),(1456,193520154042445),(1457,1058466873409683661),(1458,1288061931101593614),(1459,1117026313418997970),(1460,9003105598140916899991),(1461,544998782736498744),(1462,8966104026902922125513),(1463,8892141388779454971934),(1464,123615100178952994213257222),(1465,14020043460559512240179),(1466,68916852234211894783967389),(1467,120410617757883),(1468,458800),(1469,596756014607177867081553363110),(1470,8929061901823307538601),(1471,15839617250),(1472,1080993118353457354),(1473,4026982425),(1474,193138595101796551330933891078),(1475,297137347420983308888509530152),(1476,170976138706966),(1477,7707602883516972952303497768403010),(1478,1058470169796796585),(1479,15975704609030874193934),(1480,120960977617099),(1481,252563344724350999822212415494),(1482,120402764980251),(1483,120960976511003),(1484,8043600154838469697559),(1485,1540340479873966102),(1486,50033685127216),(1487,287),(1488,127558852821031),(1489,1116994972370288697),(1490,916177787583101432530488442964),(1491,1094503917571096746),(1492,1666456664415027250),(1493,1094504467595583690),(1494,1666447868389384290),(1495,247616118039010507887974088738),(1496,8929206035155875692742),(1497,129205167079583),(1498,8966203116541158547657),(1499,972895730301067417),(1500,1085496717980950733),(1501,14905419605058649391138),(1502,381),(1503,129207382007965),(1504,1548336),(1505,1860035030454681622),(1506,114363102445583),(1507,129205234262173),(1508,8043708259925788049435),(1509,12618090908207934595091),(1510,65892212823396703455666190),(1511,1040455772025577647),(1512,1080978823225868465),(1513,1040450275608486038),(1514,118761684885527),(1515,1089992070801309908),(1516,1094477526137757862),(1517,2028471242602572963445848871862306),(1518,1026942225773822109),(1519,6174662673),(1520,968374535803076759),(1521,8560329705972183711912),(1522,1089973376687325334),(1523,1121523315238314134),(1524,3506207),(1525,1085496717980852429),(1526,1121521666105204940),(1527,21475319864),(1528,70428452361209932601024662),(1529,21475319856),(1530,6973675500414187045006),(1531,119857371389982),(1532,517964540790104090),(1533,1094503917571219657),(1534,8412701700842472407194),(1535,1094478076094898330),(1536,1121529911972421813),(1537,986391685037899935),(1538,21475827765),(1539,8523233530552564129959),(1540,9003105606939157643476),(1541,73450729886136926427529384),(1542,792729753094307879),(1543,8120926295),(1544,1044962122311327951),(1545,8486479672687237652682),(1546,1058466323519676623),(1547,129206576603281),(1548,114363102486726),(1549,1040449725382910150),(1550,127008023118031),(1551,8412701696994047139994),(1552,1666395090622799925),(1553,9150638968851158327395),(1554,34456821090474779031592966),(1555,14351864157160289329175),(1556,1085494515534741673),(1557,136349643120727),(1558,1292583126337929242),(1559,6287829247410390991799128628051974),(1560,63140763971218915807341201539184787522),(1561,129206576603278),(1562,1121529913046376658),(1563,1058460275534569670),(1564,1116992773749678110),(1565,132505044336785),(1566,117657945710681),(1567,127005875372207),(1568,119858981961782),(1569,1711427238203187229),(1570,2951834876848101343246),(1571,103366643802266),(1572,70730646913613845308473515),(1573,819742553490006070),(1574,819742553087066140),(1575,6863017558368784269427),(1576,1558330689396105298),(1577,123615100291544634567647238),(1578,208928684867637),(1579,14315123789751940145186),(1580,122407096840658888262115334),(1581,175925820301337),(1582,14905419600110645796898),(1583,21476384816),(1584,851283146058317978),(1585,102816485294234),(1586,9150404814659709632569),(1587,1666398390298886226),(1588,777501306706093033125370069039),(1589,1094503917571219669),(1590,1058449279075868826),(1591,427413596380028176164827685574127175172138),(1592,126458200187051),(1593,113813011087535),(1594,119861331804371),(1595,1035927981598785678),(1596,129204428857489),(1597,936862535235526815),(1598,226505570058320),(1599,1040428282691272873),(1600,1080967276608700474),(1601,8412701699742960402574),(1602,21476286523),(1603,1094498968359354550),(1604,120407194779790),(1605,8412701705241055846598),(1606,96218408771726),(1607,136355549462585),(1608,517946396499173398),(1609,131957301944492),(1610,1035946125889749142),(1611,1094498968963571890),(1612,1094498968963571893),(1613,1080966172868272179),(1614,8966135553749580988598),(1615,1089973926376104090),(1616,752131377562066966),(1617,255045873673483133110347685906),(1618,1040455773166624934),(1619,986402681496395916),(1620,8523413693780991590574),(1621,8929260061856581927062),(1622,9150404799263056519191),(1623,129206173646957),(1624,134704335896755),(1625,8855432564711244300430),(1626,63779392602162),(1627,3357676757270472679438),(1628,1288055334031802385),(1629,1396214301983711287),(1630,1950150455992967218),(1631,11437499272096421175334),(1632,125908511481958),(1633,12765664863547799822362),(1634,136353804386393),(1635,3652689537967054798854),(1636,1044962121573064870),(1637,963883580156223566),(1638,65889777844154731103141894),(1639,11812593830),(1640,9596821526),(1641,1058472916629209118),(1642,128104850071694),(1643,10402127894),(1644,102816149790879),(1645,115459191160925),(1646,7600878300365559554063),(1647,120406858768467),(1648,73450914556265487358607560),(1649,13208386729564038815782),(1650,927827294809628700),(1651,95659592130575),(1652,1712220),(1654,1035945575932321934),(1655,11812593819),(1656,9150666051479267508390),(1657,108816532174561988472799270),(1658,23624130640),(1659,8855504637700055998634),(1660,1116991675178483832),(1661,1058472370632253582),(1662,8634098664021563957402),(1663,1441281085925613624),(1664,13355924648408021327914),(1665,1058442681200779430),(1666,968375087236792473),(1667,117277610963816737841471522),(1668,74962256293718160435437736),(1669,13651113095330339184727),(1670,9150675030637351862389),(1671,124806650757288),(1672,8412557571359201657000),(1674,1116992770998689846),(1675,111613048217770),(1676,13208337187768711700553),(1677,1099011914909573335),(1678,123615100178952994213257234),(1680,129207314825403),(1681,68915671624569631903293594),(1682,1085463728873414798),(1683,343),(1684,544985588664074297),(1685,132502896590993),(1686,47834259308566),(1687,10604183582),(1688,1040432681274720431),(1689,13960339627),(1690,69823878640316744065187990),(1691,311),(1692,47832447049754),(1693,111833718681875605451677746),(1694,11437499272096421175318),(1695,8375664084311025746090),(1696,1121521114201645228),(1697,133605361377451),(1698,927840490828922958),(1699,981870484633411611),(1700,9596821530),(1701,96768767647783),(1702,43433863667738),(1703,8633913996085943459883),(1704,837753101695549498),(1705,711654509138894875),(1706,6107562013),(1707,2312442300355490579888528234397719),(1708,1035926881885814886),(1709,9150620988537844391975),(1710,2312442301262406305528384630046738),(1711,8966144560948835467414),(1712,1094495120404390089),(1713,11437373169657520111647),(1714,8892357563210970554536),(1715,11437247068317056942099),(1716,1099011913835569335),(1717,1085463728873529489),(1718,1558295503815794717),(1719,413),(1720,1950125162796302374),(1721,1085494518957400239),(1722,13872496542762075299913),(1723,117570471193471488694116358),(1724,102816149790865),(1725,1914089222441812010),(1726,544999332492271641),(1727,113811266068650),(1728,8120664119),(1729,129208053096635),(1730,16616688732437931716369072554770653190),(1731,208914994651196),(1732,213862125977699),(1733,549957784193497929607120731413282958934050),(1734,122406174417886809864421391),(1735,11142099159290017587238),(1736,1712216),(1737,10551947481162623344671),(1738,8966176092743230144678),(1739,1058471271926030543),(1740,4026916881),(1741,2028404384168196360188290884845583),(1742,1548344),(1743,1089956879851757596),(1744,1116992773615460380),(1745,136354072559709),(1746,103366643802269),(1747,8412557571358597644445),(1748,131955220938833),(1749,842272098311438490),(1750,222849156487367541195838472198),(1752,34457706651298201522634779),(1753,100617260548125),(1754,10404369013427910443035),(1755,745552),(1756,34456821090472030252523526),(1757,1026924631440031901),(1758,113811198918825),(1759,8117414163180929892500),(1760,7018293144695921571928420030791706),(1761,113260167282749),(1762,108202661326189092844003375),(1763,117269494108169190139822114),(1764,14955417426364607916704153666395979791),(1765,5756032695184325312527),(1766,117277610963816738579562513),(1767,1002758937318736161087940681743),(1768,145657469730896578290034604044681771958290),(1769,15052993573043837698114),(1770,131953073455164),(1771,655389),(1772,32438411829274),(1773,842269349196734606),(1774,9150422816962517073970),(1776,1085496717980688557),(1777,50031738830877),(1778,1085492866602901649),(1779,463919145969901590),(1780,14315123807346273828881),(1781,15369650290),(1782,199027308986435),(1783,355817359065563153),(1784,11807033199946923212847),(1785,483384),(1786,119856431865872),(1787,16107405373),(1788,1080983767805583387),(1789,15052993575241854238749),(1790,50031738740750),(1791,15089981642829000548386),(1792,247724369865023502),(1793,129207784562863),(1794,1058448728514699406),(1795,247725469376651278),(1796,129207784521915),(1797,12322780866295170981919),(1798,842273747780182166),(1799,206716307021912),(1800,3210102802481504575502),(1801,91276150149420264703877134),(1802,968375087236587571),(1803,8043744286519219970071),(1805,1360181098864492558),(1807,175937967849528),(1808,30226576909058900492615714),(1809,8707655931444491026493),(1810,6863008500583537827867),(1811,684626314170916880),(1812,2028404385075001414378051304939543),(1814,986372986695770134),(1815,1612413468081176614),(1816,1693419987324821559),(1817,13208332681419566997542),(1818,1117005969499996217),(1819,72846193189352766977728678),(1820,539769061058762446553242501160),(1821,72538648572195291275821096),(1822,128657491050589),(1823,134706416533715),(1824,1026919682966642856),(1825,108203104088588605979025455),(1826,74962256293718160368320680),(1827,777501306705948902544131424303),(1828,175937967849520),(1829,1080992565912002603),(1830,7600896314764337471503),(1831,129758144340138),(1832,131953476337832),(1833,1080990360245231687),(1834,1117005967486820430),(1835,1080977171944816662),(1836,1116994972370542650),(1838,1094503917571096749),(1839,6862837345655286128655),(1840,136349911810141),(1841,113260167405646),(1842,16107405405),(1843,131951059501103),(1845,8855495615104014434446),(1849,121510666338513),(1851,990912328639266973),(1855,9150553451042148909206),(1856,69823878775441777262977166),(1862,1040455771018895529),(1863,120410483581087),(1866,131955757875289),(1867,963872585039945786),(1869,129206576603295),(1870,8523422700980246143126),(1871,1116994972370567226),(1873,9150512881256066572303),(1874,9150548929847785488473),(1875,136355549724761),(1878,120960977551519),(1879,120960977592479),(1886,1441284934148702264),(1888,1026941125121343645),(1889,6752314571529672384654),(1890,87421510402193),(1892,102814739316764),(1893,12684034079),(1896,118761349890134),(1897,115458788237401),(1898,131952066830360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33ae41480e31155 0x24ee3528a8d1275 0x2214689c29117dd 0x206c4b887909a3f) (w 0x1f7402788629b5f 0xb8417887ac9bbf 0x6c011810e9c33 0x38ae25c88589c3b)) (q (w 0x359272dc74f130d 0xcac2254d658426 0x39b603181fc9cd3 0x12c2737c057025d) (w 0x2cea20ac4ad082a 0xe441ba4b3b85c2 0x1c4e35c871286eb 0x39c60b381b31cd9))) (q (q (w 0x1bc0c9803d0e45 0x15bc55f8579123a 0x15e248ec37b0636 0x3b020e9c56f03a6) (w 0x4a45794579870e 0x394c4314af380e6 0x209404f879a9ca7 0x189a73ace69089e)) (q (w 0xe2c48146278716 0x13e41ea86869cf3 0x71c30c4e7b9626 0xbfc0bc860918aa) (w 0x6ec39a4e7d8602 0x1f82741c2bf0e6b 0x2dc742c785053e 0x3a1e14482831a0a)))) (q (q (q (w 0x40a061c34f0185 0x18e4310808b038a 0x2a82045c3130d86 0x40e19c8a3f1832) (w 0x149a0e2c4f10ac5 0xaac5f846398eba 0x2bc272475d816a 0x2fc61b883bc815f)) (q (w 0x1eb2744c02305a9 0x351c41a80d91aa6 0x354e16f87b09a8f 0x2912745c2050ca1) (w 0xa3c3ca4e918336 0x3896712881e9d27 0x3a664288a8d049d 0xbfa750c7f7111e))) (q (q (w 0x351c4704ea9991e 0x7640e889109d57 0x24e40618b1283a3 0x1ab437e830105fe) (w 0xb7c32a88b50c9a 0x5e549801683b3 0x23b467284bb0c61 0x4943c046318c5a)) (q (w 0xa7c3c14ce58f86 0x315c6c786189d63 0x359a6c7c28b051a 0xe5c2b040a5814a) (w 0x5d42924d678722 0x120c22f4eb382fe 0x28a417f4eb5881a 0x20f427e883a9d6f))))) (q (q (q (q (w 0x2aae55588269d73 0x31da75dc46d11d9 0x66c4874ebf80ca 0x30541ad83209d83) (w 0x3b1e1a9842a86b7 0x2cda766c3df186d 0x1c642a24ecf9532 0x3b6633a81a09daf)) (q (w 0x100c1fd832f1425 0x13f41e08d670692 0x25741b88bf10e8e 0x139a197c8e30e42) (w 0x2fec19043fb87aa 0xf5c4764bf198d6 0xff407084a297f7 0x2c7e58f85ae98d7))) (q (q (w 0x3b6e1028043049d 0x15da3ddc2f10f75 0x342c43545f58bea 0x145428788791126) (w 0x342e236844a90d7 0x3b763be80430fb9 0x27a276fca8f16f1 0x182a770c19303fe)) (q (w 0x22dc4614ee39db6 0xb846cc4ee597de 0x3a5c23787611dcf 0x1adc3154e9782a6) (w 0xbfc0ff8e229dd3 0x8fc40e4e238606 0x1d0e61e87429dd7 0x1dca5a9c38916a5)))) (q (q (q (w 0xea42d0477380c6 0x2ac6964c3d874a 0x12cc2568a849ddb 0x3bc630687be9ddf) (w 0x26ca553c143154d 0x3bce0d780f518c6 0x8c0fe8cbd0c15 0x6bc4dd82d50446)) (q (w 0x1eac16c87c31c32 0x163c70c4cbd9de2 0x3a440374ef585b2 0x278c3d687bd1def) (w 0xa401180fb174e 0x1f0c00a80d30056 0x27b277ccef51de2 0xd1c5a38b151622))) (q (q (w 0x2aec190806f0f5a 0x9c1c0840f13c6 0x3be42568cdb005a 0x1edc3dc84b3150a) (w 0x1f0c00a87af0f4e 0x31ba4f6cef51de2 0x2d1c58a857f12d6 0x1eb40cd817b1192)) (q (w 0x278c55d87bd00de 0x1edc01680270716 0x3bc43e1801504d2 0x3be44f68ef50b46) (w 0x2a4c60787b298df 0x3bc43e18ef918de 0x34a431647b393da 0x3bc43e18c0f962a)))))) (q (q (q (q (q (w 0x1ecc3da89ed1dea 0x1e4c12d82f893db 0x96e0b38e371376 0x296c3d88c3b0ec5) (w 0x1e0a3c9c7bf09da 0x1e9405b80b10e86 0xbe410b80930f26 0x1f0c4f68d9f05b2)) (q (w 0x180a10bc06f1de2 0xb542bd874b05c6 0x16ac0da8575140e 0x344458784fb0a16) (w 0x1f0410b89bb0446 0x5412d89ed1b3e 0x1ee43df8ef10f86 0x96e2c28574842f))) (q (q (w 0x119c1fa80931da1 0x18b465a88e117f2 0x3ec1718ec90f6a 0x26ec16a822301a6) (w 0x3bc43e18d9f0f82 0x85e4f682170352 0xb6452182e31ddd 0x1f0c6b7874b042e)) (q (w 0x85e4f687c11de2 0x4743d8865b0435 0x1e4c3b1809306e6 0x1e944f1806f117a) (w 0x3bbc07b80d30046 0x3bc43e18015150a 0x1efc10b8e190f5a 0x1f0477887c3137a)))) (q (q (q (w 0x86e10b8e1913da 0x18a40a98e15057d 0x1d442368a5d0512 0x3bbc303894d1412) (w 0x386410d81930052 0x1f046cf82170f5a 0x85e77887c313da 0x86e77889bd0f85)) (q (w 0x1f043d98c0f0f69 0x86e77887c30436 0x1d0e16c82d51c31 0x80414c8ae1175d) (w 0x265c58a86fd0406 0x2a141c387b11ade 0x278c03787430436 0x85c015802d004e))) (q (q (w 0x1ebc3d387b7002a 0x2c5210bcef10f86 0x86e77882171b42 0x19ec1718b07144d) (w 0x2a1410d82d91c32 0xdb43d8421b8966 0x31741e586010d82 0x38c38e83d103fe)) (q (w 0x11cc23b88c909ce 0x6d403787bd0c5a 0x64c0d78025005a 0x1f0c3d787a70f6e) (w 0x3bc410b8da10f56 0x1efc70c82eb0436 0x201c714806e8437 0x1e9c3db8cbd01c6))))) (q (q (q (q (w 0x36843d587c30f5e 0x88c1758ef1042e 0x86c16a8ec91376 0x368458a8e1905b2) (w 0x14d210bcef1042e 0x2e3c305421b8b36 0x166e67b857086db 0x9b441088191ba1)) (q (w 0x824124813700fe 0x2c5452286a111c2 0x321a3c9c2e1168e 0x31823d3c9a908b6) (w 0x1ece62389b3035e 0x3044652859d03e1 0xe7c19041f1867e 0x1204206874c93db))) (q (q (w 0x1b4c1dd474d862e 0x1847404b078dfa 0x197431e4baf8a2e 0x33044f6463d8482) (w 0x1d04206865d867e 0x2da65b485f893db 0x293a61dc23b1039 0x17c0fc4c618a0a)) (q (w 0x28bc3f0819303fe 0xaee42182bb132e 0x46408a803f1aed 0x316e62d8d84807f) (w 0x396a637c46d14a1 0x95c0e1842906a2 0x2c545bc881111ce 0xeac58984f9072a)))) (q (q (q (w 0x11ec14f88530ff2 0x183445643ab8f42 0x22a21d5c3ab1152 0xf543614cbd8c1a) (w 0x11e431688ed096a 0x336e46e895716c2 0x33de101829b16f1 0x128a694c1290755)) (q (w 0x1bdc06f88e10102 0x2bfc2044d8591ba 0x2d0e5a183aa95ff 0x220c5a18b410941) (w 0xeac1e5836906e6 0x22a41f388dd0dee 0xba40184b4180ae 0x37ec62e862f0112))) (q (q (w 0x35430e86110d86 0xef41a4800f07a6 0x1f4100804f1c16 0x181c212808a8063) (w 0xfec1e98c5505e2 0x12b4259862d09ce 0x364441803106d2 0x34c03e8d290f82)) (q (w 0x13b412781170406 0x1ab45a08865009e 0x193c32d86d7134e 0x23744648d6f0c16) (w 0x204c44988530ff2 0xc603483ab0182 0xda425989d30779 0x129a044c4b10956))))))) (q (q (q (q (q (q (w 0x22d41b486fd19ea 0x2240698117188a 0x214c3fc8ee28113 0x204c018877f1126) (w 0x22e09187c08063 0xc43ef81270755 0xeac178808a81ab 0x1dfa018c0310fbe)) (q (w 0xc440980d51b32 0x2c5432780c28063 0x132c46e8afb1bae 0xd542f28b868117) (w 0x22543d940d582fe 0x17ba0bfc0f50062 0x38144e3803d03fe 0x24bc54482d90cca))) (q (q (w 0x6bc049889518da 0x1f7c0498cd70062 0x7c445443ab82fe 0x35fc28580bf0ee6) (w 0xeac0bf8031035e 0x9fc62f82ce8757 0x7f46b786ad0756 0x6bc6bf806303fe)) (q (w 0x5fc3ef8cd70062 0x349445442cf8126 0x299434f877f007a 0x1f7c04982cf10ca) (w 0x5fe01881af02fe 0x7fc1488c3f1055 0xb840188b47162a 0x92c3ac42cf9082)))) (q (q (q (w 0x29c05089fd04e6 0x214c3fc88e1022e 0xeae305869b1216 0x29821fdc259133d) (w 0xb41e745e58162 0x19965b884788c5f 0x1d660188cff1d79 0xa444158c3f0029)) (q (w 0x183445680310eb2 0x1d664548d6f0d5a 0x22541678dbb1b49 0xb3e0188abd0062) (w 0x9ca409ca571b01 0xa4c0aa8bef15ea 0x1fe460288130522 0x1ab402086231126))) (q (q (w 0x227c00a882b1ade 0x48c34687df059e 0x11dc3d08b110d0e 0x1f0465e88ad08f6) (w 0x22a43ac850b1bae 0x139c476889310a6 0x1d665308014859f 0x2de44158289016a)) (q (w 0xb3c0ff803101c6 0x11ec3d0846d10ea 0xb3e65e88ad11da 0x22b407187591055) (w 0x2de41448031197a 0x1ab45f9884102fe 0x95c479417f9ade 0x17a40e1834f08e6))))) (q (q (q (q (w 0x10446582ff11ce 0xc23accd6f0d5a 0x11cc31647a180aa 0xf6409f8b110d82) (w 0x30145ab820707b6 0x52432cd6f0d5a 0x273c1d5487582ce 0x210416c81250fbe)) (q (w 0x2bb45f782ff0f82 0x21d44158291125a 0x188c3d081fb029e 0x1ab401881ff0082) (w 0x22b4432877f1ade 0x224c167817f0c1a 0xc645487f910a6 0x5fe5f986f11265))) (q (q (w 0x238458a82b9100d 0x30fc11d8d64859f 0xb9c4de43ab9a62 0x40e18b81028de3) (w 0x1d523bfc2231a61 0x1d5605b8b8f0db2 0x1e860228b2d1649 0x18a465f8d4b057d)) (q (w 0x26c23e0c22d0d36 0x13ca25ac4b5096e 0xce458144f3960e 0x1d5a3efc3e10642) (w 0x1fe626784cd17da 0x32d2415cc970061 0x210611680cd164e 0x206a372c6e50061)))) (q (q (q (w 0x219a429c76b008a 0xefa441c781008a 0x27c41443bf8db2 0x35c72f48938f3e) (w 0x1a7c6e588e10d3e 0x227e4bf863e912b 0x169c2dfc5bf0061 0xc22d3c3f509f6)) (q (w 0x16ec01845db8bb6 0xcfc0158c728b77 0x21c176861a9153 0xc04146828b07fa) (w 0x2634356827908a6 0x262c32b88b50c46 0x53c19180ab0d9e 0x1f0c0fe83cf105a))) (q (q (w 0xac2cb8877110a 0x1f8407d80ef00c6 0x1fec44b80f51152 0x28040ff82b501a6) (w 0x23e455f88a685db 0x53c19180310a12 0x1dcc0fe8c7304c2 0x22841d880630056)) (q (w 0x7546bf42ed85da 0x36f463182d519f2 0x38dc45542ed85da 0x7da454c1671132) (w 0x22b616a82d904ba 0x265c58a82071b8d 0x1fec44b8855184e 0x262459248f382e2)))))) (q (q (q (q (q (w 0xb5c111886711e6 0x26cc3f082d505b2 0x53c416889918c6 0x5b40c08d790f02) (w 0x5b617688ad1576 0xfb645383ed1109 0x22ac1978d6507dd 0x1fec44b88550bf6)) (q (w 0x10439885ab1132 0x13f41b885610446 0x15aa197c8e30e42 0x229c52c8b8d034e) (w 0xbb44338899065e 0xc46318509110a 0x28520d3c16d1142 0x265c007808102fa))) (q (q (w 0x299447c8ce30372 0x1e040a7814d0fc2 0x34ac71b8a111366 0x16bc2d585cb1156) (w 0x13f40208a950e62 0xb640d38407114e 0x88c63182d5193e 0x22643fd889710aa)) (q (w 0xc417688a110ce 0x5b616b816d0a12 0x318c7028a4d19f1 0x9c4fd41a78362) (w 0x6c463182d519f2 0x22a464f41a7834e 0x31fc0b1818b146e 0x6c40b682d7034e)))) (q (q (q (w 0x1f840698d488317 0x1f0a0d3c18b01ea 0x2e5c3a941b98246 0x12cc4ae865b14ee) (w 0xf5c27388e311ba 0x17c3f08867007a 0xfb2197c0550f02 0x69c433803d07ae)) (q (w 0x1543c041a7865e 0x2c4a0d3c063034e 0x245c4cb432f9da6 0x1d2c5b943ed907e) (w 0x1d4e6b786a109aa 0x353442c8a791061 0x22b60e385809153 0xb02479c5c312d1))) (q (q (w 0x2b9a499c0e105c2 0x3a0a2ebcb3d0bae 0x25fe0bc822d0516 0x2c924c4c20f1a05) (w 0x39da4c5c3d7165e 0x218a4d9c38717ba 0x274401846458c8a 0x10462088030938f)) (q (w 0xc211dc23b0061 0x1754018423d847a 0x16f62de80308bab 0x142a282c5050061) (w 0x16cc018450b8b46 0x16de2db80308b67 0x105a2d8c5b10061 0x103401844178b46))))) (q (q (q (q (w 0x103e2078030881b 0xc220cc5a30831 0x174c018423f847e 0x1b862d186e08ba7) (w 0x14224e7ca930061 0x2b2401845098b46 0x274e5b3803093a3 0xc24fdcab90061)) (q (w 0x2cf401849fd96be 0x29962d18bb0942b 0xc2549cbb50061 0x27dc01848d191a2) (w 0x2ae6563803093ef 0xc255ecbab0061 0x168c5eb48af915e 0x2b1e6048030957f))) (q (q (w 0xc2564cc0b0061 0x32740184af596da 0x2cb62d18caa964f 0x2f92597cc990061) (w 0x168c64f4b3d8b46 0x1d6e3ad80309683 0xc25a1cce10061 0x168c6864b5f9a36)) (q (w 0x2c16582803096cf 0xc2488c9110061 0x35a40184b6d97b2 0x2dce600803096e3) (w 0xc25c3cc870061 0x135c0184b8d9a86 0xd961b2803089af 0xc25cbcd610061)))) (q (q (q (w 0x17c40184bab9abe 0x2d365a680308be3 0xc240ec81d0061 0x39740184ba7974e) (w 0x61e2d181869763 0x912573cae70061 0x27c401842458b46 0x276e2d189da93e3)) (q (w 0xc2462c5a31189 0x168c4524aaf955e 0x6362d1818c914b 0x1aa2351c6a30061) (w 0x240c01846a98b46 0x163e2c780309207 0xc23abc7570061 0x168c2c841918322))) (q (q (w 0x2aee55d80308b23 0x97a5bec5a316f9 0x168c4f7425f8b46 0x28de51b803093df) (w 0x22c25dacbff0061 0x98401848b18b46 0xd9e1b3803084c3 0xcda544c5a31511)) (q (w 0x167c01843378b46 0x32e2d180ca8b3f 0x38fa4dac9b50061 0x30d40184bd78b46) (w 0x10562d1841497b3 0xc25f2ce790061 0x189c0184017802e 0x7460e880308c4f)))))))) (q (q (q (q (q (q (q (w 0xc247dc8fb0061 0x30ec0184bff9dea 0x2fc65f880309803 0x21aa604cc610061) (w 0x1e9c01845a38b46 0x21ae5b480308f4f 0xc24f6c9ed0061 0x1d340184b699d6a)) (q (w 0x302e77580308e9b 0xc21d5c3ab0061 0x1fe40184c359b2a 0xc62eb80308ff3) (w 0x24122ebc917107d 0x13040574c3b80ca 0x10446f587b2815f 0x311607a89831682))) (q (q (w 0x38145268d0f1665 0x317e0d78c6300be 0xc7411081f10719 0x336463b8a750a2e) (w 0x260c62f8c451de6 0x42401782f5024a 0x6bc02f80f505aa 0xb5416b805f17ea)) (q (w 0xb0a084c0f5035e 0x36c26082e7138a 0x844106814c8587 0x17c0d98c768423) (w 0xe3607489c8863b 0x19454b802d1359 0x311669b8276938b 0x1e7a62fc97316f1)))) (q (q (q (w 0xa46df4c61851e 0x238c27e8d7a98ff 0x325e2368884990f 0x31264ccd710c15) (w 0x3fc3e1489f913e 0x255601e895481ff 0x10ea531ca630c59 0x119c57d443b845a)) (q (w 0x132c3784c9d8f56 0x20b44b987028de3 0x32ae2338251193f 0x327a65ecd2713f1) (w 0x184425a4c9f88ce 0x2a4476862d0692 0x1bac3828cbd0146 0x1f94410815311ba))) (q (q (w 0x207c3e484671032 0xbde0ea82f699af 0x1da66cc2230b79 0x25cc5f74ce192e6) (w 0x340e4b98a0499eb 0x15aa35dc2890d75 0xaec15f4d0d8a0a 0x101620283ba8577)) (q (w 0x221268dc29105fd 0x6946bf4d2981fe 0x35261018b489a87 0x233a6a5c0db1109) (w 0x352c3e148cf8522 0x9d434882729a97 0x20b44b985b48d23 0x170423388d317da))))) (q (q (q (q (w 0x192c283882316be 0x357e20884ab0966 0x20a43b58de500e5 0x24e26b0c82307ae) (w 0x9c0108d61160e 0x2bd4191835f1036 0xda45cb8d5f115e 0x273c32583210966)) (q (w 0x2cbc20889d10956 0x1d5c69088230a0e 0x2c9c208864b17da 0x3ec5934af59046) (w 0x27dc57a89d2960f 0x12aa57acb070822 0x10445938af501f6 0x10445c8890295eb))) (q (q (w 0xb042e08cd8960f 0x1eac40b82e71602 0x4540498a9b099e 0x1044069807b0f92) (w 0x2c4c38386291216 0x2c1c25984671046 0x2e4603d87c8965f 0x192c5f688d319e9)) (q (w 0x1adc2088817165e 0x119c4118b130e0e 0x1e2a597cb070966 0x2fb4469809319c2) (w 0x208425283a11756 0x242c35b88190fca 0x208c58987070c86 0x1f2458384b308ce)))) (q (q (q (w 0x10445978b7700f6 0xf4427087c8965f 0x2a2c0698a9901ee 0x2bd420887410a0e) (w 0x135c0498b070966 0x269c6214cd9965e 0x15d438d857b0caa 0x2e3440b87c90f56)) (q (w 0x129469080f70c4e 0x135c0498b070966 0x2e2a252c411165e 0x1d2c49c8b1308ea) (w 0xe2c4e744758dfa 0x312c3e444a5894a 0x2c043a8890b0e36 0x135c04984b30c0e))) (q (q (w 0xcf45ee87ab05ce 0x2cbc4578af50a0e 0x18b238dcb071046 0x88c03a87c9084e) (w 0x1c6c2e085bd10d6 0x20643f28821102e 0x14ac26b84b30822 0x141c19e8bdd0f56)) (q (w 0x208c59788af15ea 0x1ff203ac4a5160e 0xda401389d903fa 0x1ec3e48b77171a) (w 0x1294283853100ea 0x22bc1918af50822 0x206c59784d70126 0x2a4509407599b2)))))) (q (q (q (q (q (w 0xe5426184278146 0x20841f98ae109f2 0x1d40a988190fca 0x14f418b8b42894b) (w 0x2b9c2e085e713a6 0x2644465844b07ea 0x268425286fd0e02 0x54c282860d105a)) (q (w 0x109a252c3b100ea 0x20b475d8ae107a6 0x54c40c87e51042 0x109e46e895700ea) (w 0x109c1f9841f1cd1 0x1d40a9882d1342 0x183446e89570dd6 0x107e41484a5104a))) (q (q (w 0x1524190840f170d 0x141446888291772 0x107c191832b104a 0x107e03a81531046) (w 0x327418a88230af1 0x2fb44698c9e884f 0x2eb457c44a59046 0x1bbc2b08d4f0bf6)) (q (w 0x1c742528c1306d2 0x10446484b30e62 0x119c4128aab0c5a 0x109c1ad8827193a) (w 0x1c5c58d44279046 0x130c46587888a57 0x18b402088ed072a 0x147c306882d1a2a)))) (q (q (q (w 0x20a423388191042 0x17ec6c884268bf7 0x10a44b4442788ce 0xd4468c43f987f2) (w 0x1d3c17282328853 0x16ac2f382490802 0x3454381868d12d2 0x2aac1fc84290d82)) (q (w 0x20643f28821104a 0x119c476862d072a 0x1043988a951196 0x209c41688c9134e) (w 0x130c68a878887f3 0xe5423388191042 0xff44a54401905a 0x2c4468a852a8853))) (q (q (w 0x14ae41688191042 0xfe2360c4671881 0xf5c40d85fb06b6 0x54c24981290ed6) (w 0x1b0464e8823094a 0xd6e128846711da 0x1b7c5d284fd0801 0x232c2f383510626)) (q (w 0xe3c41088ed105a 0x130c02087311032 0x119c5ac8d150c5a 0xfe61ad848f0882) (w 0xfe44138bb91051 0xc4c36f8ba509f6 0x232c39885e706a2 0x104476881f0986))))) (q (q (q (q (w 0x34542208b590c5a 0x2084233882d091e 0xfe61ad838f1032 0x13ec5dc85fb1555) (w 0x119c5ac881f06b6 0x5dc41244019052 0xfe42ee88270bf6 0x1c740208731152a)) (q (w 0x2c4438b84011192 0x206c1ea83130dbe 0x2d6440f87fd084e 0x18b4261882111da) (w 0x20641ad838f08ce 0xdfc2c183ae82ef 0xf5c3b5803902ee 0xf4441484271036))) (q (q (w 0x18b4476881f0966 0xd6c64e846716b2 0x1d7c66b40398ffa 0x119c47683d106b6) (w 0x3884432830082ef 0x5dc244882d16ae 0x1ab41eb83db1036 0x119c3168d6f11da)) (q (w 0x1dac40c87e51042 0x5de64e8cab0252 0x23b446583db0a55 0x147c233862d0082) (w 0x22c41eb881a87f3 0x122466b84cf11da 0x4a43b5817707f2 0xd6c64e84671956)))) (q (q (q (w 0xfe6094876a82ef 0x206c090845918f5 0x23b45fd83d112a2 0x78423381250ed6) (w 0x32740bb80e90072 0xe409184908073 0xd6c18d8315193a 0x33540a6403982ee)) (q (w 0xc6428c8b4e82ef 0x1ab436587c08633 0xd6e1708d6f0c16 0x100641f880b0f7d) (w 0xc62213c9a309f1 0xa7c50243198a2e 0x12460498b8e891f 0xc6415482a50299))) (q (q (w 0x124e1fe8cb48633 0x129640f8e9304ed 0x17a22fdc9591a35 0x2e840f645418a82) (w 0x1b0628c8517009e 0x291a166c2890599 0x1f5a365c51b0a2e 0xb1601e804f058a)) (q (w 0x2f8c6ac81571931 0x51428c851700de 0x1bbe41181490296 0x22ec04f8a7d0fad) (w 0x19a43dc8d3704ea 0x88c3068c651d4a 0x5245af89af136a 0x2c1441181450296))))))) (q (q (q (q (q (q (w 0x15c238dc5170a3a 0x16ac27e888d036a 0x146c28b80410e62 0x5140a4814b16ce) (w 0x3b4c4ca475f8446 0x9fc65a83f515d6 0x88c3af88890a6a 0x22645b385190a2e)) (q (w 0x5240a2871b0c1a 0x11444d7475f8296 0xa0c3cc8093016a 0x5143818289053e) (w 0x1044c681490296 0xb1470d82d68f13 0x3a94608885d01f6 0x52c47189790f12))) (q (q (w 0x14640a481450a2e 0xa1c0a7816b1132 0x3a9423d8799016a 0x5240a2814b0f12) (w 0x520b5c06f1132 0x145c0b583230a66 0x18343af88990a32 0x88c222416b8e36)) (q (w 0x13f402087310b56 0x25241638d59111a 0x145c3068b6702d6 0x51438d851b0a32) (w 0x321a0b5c14b0292 0xbbc0ff89870c02 0xbfc6028b790326 0x1ab423b85e90216)))) (q (q (q (w 0x1046b787031196 0x223444c871b0fe2 0x2d9c28d8517058e 0x5140a58c650e36) (w 0x2172162c14902d6 0x1b2c7708369080a 0x23e4446857103a6 0x9dc04984630646)) (q (w 0x188c4ae84671d4a 0x104471870302ae 0xb140378be31ab2 0x146428b889918ca) (w 0x1c6c0b588230a36 0x18340a58149028a 0x9ec67485a082d7 0x5ac43d84b90a32))) (q (q (w 0x183463242c58a36 0x52c0a28269058a 0x5444c42c58292 0x36da202c9490c1a) (w 0x1014411444587a2 0xb1628c8517058a 0x48c4c386c11459 0x33043dc85e910ba)) (q (w 0xbbc17588cb0f32 0x11ec752847705e2 0x1c0c4de80410d02 0x52c0a287f10c16) (w 0x222444c84b90292 0xe5c273440580de 0xbac46585e90e9e 0x25dc020847305de))))) (q (q (q (q (w 0x2d9c2028703137a 0x212c3f8860d1132 0x5140b5887b0972 0xb16162814b0292) (w 0xcba202c51f0029 0x1bf416c89bb04fe 0x222429a8d6f137a 0x22646328417080a)) (q (w 0x146418f85170c1a 0x12e40a4814b028a 0xb160b582c510f6 0x1d1c42e8c110ee5) (w 0x226437782c7111a 0x2b1c11183f50c1a 0xb144da8deb160a 0x145c0b5887b0972))) (q (q (w 0x146c28c831f0a3a 0x64c64281f682d7 0x20e46b7894f0d5a 0x88c120887502d6) (w 0x22640b5814b136a 0x5441142c58c1a 0x26f4259851f1082 0xb1e17084db10f6)) (q (w 0x13f44b483f515d5 0xb1c0c98571111a 0x26f426d84b310f6 0x146c28b82c516ce) (w 0x5140b5883905c2 0x183444c814b0292 0x21ec1fa84ae858b 0x136c2598969097e)))) (q (q (q (w 0x16ec5b389bd09fa 0x66c748822301a6 0x1bc5bf888d12f6 0x146c28e8517058a) (w 0x5140b5883905c2 0x183444c814b0292 0x11cc23b8bda858b 0x16ec3c489bd0452)) (q (w 0x27a411182030402 0x143428e851712f6 0x66c170884b0fe2 0x1bc5bf8be3111a) (w 0x5140b588390a36 0x14d40a7860d1132 0xb1444485330646 0x26d2163c5170a32))) (q (q (w 0x31941ad814b0482 0x222416389491046 0x146428b860d058a 0x5240a2816b1072) (w 0x122412f41458296 0x22420a4c0b50556 0x1aa420c4145828a 0x1f720a5c3b104c2)) (q (w 0x349c227416b947e 0x1f443f0846d058b 0xb1e1fa80930f8e 0xb1c18fc0b50261) (w 0x10161f38b3886b7 0x1f74163845b06b6 0x40c1f28050858f 0xf8459c4103828a)))))) (q (q (q (q (q (w 0x15c1f083c886b7 0x105e66883ce87cb 0xf416380930d3d 0x38461644af879e) (w 0x1dd43b68ac10a1b 0x32c57289ec8a2f 0x143446145198a3e 0x1c46ce81de8a1b)) (q (w 0xab4154814d0b16 0x146401d81450512 0x9f422b83cd07ce 0xe241be831f00ae) (w 0xb4257802b0042 0xd447841df895e 0x24c14088e10c1e 0x2204286883e8503))) (q (q (w 0x24c140827f05ae 0xb1c1e683e707ea 0xc7c02b81df06d2 0x12bc015802d070e) (w 0xa065e2869e83bf 0xea156c27f1039 0x36f42a8827d0bf2 0x31d44f389e303fa)) (q (w 0x77c2098433062e 0xc7e0158027005a 0x21fc41a8a030f69 0x19544b589d50946) (w 0x145a219cab71a8e 0x43c09482d914b6 0xac18f806f0866 0x24c1b483890042)))) (q (q (q (w 0x290416380bb07ea 0x77c0a58413086a 0x1bc5cf8ac0863f 0x3aac0948c730867) (w 0x2ec049814b063e 0xf920efc2c703be 0xe1c25742c7828a 0xfd469641df83be)) (q (w 0x24c0a98323063f 0x77e0ef83e588b6 0x1f745cf8edd0231 0x109c22744af80de) (w 0x14366fa8938884f 0x26c205fc1df017d 0x1fbc43c8835007e 0x196c25c84c71092))) (q (q (w 0x237447684231bea 0xe2420b442389ce 0xe2422283c6882f 0x116c04984170fa6) (w 0x28ec3834417817e 0x8c25684b31272 0xf4452a803d070a 0x102c1c280511596)) (q (w 0x2fc22d8093082e 0x31cc2574417828a 0x116c0498051058e 0xe1c0a280bf0816) (w 0x145e31781fc895f 0x178414485f90fc1 0x55c72182770a7a 0xda41e7806300de))))) (q (q (q (q (w 0x2f5c4f5896915be 0x1a6c3e987db07ea 0x146e0208a950c16 0x1f7428d840d0205) (w 0x116c22b80930fb2 0x1f242578417017e 0x10340b5451b83be 0x2fc28d845b1836)) (q (w 0x7c46bf416b828a 0x32a4031862f0fba 0x77c28d816b0a16 0x5ae20b80bf08b6) (w 0x7c4031862f1afd 0x31da0f8c50b1952 0x5bc031851b8c5e 0x32a40b741f183e2))) (q (q (w 0xac0948eab1682 0x7c44ff8057079e 0x77c04980b913ba 0x299420b850b02d6) (w 0x12bc05f845708b6 0x7c6031851682df 0x196c5608129156d 0x2e40f8806f11ba)) (q (w 0x12bc22d816b0126 0x5be0ef80bf02de 0x2384069802d1511 0x5bc34f803d079e) (w 0x2fc22d81df0126 0x2c74617416f82d6 0x2b4402180490ede 0x7c615a877300de)))) (q (q (q (w 0x534286816319cd 0x8408782f305ea 0x306c54b83d10a32 0x1bf434d803d03e2) (w 0x35bc30588e10d3e 0x24c094814501de 0x116c0b584af08ae 0x5bc0ef80b9017e)) (q (w 0x1a7c34d81f082c7 0xd6a0f8c60b11c2 0x10340b1812f028a 0x58e05f845b02de) (w 0x58a179c2d91ba9 0x3260ef80b90192 0xb40b1c2f305a9 0x3bc60e83c90ee6))) (q (q (w 0x334420681031ce6 0x30740f842f38252 0x134c1be83a5058e 0x12bc04980c905e6) (w 0x116c0b7840d02d6 0x3260ef80b9017e 0x1ba0f8c0930501 0x196c01e8ac10a36)) (q (w 0x108a140c8dd0d3e 0x147c031865d068e 0x10341e883e10502 0x7c41f08433028a) (w 0x5ac25780930192 0x2fc22d816f081a 0x54a05fc14503be 0x3122064c0bf016e))))))))) (q (q (q (q (q (q (q (q (w 0x26b40fd8d4302ce 0x90c209416b80ca 0x1004440416f828a 0x2dc0a583f51d2a) (w 0x4941f0840f0162 0x10620efc145017e 0x10c405b81df1d5e 0x77e0a280bf07c2)) (q (w 0x27fc20980f702dd 0x18405f80b703be 0x268c22641df817e 0xc8c69641f189f2) (w 0xfd404983cd0487 0x2fc0ef80610192 0xf4474b84f883bf 0x1834662428180d2))) (q (q (w 0xf34191844d05e7 0x1ad44c889570502 0x52c03083f50d5a 0x8421a8a8086b7) (w 0x2a641e584131482 0x113a1e4c0611d1e 0x26441fa860d1856 0xb641e482810dfa)) (q (w 0x1a4102835b0602 0x389c21342818296 0xd6e1fa83d107ce 0x2c4c54281251be9) (w 0x30ac22689910dfa 0x3a3c1e683230c1a 0x2c41fa809306b6 0x2fc03081df0192)))) (q (q (q (w 0xec20c8b4c86b7 0xf3c4f083870a0e 0xbcc0f843c98b2e 0xf442ce83c90646) (w 0x5340b7831713ce 0x28442cb86d102d6 0x24c140806f09ea 0x77c06480b107ea)) (q (w 0x2fc05b814b00c2 0x2f4064c14506b6 0x12ec0878a5c8297 0x13e449c82d914be) (w 0x35bc35686fd05fe 0x10c4205802b0042 0x5141e88a3f086a 0x18340a5845b1832))) (q (q (w 0x52c30689728297 0x2b7c252414b8192 0x188c15783f50126 0x31dc037416b8082) (w 0x2fc03080c902d6 0xd8c5e889c482d7 0x24e20b7cc111952 0x28a4259827711d2)) (q (w 0x244539893f021e 0x884099807b0562 0x1844e28a75154e 0x2c2a0efc40d07a2) (w 0x35bc0c186ad127e 0x77c0378169151a 0x16c420689ed0fbe 0x14640a7816f0a16))))) (q (q (q (q (w 0x24c0b5851f183a 0x2fc03084570192 0xdf4010802d028a 0xda41c383890056) (w 0x52e06480bd0296 0x33a20b4cd291085 0xc8c4ee816b950a 0x24c09183f51a5a)) (q (w 0x2fc0a580b302a6 0x47c1e7414b870e 0x2fe05f814b07ca 0x51422c8483120d) (w 0x52e0a28320823f 0x2a720b7c14511a5 0x51450a4183828a 0x5360a2814c83bf))) (q (q (w 0x12320f8c14517d9 0x5145ee4281828a 0xc860a28c8a85e7 0x2ff21adc1451209) (w 0x5146414363828a 0xf960a285368793 0x28fa200c14508a9 0x5146884417828a)) (q (w 0x108e0a28d228833 0x34d2213c1451535 0x5145d54433828a 0x11360a28e9c886b) (w 0x14222ac145183d 0x5146f24051828a 0x11660a2875688af 0x36ea246c14516e9)))) (q (q (q (w 0x51472044a5828a 0xf860a283e0895f 0x369a269c1451b2d 0x51449444f5828a) (w 0x146e0a28b7a8a33 0x122a033c14500cd 0x5142bc448b828a 0x14ce0a28d648a3b)) (q (w 0x247209ec1450279 0x5145f84535828a 0x15460a287b28a6f 0xc22b8c1450ff1) (w 0x5141d54031828a 0x15e60a289b28757 0x8422c5c1451875 0x5140bb4211828a))) (q (q (w 0x10740428afe828b 0x12c1958de71a5a 0x31a0bbc69f11c2 0x16c61ca80c51d8e) (w 0x382a2f0c26f16f1 0xc2c6334601865a 0xc2c47946c18612 0x66c25f46cb8612)) (q (w 0x20bc185830700de 0x1d0405f8bd28da3 0x64c1f783c08ddf 0xc1446e84bf0dae) (w 0x21521f7c30b060e 0x1d06071871b8c1a 0x1d021f7c3ef03fe 0x12fc36b83c103ca)))))) (q (q (q (q (q (w 0xc2c183830511ba 0xfbe42283ef00de 0x53c6648d0b108d 0x182c375869b125a) (w 0x1d06184830511ba 0xfbc2a5860d10aa 0x14cc6a147578446 0xbf42fe85e88ebf)) (q (w 0xa443a081e30a7a 0x1c7442a892d1bda 0x1834356873d0d36 0x35bc30588c9097e) (w 0xfbc2ab830b060e 0x1bbc42342fd80de 0x5343af82fc8e83 0xfbc111823d0eae))) (q (q (w 0x1d5e0f886ee85fb 0x21541488ecb05a1 0x12fc0c987cd0c1a 0x21223afc3070616) (w 0x1d7c53f878995be 0xc2c18384bf0326 0x1d0217ec2fd0612 0x1cf42f5846708da)) (q (w 0xa442e186c1140e 0xbf41f7860d10aa 0x202c236871a85fb 0x48c07b87af1092) (w 0x24c04f89cd0f1e 0xbf4368882f0612 0x3dc42446c187de 0xc2418380d30946)))) (q (q (q (w 0xa4439d87ae8947 0x20bc30688550246 0x275425189cd017a 0x292c37686e70d6e) (w 0xbf436882690d82 0xbfa251c44107de 0x1b0645d86cf0572 0x1a6c36082910e35)) (q (w 0x292c37686b71216 0x20bc25187cd0156 0x32dc42444a385fa 0xf7c1cf8b2b007a) (w 0xcfc184830702de 0x17b442a439f8dde 0x195c30689871196 0x23343b78225040e))) (q (q (w 0xf402e8e071c02 0x1b4428f830d0fd2 0x1e3c14786ef08ce 0x20bc2518847073e) (w 0x4c2112c3ef05fa 0xcfc11283cd07ce 0x128c423839f0222 0x8961f782fd105e)) (q (w 0x2cc6648ca10f1d 0x31ec0ff859d0126 0x8943e689c50b16 0x1b442518847067e) (w 0x2fca112c3ef05fa 0xbf61708bef12fe 0x2f92186cc1500a1 0x2ee45af814b087a))))) (q (q (q (q (w 0x18021cfc5051526 0xc321f7c307060a 0xc361c286ef067e 0x16ea1f7c3ef1089) (w 0x14f42e08a371976 0x1a6c39e8e310bd6 0x11b422586ed1322 0xc1430688550522)) (q (w 0x89442785050612 0xe7c3c444a3908e 0x213c18483070946 0x23cc42a4225844a) (w 0xc2418582250c1a 0x2cc26b8788844b 0x1e3c2338309060e 0x128e306885508f6))) (q (q (w 0xd86184830706c1 0x189c6908e1914e1 0x21242088be50966 0xc1c25187cd15be) (w 0x128e30688550612 0x13cc22b83d70edd 0x15a44228c630b42 0x2a2c5cb89d30ada)) (q (w 0xbcc2668365139e 0xc1457c80f30966 0x20ba22bc411060e 0x2b7c42484571be6) (w 0x19a43d78309060e 0x2baa22bc60d0946 0x128e20889d313ee 0x115c2838adf1092)))) (q (q (q (w 0x115e3068309060e 0x11b4279cd270895 0xa443658457108e 0xc24182860d10aa) (w 0xc146964225844a 0x24c27044578612 0x89442841838306 0x15a628284d2844b)) (q (w 0x15b618483051a15 0x13ce184830509e5 0x1f3425983d10305 0x273c06980f71532) (w 0x60e208838713be 0x13c2c5cd251001 0x8c34a876f15aa 0x2144183830501a6))) (q (q (w 0x27642c546018f9a 0x24c013898b0ede 0x1f343008435139e 0x2e344288307060a) (w 0x27c20c1c183108a 0x12cc575458b816e 0x89440c858b0306 0x183442841838822)) (q (w 0x211c693856c8c03 0x180442a41838306 0xc1c56f41838306 0x60e0c188490612) (w 0xd8425c896518f9 0x2004102875486c3 0xf5c53d84671306 0x24ac01e81250ede))))))) (q (q (q (q (q (q (w 0x89440c8307060a 0x8141b6460181d2 0x180442280651002 0x4943b7892b007a) (w 0x89440c80b701d2 0x1bac237844a8c03 0xc1409188dd0f1e 0x180630088470612)) (q (w 0x60c184830b163d 0x26ac34ac2230613 0x11bc42a878f0162 0x89440c84f308da) (w 0x2dc34a8db289e7 0x18043d784f3108e 0x2462279c2251032 0xc240208223152a))) (q (q (w 0xa242bb882e8c03 0xc244cb8b790572 0x10454a8529029e 0xc1418582251032) (w 0x7ec40042b9909a 0x215415c81ff03ce 0xf4294814f002a 0x10434f88e1152a)) (q (w 0x13cc3e6830b060a 0x24c42682251032 0xc2c182884d0c02 0x25d215cc2251032) (w 0x2bf2140c6ef0502 0x2122185c6ef066e 0x277419083d106c2 0x211c377833f08ce)))) (q (q (q (w 0x206404980c908ae 0x2142064c2b9044a 0xcfc57e842f0206 0x21521b0c2b90dde) (w 0x88c3c7856d1356 0x2374184809d0dd6 0x3241b0884708ae 0x89440c84f30f9a)) (q (w 0x32627987cd07de 0xf44288a830edd 0xc141dd83c107ae 0x20640b3832d060e) (w 0xae40648801044a 0x200434a899e860b 0x89440c82b90192 0x211c01e80ca860f))) (q (q (w 0xc1c04984570232 0x182c4858305108a 0x60c064880102ce 0x89440c84f30f9a) (w 0x104c0ef40c98572 0x8ec5f140cb862e 0x74a0c1c5050286 0x141451b8183180e)) (q (w 0x32404a8d1c8307 0x416082891083bf 0x89608a88b705fd 0x17b42f585c7130d) (w 0x80410186208573 0x102c03684aa860b 0xc1e205814a80db 0x38145268c630299))))) (q (q (q (q (w 0xe144e741b18362 0x117c21b8e7e8613 0xd861838426865b 0x113a1ddc96d0229) (w 0x30946b143ef934a 0x242c34d86cf04f2 0x153c51b44138192 0xcfc37d815288af)) (q (w 0x92c31044f38646 0x201c58a8cf70402 0x324147897119b6 0x171e28285da8adb) (w 0x151e0a585370a8d 0x20a44558d13107d 0x9042aa81828c03 0x176c0a18e448aab))) (q (q (w 0xf141d181b30aaa 0x2e1c2068547062a 0x103422f45558a0a 0x15522a3c5370a8e) (w 0x14142c183a31c12 0x23c449d45558a8e 0x3a340c780730d2b 0x29642ed814d0306)) (q (w 0x60e669806f0a0a 0x13c0f789151309 0x237c1338c7f10c6 0x8ec67885bb029e) (w 0x24ac66981830286 0x5c03785830aaa 0xe9c5aa8a59003e 0x6cc0d681b5157a)))) (q (q (q (w 0x64c18d8029005a 0x60e2828547078a 0x14145a58b4d0299 0x1cc34a8cd2831f) (w 0x115c0c081850242 0x141452c8a4f029a 0x2f3437988348303 0x2a1470c8d471bbe)) (q (w 0x16ec090863d19a6 0x2e1c1fa81810baa 0x1bc2c183a7031e 0x6d41ad80170ade) (w 0x7c1c181b3035a 0xf140c98a4f14b2 0x2e340c185050a8e 0x6062828547078a))) (q (q (w 0x60e6b786ad1d51 0x4d42f08821049d 0x182c276804f03da 0x61606488e312f2) (w 0x136064804d0c21 0x32020c7c0c9184d 0x7bc0d6c193056e 0x1fc1258c57009a)) (q (w 0x9dc13980e30446 0x20a415788ab191e 0x188c431888f0fee 0xb6447189790082) (w 0xb640d642678306 0x1c30841ad8446 0x1fc44e81ad0e46 0x315c1578c8f04ee)))))) (q (q (q (q (q (w 0x10431186f90496 0x784071888f0306 0x3243fb88ab1052 0x54c02b835a835b) (w 0x20a434f880f0126 0x186215bc8dd0cb6 0x9dc1398c270496 0x2a3410182b703ce)) (q (w 0x60c07186230402 0x20a43fb888f0082 0x3240d68c8f1156 0xade049835a8307) (w 0x33dc310438382a6 0x1fdc44780c919b6 0x227c13a43a78f3e 0x124c5da88291126))) (q (q (w 0x20fc24d87dd01d6 0x92c12a82570f7e 0xe9c14b82e905b6 0x1e7c4398e9505de) (w 0x79c209425585b2 0x1a7c3058b790092 0x373c08a42e98156 0x2e4a1d3c0c90232)) (q (w 0x34b423580df0016 0xff465e869f11c2 0xd2c2f343c58192 0x16f222bc53f0a46) (w 0x48c26e449387ea 0x4ec71987f28937 0xf5c7134523826a 0x2c5229fcb0d16a2)))) (q (q (q (w 0x11bc27c42cd859a 0x132c173894c88df 0xf5461384b485cf 0x151e06488ed0c5a) (w 0x1b3c01e80d30361 0x2e2413a4555901e 0x16ee1f08c168adf 0x1efa2edc9131625)) (q (w 0x12240c3463d824a 0xac2fb41878dde 0x17de0da8ba70a0a 0x37dc08b86530c11) (w 0xe742c046098fba 0x1fdc304810118aa 0x19544d3864d1bee 0x39243df8aed02f2))) (q (q (w 0x1f7408b88b50d5a 0x1ab47248609038e 0x4063ee8117116a 0x2d921cec5d71629) (w 0xfb4522865b03ca 0x1efc41f87dd11ba 0x175e06983ed8bae 0xfaa304cd3910e5)) (q (w 0x18a418082ff02f2 0xfc6f443eb8d6e 0x1c642a1464d8192 0x2c641db88ec8ca7) (w 0x27434f8e95076f 0x36a234ac8730f3e 0x2c4a360c7bf0252 0x33fc03746cb9d2a))))) (q (q (q (q (w 0x28846cd89e88da3 0x1b9e06488e312f2 0x228a379c91b0201 0x1a5443146f989fa) (w 0x23fc35046958fba 0x176a38dc0db0e76 0xb8416645db9d2a 0x182630488288e83)) (q (w 0x1d5645a86fd0979 0x1dbe414875f8d9e 0x285a3aac7550229 0x32457147898192) (w 0x185e06486168f1f 0x1872000c0c90001 0x32430f461d8192 0x13ae06484ea8c3f))) (q (q (w 0x26c2189c0c90625 0x32436147998192 0x184606486108d87 0x30c230ac0c90c29) (w 0x32439c47af8192 0x1ece0648c588e73 0x314a187c0c9061d 0x3244cc47b98192)) (q (w 0x1f360648ca28f83 0x2c423a7c0c90e9d 0x32434347d78192 0x1f7e0648d8c8d0f) (w 0x37ea3f4c0c91aed 0x3244db47f18192 0x1ff60648dac8ff3 0x36e2400c0c91715)))) (q (q (q (w 0x3246e4480b8192 0x93e064824e9033 0x10aa23cc0c908f1 0x32446a442b8192) (w 0x20be0648dd09047 0x2ad203bc0c900ed 0x32423f48398192 0x21060648dd288ff)) (q (w 0x30a422c0c91709 0x32473d40c38192 0x76606481d8908f 0x352424c0c91dc5) (w 0x32476d40d58192 0x21360648c5a9097 0x22a1e1c0c90785 0x32401f408b8192))) (q (q (w 0x1d660648758807f 0x3882427c0c910c9 0x32425a48518192 0x19960648664896b) (w 0x5da23ac0c908e9 0x3242d841778192 0x154607a85508193 0x31122d8c6ab04ed)) (q (w 0x1aae414806f055e 0x10d2082c1051575 0xac42fc485581f6 0x1164536843d0282) (w 0x24c445586ab03e2 0x1e7c16c810d051e 0x2cc53f8c0318c6 0x24c1b2864b0212)))))))) (q (q (q (q (q (q (w 0x104425584b310aa 0x3ec5c68abb1052 0x318c1088aae8563 0x117419189d900de) (w 0x2e4072816f0efa 0x2aec43182b10fba 0x2e341b483870966 0x12c4255864b0126)) (q (w 0x39620880fb10aa 0x12e456f85590f5d 0x6b42ee8b5906aa 0x149c27d85351146) (w 0x269c54a82af0a52 0xe3c464804100de 0x22740a588290ee6 0xec4377833904c2))) (q (q (w 0xc8c0728881111e 0x228c1b88ade835b 0x39444083430302 0xfd420681ad10c6) (w 0x32ba158c45f08c6 0xdac45187af036a 0x2b7c3a389a706d2 0x17741fa888f1192)) (q (w 0xd1c3078b590972 0x6b443188810562 0x118c22f83f5081a 0x2d6444041ad81ca) (w 0x6b423380e50563 0x1f740c1806e835b 0x2bf42068baf00c6 0x1ba1a1c90106b6)))) (q (q (q (w 0x9843b943658ee6 0xc8c717436b8762 0x1224111845d0b7e 0x188c54a879f04f2) (w 0xabc020828f191e 0x22741b5806f0d56 0x20a40d680bf0126 0x1f721b5c3b104c2)) (q (w 0x6b424480b30306 0xdac37783b104c2 0x35f42f988aa8a6b 0x16f40a785c11992) (w 0x201c311822304ee 0xa3c37784670082 0x24c03785350f3e 0x98441481ad017e))) (q (q (w 0x47a29ac36b0762 0x14d408480b900c6 0xec4130836b0dde 0xb6473e436b835a) (w 0x12c62386110972 0x45434f80d301be 0x24c44087f7111e 0xdac08487dd10c6)) (q (w 0x23244d388dd0cb6 0x6b4072860b0d6e 0x1e7c05987dc8a6b 0x1fdc447856d09da) (w 0x6b404980e51102 0x218c29a806f1052 0x2dc72b40e586d6 0x24c1b580e50346))))) (q (q (q (q (w 0x144406a40e5835a 0x6b6452858e81ab 0x31721b5c11115b1 0x3c41f6453598aa) (w 0x2fc258455981a6 0x15b61c380f70662 0x9841c385590961 0x1ba2acc56d0762)) (q (w 0x15b407885970bae 0x175e20883b104c2 0x8c2eb84170795 0x391a2ebc40f070e) (w 0x26344b5844b08da 0x1bc0a980411192 0x2e9c306833b0a3a 0x273c2b683b104c2))) (q (q (w 0xc8c20b8d3307ea 0x18c258840f00a2 0x212219dc3870792 0x17ce3b688370fce) (w 0x1bc3b28ee70f95 0x1dce70983008d57 0x81430680150f01 0x1a043b981168f5f)) (q (w 0x2374305865b0d6e 0x1aac3d785f310ab 0xcec03783b104c2 0xdcc1e4803d00c6) (w 0x6da19dc3870ada 0xbc6538073039a 0x16ec163803306be 0xbe1c3805707c2)))) (q (q (q (w 0x1f720dbc3870791 0x18c037860b1d42 0x98401781b7007a 0x12c4207833b0762) (w 0x6da017c56d070e 0xbe2b6802f1cde 0x15c5478e4b0cf1 0x2d4c1e4806f007a)) (q (w 0x52c4f38e190752 0x98401783630a3a 0x103c19d89cf0762 0xbe1c384ad0962) (w 0xbc01183871165 0x175c34e8aea839b 0x2f84213433b805e 0x52c4fb850719f6))) (q (q (w 0x2bac0e680230676 0x15b401785d701e2 0x278c2ac806e8677 0x175c011833b0052) (w 0x3aec6ee4363805e 0x16f411183630c1a 0xf441d2814b087a 0xcec54b83cb02a6)) (q (w 0x8c2eb8aeb039a 0x9842b6802f01e2 0x15e2017c3870762 0x18419888b3017e) (w 0x1b5442487ad0f96 0x20dc1c3806f040a 0x16741e541cd8fce 0x59c0318949199e)))))) (q (q (q (q (q (w 0xdcc0e6876c8663 0xe1c017850b0662 0xcc4773806e839b 0x734017850b070e) (w 0x54c18f85788677 0x1da43b18011001a 0x53c06b861d194a 0x248c510876518ba)) (q (w 0x1ddc3b3803d00c2 0x46305868106e6 0x23b462e846b0fad 0x249c1e8830109ce) (w 0x8c400883cf0796 0x25ec74886ad0452 0x1ddc3bd82e11ade 0x147c1b9833b0ece))) (q (q (w 0xbc285833100de 0xc82008c1cd070e 0xcfc3778103085e 0x7343548010839b) (w 0x1c9c20a4011805e 0xc7e01783870882 0x1bc3b282051249 0x4640498b2c8643)) (q (w 0x182c32d86810642 0xf4030806311ba 0xc860088373005e 0x105c20587ed09cd) (w 0xc7c0a983cb07a2 0xc7e19083870022 0x2aa40a085530b11 0xd8416a82d714da)))) (q (q (q (w 0xf2405f82f3004a 0x2ddc30684ad1542 0x4418f86a901f6 0x1d8a008c02f070e) (w 0x1e9218fc76d11ea 0xc7c45e87cb11ea 0x38641e8806f0af6 0x3c454c85970dc2)) (q (w 0x734354841501a6 0x44269856d0a12 0x46017838706e6 0xfb20e6c25d19dd) (w 0x1bc07b80d30022 0x1efa0e6ce19039a 0x2a343ee883f12a6 0x15c030806300de))) (q (q (w 0x88218fc011007a 0xc7c0db422196fa 0xe1c20a41cd839a 0x12c405f8b2c863f) (w 0xf22190c02f070e 0x3c41c3833180c6 0x3c4190433b839a 0x3c418f802e8643)) (q (w 0x61c098431f839a 0x15c0308bbf0a16 0xc8418f8a970502 0xbc1c381cd0676) (w 0x940b1402f8022 0xe1c00883c900ae 0x3ec198802f01f6 0x4ba008c387005e))))) (q (q (q (w 0x3dc07883cb07c2 0x27fa017c38700c6 0x2ba41e5802f0ffe 0x1b3a017c38700c6) (w 0x2822098c0ab131e 0xbc1e441638996 0x229a017c38700c6 0x736413883d1a26)) (q (w 0x12b42598ce9078d 0x2a34724431f870e 0x15c037860b0d6e 0x26f2190c02f036e) (w 0x12cc3068e471c32 0xc84544860b0c52 0x134c18f83390a3a 0x4425682810a12))) (q (q (w 0x184012802f00de 0xa061c389cf036e 0xf418fc0ab0d3d 0x268431643219052) (w 0x144191860d1c22 0x54c0db803d0642 0x10c425983f50502 0x441c384b1095a)) (w 0x18b42368d2e8643 0x54c0db80610642 0xe1c25684b30502 0x36f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217926),(8,14698537143),(9,3033037474736217297269997036726999103628779534),(10,15436537977),(11,8154429267762761384050),(23,14698537135),(24,9150643533480057020530),(26,1121499123834839191),(27,8892389092256384262289),(28,119309226369078),(29,136354878382234),(31,117578587760863920896786449),(32,420),(38,14351922699557398528015),(40,1085484072322023622),(51,8892285521559649763471),(53,131955422773392),(54,8486488680436583743642),(55,1425454),(58,986406528108871734),(59,53174921293819927686076028243750887446),(61,12215115830),(68,8080619704192298377230),(69,3689619057659869372442),(82,11437373171306787553299),(87,481935193209544730),(95,14161666199),(97,386577386038335467288713041540026365878298),(100,381132868187880385596724469937039189655558),(101,74962071826273027373998194),(102,517946396431958042),(104,990911227651121309),(106,472926894779105337),(113,8120623152),(114,131955825270898),(127,104581233684353502224728123),(128,72541379050624864860979214),(129,1085485721925050566),(130,842273747042017394),(131,2454453842597238586166346861051931),(132,118210050777247),(133,1441254696841199672),(138,157232243359766),(139,157232243359758),(140,157232243326990),(141,1414162722278776874),(142,15791237168294584082458),(143,8006855315719552426126),(150,131957167767739),(152,3210102802481504575514),(158,1058466322848104590),(159,14905419600110310195234),(162,1049437680969285774),(163,131953543487662),(164,9187523502030688821363),(165,14228750536),(166,12081004712),(169,1753174),(174,10847144907794660253702),(175,10847144912192706764806),(177,63775701401629),(180,104581233963612967367802962),(181,14631444636),(182,74961887160650264221007992),(183,119311441690777),(187,282281462117727569246540783638),(189,7248511035),(191,409868251980759066),(192,1058472920454709362),(193,9150666038282174193695),(194,819698566112337951),(195,72544072590571531473723507),(197,9150643509288452178040),(198,8523413677836462268531),(199,1751930493898842135),(200,127243907139973097386860582),(206,1342104577880981547),(207,1342130966160048171),(208,1342130966965354539),(209,131953946189999),(211,1116995523670302840),(214,986391685038006431),(216,1058448728514576526),(219,14698537114),(220,1116980129030930460),(223,12416573609),(226,7342531893376476957884493351698472),(228,69519064483545852848431127),(229,856725236946700783730016108570),(230,11807033228537045106794),(232,842273747243212914),(233,1058470170803470504),(235,131957167612079),(236,86744117320527988788535322),(238,85771571142672),(239,1841990941372784663),(244,16711630906),(248,136903762043084),(250,1288112510515535901),(264,98967926202513),(267,1277980),(268,8892371075658583056529),(269,1085494518957351078),(270,1711499814426804284),(271,129204361674911),(272,594267440659900176538755268723),(274,270246766048395286),(281,11289668611578937106450),(282,282280554095039643588122443794),(283,11289920815357093109778),(285,100617462112370),(286,102816485367922),(287,102816619585650),(289,109407246106646),(290,6973707030560253460595),(295,130869909538296972991258638),(296,16711598134),(298,72543445067938474611941423),(301,1085496716369961130),(302,1450044),(303,616564265231618840321659682931),(304,102816619053134),(307,9150666050928169631791),(317,1450040),(329,11437526317883373985814),(330,4464634533977927376921),(336,614054529363309102598229131288),(342,68312352552513622515048562),(343,1080990366620311591),(344,16107913304),(347,1040449725315268631),(348,62476170258210127769589112657001414690),(349,52177229451551811489398441050619756571),(353,114860719424477891580616733),(354,48384350765078),(355,954876934013632657),(356,481935193209561105),(357,851283145722814619),(358,824191721117311002),(359,265743168031678486),(369,12550627421),(370,1711431637256331309),(371,544998782736490525),(372,34457595853725325345546271),(374,9150517408498885935224),(377,121510733349021),(379,103916332548273),(382,792376530062711697818893344814),(386,15089887040847741313058),(387,986406530055766216),(388,8670956121173276180594),(389,8523377664983972364403),(390,8892389116448727556303),(391,2332739578539273610330769466179618),(393,1805998431794724936),(396,75264155630656302309892268),(398,1058472368484507807),(399,47832447049742),(402,4243233072146943696927),(406,9150580474289180573846),(407,1585382527622651996),(409,12027664488512367419398),(410,12027736546106405347334),(411,119861331779699),(417,5030631862747944185731426236416114),(427,1378133375638200343),(428,8560329705974331482318),(429,1040449725315334286),(430,50033618018335),(434,1035941726299537454),(435,842273745968218226),(437,7600896313664087515158),(438,824241198402494478),(439,1121523314097250473),(441,132505849684113),(442,32040223946949319195189320),(443,1486246157188956235),(449,1040445322906222615),(454,96217939026070),(460,10884029392041627942946),(462,131953878859832),(463,8892389116448727556210),(467,122414291183444772698447894),(469,8892371076209278574706),(470,11745468561),(475,396364601266192399),(477,2213875024314985824278),(478,1504246261309063182),(479,1945599024791339022),(480,1504245711217672206),(481,17531416866987304116436998),(482,284757040001736913736708644886),(496,116562259992721),(497,1630397080533745738),(498,8523382168583801094294),(500,8043613682685285965914),(501,1072090532096617398152890515498),(503,465522895184273126349768142905644115214342),(504,1121523315976298665),(505,193522167414871),(507,247615514129579597174357114886),(508,819741454112309264),(509,8523229028602338467990),(511,12765628834200219279389),(512,977399330801049742),(514,132505044304017),(515,129207784661167),(516,12470512453668838203410),(518,118211795902578),(519,120410819158130),(520,120410953375858),(521,8782565635006407006921443971874822),(522,986405979695562867),(523,132505379938511),(524,842273747646120104),(525,2312442299146564760276648040136722),(527,4766908530817115286564888622915607),(529,6899906535768945041562),(532,6937391256114866212516770131591240),(533,247616118186611472178669068294),(537,8523238036351483216022),(538,986406526230118514),(540,193522167373904),(541,4243233054552609906714),(543,8523413693231168676015),(546,1712219),(548,13318999609771288756258),(549,1540279456911474758),(550,1040449725315408022),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(554,986399382491603098),(555,113652235457531251960594505),(556,69823546729544850863652978),(560,2454453842597238586166346861051922),(567,193519885615129),(568,8634040080387332194393),(570,124523639542368447867977753),(572,1837523629521862681),(575,297135835857889432578000748568),(581,1121515617918369943),(582,8080516178031825715357),(583,66523607801873),(584,15975704552955713871886),(585,134152364900435),(586,8597218666330316988586),(589,106394622638976871993311319),(590,1558296054712647754),(591,1558361475721682970),(592,1558296054712582170),(593,1117016967100424306),(594,103916399558813),(599,98967926169768),(602,1747451637243011144),(606,23623065688),(607,58830449360938),(617,129207784661199),(618,50583642456090),(619,986407080079573106),(621,7785373756),(622,12987624833859280044119),(623,1585333595462557769),(624,414375148263784470),(625,1058472918307430542),(626,12765628834750780792858),(627,753744),(628,11745411121),(629,15090724729618878947342),(630,43433863667734),(632,4464639043075850993704),(633,8523328116583991533599),(634,842273747042107549),(635,534855082268526168386226962446),(636,23623041104),(639,194620672491619),(640,194621209362531),(641,194621209395299),(642,129208120270962),(643,15705358563),(644,15436898419),(645,15705333875),(646,1585386925266173968),(651,932353986262253710),(652,824257699667894444),(653,72844680538322124993282214),(656,321),(657,1612415116274950179),(661,7626800084242881631041392283811894),(665,132503232192687),(666,1000370411501817269607763140642),(667,1058472920589369458),(671,64685132110586143599943759),(672,13872496542763081728041),(673,1621353597059530792),(674,1621361843598065704),(675,247615514166455059375844483095),(680,12550791327),(682,86446866914429972905386015),(690,132506923425937),(692,1058472920723611762),(693,1080993118353318063),(695,2066283061724846440470),(696,75264155662188648540119154),(697,544757697290793402271590973580),(699,1121499123901980838),(704,32947139636544433371283490),(707,1058458625931436205),(709,986406528176349298),(710,131957302050988),(711,103366643867762),(712,1117005965138223182),(713,109412029908202684592807978),(714,13892804689),(716,1666447872617291891),(717,1080993118353334442),(719,70730241089731879131857010),(721,1666451723256750181),(723,97863179329587),(726,990912325216321686),(728,6288304630892586417713187142393894),(729,134705409581170),(730,544999332760977464),(731,124808731189362),(732,69822218379288214724108314),(734,134154512908402),(735,124258908258418),(739,9150643533478043730034),(744,13724918087124272185396),(745,136905641074802),(746,136905640812658),(748,8855401026316827549785),(749,12987588811663223259288),(752,30239791308823),(754,8523224525002308313241),(759,270242368001851406),(760,1017916332539568242),(762,1121524412870746278),(763,1080993118688862322),(765,544986138285670455),(768,1441288236308054198),(772,1080981570527158298),(773,432),(776,213857293451270),(777,1666398390298755122),(778,216056316706822),(779,218255339962374),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,222653386473478),(783,224852409729030),(784,15089887040847405711394),(785,3449143),(786,118211393167510),(787,1058466323385000050),(788,3547451),(789,175925820252177),(790,753752),(791,113812742430862),(792,981897978934591576),(793,8120918103),(794,3514641),(796,108205650081569638412247110),(797,118477903405421912725274630),(798,131952066830364),(800,3514649),(801,3547417),(802,1080977169930641423),(803,3318043),(804,3350811),(805,120410617782426),(806,5801016760042665667482119101923345),(807,3514653),(808,3959816221),(809,1837526379173314600),(813,3514655),(814,69823399137573463825432678),(815,14499591230488700059682),(816,4026990623),(817,14794739135668052885538),(818,247614909260620719114252640262),(819,3187043),(820,5906038813),(821,3186983),(824,3186987),(827,3350827),(828,270242369075757070),(829,120960977576123),(830,1040418382992457758),(831,264946674421302480245042307086),(832,3547439),(834,247603725700719154157431570448),(835,224307083714632),(836,3186995),(839,3350835),(840,767611684168065468537604784168),(842,1080981572138811544),(845,3547447),(847,2080555022),(848,32989308665882),(849,968376736504078450),(850,927828394320977935),(857,270242369075724302),(859,3547457),(860,3187015),(861,833192321423163406),(862,3285329),(863,3318091),(864,1080977170534899740),(865,1837523629186318408),(866,1085481322938507406),(869,1585399024592289884),(871,1288077325875011610),(872,1441281085924638766),(873,3383631),(874,393245),(875,3514703),(877,100954161428869262558674958),(878,3187027),(881,963870386419859479),(882,15385098017863092363295),(883,17780452830676257372643791779796344850),(884,11437526324480443850790),(885,3514711),(887,127008090284239),(888,66528171483165),(889,72542412077327680581369870),(890,265739867886141454),(891,3514715),(892,1080992561147732067),(893,396364600662482975),(897,66528171720760),(898,846816880043695580120248672326),(900,1414180314733232157),(903,1121514516997619865),(904,11585073225236054728730),(905,2957639),(909,96720817753091287584038941),(910,3416427),(911,12322888959833724805134),(912,3481963),(913,463901001343385614),(914,1085494518957662409),(915,126458200187035),(916,102266997989527),(917,1693481561117065304),(918,129207382007995),(919,3416435),(920,3449203),(921,86446239810705904330072086),(922,32040223802816536785543208),(924,36272091640008665385730100),(925,175925820325917),(927,463901001410535438),(928,100609273618458),(929,93468958605373),(931,481935743771099215),(932,1116994974383554617),(934,9187514494833447780466),(935,299613227610234533879222730786),(937,4243165518150721036314),(938,409875946682925078),(939,1121523315238363340),(940,2454429083796157685604828032860194),(941,1117016964818419826),(942,75264229494199290384801945),(943,3357703786014794047514),(948,127008761258150),(951,72542264201596531200221210),(953,96725207668329623993933838),(959,1040432681274695731),(964,264949393471234821048244518918),(967,1020099166066955370942114816029),(969,6715096760428079038481),(972,1747451636638908488),(976,827030392408698227366784393233),(979,571996610391591634844800704626),(980,132506923163803),(985,14942272545964605792262),(988,15089702383366206349318),(989,126454307012669),(992,2140029502325308669958),(995,16711401502),(998,31133529438104465258635282),(1003,222657816272968),(1007,14942074387581001416719),(1009,8080583716077814079510),(1012,14351832620417824284678),(1016,1837523629790265373),(1020,517245814935963457858698758852144938737698),(1022,27202970916779489044348934),(1023,113811198795921),(1024,940869492616817987341735567432),(1025,1414162721406165018),(1026,1085496717511073962),(1027,30790016974870),(1028,544983387359035417),(1029,4206118886174890352646),(1030,13208413748962376736809),(1031,1288077325875011598),(1032,66528238829624),(1033,15089981642828597755938),(1034,15385665541237277081626),(1036,1825612476385536330874805383479311),(1038,1017933376915914866),(1041,124836680667673518697365535),(1045,1017933926738837618),(1047,17780452833154253255857309269266481170),(1049,1117010367815032890),(1052,30226060341671993282936863),(1056,1837523629521952844),(1058,23575750736072334194630662),(1059,1837662168725258319),(1060,450385803542257681),(1061,15975330753636013957137),(1062,53171148218447224378777975823697911814),(1063,4464562470333958078481),(1064,3689767689093768347682),(1065,7600878292668978028559),(1066,265738769448296462),(1076,1116992773749702686),(1077,616567892599378012461369319538),(1078,7600896314770914394139),(1079,70730204155700334916419614),(1082,100617059360889),(1089,9150512881256066441231),(1098,6862891436129814568982),(1108,8043708259918338580506),(1110,32947139636544433706827810),(1111,986407080079966322),(1114,3383583),(1116,1117019161626460249),(1117,11437373169657520209951),(1119,1585403424383631452),(1120,5905973277),(1121,1288079525166702614),(1122,8486484176836486152307),(1123,1058459725644046478),(1124,416),(1125,3449209),(1126,1288059732078305294),(1127,544999333566054455),(1128,1058473471284658290),(1131,3088737),(1132,544999332492476472),(1133,2892063),(1134,428),(1135,136355885252797),(1136,2080587798),(1137,424),(1138,846853145309220565352855535686),(1139,66527433523256),(1141,12322888955985366491143),(1142,720976),(1143,1504253408134668358),(1144,1080983769818849307),(1146,59378997092381),(1147,3481959),(1148,517972787932479526),(1149,513460389258977294),(1150,1058466873409683663),(1153,990912328974811250),(1156,1035945575932575886),(1157,3547423),(1158,1058448728514674830),(1159,11142297321521979711530),(1161,131956026343517),(1163,131951864815675),(1165,1080966175754780699),(1167,1117019165788070071),(1168,109411771653782901061181479),(1169,11142315338119512449038),(1173,968374535870169230),(1174,1396182408629731366),(1175,1058448728716075162),(1177,1414180314733232159),(1178,1085496717980573866),(1179,284756435391235138336973930502),(1180,23623073872),(1182,1288079525166702606),(1184,2629947),(1185,32439351525418),(1186,1693419988130242616),(1187,1288072927291629590),(1188,1044962122311065775),(1189,846849518089030855946956030024),(1190,544998783005163580),(1191,3959832618),(1194,113812741693455),(1195,3514721),(1197,50033148256304),(1198,3481935),(1199,63777781809200),(1200,544998782937727005),(1201,1058466322915647630),(1202,3383643),(1203,1116992773749694494),(1204,63779392733266),(1205,3416379),(1207,86322065391674),(1208,3691380761),(1209,136351656902713),(1210,1040449725382910154),(1211,66528171884636),(1212,3481903),(1213,481918149437308975),(1214,100954161410918086504472593),(1215,52174531574135881641439197620817240110),(1216,1445722008624758840),(1217,968374536943952026),(1219,31738066224962816346259490),(1220,1085496714558021798),(1222,3449175),(1224,3383639),(1225,2066283061724846432270),(1227,491568),(1229,3394610777814538207261),(1230,1450043),(1232,1117010367546597430),(1234,247616118444883924500303011846),(1235,3416445),(1236,1040455772025569454),(1238,932341891634380959),(1244,32947139713105627036581922),(1245,12617998514),(1246,66528171753532),(1247,837756952401887248),(1248,2892079),(1249,23689920560),(1251,1062978720179241074),(1252,96217939001494),(1253,102816082550934),(1254,932341340804694166),(1255,986406529451376754),(1256,1017933926604423282),(1257,1117016966630621298),(1258,3416411),(1259,9150548930945954291766),(1260,2914918868504595914774),(1261,986405978688839795),(1262,13960339654),(1265,1040432130981970062),(1266,1040443126635159694),(1267,7896143326083057901743),(1268,26391433527334),(1269,8633787858466026315806),(1271,75264487744112170787610739),(1272,986406526565662834),(1273,1666398390298886194),(1274,544999332760969272),(1276,12618090910408166268950),(1277,842273746773524594),(1278,1121511768218574962),(1279,131955691233424),(1280,96768768688283),(1282,3758481425),(1283,3383667),(1284,63777848918072),(1285,3039543),(1286,747805852612901954708832616486),(1287,102816753819802),(1288,132503433502889),(1292,9150639005135377129515),(1293,13872496542212319518776),(1294,1693419988129865753),(1295,1116979576859156510),(1296,11142315338119445266446),(1297,846779546095444138),(1298,121510263619773),(1299,986400482137440410),(1300,136349642858551),(1301,32438814588954),(1303,9150639005139001606187),(1304,118761685434439),(1305,6107537434),(1306,1040455773099507878),(1307,1058473471284396146),(1308,990912328639144095),(1310,101716571013289),(1313,1711434386572542012),(1314,32989308600346),(1316,13208332681418425950255),(1318,842269349196808334),(1319,15772434587),(1320,23623041053),(1321,131955220422673),(1322,1058466322848465038),(1323,1842027227269890082),(1324,15772434575),(1326,1116978479696125980),(1327,1117012564556595289),(1328,1040432681274695830),(1329,981886983817855034),(1331,981872140209569820),(1332,47834058006550),(1333,12987624833859011608668),(1335,13651113095330338922551),(1336,66526627987487),(1338,96218677321870),(1339,1504245711217238030),(1340,50031738871839),(1343,986391134678106271),(1345,1085463728604979342),(1346,14631010397),(1347,517946946456313882),(1348,842273197286178931),(1350,131951059410991),(1352,972895730905194646),(1354,3449191),(1355,1040449725315760270),(1359,968388282986971311),(1361,118211594494102),(1362,819742001720664094),(1363,131953543487632),(1364,103915862761628),(1365,8634112154473641828406),(1366,13872496542762007986201),(1368,31738066224962816346284066),(1369,1035928531555958934),(1372,124259109585010),(1373,842273747041992818),(1375,990912328907784307),(1377,119311374598343),(1378,12214796342),(1380,69520134538887693346340978),(1382,1630427866859126826),(1383,6715263390866586460175),(1384,6715398548333900587023),(1385,124807925784691),(1387,12987624840459705319568),(1389,396360199998488593),(1390,1540278906819895321),(1391,6107578442),(1392,193522167308361),(1395,1099007517198532722),(1396,132505044115611),(1397,14765744338),(1398,21475295261),(1399,544999332492312632),(1400,986391685037965471),(1401,515043206896254627164032450700),(1403,117270269065076169429549090),(1404,990912328639144093),(1405,720925),(1406,1040449725517127830),(1408,63777849147452),(1409,936862535235395729),(1410,1099002566443196530),(1412,50031738740758),(1414,117658214400080),(1415,1085494518957400233),(1417,23623073880),(1418,491576),(1419,131953610391609),(1420,48384350666774),(1421,113652309244507546731610184),(1422,8486322008206566809616),(1424,8486331036855090659496),(1425,108816532386240517144068136),(1426,1288072926217814033),(1427,8338914727845095194738),(1428,1058470169864003759),(1429,8523382168583667310797),(1430,8486340044054076768371),(1432,1035915336006549520),(1433,15772434607),(1434,123323642009937538569273382),(1435,113810125045910),(1437,59379802398768),(1438,837770147146154099),(1439,203417369329699),(1440,842273197621723251),(1441,71032952232058840738758770),(1442,1666430276203339874),(1443,483376),(1444,59485386955573298366970991795922845730),(1445,1121523315976364201),(1446,1121520564311597170),(1447,8560329705974331457736),(1448,113260167823448),(1449,129758144364751),(1450,129207784571087),(1451,175929980952593),(1452,745560),(1453,12618090910408166268998),(1454,1080992019110232231),(1456,193520154042445),(1457,1058466873409683661),(1458,1288061931101593614),(1460,968391028141899890),(1461,544998782736498744),(1462,842274297670320242),(1463,8892141388779454971934),(1464,1098993770350174322),(1465,1121511768487010418),(1467,120410617757883),(1468,458800),(1471,15839617250),(1472,1080993118353457354),(1473,4026982425),(1475,1017928976990388338),(1478,120410953048178),(1479,15975704609030874193934),(1480,12214255646),(1482,120402764980251),(1484,8043600154838469697559),(1485,1540340479873966102),(1486,50033685127216),(1487,287),(1489,1116994972370288697),(1490,916177787583101432530488442964),(1492,1666456664415027250),(1495,69823841881953629843873951),(1496,1058472919582482546),(1497,129205167079583),(1498,846779546565034098),(1499,972895730301067417),(1500,1085496717980950733),(1501,14905419605058649391138),(1502,381),(1503,129207382007965),(1504,1548336),(1505,1860035030454681622),(1507,129205234262173),(1508,8043708259925788049435),(1509,12618090908207934595091),(1511,1040455772025577647),(1514,118761684885527),(1516,1121520566325100658),(1519,6174662673),(1521,8560329705972183711912),(1523,1121523315238314134),(1524,3506207),(1525,1085496717980852429),(1527,21475319864),(1529,21475319856),(1530,6973675500414187045006),(1531,119857371389982),(1532,517964540790104090),(1533,5906227217),(1535,100615783858237),(1536,8338910223695510675570),(1537,986391685037899935),(1538,21475827765),(1540,129208119681138),(1541,8338910223695779127410),(1542,792729753094307879),(1543,66526628241468),(1544,1044962122311327951),(1550,127008023118031),(1552,1666395090622799925),(1553,9150638968851158327395),(1556,1085494515534741673),(1561,129206576603278),(1562,8671010163818981802098),(1563,1058460275534569670),(1564,1116992773749678110),(1566,1085495068377850032),(1567,127005875372207),(1571,103366643802266),(1574,819742553087066140),(1575,6863017558368784269427),(1576,1558330689396105298),(1578,208928684867637),(1579,14315123789751940145186),(1582,14905419600110645796898),(1583,136351656902704),(1584,131951596347447),(1585,102816485294234),(1588,777501306706093033125370069039),(1589,104576326557677776622018591),(1590,1058449279075868826),(1591,193522167373853),(1592,126458200187051),(1594,119861331804371),(1596,129204428857489),(1603,517973337956999210),(1604,120407194779790),(1606,96218408771726),(1607,136355549462585),(1608,517946396499173398),(1609,131957301944492),(1610,1035946125889749142),(1611,1117012560395837527),(1613,1080966172868272179),(1618,1040455773166624934),(1620,8523413693780991590574),(1622,9150404799263056519191),(1624,134704335896755),(1625,8855432564711244300430),(1626,63779392602162),(1628,1288055334031802385),(1630,517963990832963606),(1631,11437499272096421175334),(1633,12765664863547799822362),(1634,136353804386393),(1635,3652689537967054798854),(1637,963883580156223566),(1638,65889777844154731103141894),(1639,11812593830),(1641,1058472916629209118),(1646,7600878300365559554063),(1647,120406858768467),(1649,13208386729564038815782),(1650,1116980126815584272),(1653,136355549462576),(1654,1035945575932321934),(1655,11812593819),(1657,108816532174561988472799270),(1659,3154452505),(1660,1116991675178483832),(1661,1058472370632253582),(1662,8634098664021563957402),(1663,1441281085925613624),(1664,13355924648408021327914),(1665,1116992773346942993),(1666,968375087236792473),(1667,117277610963816737841471522),(1668,74962256293718160435437736),(1670,8855495628299160641650),(1671,124806650757288),(1673,175929981100087),(1674,1116992770998689846),(1675,111613048217770),(1677,175929981108279),(1679,11807033219734508625975),(1685,132502896590993),(1686,47834259308566),(1688,1040432681274720431),(1689,13960339627),(1692,47832447049754),(1693,111833718681875605451677746),(1694,11437499272096421175318),(1695,8375664084311025746090),(1696,1121521114201645228),(1697,113811266068653),(1698,927840490828922958),(1700,487304289940056460222226387314046782455842),(1701,9150566931048664883227),(1702,43433863667738),(1703,8633913996085943459883),(1704,837753101695549498),(1705,927827290380279867),(1706,6107562013),(1707,2312442300355490579888528234397719),(1708,1035926881885814886),(1709,9150620988537844391975),(1710,2312442301262406305528384630046738),(1713,11437373169657520111647),(1715,1630361895557537869),(1717,1085463728873529489),(1718,1558295503815794717),(1719,413),(1721,1085494518957400239),(1722,13872496542762075299913),(1727,113811266068650),(1729,129208053096635),(1730,50032745373715),(1731,208914994651196),(1732,213862125977699),(1733,549957784193497929607120731413282958934050),(1735,7870322672225898957079418149060642),(1737,10551947481162623344671),(1744,1116992773615460380),(1745,136354072559709),(1746,103366643802269),(1748,131955220938833),(1749,842272098311438490),(1751,927841588997636144),(1752,34457706651298201522634779),(1754,10404369013427910443035),(1755,745552),(1760,7018293144695921571928420030791706),(1761,113260167282749),(1762,108202661326189092844003375),(1766,117277610963816738579562513),(1771,655389),(1772,32438411829274),(1773,842269349196734606),(1775,1080977170870165519),(1776,1085496717980688557),(1777,50031738830877),(1779,463919145969901590),(1783,355817359065563153),(1784,11807033199946923212847),(1785,483384),(1786,119856431865872),(1788,1080983767805583387),(1790,50031738740750),(1791,15089981642829000548386),(1793,129207784562863),(1796,129207784521915),(1797,12322780866295170981919),(1798,842273747780182166),(1799,206716307021912),(1803,8043744286519219970071),(1804,12483526717),(1806,990895282651824271),(1807,175937967849528),(1809,11806979151805337927736),(1810,8043618185727237677083),(1813,119860592615502),(1814,986372986695770134),(1816,1693419987324821559),(1818,1117005969499996217),(1820,539769061058762446553242501160),(1821,72538648572195291275821096),(1822,128657491050589),(1825,108203104088588605979025455),(1827,777501306705948902544131424303),(1828,175937967849520),(1829,1080992565912002603),(1830,7600896314764337471503),(1831,129758144340138),(1832,131953476337832),(1833,1080990368231252039),(1834,1117005967486820430),(1836,1116994972370542650),(1840,136349911810141),(1841,113260167405646),(1842,16107405405),(1843,131951059501103),(1844,12618036865563303231567),(1845,8855495615104014434446),(1846,113811198918822),(1848,1058472919918108847),(1850,846820506821127387566534443087),(1857,52174349017582079009859655311515041832),(1858,1116979579207491614),(1859,9150553435097082044446),(1860,103366643761295),(1861,32438747373585),(1864,481918149437284378),(1866,131955757875289),(1868,1072128614883428874845017071630),(1869,129206576603295),(1871,1116994972370567226),(1873,9150512881256066572303),(1875,136355549724761),(1878,120960977551519),(1880,702645112874147868),(1881,1612345298024603689),(1883,1441288230401441847),(1884,8634112156672665083962),(1885,8120885328),(1887,8486434619096563007647),(1888,91277847448039477437923375),(1889,6752314571529672384654),(1890,87421510402193),(1894,1085496716705767622),(1895,114363102126230),(1897,115458788237401),(1898,131952066830360),(1899,1837534625711849512),(1900,1819512527466627115),(1903,131953073455160),(1906,409860005442084886),(1907,3959808017),(1908,238048227221521),(1910,391858252256043039),(1915,783685163061567514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4448184b309cd 0x134c4b18cfb0a12 0xa060db8023070e 0x1de2190cdd70f49) (w 0x32e43bd8b1d11f2 0x2c9c46e865b0642 0xf2c484832307a2 0x441c38373079e)) (q (w 0x3ec01180f101a6 0xa0428381b701ee 0x1db2190c02f00de 0x32e4568877b0876) (w 0x1bc46e865b022e 0x2ac56881168663 0x54c46e88950cb6 0x34c0088331164e))) (q (q (w 0x141c0db80fb01e2 0xcc6017806f0502 0x1eac40b81ff0ca1 0xd141af80ab00e6) (w 0x103c1f082c711c2 0xe1c5938153170e 0x7401180f101a6 0x3ec14085070662)) (q (w 0x205a00ec011036e 0x34c6a787ab1006 0x3ec305862901e2 0x1bc1408011036e) (w 0x10ec41f42c7805e 0x1ef416f8a868663 0x741638331107a 0xbc03780f101a6)))) (q (q (q (w 0x6dc07d82810642 0x6dc07b83210fba 0x15d42bd88f4803b 0xbc037843b0fb6) (w 0xf2c1e8802901a6 0x8c1c380110f92 0x3dc3e580f10f4a 0x3a42140c1b701f6)) (q (w 0x1f2c140867d05be 0x34c017806f0f4a 0x7407b80fb01e2 0x376440b4281836e) (w 0x34e40378d4f0f56 0x3ec07880d3005e 0x7454b81530502 0x440db8023070e))) (q (q (w 0x23f425984e0805f 0x34c055813107ea 0xf2c1e883cf0646 0xbc54b81530502) (w 0x740db8023070e 0x1eac47a8816803b 0xbc2ba857b003a 0x8c07d83cb07a2)) (q (w 0x440db802901e2 0x24c08c4011870e 0x95c0e18986803b 0x239c3308b7907aa) (w 0x12aa014cebb1022 0x18443cc402f8822 0x4c613a8a1b045e 0x34042b081c10f81))))) (q (q (q (q (w 0x11c0f541b786e2 0x23dc47141c1840a 0x3c422a425799c6 0xb1e127860a8503) (w 0xc861a483951349 0xa442f585a504e9 0x59c02e8a828663 0xbbc14e86188677)) (q (w 0x1ab4602899716f2 0x9b447043459ade 0x337c589435f8d42 0x1ad44c88957089e) (w 0x12dc21543618d5a 0x2c4c27c83530006 0x19044ab80c7018a 0x264c13a856f0d32))) (q (q (w 0xc06443538136 0x4544668b1309f2 0x190432d8957018e 0x184431b40038136) (w 0x1403c842d011a 0x1612680c7018a 0x12dc1a881311015 0x233458984f90012)) (q (w 0x190c45a8707022a 0x9dc12680050c7e 0x1d1434c8a1d0bda 0x11ec04d83530006) (w 0x1630886188007 0x74a03cc505170d 0x22c4cb408d9a1e 0x326c414408b85e2)))) (q (q (q (w 0x31e4c08302818b 0x2982064c34f08fd 0x250468d413187f6 0xa543c6424d8e22) (w 0x17a214ac8431cb2 0xe4c2734353930e 0x237436b83d3077a 0xdce06f861086c7)) (q (w 0x1ba1c3c6b90f31 0xe4e0ff8c5d187e 0x22021d4c0950c39 0x185431d43bd8db6) (w 0x24f4461804b078f 0x151c23987988793 0x5cc34243e1831e 0x38c49682db05ba))) (q (q (w 0x9642de43ed9a36 0x145430c425984c6 0x8b40ca85ab0c22 0x18543634195826e) (w 0xd6c08f86ee84c7 0xfee19e814a823f 0x11921c0c38108a9 0x274a19bc463066e)) (q (w 0x62425744278a0e 0x1bba0c4c1fb03fa 0x35ac037442b88ce 0x10be05f845c885b) (w 0x1b0a02ec05d00dd 0x34ac03744318c42 0xaac3ae825e8877 0xf54212873884bf)))))) (q (q (q (q (q (w 0x361c3a98c0f18aa 0xb8425c8db716b2 0x1ab446489a71466 0x1004232443d9ade) (w 0x2f5426a440188c6 0x1b341bb445d91c2 0x2d841f044658c2e 0x12be6b786fd1612)) (q (w 0x2104228834909f1 0x38b225bc4c70d0e 0x12c3dc44d581a6 0x147606f88e089c3) (w 0x154e004800b11f1 0x31722acc22d04f1 0x83c03745618f66 0x15b60928da8841f))) (q (q (w 0x1ba2b7ca4d00dd 0x5dc43e436f86de 0xb845c145798fde 0x9e411185a68b13) (w 0x22122cbc1571b8a 0x251c03745a593f2 0xedc34f45a79216 0x20442ff8b14876f)) (q (w 0x1d522ddc29f0c5a 0x155403745d781c2 0x42e085806e8aab 0x1f2a0d8c1b100dd) (w 0xcc422745f399fe 0xcc64658623131a 0x1ba31bc8db1625 0xe541f7463b9a1a)))) (q (q (q (w 0x18b437583490016 0x237458c88e10d3e 0x32f43f7887911da 0x216c3f5832087df) (w 0x2c1db862d11da 0x1bac22788e10d3e 0x103c5ec432191ba 0x1bac19084508c83)) (q (w 0x53c13b445191ba 0x2e00588448c87 0xd2421486b90969 0x18b447686eb16b6) (w 0x1b743cc442991ba 0x23bc26183d511ca 0x18b4476898d12ba 0x39a225ac04111c6))) (q (q (w 0x257447783d5126e 0x18b447680a9131a 0xcac6f3804111c6 0x1a7630e866e8d33) (w 0x4a43d5415d82ba 0x1aae17d897e8d53 0x184409f82dd1b99 0x2d5c08c80a90c3a)) (q (w 0x37438386b71216 0x1dac1eb8adb09f2 0x206c3f2882110a6 0x263419885a48d8f) (w 0x6360c68d088663 0x2d622acc0ab0ab1 0x1b3641a85a59066 0x187a36dc46d0979))))) (q (q (q (q (w 0x28cc42080a30152 0x5b2370c429078a 0x1dc23a2c1af01f6 0x3a6403747559092) (w 0x4a43b6475d8c16 0x35bc35682fc8ef3 0x7ba17ec8c912d6 0x17ca3d7c137026a)) (q (w 0x389437045f39a26 0xff4464872f167e 0x1ef405583c48f7b 0x232439785a3167e) (w 0x37023dec15307fa 0x7fc18047c18d9e 0x200e0c48a608fdb 0x179242ec2df1629))) (q (q (w 0x1b1c41645e58556 0x1b1e0a988171342 0x220c23683210df5 0x196c36380ab101e) (w 0x1f82190c15311ba 0x203a37ac8430dea 0xc84602882d1106 0x182c35b88dd0cb6)) (q (w 0x259c3e5432182a6 0x206a190c3210df7 0xeda20fc0ab083e 0x5dc433486588da) (w 0x114423687fb1142 0xe661cc869090f7 0x182c1f5c20107d5 0x22365a3819b1113)))) (q (q (q (w 0x140e281861f0e19 0x225a0fcc1f900dd 0x4c440148919c1e 0xed4250480382ce) (w 0xa7c39d44a189ce 0xf454188829127 0x24c01e8802912b 0x237432d88e1022e)) (q (w 0x354405a8b3c9133 0x38442186cd0972 0x30fa44fc89902ce 0x20d4452cb4703fe) (w 0x2b841f0489f913e 0x2d8441b8843102e 0xd4a458c8dd12ae 0x2de4570835385de))) (q (q (w 0x210c68d85c3180a 0x38471287e70e92 0x182c35b88dd12ae 0x1282459cd6f0e7a) (w 0x237432d81170972 0x275428f88b30943 0x1e82459c89f1192 0x385c1eb87a188ce)) (q (w 0x70c64883ed0572 0xa44570822d1a36 0x20d4442881f1072 0x227c45987ef10f2) (w 0x255c36b865b0a3e 0x182c34d86b711ba 0xae60f08d6f0e7a 0x295c1f6c4730d85))))))) (q (q (q (q (q (q (w 0x80c25c8b59181e 0x210c5b08ae1049e 0x255c32d893d106e 0x1bc02787af11ba) (w 0x227e30586810572 0x171416d88cf02bd 0x1b0c62b866d0a86 0x187c30886150e32)) (q (w 0x382a2a1c203001a 0x1afc30e8377001e 0xaf60f782bd1b16 0x80c10085431442) (w 0x3534399877301ba 0x20d44428ae106c6 0x13c3d7889f10f2 0x1adc34082b900de))) (q (q (w 0x1cbc32d86d712ae 0x147c46488dd0c16 0x1ca43ad42b98762 0x1da41a085050302) (w 0x14140b383ab179e 0xae42828b3286ef 0x137c23087468b8b 0x20dc421883d07e6)) (q (w 0x37c5b084b9097a 0x171425086bf81c2 0x255c46489d50572 0x60441944a191ba) (w 0x364c35f809316b2 0x12840378d4d09da 0xae446e865b12ae 0xe4e3eb83928573)))) (q (q (q (w 0x29c45708c05103e 0xb844ab86b71a36 0x221446e860b168e 0xae43f78879106a) (w 0xbbc23e89868573 0x2c545bc87030bd2 0x1cf43f3878d1746 0x11f642185c31ade)) (q (w 0x225404984e90bdd 0x1c42250c1670b72 0x1cd22e2c82d05c2 0x24c2dc46bf9042) (w 0x24cc144877e8e23 0x230c32a896b1dca 0x936170824c8e33 0x38417087110e31))) (q (q (w 0x1c6610a8c3e8e23 0x1e5452f829f16d5 0xf40fe4729910a 0x7fc04981b30bde) (w 0x59c1f48c3f14c2 0x59c4c482e10e52 0xf415b43e9906a 0xff459f86e0856f)) (q (w 0xf41ad81530b46 0x2c246fe872f0126 0x1cce070851f1192 0x2f2444c88a900dd) (w 0x54a39ac2b90222 0x12e4316842b8856 0x255c39988430db6 0x1b6e39a82b911ba))))) (q (q (q (q (w 0x20c44338d131035 0x210c3a487028e67 0x2c2415b8dfc8e6b 0x1ef437784670e6a) (w 0x1b6c30586b70e66 0x1ba15bc2b90a3e 0x2c5236dca790e22 0x20c417086db1c6a)) (q (w 0x2ec404647118572 0x1bbc28283891802 0x14145878beb0a6e 0x18c31789e2811b) (w 0x212c38384bc8a6f 0x14dc03784050eda 0x20dc377833f08ce 0xc0a202c7110fce))) (q (q (w 0x13a60b386b709d2 0x1692317c8330979 0x1682202c6db080a 0x14f420b80510746) (w 0x17b4241816f03fe 0x1adc465878d0606 0x19a438387010006 0x1f9c41b8467097a)) (q (w 0xe42188170e92 0x25cc57e80931dc9 0xf7c20b816f081a 0xcfc00186ef183a) (w 0x101438882b70dde 0x38c40be861a8007 0x232c17783031176 0x37c2e786b70d36)))) (q (q (q (w 0x27d438387010bf6 0x20cc31784b90ebe 0x210c3f3883702a6 0x101415b88170e92) (w 0x1441ae815280a3 0xf451040038006 0x14629d83cd029e 0xe8e1f4850b1ae5)) (q (w 0x5bc2418067186d 0x1bbc19f8729023e 0x23c70e8c3287d3 0x2d52047c245189e) (w 0x1ca44ee808f15a6 0x253425982e70f6a 0x54c64b8b6b0512 0x20d4170888507d2))) (q (q (w 0x1dd47748706811f 0x23c1e883e70872 0xfa40a9806f110a 0x23e088883505c2) (w 0x1f7c3f4800d0231 0x242c62e8c570dce 0x2d1c74882310452 0x21fc0cd897b0c16)) (q (w 0x1fbc1d1806f011e 0x23e41a82e110f2 0x252a122c33f0a6d 0x1ae436e80a30812) (w 0xf6c26187990c9a 0x325c21c83f307b2 0x54c44288790fde 0x1c1c35688b5048a)))))) (q (q (q (q (q (w 0xa2427482ff0dda 0x147c19d83ab0eea 0x2164047883505c2 0xcec446806e8677) (w 0xb84047808d10fe 0xae442c887904d2 0x37ca047c003106a 0x23c40f82b98522)) (q (w 0xe0018835110a 0x23e6a6889900dd 0xcee25784770a8d 0x20ca1d1c003107d) (w 0x54a1f4c4670dde 0x1016233846d0dde 0xade15b80031101 0x23c414833b1611))) (q (q (w 0x223c3fb883f10c6 0xc47888ab1102 0x1026401806e8677 0x220400186db107d) (w 0x24c1a144178006 0xd0e37784670bae 0xd0c0a98ea70edd 0x105c19d82b70006)) (q (w 0xc44083a301c2 0x2f7c5ca8a768007 0x20c43b6808f008a 0x2cf2022c8dd0dae) (w 0xf427142b782ce 0xcee15b80930d3e 0x1b5c06e85430579 0x1a043d7869f11ba)))) (q (q (q (w 0x353410082030c16 0x1e043bb8ae106c6 0x1a9442a82050ee2 0x1cbc022833b00de) (w 0x4446b788c90dfa 0xc2ab84990a3e 0xf4c2638938857b 0xd0e23c88468677)) (q (w 0xe8e19d82970c42 0xa5c0af8c5d0d65 0x199442344178536 0x2fbc35a89570676) (w 0x185430e866d082e 0x105e170809903be 0x8a4257c3a30541 0x386426589bc89d3))) (q (q (w 0x1f5c4bb45378f5a 0x8046028c5d0b02 0x393412783630406 0x210c570871900de) (w 0x44441b87e71062 0x1bf430586b70aae 0x34ec62a453b9ade 0x105c15085cb0452)) (q (w 0x2154101820117de 0x1c6403784ed009e 0x219c04780d301ba 0x9a428f88970ff6) (w 0x35bc3a5860b0d6e 0x29122a3c8c90e5e 0x341c5a345a183ca 0x12442d87eb0fd2))))) (q (q (q (q (w 0x26e430245a5809e 0x170c2ebcc05137a 0x1dcc101820105c2 0x1a0435b85a50f5e) (w 0x17ee6b7874b0c16 0x45c17085a1168d 0x151c38c806f0bf6 0xaf4305890b0a76)) (q (w 0x2e9215ec5570006 0x1ab42eb453b89fe 0x151e32a88b5134e 0x2f7c23b820910a1) (w 0x20dc39a80e30cc2 0x1d2440b88430fce 0x24e446b85e88b43 0x11dc1758851130e))) (q (q (w 0x168441845d791b2 0xfa2d0c2bd0eda 0x186432d803f831e 0x81c355828b0d4e) (w 0x187433a46158412 0x250c053819f0c37 0x1bd406e86151922 0x1e04441822d040e)) (q (w 0x44444b87fb105a 0x242c36b87a0833f 0x185630588dd11da 0x19bc6c58a0b0d21) (w 0x44430a83208c9b 0xbcc5df432187ae 0x2daa332c463067a 0x199436389a10532)))) (q (q (q (w 0x2c945b280930f56 0x1dac10382090a8e 0x155c00187e50072 0x170c2d082e1057a) (w 0x6ec3eb864c8ccb 0x14440be8355026e 0x233c4a18b6b1412 0x170c332822d0522)) (q (w 0x2d1c0cf851f05c2 0x19362ab82bd0b42 0xa4412681131921 0x2d1c0cf864d10a6) (w 0x67e2ab82bd0b42 0x67c42d82fd1035 0x67e2d082bd0aae 0x225c3fd88490f01))) (q (q (w 0x17ee2fd8d4c8c9b 0x17ec42d87eb0ea9 0x155c2d0819f0c9a 0x16860718842833f) (w 0x1cf423b82eb06a5 0x1f9c6b78735162a 0xd4e42185c30e92 0x147c2d0c8170b42)) (q (w 0x155c17e464d857a 0x363a332c82d112e 0x2c541378681031e 0xb8433284ed0c16) (w 0x225c3fd8867105a 0x1c2c36f853a8ccb 0x14ac3eb831308da 0x290c19d8ae10986)))))))) (q (q (q (q (q (q (q (w 0x281c4d388cb12ae 0x1ab435786b10d6a 0x1812189c5c31042 0x5e434281c7177a) (w 0xc4c6028bf317de 0x20843f282e10b86 0xc4e2ab84990a3e 0x11dc288861f0d0d)) (q (w 0x282406e8137014e 0x250c6488b6b119e 0xa4417085c3049a 0x155c2fd8313045a) (w 0x67c034864d0cca 0x26920cfc003057a 0x29c3098477098e 0x32445038b6b1412))) (q (q (w 0x1ab411682e1049a 0x1ccc40d8e350b22 0x19940cf885b0fd6 0x67e30782bd0c9a) (w 0xf5412782990725 0x3aec30580290c5a 0x1bc726824d8a3e 0x1f9c41b811106ee)) (q (w 0x1d2401442bd9086 0xe7c0a98833057a 0x1f9c0cf80030a3e 0x2bca15ec83f1086) (w 0x29643c08a270066 0x1acc0ff82050716 0x1da44688359029e 0x2ee44e8814b0a92)))) (q (q (q (w 0xce1cf8505161e 0x13c01980d3011d 0xce1bb806f05c2 0x1ebc01487e915ed) (w 0x80439e86811122 0x35bc30580a90406 0x13c1db8d4d10aa 0xddc037831388da)) (q (w 0x54c15e851f0066 0xce0cf8003073e 0x1bf43dc833b1081 0xedc6b788e10096) (w 0x225c3fd83598d3e 0x54c019841f10ca 0xaf40cf8003073e 0xd2447240338c1e))) (q (q (w 0x315c62e86dd0fae 0x29c414c86eb0986 0x3aec3308be9168e 0x219c15ec46d05c2) (w 0xe4e24c885b0fd6 0xd441ca83871295 0x17b421c83f307ea 0x2644465895715ce)) (q (w 0x1ac435a85c10b9a 0x147c5f78aef0d5a 0x1ba1c3c46d05c2 0xe1c71a839306ee) (w 0x216c001839f02a6 0xcc43188671062 0xce0018011033e 0x210a03cc40f00f1))))) (q (q (q (q (w 0x26f4723419f8a6e 0x18a40ff8c3f00de 0xdde088860b132e 0xe1e25980331c32) (w 0x368406b89bd0b89 0x38643058b150c52 0xe1e1c384b3033e 0x28821c9c3f31085)) (q (w 0xfcc43388a7009e 0x182c37e86810726 0x25240a7806f1ade 0x1c942a4876902a6) (w 0x20cc39a43938a16 0x20b40558358872b 0xfcc1cfc8970ff6 0x35bc35686fd0e66))) (q (q (w 0xe4c0a98395083f 0xe4e019850b0e4a 0xcf445f8487176d 0x54c1f988aa8873) (w 0x10e66b786fd0872 0x10e46b786ad0c01 0xc1c382f30726 0x1edc2a143878966)) (q (w 0x37451083630f5e 0x23c0278ae101ae 0x1bf428f8e630bf6 0xdac30586811ade) (w 0x7fc61f806f1c8e 0x182c1bb89970c52 0xcc088819f1c32 0xc5c3928abe833f)))) (q (q (q (w 0xdde5ef877886d7 0x3b4c1fa8db50c25 0x1f5c32487171636 0x147c05a83770d0e) (w 0x170c41b80fd0932 0x1cc46b7873d011e 0x2d3a1bbc8430082 0x11f41bb88330e56)) (q (w 0x255c39e8c0515c2 0x2fa42e18d6f0d6e 0x147c41888430c16 0xe0418343778a16) (w 0xf1a183c0f10956 0x116c59e4381801a 0x46404982b68727 0xda41e086d91216))) (q (q (w 0xc8c44a83930952 0x12845e7816701a6 0x1bf41d18bee8873 0x105c1c0447d8d5a) (w 0x1bc02784ed1442 0x23c17080dd0872 0x225c3fd8867114e 0x1a04134850b0a3e)) (q (w 0x12aa1c0c4410c16 0x2f3c43a80d30726 0x57a21cc50b1132 0x1ebc0b9800d0d3a) (w 0x13b451080dd1246 0x147c2fd808f009e 0x121e305868104d2 0x1fa4373800d0d3d)))))) (q (q (q (q (q (w 0x291462b82310b4a 0xb845a38c05129e 0x216c3f588610336 0x8c66b786ad090e) (w 0xe04118843900dd 0xe060198003070e 0x13ac21cc841108d 0xd6419d8113090f)) (q (w 0x225c3fd8867011e 0x237432d8d6f0dfa 0x1bc1a08bce8943 0xe040a984a10462) (w 0xcc0cf83770a16 0x142c001836b0006 0xc820cfc3870066 0xa2c0cc868500d2))) (q (q (w 0x2fbc4bd894f02f2 0x20b4116883905c2 0x1ccc44b87fb1086 0xcc6b786ad039a) (w 0xd4c0714069833e 0xf5c30a4231902e 0x1f9414e86848643 0x2fbc60282e51042)) (q (w 0x2e921a0c5c31a26 0x1b7c28a850f0622 0x3406e80010a86 0x28846a687af06c6) (w 0xc841a0804f09da 0x1d2c37e86ad15c2 0x1a0402087311ade 0x8c45a384410c16)))) (q (q (q (w 0x147c39981cd00d2 0x35bc35680030932 0xd02000c033033e 0x1ab41898ebb07ae) (w 0xe545a38d6f0e96 0x54c39981cd00d2 0x67c6b786ad0002 0x2882000c0330a3e)) (q (w 0x37444788a30a86 0x2b8442a87af06c6 0x147c027808f09da 0x35bc37e860b0d02) (w 0x1bc455883f10c6 0x4019850b031a 0x1fa46a6869080d3 0x29c0b986190cd6))) (q (q (w 0xb3c65f82dd05b6 0x323c06280e31a36 0x218c3fb888f1052 0x1043118d6f0d5a) (w 0x403488ab107e 0x7640fa40018a3e 0xb8406b84cb0b72 0x1b0c239884680d3)) (q (w 0xa062c33b15c2 0x6000818d8022 0x2220cfcd750a55 0x219c3c0888307ae) (w 0x13c444867883eb 0x7d438c806f145e 0x225c0a9841105c2 0x8c643382691086))))) (q (q (q (q (w 0x411884a11085 0x4445580030066 0xd7c39d42318006 0x35bc35680d705be) (w 0xb840948eb68623 0x35bc356841103ea 0x54a0fac3110f86 0x400181f5073e)) (q (w 0x219c118882d1086 0x12cc069802e83eb 0x2bf4049862d11c2 0xc377841108ce) (w 0x181c1cb87388683 0x1d2c17084e702f6 0xb9431043539ade 0x131c25b836b8e72))) (q (q (w 0x38b4235846906a6 0x1bac069828d0516 0x238416786fd0e96 0xb3e0558d6f11ba) (w 0x1fec44b834102a6 0x20b401988a71086 0x411881f50006 0x38642658a7083eb)) (q (w 0x1c1a118c1f50f5a 0x396458989e30b4e 0x2d42598b8d004e 0x273c21a802f0126) (w 0xd06418849912de 0x1c64089824d00dd 0x20cc022808f076e 0x4118834102a6)))) (q (q (q (w 0x1f9c41b81f50006 0x10d2022c83f1062 0x96415980b501e2 0x6fe20883ab037e) (w 0x24c2338637128d 0x13342678aa308b2 0x104457584b305e6 0x10d405a87828463)) (q (w 0x2c5406980d7053e 0x40018e19011e 0x3bda126c04503ea 0x21844368d531132) (w 0x1140198111049a 0x12cc72a8b12849b 0x10d401786fd016a 0x1bc11880f11ade))) (q (q (w 0x4001824d037e 0x8c638c806e837f 0xa24126c2e10cc1 0x1fac15e42598756) (w 0x964037831310b6 0x400184990a3e 0x7d40df8153008a 0x2d9425981d8808b)) (q (w 0x223c3df891b15d6 0x6fe088804f0fee 0x24b2022c0450c1d 0x3140b9868f0b62) (w 0x70c4ab86230d0a 0x2fa4020832105d6 0x1f9c41b80e30cc2 0xa20e1c8171062))))))) (q (q (q (q (q (q (w 0x1d240e181531066 0x7d428f87e71062 0xa60f08001008a 0x9320e1c98711cd) (w 0x462126c0750522 0x1ee44174259814e 0x301434387e5053a 0x28c05482e117de)) (q (w 0x22441db83d50156 0x1ab439e8733039a 0x11420f8ebb1ade 0xcc0fa815308da) (w 0xc014824d849a 0xa602281f50002 0x34c159c43502a5 0x13b46a682e90126))) (q (q (w 0x93441888170e92 0x4001802900de 0x2382000c04503ea 0x634000400389aa) (w 0xe23680028003 0xa634f84e111c1 0x1165a382e107d5 0x182c41f888f1c96)) (q (w 0x12ec4cd418d80de 0x93675d815283eb 0x20a215ecc0d00dd 0x134a189c8ab002a) (w 0x145c03743418a12 0x2b84239880086a7 0x170c25c8db716b2 0x20dc42188351062)))) (q (q (q (w 0xdde6b7874b0dfa 0x219c1c0c0e10879 0xddc00a8387910a 0xe04689881e872b) (w 0xddc1ca83870e66 0xdde0008d6f0d5a 0x205c3a485411025 0x20c42e180c5002a)) (q (w 0x20dc3f388431076 0x46b7873d0dfa 0xe564568604870f 0x32d21cfc509080d) (w 0x172c1148c5519be 0x80406983a30542 0x5e41cf806f1a9a 0x1fec4338bef168e))) (q (q (w 0x1d2c37e86ad112e 0xe7e00a82691ade 0x13b41dbc18f18ad 0x2fbc5a382fd0516) (w 0x1ab444b87fb105a 0xa74456441f9ade 0x2fbc60286050fca 0x170c689833b05c2)) (q (w 0xe7c399841f168e 0x1d2c37e86ad070e 0x42ab83771ade 0x368c070875286ef) (w 0xb842698387910a 0x11dc400439f9086 0x12e46db8b5908e6 0x20d220fcd6f0e96))))) (q (q (q (q (w 0x20dc2e1841f0682 0x1fbc2c043418aae 0x136c14e84c7038e 0x2fbc6028a710c0a) (w 0x1ab42e182e1168e 0x186221ecd6f0e96 0x134c21e44a18fd2 0x155c284839f0682)) (q (w 0xf721a0c3770002 0x25dc273857d109e 0x1af43eb80c5068a 0x1a2c346868f0d12) (w 0x1d3c6b384e686ef 0x17a4177885108e6 0xa4468d880d0e6a 0x21c1bb823304d2))) (q (q (w 0x1c7460284570b56 0x255c39e8a950e62 0x35bc02088c90d6e 0x182c2e188dd12d2) (w 0x210c41e883b1d72 0x16aa1bbc8370fce 0x1fec44b82e509d2 0x6642bf8562873f)) (q (w 0xe8c2e582a087bb 0xe7e3fd8897073e 0x37411487cd0dcd 0x1bc5178e9112f6) (w 0x10f645387fb112e 0xe7c25bc01110cd 0x5e4020873104d2 0xe7e5a382e1162a)))) (q (q (q (w 0xa2c30c803f0d09 0x10f40f0839f105a 0x1d2c38e817907ba 0xe1c58a865b12ae) (w 0x35bc27e88c9168e 0x1fec45088a711ba 0xd041bb82e1112e 0xa741ca403f8002)) (q (w 0x2c543a584c70532 0xb846b78b4714e2 0x115c21843878fea 0x2aac41288210fca) (w 0xa4414c829d05ca 0x1d2c54a84c70986 0x29c458a83870e7a 0x170c1708d6f0082))) (q (q (w 0xd041bb803f002a 0x71c2b1403f8002 0x2641d441998332 0x7ee0fd806e838f) (w 0x24e4589834f1001 0xd060aa892c85cb 0xace04980ab0565 0x31e21bbc1290f85)) (q (w 0x13c441806f042a 0x22ac1d8888511f6 0x2c5210ac03f1086 0x24e21c3c82d06be) (w 0x1b9401d86ff0b2a 0x210c17088851b46 0xe1c01f821510ce 0x210c170888501c2)))))) (q (q (q (q (q (w 0x400a42158002 0x177c3ac4395842a 0x36dc20f833b0526 0x188c37e88b116b2) (w 0x20dc14880e30082 0x389468988350fce 0x20ec2ab8d6f0d5a 0x35bc3568e251a26)) (q (w 0x1db42b2883e873f 0x1f9c41b8db7109e 0x344c1cf8bc9106a 0x1ab40888e2501c6) (w 0x22c441a439f9ade 0xa7435f43a98fce 0x2d1c5f78d13148a 0x155c6a683a905c2))) (q (q (w 0x23846b786ad180a 0x41ca8215073e 0xdec22283ca8753 0x26c3c68b690296) (w 0x100419c8835102e 0x1fc1e3437b8126 0x344c350829f0fca 0x1ccc1bd82e117de)) (q (w 0x45c01e80070752 0x1ab432d839f11c2 0x11041ca8d6f11ba 0xdee10a803f0002) (w 0x202a1cfc2ef132d 0x1b3c6b188bb02b6 0x441d88170e92 0x28c20d415b807e)))) (q (q (q (w 0x208447086a1148a 0x2fbc689829d1c4a 0xe540ad82e1168e 0x1ab432d8623180a) (w 0x54c6b788dd0082 0x85601f821506f6 0x41bdc0151085 0x38400a8884872b)) (q (w 0x41ca82e1059a 0xa4c6ae82748753 0x202c1a0861884eb 0x37c13a80a7031e) (w 0x2d64233845c84eb 0xbbc13a83418972 0x205c3a48c051a36 0x1f9c421883b106a))) (q (q (w 0x1ab40208623106e 0xfc1d480011ade 0x38940708d1e84eb 0x21141e4881e81c3) (w 0xd7c09c807f000e 0x238435081171d22 0x25cc06080e10f26 0x110413a82e117de)) (q (w 0x1ab40e688dd0cb6 0x8561d482151ade 0x56e4218c0502b5 0x384367835d103d) (w 0x188c10a815302b6 0x237402086ad0cb6 0x20c2070c3a91ade 0x31741a2415b8022))))) (q (q (q (q (w 0x1ab460287df0c22 0xe4423242159ade 0x109a13ac71f0782 0x543e184cd0716) (w 0x34c20889cf005e 0x44c0548274868b 0x1b5c433887b0656 0x9d645087fb11ba)) (q (w 0x18b427383971081 0xf425984eb02f6 0x9d41c2813d095a 0x37406984990aae) (w 0x1fec44b88dd0cb6 0x44c275884082f7 0x219c43d833b1cd2 0x1bac32d8d6f0dfa))) (q (q (w 0x22843fd889711ba 0x27444e983f50022 0x34c24c817b0a0e 0x5406b834502a6) (w 0x1454289860481af 0xfc00080d682f7 0x12ba06bc39501c2 0x2fcc12481790376)) (q (w 0x25ac35686fd0582 0x8941dd8655116a 0x1fec44b82e1022a 0x8940498c94844b) (w 0x12dc20882690762 0x6ec0bd8234844b 0x1d2c14c807f046b 0x23843508a4502f2)))) (q (q (q (w 0x8945a38d6f162a 0x8d2112c2e104d2 0x5e43a580a30492 0x2c5447086a1148a) (w 0x8940a98b471ade 0x9a41ca82e101ae 0x35e070803f0002 0x201c34f80831031)) (q (w 0x1f9c26c80fd044b 0x1b44188093102e 0xbc32585070612 0x42088b27086a) (w 0x1d2401f80e10932 0x3572036c0d301ae 0x188c17780830526 0x2ac0208b15100e))) (q (q (w 0x20dc01f806d02a6 0x441d88430fce 0x1b606b8749102e 0x133c3d6423591c2) (w 0x5bc1bf86691206 0x26c26b878d08ce 0x2c9c28382350126 0x205c070803f0002)) (q (w 0x54a11ac0d70e92 0x205c03682351a72 0x189c6d0406d81ae 0x1d459383110a0e) (w 0x229a11ac2e1162a 0xf4433813d059e 0x20b4055880f02ee 0x196c24c87fb1142))))))))) (q (q (q (q (q (q (q (q (w 0x35bc3a5817b11ba 0x1b4170823502a6 0xfc070800101ae 0x1a1c1a4844a84eb) (w 0x44c25584eb07ea 0xfcc75d8e2d0966 0x9d468987e51342 0x196c37e86ad01a6)) (q (w 0x1d2c0bd88dd0dd6 0xb8411a81531ade 0xfc07080d700da 0x1fc20d40e18002) (w 0x1a8452288e10532 0x5ec070838706be 0x35bc58a81790e96 0x35c03682e1168e))) (q (q (w 0x76408b403f807e 0x5bc548814a80db 0x386306803e81af 0x76634087af049d) (w 0x2a9c01e86bb189d 0x24c66784e303fe 0x252211ac167056e 0x2a1a11ac2350a16)) (q (w 0x23c441f882905c2 0x20fc1c0886284eb 0x12c12c42939102 0xa4e070829284b3) (w 0xade10883ad0a31 0x1efa160c0e1107d 0xc2648d806d80da 0xd1625982f30de5)))) (q (q (q (w 0xd2648d8e650201 0x155c0888345060e 0x138c03743458a9a 0xfc1a2803d009e) (w 0xd7602a84e2868b 0x17e445a85c108e9 0x14e4049827d128e 0xbcc242833d17ce)) (q (w 0x8d213ec5570966 0xd1c13e423586ba 0x1e7c1a48bbf0502 0x8d40378149009e) (w 0x155c088888f0716 0xa4c0708345007e 0x12a401e89e4846b 0x7fc07882f30bde))) (q (q (w 0x1a466780930f7e 0x1fdc4478b3d05c2 0x2f3c1c981670a9a 0x1a601f850b02ce) (w 0x44425982f30611 0x1b213ec88f0fee 0x1fdc088891b1cca 0x25420b406d911e)) (q (w 0x9f4183806c8503 0x1bc027803f0a9a 0xb04070823500d2 0x22d423e40698526) (w 0xa041018201128e 0x392c3cf82e10cf2 0x147c13487f7111e 0x25240378149009e))))) (q (q (q (q (w 0xfc11a80690a16 0x1d72034c0e10582 0x24c0898a610252 0x1a5448d83590556) (w 0x23c08887f7111e 0x384160803f02a6 0x1ee421c406980d2 0x223c1ac833b0152)) (q (w 0x1a4431406d8fee 0x121422c406981c2 0x74a047c315062e 0x14145a58b4d0716) (w 0x1834452818c83a7 0x1a4134803f03a6 0x2002034c2930582 0x210434c418d89de))) (q (q (w 0x119c51888f8846b 0x38ea13ec62d1146 0x16a4193817d04a6 0x2d1c5f784c307ba) (w 0x228c27e88f904ae 0x1043988d6f0d5a 0x101c1fa814f04fa 0x1a7c0498c95167a)) (q (w 0x1a0a129c50906c6 0xb340bc820b0fd2 0xb845a38bef07ba 0x1ab43fb88a309fa) (w 0x12c20383211ade 0x1c7428481e104a6 0x38441f889d1192 0x2132105c29300d2)))) (q (q (q (w 0x804447879f0132 0x13b43d788550406 0x1bc4f7804f1a9a 0x182c35686810416) (w 0x38441f803f1ade 0x223c11a420b80d2 0x1a7c08b80a90f72 0x94e46e865b06c6)) (q (w 0xb8419d817b0469 0x2f2c129804b0c3e 0x35bc3a586fd0656 0x148c44e88dd0dd6) (w 0x82c0a98041152a 0x12e03480e1107e 0x12c105c0e110c5 0x10444fe82b68097))) (q (q (w 0x104430680891b52 0x22601f804b0526 0x141c4158b8d1d85 0x10d432584d90c4e) (w 0xf4208874d0956 0x94c06982cc84a7 0x1a441f808905c2 0xfc149804b0c1a)) (q (w 0x1bf403681168113 0x94e46e865b1ade 0x22740bb81130e81 0x94c0208a950a46) (w 0x12640448153107e 0xa4c025860d00d2 0xc8c4574069807e 0xda4049848b13b2)))))) (q (q (q (q (q (w 0x44425884350c96 0x3c40df40898822 0x7a420880890c1a 0x54c30682528113) (w 0x1bc02781e90112 0xa4c025803f00d2 0x894470404b8416 0x22644582fc80d3)) (q (w 0x20a2078c88f1071 0x6fe025817781c2 0xa3414581bb0941 0xb845f7894f150e) (w 0x1ab43fb888f01e2 0x237432d82591ade 0x3840df82c1045a 0xc1a078c0e110c6))) (q (q (w 0xc4404787bf0ae2 0xa4c03a860d107e 0x23e01f80f10096 0x2ac470806d107d) (w 0x20a44318d6f0dfa 0x12c047815301c2 0x5d409a815c80db 0x118c20583fa811f)) (q (w 0x23c13c415d88be 0x23e1168d3d01ba 0x23b206ec48909ad 0x5d6279869f12aa) (w 0x147c37784810cb9 0x7a60b7815c837f 0x141403c8bb90295 0x1444287852480f3)))) (q (q (q (w 0x8961a0887c8417 0x13b401e813d10c5 0x94e06982b30d3e 0x23f45b1816f0f21) (w 0x1044233862d0966 0x24c04d815309ae 0x94c6a688e10d9e 0x140a129c8dd0cb6)) (q (w 0x13ac11a427d8276 0x2841318332846b 0x202a140c0ab014e 0x12413c82770492) (w 0x187476c424982ae 0x44c391873f0376 0x35a149c0a1014e 0x52c19c816f085e))) (q (q (w 0x454124811881af 0x29520a5c90b0d36 0xfa45ac405780ae 0xfcc2154249906a) (w 0xade46e89570c5a 0x240a160c62f1069 0xb365958379074a 0xbce316860d1341)) (q (w 0xc2607b838b0829 0x293a172c47305c9 0x129c25683f51752 0x165c69643118716) (w 0x3714052827d015a 0x1a6c2ab81570656 0x2960208a950c16 0x20fc44082c30f7d))))) (q (q (q (q (w 0x182c31488dd0dee 0x298a18bcd6f0e96 0x140425f43219cb2 0x1f5c1d9832b0e16) (w 0x3aec23683f3096a 0xc9e46e895715c2 0x22e2195cb590969 0x54a19cc4670dde)) (q (w 0x14fc665433d964e 0x39645fd434596a2 0x1ec21a3c76d1062 0xd263b18a5d17f6) (w 0xd6656e8e750f21 0xd261a484cb14d5 0x2fe219cc3391989 0x287c537435d81a6))) (q (q (w 0xde63e587d913d6 0x1ba0b0c16100dd 0x7dc03741b38366 0x84e109806e83ef) (w 0x1ba0fec1fd00dd 0x59c03741af835e 0x17e02f806e82cf 0x1ba02cc05900dd)) (q (w 0x18c03741f383e6 0x196032806e80c7 0x1ba02ac05500dd 0x694037420d841a) (w 0xe064f3806e834b 0x1ba10fc21f00dd 0x7845f1438594ea 0xe460f08ac8870f)))) (q (q (q (w 0x2aca1c9c1e11659 0x2a7c037439583c2 0xea65a0806e872f 0x32a21d6c1e11351) (w 0x288c03743b383c2 0xf065b7806e8777 0x1ba1e3ca0100dd 0x243403743c9947a)) (q (w 0xfa6667806e87bb 0x1ba1fdc9cd00dd 0x278c037440795d2 0x106e4a4806e882f) (w 0x1ba213c1e11641 0x376c037442b9a7e 0x75e0eb806e885f 0x1ba21ec98300dd))) (q (q (w 0x311c03744459392 0x11763d4806e88b3 0x1ba232ca1100dd 0x272c03744759666) (w 0x12066d2806e88fb 0x1ba1f8c3f100dd 0x2ca40374485892a 0x1256636806e8917)) (q (w 0x1ba250ccef00dd 0x24bc03744a797ea 0x12ae4d6806e8953 0x1ba0d1c1a300dd) (w 0x7840a344af9c06 0x12d6614806e828f 0x1ba25bc7ff00dd 0x146403742cb8596))))))) (q (q (q (q (q (q (w 0x133e698806e899b 0x19a26ac51b00dd 0x39c4037406783c2 0x138e736806e89c3) (w 0x3b7a274c53300dd 0x7843d344eb83c2 0x13be75f806e83c3 0x1ba21fc43f00dd)) (q (w 0x154403744f39506 0x144e6bf806e8a07 0x1ba28bc56b00dd 0x5b4037418b8316) (w 0x69e0d3806e82db 0x1ba176c2ed00dd 0x21d403743ab8756 0x5160a2806e8a33))) (q (q (w 0x1ba108c21100dd 0xc74037451b9a86 0x426084806e863b 0x1ba1c6c38d00dd) (w 0x884037452b991a 0x14ce2f2806e8443 0x1ba29cc5f300dd 0x4c403741898312)) (q (w 0x14ee3a2806e8263 0x1ba29fc9e500dd 0x330c0a9406f848a 0x1704249844e848b) (w 0x2024556809f0446 0x35bc39e815308e2 0x113e3ce88dd0dd6 0x2822238cdf30f95)))) (q (q (q (w 0x1bea249c2e117ee 0xc722a0c03f04d2 0xe722a1c54104d2 0x1546275854d824a) (w 0x12ae0c981ff0955 0xfea06bcb6901ad 0x53c13b809301d2 0x7fc34d8e1903f6)) (q (w 0xa44071860b162a 0x38622b1c54100ca 0x28143b68b15024a 0xa442a085631be6) (w 0x204c10489be8ac7 0x2c5437e8e19018a 0x20dc41880e31ade 0x15046f982910fce))) (q (q (w 0x39822b1c5630522 0x2bec0dc45658246 0x9a40938df08ad7 0x3adc6b786ad05c2) (w 0xb842a18d6f0d5a 0x150e2a085631086 0x143e28a850f0b55 0xbf6020873105fa)) (q (w 0x20fc2b1c22d0aae 0x165613a87dc8b03 0x165e284826909a6 0x165c078c0f10fb9) (w 0x162476a8e668b2f 0x16042cb883f05c2 0xbf611682fc8b2f 0x2fbc17088f106bd))))) (q (q (q (q (w 0x443ee8d6f0d5a 0x9f459a45a5907e 0x227443182590052 0x4e40208a951216) (w 0x3a0c115826d04d6 0x5e430586290516 0x5ec3568bef168e 0x1f741708d6f0e96)) (q (w 0x150c2ee85a50aae 0x2202014c83f0b2e 0x1f74129826d94f2 0xa62cb8029107e) (w 0x15a129c269063a 0x22743be8a490646 0x1ab426984fb0c56 0x20fc0208a951ade))) (q (q (w 0x2cc06e405784a6 0x218c3cf80a502a6 0x165c02b8589113a 0x150c129883f0052) (w 0x10941a787f88053 0x136c6db8b590972 0x2fbc3fb888f1102 0x1d2c35682e1168e)) (q (w 0x94c41f80291ade 0xa430685428053 0x15e1ba8ade8053 0x10a2052c0ad02a5) (w 0x4d41cc40ad88da 0x32fc16e82db02e6 0x182c34d8b1516f2 0x8b402087310a1e)))) (q (q (q (w 0x5ce50f849281bb 0x282450384b30621 0x5cc68982e10d5a 0x9a43f08aa5143e) (w 0xa401987cb045a 0xf5c0ad883482e7 0x396414a88d90972 0x210c092876d0246)) (q (w 0x1eb20adc2690e92 0x170c0ad8e1902c6 0x56e13488430e92 0x58e0b9855705fa) (w 0x9a42a68a8d19d5 0xa4401480330fba 0x16820b9c8ab02c6 0x94e014851f04d2))) (q (q (w 0x20140f4427d8572 0xa5609280b31a96 0xa5427f80a50329 0x188413c870d00fa) (w 0x80c145819303c6 0x253c3c08eb70402 0x18ac1708bf317de 0x9f43f087fb0b8a)) (q (w 0x1a6c31487310a1e 0x35bc30580410d5a 0x155c1348253045a 0x58c01480330a3e) (w 0xf9c581403382e6 0x58e3fc8938814b 0x6020b9c4b31411 0x70a0cac50503c2)))))) (q (q (q (q (q (w 0x1fdc753820105b6 0x70e14880e3162a 0x3a9c75d835111cd 0x70e14881530386) (w 0x20fa0f0c50508e9 0x7840ca851f0386 0x22ac014803304d2 0x50c12085c68387)) (q (w 0x141403c8549070e 0xb84160407983c2 0x35bc14886fd162a 0x70c03c81e1032a) (w 0x90613480290066 0x1d2c23584690ff1 0x2d646db8b47162a 0xc02129c2e11ade))) (q (q (w 0x1ab437e874b02c6 0x1fec44b825282c7 0x9044428da31086 0x6540a981c300f2) (w 0x9a4014803303c2 0x1e613485948067 0xb843df81251ccd 0x18a444087090387)) (q (w 0x1e441f822d0c16 0xcc30685810022 0x399c76a87dc80f3 0xb842b1806d0b12) (w 0x18340148079107e 0x141425740798066 0x220425c82528483 0x1d2c170817b0fee)))) (q (q (q (w 0x6540a9883f1ade 0x9a401480110482 0x784014424180f2 0x188421c41e180f2) (w 0x1fdc10082030516 0xb845a38bef02f6 0x1d2c41f88630676 0x54c6b786ad0dfa)) (q (w 0x1e412081e1032a 0xcc30682690052 0xce00880f08053 0x1f74019826904e9) (w 0x211c1a788ea8067 0x21471d86850c22 0xa3430c86210842 0x16bc2d58a870516))) (q (q (w 0xb845f781990676 0x22745a3886309fa 0x35bc37e86ad0fee 0x232438e88dd0dae) (w 0x22402087310a1e 0x20fc014822d0022 0x43c553809080f3 0x7c0fd89ff1966)) (q (w 0x33b40a78397005a 0x48c092809304f2 0x34c16c8e1907f6 0x13bc0c980cd057e) (w 0x18a434d826900ca 0x20fc11680330c16 0xc5c2b68db6819b 0x33404480331102))))) (q (q (q (q (w 0xce41f802900f2 0x2a1a03cc6f91139 0x35bc3568d1b0576 0x8b4014860b0c52) (w 0x33601488a28113 0x55c76082fb197d 0x33444e822d12f6 0x182c34d8681107e)) (q (w 0x66c4a740338066 0x2404740cd845a 0x1564055880f0d9e 0x30e416f81b88013) (w 0x9a400080891452 0x628f80dd0522 0xca047c1870f3d 0x1f72078c7dd00da))) (q (q (w 0x3c404781530012 0x182c34d890b0a16 0x147c06e828f0052 0x7e2004c033107e) (w 0x253c0ff819300be 0x20fc1168009168e 0x20fc06688a28013 0x1742004c0090052)) (q (w 0x2ebc3774033884a 0xc6c5d783b2811f 0x190a066c7570dde 0x7fc1c683e90126) (w 0x182c071839d0d36 0x1f741348c8f1156 0x323c3ee8551007e 0x1bba06ec03f04d2)))) (q (q (q (w 0xb3c19e40f18912 0xd7c3fb88a311e2 0x9a41708bef02f6 0x3742ee883f0012) (w 0x35bc3a586ad0a0e 0x109471d41958052 0x181c103834f07b2 0x39943be8afb1bae)) (q (w 0x1d2c09181270f7e 0xa341458b4705c2 0x1e7c6b786ad17de 0x65441f87dd0b12) (w 0x11ac234836a832b 0xb3c47841999082 0x3742ee800906be 0x35bc3a5817b162a))) (q (q (w 0x228c3fb883f05c2 0xb0c44041b98052 0x1f7409187bf0022 0x1d2c07881530372) (w 0x1bdc30586291ade 0x6543cf88a311ba 0xa441f858901ba 0x27c46db888081e3)) (q (w 0x6e609380b31b52 0x66457d86c111d9 0xcec3ee81b902a6 0x1e7c078886300da) (w 0xa340bd87f71146 0x2c5437e874b0516 0xa40048d6f0b12 0xb840ca80dd0bba)))))))) (q (q (q (q (q (q (w 0xfd41624009907e 0x19429583fa80db 0x9ac0268a2081bb 0x265c4bd8c570456) (w 0x136145860b0d02 0x243a078c4490a89 0x2220cac1970402 0xde40ad808985c2)) (q (w 0xa40208731007e 0x35220adc0090c1a 0x1ab417f8b7905d6 0x6e60208a951ade) (w 0x220f0c28d1691 0x17fc408422b81c2 0x38640918e591aa2 0x9a442187491a36))) (q (q (w 0x1834116cd6f0d5a 0x8ae004822b0f96 0x9dc17582031aad 0x1ab417f8b7904e6) (w 0x906305869b1ade 0x1834134803f12cd 0x54a129c0090456 0x22142638b270332)) (q (w 0x1cdc01984db0c0e 0x15ac3c082070cc6 0x3adc145828d024e 0x344c5a38bef0ff6) (w 0x9a40e682e102f6 0x1d2c356815b0a0e 0x94c11580291ade 0x220adc0090c1a)))) (q (q (q (w 0x8b42a041998c1a 0x1d2c2b286068457 0x81c331422d9ade 0x49c01987810e6e) (w 0xa2c146856b045a 0x2d1c5f787fb1d6e 0x1ab4170817b1a26 0x42a08d6f0e96)) (q (w 0x222000c15b0456 0x12fa019c22b007e 0x16c28083cb06d2 0x315c399866707ce) (w 0x2fbc08d8df1009a 0x225c3fd82e1168e 0x8ac0cd80330572 0x182c314815b0a3e))) (q (q (w 0x246b786ad039a 0x150400082690052 0x2652b86528003 0x20a4000c1990001) (w 0xce00a87e08053 0x13601f80010f92 0xd0202dc00100f5 0x226008888111e2)) (q (w 0x31ac08dc0111101 0x237437b890906d2 0x18c0448153107e 0x12ac52240898fba) (w 0xe340698e19132e 0x56e03280b71256 0x2424016899d0a25 0x224032883f02b6))))) (q (q (q (q (w 0x146c26640898052 0x2d7465885f882b7 0x2d4244828508be 0x2cea0ccc70f0556) (w 0x12e40bf8a2b0aba 0x1f74451888111e2 0x2d340ad81ff107e 0x2240eb85070022)) (q (w 0x16c0bfc0290c1e 0x12dc0cc8132839b 0x2dc495838d0c4a 0x13442b9419980ca) (w 0x9fc2de81330ba6 0x8440fe80bf0162 0x841be83fb05ee 0x2424393815b005a))) (q (q (w 0x75c2838b4d0332 0x5fc03281cd0022 0x882010c60f0112 0x7ec0d28d3300e2) (w 0xa40318167082e 0xc540df40898042 0x33c435417f8eae 0x5340a283f10b66)) (q (w 0x2ec15584cf0476 0x102420b80bf034a 0x224010802900de 0x43a044c0630c1e) (w 0x32cc099809105ee 0x7c03889ff154e 0x7f40fd853f1a66 0x22403285330a56)))) (q (q (q (w 0x183c010802902ce 0x45c880e10043 0xfc3f0801500e3 0x22430680208113) (w 0x247c203892a8113 0x22403280710042 0x56a044c0210c1a 0x84232814d041e)) (q (w 0x1c427080888123 0xfa42ce8380817f 0x142c20d8ca50ed2 0x2240b38021017e) (w 0xa8c05d40bf80e2 0xeac03180910812 0x1c401080bf00de 0x2f0c35640918112))) (q (q (w 0x7fc1918cc50606 0x7ec1a980930162 0x54c048806501ba 0xeac144816700de) (w 0x1c40108089017e 0x1daa010c0210c1a 0x409281231a06 0x35540618b1280cb)) (q (w 0x194439d84bb01b6 0x23744ab864f05be 0x1e2a037cd6f0d5a 0xb7c4498df1024e) (w 0x20b440b80650f56 0x846b786ad0002 0x1c61bd8065809a 0x3a4044c06f0f85)))))) (q (q (w 0xec44b87fb110a 0x1c40088091802a 0x7aa032c04d00ca 0x1c650c8781040a) (w 0x2d6405dc0110fa5 0xfc03287e1080a 0x1441b48acc817f 0x1460cd833f12ea)) (w 0x23b4061c3d11d35 0x22ac05f8065080a 0x19f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,986354844686344214),(2,30225064149929771279728646),(4,31738066351074601834184738),(5,23576673127328011427905551),(8,1794255),(9,3033037474736217297269997036726999103628779534),(10,15436537977),(11,8154429267762761384050),(14,157240296464398),(16,13893058606),(20,16107651254),(23,990912328974418034),(24,9150643533480057020530),(25,1117019163707293726),(26,1121499123834839191),(27,8892389092256384262289),(28,119309226369078),(29,136354878382234),(31,16644522015),(32,420),(34,130870426281324815894044714),(37,113262181408799),(38,136354878406814),(40,7342980062129032182714003110715439),(42,9731956782),(43,262473514831676752877232701512),(44,87420906364974),(45,12483739807),(46,113809185431598),(47,10671480878),(49,13892706350),(50,136354878578874),(51,8892285521558575898671),(52,1825612476386348095703738464043030),(53,131955422773392),(54,116004383023126),(55,450409994475814941),(56,747790745763099768247554531342),(58,986406528108871734),(59,53174921293819927686076028243750887446),(60,1080992568865349731),(61,12215115830),(68,74959156740744943185125410),(69,54977863327770),(70,72846451641947425848352882),(71,8523418197380954710175),(72,9150621008333282467899),(82,1085481322938622097),(86,36574249253901629412532302),(87,481935193209544730),(93,113810057412638),(95,136353334902942),(97,129206509101137),(98,1837662170134642767),(99,544999332492279856),(100,297135835857889432578336325656),(101,74962071826273027373998194),(102,75264155635160451491553327),(103,1117024664755495098),(104,990911227651121309),(106,472926894779105337),(107,7933032308978427805810),(113,8120623152),(114,131955825270898),(120,297137347420929252496962289698),(127,104581233684353502224728123),(128,72541379050624864860979214),(129,1085485721925050566),(130,842273747042017394),(131,2454453842597238586166346861051931),(132,118210050646062),(133,1441254696504721454),(138,157232243359766),(139,157232243359758),(140,157232243326990),(141,16107823194),(142,15791237168294584082458),(143,1040449725315358862),(150,131957167767739),(152,1040432131384459310),(158,1058466322848104590),(159,14905419600110310195234),(163,131953543487535),(164,9187523502030688821363),(165,1072090532207288853196399960086),(166,12081004712),(169,1753174),(174,8523382169133892862102),(175,10847144912192706764806),(176,100616656707630),(177,68457270251689889948911730055264460834),(179,127005875298350),(180,104581233963612967367802962),(181,14631444636),(182,74961887160647514367918126),(183,119311441690777),(185,121503819989048),(186,8523328055558881402902),(187,102266795638815),(189,25502195772),(191,1121523315238363278),(192,1058472920454709362),(193,9150666038282174193695),(194,819698566112337951),(195,72544072590571531473723507),(196,833264898251276334),(197,9150643509287042613294),(198,940869492616817985692468125768),(199,1751930493898842135),(200,127243907139973097386860582),(202,11142315362309238022189),(206,1342104577880981547),(207,511825889608658945858178486160667854905398),(208,1342130966965354539),(209,131953946189870),(210,11611234350),(211,1116995521522630702),(214,986391685038006431),(215,12550758446),(216,1058448727105191982),(217,15771983918),(219,7342497225312352008643822783447046),(220,2434144198313054543641896422785058),(224,1360130521329647633),(225,1080951325703135260),(226,7342531893376476957884493351698472),(227,1823976542863302679),(228,69519064483545852848431127),(229,856725236946700783730016108570),(232,842273747243212914),(233,9187537021628080119922),(236,15975330754186642186254),(238,85771571142672),(239,1841990941372784663),(240,487304289940056460222410881779130421264418),(244,8523382168583398432918),(248,136903762043084),(249,94019452526638),(250,409868251980709917),(251,96768433111086),(252,96768432914478),(261,196819494412326),(262,97318390079534),(263,132503030833198),(265,132503030800430),(266,299611714386699474614622478342),(267,1277980),(268,8892371075658583056529),(269,1085494518957351078),(270,1711499814426804284),(271,129203757637678),(274,8486484176829505855514),(280,1085494516071407662),(281,11289668611578937106450),(282,47522233581461036846777853677255516174),(283,11289920815357093109778),(286,102816485367922),(287,102816619585650),(288,2312442300355638171857165956202530),(289,109407246106646),(290,12766110732555360362522),(292,9150625511934520672314),(294,14362288208),(295,130869909538296972991258638),(296,16711598134),(298,72543445067938474611941423),(299,517972787999858726),(300,1288072927828500487),(301,1085496716369961130),(302,1450044),(303,616563963000163936112596926579),(304,102816619053134),(305,179772432990214),(307,9150666050928169631791),(310,1080983761296154655),(317,1450040),(320,23576710133417695477227543),(329,2150190451166623591223145204506647),(336,614054529363309102598229131288),(342,68312352552513622515048562),(343,1080990366620311591),(344,16107913304),(345,8080367521303252688919),(347,127007485534300),(350,792727002435403815),(352,12987624840460242468922),(354,48384350765078),(355,3689565013364829315086),(356,481935193209561105),(357,851283145722650670),(358,8523382168583600185458),(369,12550627421),(370,940940819793649637966022934617),(371,544998782736490525),(372,34457595853725325345546271),(374,9150517408498549981230),(377,1085485170155028534),(386,15089887040847741313058),(387,990912328974794909),(388,1058466323317907571),(389,8523377664983972364403),(390,8892389116448727556303),(391,2332739578539273610330769466179618),(393,136355549855798),(396,75264155630656302309892268),(398,1058472368484376622),(399,47832447049742),(400,9150566947543755980858),(402,4243233072146943696927),(403,299615947840974684677510651946),(405,4206308057152865558598),(406,9150580474289180573846),(407,1585382527622651996),(408,1042420474522404676952757035030),(409,12027664488512367419398),(410,12027736546106405347334),(411,981902929555538035),(412,1117006517242740825),(413,23622967373),(416,118203607146522),(417,15054128486196712144921),(418,7896134290843035107415),(419,9150512904347959033914),(420,12987624833859280109712),(427,1378133375638200343),(428,6937153599133337569508174022197303),(429,1040449725315334286),(430,698121170335785047),(432,11843796068308227907606),(433,5302231054),(434,1035941726299537454),(435,842273745968218226),(438,824241198402494478),(439,1121523314097201198),(441,14351976735605900140550),(443,1116976829959176220),(449,1040445322906222615),(450,93469830922286),(456,69520134538887692943245359),(457,8486340044052465868847),(458,1035928531555762223),(462,131953878859832),(463,393261),(465,871540013717240372275160825881),(467,122414291183444772698447894),(468,842273196212117550),(469,8892371076209278074926),(470,1040455772025569327),(473,8523413693780991590447),(475,247604632505777842019316785175),(477,846779546095403054),(478,100954161428939081547038734),(479,1945599024791339022),(480,8892141388778313203742),(481,17531416866987304116436998),(482,284757040001736913736708644886),(483,96768433020974),(484,101716235460654),(494,1058448727910498350),(496,20106601902536183983818464085584109591),(497,1630397080533745738),(498,8523382168583801094294),(500,11812519982),(501,8782565638935489725668479438544938),(502,15053088154683460649032),(503,8043298378478862458902),(504,1121523315976249390),(505,193522167414871),(507,247615514129579597174357114886),(508,819741454112309264),(511,12765628834200219279389),(512,968387732626915470),(514,127007485534297),(515,132505043951662),(516,1040432129304018990),(518,118211795902578),(519,120410819158130),(520,120410953375858),(521,8782565635006407006921443971874822),(522,986405979695562867),(523,1040432130646196270),(524,842273747646120104),(525,1044962122311065646),(527,544999333700599899),(529,6899906535768945041562),(531,8486331036855090610223),(532,34760380900121621943738446),(533,8375664084310824402990),(534,1085460979356147758),(535,842268247806033966),(536,247613398103517349159771635746),(537,8523238036351483216022),(538,986406526230118514),(541,132502560841774),(542,968374535870169134),(543,8523413693231168675886),(546,87421510402094),(549,1540279456911474758),(550,1040449725315408022),(551,579420621525262547955529220151),(552,927789907588669462),(553,1540278906820018198),(554,986399382491603098),(555,113652235457531251960594505),(556,103366643630126),(558,132506922999854),(560,2454453842597238586166346861051922),(567,193519885615129),(568,102265185042462),(570,15772434478),(572,1837523629521862681),(574,102815008735278),(575,297135835857889432578000748568),(576,103366643654702),(578,8597218666330316947502),(579,7140116312414214806407383867449358),(581,1058470169864003630),(582,8080516178031825715357),(583,66523607801873),(584,15975704552955713871886),(586,1058449279075696686),(589,106394622638976871993311319),(590,1558296054712647754),(591,1558361475721682970),(592,11812429870),(593,1117016967100424306),(594,103916399558813),(595,6973675497664468336686),(596,1058448728715903022),(602,1085494515199189038),(606,23623065688),(615,1040432681274720302),(618,72844680538322124657705006),(619,986407080079573106),(621,7785373756),(622,12987624833859280044119),(623,1585333595462557769),(625,113810863341614),(626,12765628834750780792858),(627,753744),(628,132503232192558),(629,131951059468335),(630,43433863667734),(632,4464639043075850993704),(633,1085458779393343534),(634,842273747042107549),(635,534855082268526168386226962446),(636,23623041104),(639,194620672491619),(641,12550660142),(642,129208120270962),(643,15705358563),(644,15436898419),(645,15705333875),(646,1585386925266173968),(647,203417369485362),(651,1080993118353317934),(652,100616522113070),(654,50029859618835),(656,321),(657,1612415116274950179),(661,91269868142638),(665,9187518980837264793646),(666,1000370411501817269607763140642),(667,837755300718993466),(668,792352655364261829036600573982),(669,9150621008883306397742),(671,1040443126634889262),(675,5821351172800628471075134773723170),(681,517972787932028935),(682,86446866914381592246206495),(688,2028466281170160629202035841130502),(692,1058472920723611762),(694,1080977170938175569),(695,842268248410013742),(696,75264155662188648540119154),(699,1121499123901980838),(700,569518308734706944349917405206),(707,1058458625931436205),(709,986406528176349298),(710,131957302050988),(711,103366643867762),(712,1117005965138223182),(713,109412029908202684592807978),(716,1666447872617291891),(717,1080993118353334442),(719,70730241089731879131857010),(721,1666451723256750181),(726,990912325216321686),(729,134705409581170),(730,544999332760977464),(731,124808731189362),(733,8120893465),(735,124258908258418),(746,136905640812658),(747,164715941464726489357525021795045515526178),(748,8855401026316827549785),(749,12987588811663223259288),(752,30239791308823),(760,1017916332539568242),(762,1121524412870746278),(763,1080993118688862322),(772,1080981570527158298),(773,432),(776,213857293451270),(777,1666398390298755122),(779,218255339962374),(781,164379270201350),(782,222653386473478),(783,224852409729030),(784,15089887040847405711394),(785,3449143),(786,118211393167510),(788,3547451),(789,175925820252177),(790,753752),(792,981897978934591576),(793,8120918103),(794,3514641),(796,108205650081569638412247110),(797,8855495628299160141870),(798,131952066830364),(800,1121520566727778418),(802,1080977169930641423),(803,3318043),(805,120410617782426),(808,3959816221),(813,3514655),(815,14499591230488700059682),(821,3186983),(824,3186987),(827,3350827),(829,120960977576123),(830,1040418382992457758),(831,264946674421302480245042307086),(832,3547439),(835,224307083714632),(836,3186995),(839,3350835),(845,3547447),(847,2080555022),(849,968376736504078450),(850,927828394320977935),(852,819739254552182812),(859,3547457),(866,1085481322938507406),(869,1585399024592289884),(870,1117012568718131258),(871,1288077325875011610),(872,1441281085924638766),(873,3383631),(874,393245),(875,3514703),(880,2332729674414459505973208641953818),(881,963870386419859479),(884,11437526324480443850790),(885,3514711),(887,127008090284239),(888,66528171483165),(891,3514715),(897,66528171720760),(898,846816880043695580120248672326),(905,2957639),(909,96720817753091287584038941),(910,3416427),(912,3481963),(913,463901001343385614),(916,9150566928849306337340),(918,129207382007995),(920,3449203),(927,463901001410535438),(929,93468958605373),(931,481935743771099215),(940,2454429083796157685604828032860194),(964,264949393471234821048244518918),(967,1020099166066955370942114816029),(972,1747451636638908488),(983,166029410197518),(985,14942272545964605792262),(989,126454307012669),(992,57494912166266088324436146942078345242),(995,16711401502),(998,31133529438104465258635282),(1003,222657816272968),(1007,14942074387581001416719),(1009,8080583716077814079510),(1014,21476286524),(1016,1837523629790265373),(1022,27202970916779489044348934),(1026,1085496717511073962),(1027,30790016974870),(1030,13208413748962376736809),(1031,1288077325875011598),(1032,66528238829624),(1033,15089981642828597755938),(1034,15385665541237277081626),(1038,1017933376915914866),(1041,124836680667673518697365535),(1059,1837662168725258319),(1060,450385803542257681),(1064,3689767689093768347682),(1070,3959881757),(1076,1116992773749702686),(1079,70730204155700334916419614),(1096,206724829847640),(1114,3383583),(1120,5905973277),(1122,8486484176836486152307),(1123,1058459725644046478),(1124,416),(1125,3449209),(1134,428),(1135,136355885252797),(1136,2080587798),(1137,424),(1139,66527433523256),(1142,720976),(1147,3481959),(1148,517972787932479526),(1150,1058466873409683663),(1157,3547423),(1161,131956026343517),(1163,131951864815675),(1168,109411771653782901061181479),(1173,968374535870169230),(1174,1396182408629731366),(1178,1085496717980573866),(1179,284756435391235138336973930502),(1180,23623073872),(1186,1693419988130242616),(1187,1288072927291629590),(1190,544998783005163580),(1195,3514721),(1197,50033148256304),(1198,3481935),(1199,63777781809200),(1200,544998782937727005),(1202,3383643),(1204,63779392733266),(1208,3691380761),(1209,136351656902713),(1211,66528171884636),(1212,3481903),(1213,481918149437308975),(1214,100954161410918086504472593),(1227,491568),(1232,1117010367546597430),(1234,247616118444883924500303011846),(1235,3416445),(1245,12617998514),(1246,66528171753532),(1248,2892079),(1249,23689920560),(1251,1062978720179241074),(1258,3416411),(1259,9150548930945954291766),(1261,986405978688839795),(1268,26391433527334),(1269,8633787858466026315806),(1271,75264487744112170787610739),(1273,1666398390298886194),(1277,842273746773524594),(1278,1121511768218574962),(1282,3758481425),(1283,3383667),(1284,63777848918072),(1286,747805852612901954708832616486),(1287,102816753819802),(1292,9150639005135377129515),(1295,1116979576859156510),(1296,11142315338119445266446),(1298,121510263619773),(1300,136349642858551),(1306,1040455773099507878),(1307,1058473471284396146),(1308,990912328639144095),(1313,1711434386572542012),(1316,13208332681418425950255),(1319,15772434587),(1320,23623041053),(1321,131955220422673),(1323,1842027227269890082),(1324,15772434575),(1326,1116978479696125980),(1327,1117012564556595289),(1331,981872140209569820),(1332,47834058006550),(1333,12987624833859011608668),(1336,66526627987487),(1343,986391134678106271),(1346,14631010397),(1348,842273197286178931),(1350,131951059410991),(1354,3449191),(1362,819742001720664094),(1364,103915862761628),(1365,8634112154473641828406),(1368,31738066224962816346284066),(1372,124259109585010),(1373,842273747041992818),(1377,119311374598343),(1378,12214796342),(1383,6715263390866586460175),(1385,124807925784691),(1387,12987624840459705319568),(1391,6107578442),(1392,193522167308361),(1395,1099007517198532722),(1397,14765744338),(1398,21475295261),(1400,986391685037965471),(1404,990912328639144093),(1405,720925),(1406,1040449725517127830),(1408,63777849147452),(1410,1099002566443196530),(1414,117658214400080),(1415,1085494518957400233),(1417,23623073880),(1418,491576),(1419,131953610391609),(1425,108816532386240517144068136),(1432,1035915336006549520),(1434,123323642009937538569273382),(1435,113810125045910),(1438,837770147146154099),(1439,203417369329699),(1441,71032952232058840738758770),(1442,1666430276203339874),(1443,483376),(1448,113260167823448),(1449,129758144364751),(1451,175929980952593),(1452,745560),(1456,193520154042445),(1462,842274297670320242),(1464,1098993770350174322),(1465,1121511768487010418),(1467,120410617757883),(1468,458800),(1471,15839617250),(1472,1080993118353457354),(1473,4026982425),(1478,120410953048178),(1479,15975704609030874193934),(1484,8043600154838469697559),(1485,1540340479873966102),(1486,50033685127216),(1487,287),(1489,1116994972370288697),(1497,129205167079583),(1498,846779546565034098),(1499,972895730301067417),(1500,1085496717980950733),(1501,14905419605058649391138),(1503,129207382007965),(1504,1548336),(1507,129205234262173),(1509,12618090908207934595091),(1523,1121523315238314134),(1527,21475319864),(1531,119857371389982),(1532,517964540790104090),(1535,100615783858237),(1536,8338910223695510675570),(1537,986391685037899935),(1538,21475827765),(1540,129208119681138),(1541,8338910223695779127410),(1544,1044962122311327951),(1550,127008023118031),(1552,1666395090622799925),(1553,9150638968851158327395),(1562,8671010163818981802098),(1564,1116992773749678110),(1566,1085495068377850032),(1574,819742553087066140),(1576,1558330689396105298),(1578,208928684867637),(1579,14315123789751940145186),(1582,14905419600110645796898),(1583,136351656902704),(1584,131951596347447),(1585,102816485294234),(1588,777501306706093033125370069039),(1591,193522167373853),(1592,126458200187051),(1594,119861331804371),(1603,517973337956999210),(1604,120407194779790),(1607,136355549462585),(1609,131957301944492),(1610,1035946125889749142),(1611,1117012560395837527),(1622,9150404799263056519191),(1626,63779392602162),(1634,136353804386393),(1635,3652689537967054798854),(1638,65889777844154731103141894),(1641,1058472916629209118),(1646,7600878300365559554063),(1649,13208386729564038815782),(1650,1116980126815584272),(1657,108816532174561988472799270),(1659,3154452505),(1660,1116991675178483832),(1662,8634098664021563957402),(1666,968375087236792473),(1671,124806650757288),(1674,1116992770998689846),(1675,111613048217770),(1677,175929981108279),(1686,47834259308566),(1696,1121521114201645228),(1698,927840490828922958),(1701,9150566931048664883227),(1702,43433863667738),(1708,1035926881885814886),(1709,9150620988537844391975),(1710,2312442301262406305528384630046738),(1713,11437373169657520111647),(1718,1558295503815794717),(1719,413),(1729,129208053096635),(1730,50032745373715),(1732,213862125977699),(1745,136354072559709),(1748,131955220938833),(1749,842272098311438490),(1751,927841588997636144),(1752,34457706651298201522634779),(1755,745552),(1761,113260167282749),(1775,1080977170870165519),(1776,1085496717980688557),(1777,50031738830877),(1779,463919145969901590),(1783,355817359065563153),(1784,11807033199946923212847),(1785,483384),(1786,119856431865872),(1788,1080983767805583387),(1791,15089981642829000548386),(1796,129207784521915),(1797,12322780866295170981919),(1798,842273747780182166),(1799,206716307021912),(1803,8043744286519219970071),(1804,12483526717),(1807,175937967849528),(1809,11806979151805337927736),(1813,119860592615502),(1814,986372986695770134),(1818,1117005969499996217),(1820,539769061058762446553242501160),(1821,72538648572195291275821096),(1822,128657491050589),(1825,108203104088588605979025455),(1828,175937967849520),(1829,1080992565912002603),(1831,129758144340138),(1832,131953476337832),(1833,1080990368231252039),(1834,1117005967486820430),(1840,136349911810141),(1841,113260167405646),(1842,16107405405),(1843,131951059501103),(1845,8855495615104014434446),(1858,1116979579207491614),(1859,9150553435097082044446),(1860,103366643761295),(1861,32438747373585),(1866,131955757875289),(1871,1116994972370567226),(1873,9150512881256066572303),(1875,136355549724761),(1878,120960977551519),(1880,702645112874147868),(1881,1612345298024603689),(1883,1441288230401441847),(1885,8120885328),(1890,87421510402193),(1894,1085496716705767622),(1895,114363102126230),(1897,115458788237401),(1899,1837534625711849512),(1907,3959808017),(1910,391858252256043039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x376000807b017d 0x2fc03280b70899 0x18cc533872881c3 0x1b340a982e105ce) (w 0x101400880bf01c2 0x472087c0dd00ca 0x3fc6a581458dee 0xc3c19c80b10246)) (q (w 0x1fec6d183fd05c2 0x54c366810f110a 0x147c1d8801101c2 0x19406e80bf0aae) (w 0x1942b4808c81c3 0x23606780dd01c2 0x10a401e892b02a5 0x48c092833900e2))) (q (q (w 0x182c3e1868101d2 0x225c3fd888500de 0xec4008810f1086 0x194046851f0042) (w 0xada067c0dd017e 0x24c5cd40dd9c7a 0x54c0308ecf079a 0x1a0438e83d100a2)) (q (w 0x232412488ed0dd6 0x101406e88dd0c16 0x2fc032808d0042 0x11430540518022) (w 0x14442188971432 0x33c04680210002 0x1461f58706808b 0x1f72022c60d0089)))) (q (q (q (w 0x20fc008802104da 0x1b8408983c480cb 0x1960228064811b 0x4444080c31b6d) (w 0x378c0e140bf80ca 0x19441f88811c96 0x11401080bf0022 0x8402587dc8043)) (q (w 0x40bb87c8808b 0x3dc2224045808a 0x2cf40b388c5016e 0x7e2025c021016e) (w 0x2d1c0ff805f0366 0x2c474a8de680cb 0x53c59e80bf8126 0x394c03288a311f2))) (q (q (w 0x84431883f113a 0x114014804b02a6 0x10fc10f850a8187 0xa402580c302ce) (w 0xefa061c0450042 0x2a345c740cf971e 0x37605b803d00a6 0x3a4440806f0f7d)) (q (w 0xa406e892b01ee 0x11441f888f0fee 0x38ea014c0c30c16 0x80411484c9098a) (w 0x25ec0bc86cb14d2 0xe740938093132e 0x49409089170f7e 0x392c0e0877d00a6))))) (q (q (q (q (w 0x218c18480f71146 0x1a0441f8d6f0dfa 0xa401081530c16 0x399a070c0450186) (w 0x1efc092812304aa 0xa4070888100de 0x1fdc447883f10c6 0xa601080c3008a)) (q (w 0x3252061c05f0811 0x314421e40e18822 0x3a605b8c9507ea 0x20fa07fc0b701c1) (w 0x3a2032c04500ca 0x12e449c86fd12ca 0x34c0a28d6c81d3 0x164092892b0f7e))) (q (q (w 0xdc417080e91b52 0x218c05b80e11102 0xaac06a863881d3 0x3a542348bef0676) (w 0xcac47b86b70dfa 0x2fc471860b1ade 0x227407481531ca6 0x114431883f111e)) (q (w 0x183c01480011052 0x35603288a30042 0xc644408cfd099d 0x14ac0ff81a5173a) (w 0x17c1f484170a7e 0x14cc05b8e95146a 0x19406a81670186 0x11441f80210c1e)))) (q (q (q (w 0xc4a032c0011052 0x191433f40c38002 0x1efc0928da9151a 0x228c725837103ea) (w 0x2dc2c581811102 0x218c41f80011052 0x3dc48940d58042 0x36a402981250242)) (q (w 0x22ac0108ebb0c5a 0x30c06a8ea702a6 0x3a6022802900ca 0xa7c75d856d0739) (w 0x54c07480b10f3e 0xa445580c301aa 0x19402280011052 0x2a344ad40c38042))) (q (q (w 0x19441f80211b52 0x325437b849e81d3 0x4943df80db023a 0x2dc44084b901d2) (w 0x4414804505c2 0x2dc070883f0042 0x441480290042 0x3dc76240db808a)) (q (w 0x38409385da81c3 0x1bf44be877d024a 0x2fc4718d6f12ba 0x218c44e80db02a6) (w 0x19402280011052 0x19141b640bf8042 0x840008829151a 0x38402240db80ca)))))) (q (q (q (q (q (w 0x293c09040e981b6 0x18f2087c50500a6 0x228c725837103ea 0x36c0748881021e) (w 0x84431883f0052 0x36e05f8065008a 0x14140e982ad1869 0x23040288a5081d3)) (q (w 0x20fc44789170f7e 0x3a472580b11d2a 0x30c05f80d501b6 0xa40008829008a) (w 0x702028c0650042 0x36a43be846f1382 0x494028410f90c6 0x1e7c0748e4b021e))) (q (q (w 0x3540a980db0162 0x20a403280c3017e 0xa402280210002 0x1d8c16f871a8053) (w 0x1f5c62e40458eea 0x30141708a4300a3 0x3a146f94065968e 0x2fe01f87cb0252)) (q (w 0xb7423b84730861 0xfa2061c299053a 0xa405a81310782 0x93400087c902ce) (w 0x1f3c3f080d587ae 0xfc05f87650042 0x3a1423840db809a 0x265a06dc03f01b6)))) (q (q (q (w 0x23b45bc83630186 0xf5c3ea87c50fc2 0x8435287cf0f96 0x2fc3b280db040a) (w 0x8c401440bf807e 0x30c06a87648187 0x1f3c00087c90fc2 0x35601f804d0042)) (q (w 0x43e480c30255 0xfc05f80d5009a 0x18b41e983ec809b 0x188457087f109ce) (w 0x255c14c829d0402 0x1f8446e8b15132e 0x1f2c16f87d50f8a 0x1e94010803f0f9e))) (q (q (w 0xfe01f804d017e 0xa2026c6210fe1 0xfe01f80bf8c1a 0x2d1c5f782010745) (w 0x35619d83428187 0x3dc025802d0829 0x36e01f8029085a 0x36c54280911d3d)) (q (w 0xfc093805b024a 0x35bc37e84dc81b7 0x12c09181530042 0xf5c67240e980b6) (w 0x3f427c801510ce 0xd14087cd6f0dfa 0x840258153198a 0x2b5a02dc0e900b6))))) (q (q (q (q (w 0x16a074c0210dfa 0x19202dc03f01b6 0x1ab437e874b15c2 0x208440d882d1ade) (w 0x8400088170fca 0x1e8c67b80c280cb 0x210c44b87fb10ce 0x23744ab8127002a)) (q (w 0x30e0108d6f0d5a 0x16c03280b10725 0x18ac3c040db807e 0x30c06d8347002a) (w 0x1940108d6f0d5a 0x4a02dc03f00b6 0x7040f688ed0532 0x8141eb8a0516ae))) (q (q (w 0x20dc418876d008e 0x1ab446e86350042 0x4e30586811ade 0x30e3b88e8b0f61) (w 0x1c60108ea300e1 0x8429b8123068d 0x1e44247877081b7 0x205c4b9885c823b)) (q (w 0x13cc09281670f56 0x401f8059024e 0x11dc21840598052 0x81c2638c050986) (w 0x23b427386b70412 0x1dac1eb860b168e 0x1f94410881b105a 0x4a60108001102e)))) (q (q (q (w 0x4ae0b3821f007d 0x4ac285804b087d 0xfc01080590252 0x1ec01f404b80b6) (w 0x2dc07040598002 0x16c6628afa80b7 0x1640938125042e 0x3b9c3b5405b807e)) (q (w 0x3a1a000c001102e 0x54c7698b150b32 0x48c26e8b511c32 0x1bf408880210162) (w 0x44602087311ade 0x2e3c51082050ef5 0x24ac59e803d029e 0x1d82094c681016e))) (q (q (w 0x331475d83d70b76 0x3b45df812902a6 0x29ac08e83490966 0x35bc30586fd0222) (w 0x6000802101b6 0x44218ee70f01 0x6025805b007e 0xc8202dc0650095)) (q (w 0x1e5c0374065824e 0x11ec52f8a5d0f0e 0x194378821680df 0x36e01f8001024a) (w 0x225c3fd80891109 0x49403280db0113 0x3a206dc001007e 0x36c01f80e98246))))))) (q (q (q (q (q (q (w 0x4a088c0011ade 0x33a009c84308f6 0xc8c023820507ae 0x54c0588bb7008a) (w 0x35bc356846d00de 0x18c400980c308ce 0x4c04480458042 0xfc01081110c62)) (q (w 0x36c02d80010096 0x2bec3d84001817e 0x80414c804c8027 0x194458a862d0406) (w 0x2dc21a404785be 0x136010810e8097 0x38b425980930b59 0x3b402581530c5a))) (q (q (w 0x13202dc03f0002 0x48c000804b198a 0x12e01f805901da 0x8401f80ff00b1) (w 0x11c758404d8002 0xb466287e2808f 0x11140fc80930162 0x265c0ff80f700be)) (q (w 0xfc02c804d02a6 0x3982044c04b1c32 0x18b41ea8523008e 0x2e8c58680131122) (w 0x8426e8127198a 0x35bc39e86fd02a6 0x386458a88e311ee 0x134025803f0112)))) (q (q (q (w 0x4946b780e8808f 0x13601f80470097 0x182c340804500e1 0x1c60488064808b) (w 0x117c1fa801502d1 0x84038863108ce 0x13405b88dd0dee 0x13601f8059008e)) (q (w 0x1bf402380910581 0x13401f80591ade 0x1364d08b58808f 0x59c144827b07d1) (w 0x11c02c80290756 0x331402d40718002 0x164000858b0246 0x3314716405b807e))) (q (q (w 0x38407b80930162 0x846b786fd09ba 0x42c5815300b6 0x12c010c03f00b2) (w 0x30040a6404b807e 0x29645bf892b0b0a 0xa42828c09161e 0x1ba000c03f0002)) (q (w 0x31a43168065024e 0x182c3148001008a 0x164023804b150a 0x2fc0388021007e) (w 0x2010c2b50003 0x68c000402986ca 0x1166c18000807f 0x35bc3568c8f0215))))) (q (q (q (q (w 0xea400040478002 0x1660d780008097 0x202dc2390001 0x6ac0004065847a) (w 0x1c60da800080df 0x2044c0fb0001 0x3e4000409181e6 0x30e07a8000817f)) (q (w 0x2067c0ef0001 0xb4400040db81d6 0x3ae16a800081d3 0x2076c2d30001) (w 0x840d040ef85ae 0x3d6010823681e7 0x67207bc0210465 0x8407340f98042))) (q (q (w 0x3ee11f800081cf 0x207fc1a90001 0x283c000410f85ea 0x4764dd80008223) (w 0x2094c9fb0001 0x2f1c000412b8e5a 0x5161c880008263 0x20adcb770001)) (q (w 0xeec00041699806 0x5e6010835682ef 0x20ccc3dd0001 0x2be4000419b8ade) (w 0x68620c8000833b 0x20d1c4230001 0x345c00041a9960a 0x6be5b680008357)))) (q (q (q (w 0x20dac0211419 0x2dcc00041bf96e2 0x70e21980008383 0x20e6c5f10001) (w 0x161c00041d38856 0x7d60108ccc83af 0x36c20fdc0210ff9 0x10bc00041fd8042)) (q (w 0xde01b8000840f 0x2104c9db0001 0x19ec000421188b2 0x88623e8000843f) (w 0x2114c4810001 0x42c000422b8b1e 0x8b66d580008217 0x2118ce090001))) (q (q (w 0x122c00042339576 0x8e624a8000846f 0x211dcbb30001 0x28e4000423d8952) (w 0x3460688000847f 0x2124c48d0001 0x2ed4000424d894a 0x95627a800084a7)) (q (w 0x2130c2610001 0x15dc000426b8596 0xd601a800084db 0x213ac4d50001) (w 0x2a24000427b86ce 0x9fe171800084fb 0x214acde10001 0x2bc400042999c1a)))))) (q (q (q (q (q (w 0xad63688000855b 0x215bce890001 0x140c00041d183a2 0xaee01083c28573) (w 0x215fc5170001 0x302c00042c18bea 0xb2e35180008587 0x20c5c18b0001)) (q (w 0x318c000416d82da 0x69e0d38000859f 0x2168c2ed0001 0x6b400042d394fe) (w 0x4260848000835b 0x216ac63b0001 0x6c40004105820a 0xb5e01084128363))) (q (q (w 0x216dc02105d1 0x17dc00042dd8aaa 0x4b6096800085bf 0x6da072c0e50001) (w 0x14ec00041b78042 0x1a601080688003 0x3572149c0210525 0x840a542e18042)) (q (w 0x8601082408297 0x16ba120c3850299 0x28403f80811556 0xb3c0cd824085c7) (w 0x223c04587be8337 0x34c04882e78fee 0xf415e42e98096 0xba617480e4857b)))) (q (q (q (w 0x1f72176c2d91a35 0xaf413c42f58d9e 0x1a6c48580ab101e 0xbde16c87ec857b) (w 0xbdc3ee82bd1051 0xaf607580ef0446 0x1f94410808b0f55 0xaf4069809105ea)) (q (w 0x242c6b786ad02a6 0xfc02c82e90c16 0xaa40b0826c8117 0x2aac68a85a882c3) (w 0xba661188a0857b 0x3bc16c825d04d5 0x22413e40e981d2 0x30f4512425d80b2))) (q (q (w 0x9c0ad84ad081e 0xf1c0bb81f9090a 0x974074806509d2 0x7da074c08b00b2) (w 0x183402c816d0a32 0x6845e080ec82ef 0x5dc0ff820f0426 0x22e04480e90116)) (q (w 0x206a074cd1b1051 0x5de412881f0b26 0x2274440859310c5 0x24c46241f99146) (w 0x97607187c88427 0x6da135ca4f0095 0x1e443188a304b2 0x142415f834101be))))) (q (q (q (q (w 0x238c390860b1216 0x114c1da800a85eb 0x2ac40780df093a 0xbd40a987c107fa) (w 0x12e452981f9026e 0x1bdc39088811b6e 0x238c414890b0dd6 0x1f7415f860b11ba)) (q (w 0xa4072800b8a12 0x2e7c16e41378116 0x20a409b81f982a6 0x34c01e81b0826f) (w 0x21620d8c1150232 0xfdc3a342dd8af2 0x228c12c8b610972 0xb743fb888f10c6))) (q (q (w 0x54c055845108d6 0x35bc48586fd01ca 0x1f7409b88290c16 0x2e04580290016) (w 0xad209bc50904d5 0x221430582910d6e 0x16dc22e823c84d7 0x255c0d88093065e)) (q (w 0xad435686b5116a 0x6c623a84b90522 0x62c15ac0d30681 0x4dc0fc826b0362) (w 0x1adc2f1810a826f 0x207c3058b59083e 0x155c09b8821105a 0x148429c41378366)))) (q (q (q (w 0x4dc3e487e11872 0x2c306808b0016 0x62e11180ec826f 0x13f4062880d14ad) (w 0x21e443e887f1a36 0x207c42c88850fde 0x35bc37e860b0d6e 0x42a0d8c8e311ee)) (q (w 0x182c35b829100b2 0x96420181b68217 0x219c45382e90e8e 0x182c485810b1b46) (w 0x6de0d888e30e42 0x136c0de867701f1 0x206c68a8177018a 0x6dc4108827105a))) (q (q (w 0x1c846b786fd0362 0x203440940f991c6 0x1f843e789eb018a 0x1f243e287d50fb2) (w 0x23dc6b786fd01f2 0x4dc014808b11c6 0x55407a892c81f3 0x1a452b868f0142)) (q (w 0x346c0628c0515da 0x1fbc43c887d0522 0x1a6c35b8859110a 0x1a66b786fd0c16) (w 0x10741ea83730f31 0x9645b084e50e8e 0x219c4538b591b6e 0x42c44b87fb1b46)))))))) (q (q (q (q (q (q (q (w 0x1bf4305890b00d2 0x1a646e86f71ade 0x361456f846d08c1 0xdc45b08ae116b2) (w 0x209c416881f1036 0x35bc37e80691042 0x137c5b0810680d3 0x21bc0e5862d07e6)) (q (w 0x1f843e98bf70f9e 0x1bdc07c80690faa 0x22c6b788dd0dfa 0x2c30681370052) (w 0x1a600a82d08017 0x183a07ac50908e9 0x6cc07a823308ba 0x16403440f58016))) (q (q (w 0x33c0b640698016 0x164c1ff81930f86 0x22844428867114e 0x1c8446e86f70fc2) (w 0x2c045801511c6 0x8aa034c06901ea 0x3ec0d48ab911be 0x2c07a850700d2)) (q (w 0x22e02e820680d3 0x7cc0a682a504d9 0xfa07ac161034a 0x2c03480f98c1a) (w 0x623680008017 0x471680930441 0x2c05f810902a6 0x844176816c8003)))) (q (q (q (w 0x1a66b786ad00b2 0x2a140938cc50c59 0x1a406d84dd020f 0x35bc37e815300f6) (w 0x2c08480290002 0x2c061803a8003 0x48c25340018002 0x16405e82d30053)) (q (w 0x2fc10881091912 0xa2034c00b00be 0x42402c881d00be 0x12c1088221017a) (w 0x1a418e85070212 0x2e00580c30016 0x600580f90001 0x2382005c25d0fc1))) (q (q (w 0x237432d8117000e 0x26841fe8eec800f 0x1bac0a98705192e 0x187c062402991ba) (w 0xb6407481a680bf 0x1adc02c80eb0336 0x36405740698c16 0x209c40d881f0f56)) (q (w 0x10ec09740e98f92 0x3ac167814d021e 0x40348059096a 0x138c56983ce80d3) (w 0x3e611b82b70356 0xf1c0ea80231cd5 0x11e02c80468213 0x42e023845d00d1))))) (q (q (q (q (w 0x1a209bc08900d1 0x101c03441558942 0x2bc3e14047808e 0x38c453888510ce) (w 0x5540ff80cf01d2 0x34c0858047026e 0xfe01f804780d2 0x83c26781d30435)) (q (w 0x59c02c81f704ea 0xfe0008047007e 0x11e18581870171 0x12c02c810901f1) (w 0x2fe430487d280d3 0x142c0238153150a 0x4067808900d2 0x72a023c04b01a6))) (q (q (w 0x1a63e987a50982 0xf40cc8ad3066d 0x238432d8093022e 0x385a057c0d311ba) (w 0x238405789d5048a 0xafc06987dd1192 0xd0444040af950a 0x1a4367815301a6)) (q (w 0x3a446e865b0dee 0x22406780af01a6 0x902023c04b008e 0xeba025c08b00ba) (w 0x17e456181f1002e 0xdbc2a783c90b66 0x43c126858d07e2 0x1ac00d802701d6)))) (q (q (q (w 0x66c077806300aa 0xfc02a812f0002 0x402c819b05aa 0x8c1204017808e) (w 0x4bc08782288037 0x16400b804b0036 0x24e417889c28097 0x7fc1068da904fe)) (q (w 0x33c10b801b078e 0x6e0258059002e 0xb6440a86af0601 0x128408e827f03fe) (w 0x34c1fa80650112 0xfc00d80170382 0x5e01f860d008e 0x8f411c81a31551))) (q (q (w 0x142c160841a8037 0x8cc0b081f70036 0x9b4152818901ea 0x5c000803f02ce) (w 0x9b415281890046 0x400b8167007e 0x72440340018572 0x5e020862304e6)) (q (w 0x6e3ee818304cd 0xa4c08b40238002 0xa2c139403f8d3e 0xbbc0da4047844e) (w 0x1f7c3398c5d132e 0x2e041b48d850c2e 0x12400888c71102 0x155c01f803d1bbe)))))) (q (q (q (q (q (w 0x1f743fb88490efa 0x12e4718979111e 0x228c0ca81e10371 0x11c025805580f2) (w 0x196c4bc88f70c46 0xabc46e88e30082 0x1fdc4478829113a 0x8c2ee80010a12)) (q (w 0x11c1db82768047 0x1ebc01f404b81c6 0x238c4bc88dd0cb6 0x144409d8214807f) (w 0x100419185270a52 0x238c47b80930142 0x9dc024803d02ae 0x55c2ab803f0522))) (q (q (w 0x16600080410c46 0x38d442d87eb0095 0x12e02780410c46 0x1640a982911ac5) (w 0x55c02086230096 0x1660008557007e 0x1f7c6638c5d073d 0xda41918d850a52)) (q (w 0xf9c44283cb079a 0x1e040238171027a 0x225c3fd8cf910ce 0x124027804300b2) (w 0x40ab803f007a 0x8c28482950aae 0x10431188e311ee 0x261aa8008808f)))) (q (q (q (w 0x346c0b887030bd2 0x22846ac85c30522 0x1cf402387f3110e 0x8c14a8d6f0d5a) (w 0x242f540478a12 0x1ab439e8d1b0bd2 0x62c49640098522 0x2c5402082d90c46)) (q (w 0x1f643f08aa502ae 0x1f32023c001008e 0x3cc0f740599042 0x315c338805900bb) (w 0x45c0ec807d0402 0x20843f285570d3e 0x25e446e865b0c16 0xda46c2405991c6))) (q (q (w 0x4f41f3881f0796 0xf40248cdd042a 0x1ab43b58c0500b2 0x1f244168d6f1092) (w 0x11c3f28821104a 0x4fa023c0230002 0x390c30e880d0a22 0xb8c053819709fa)) (q (w 0x1a7c3d78723007e 0x1cc447188f712f2 0x10431181570dd2 0x5f430f8b34807f) (w 0x1a7c39f82e3014e 0x55c29280410e62 0x85202cc8e311ee 0x1cf41718291128a))))) (q (q (q (q (w 0x170c02087311ade 0x9cc09c803f0092 0x104311829104ee 0x1b14433403f82ae) (w 0x1e04191803d009e 0xba44248a4900b2 0x23dc01f88970ff6 0x80c004403f91c6)) (q (w 0x221c45085c301c6 0x46b7803f0fe6 0x154c2bf800480b3 0x9da002c723190e) (w 0x143c4800f1872 0x29242d586e9045e 0x1f6c4f58157101a 0x1f543ec8a1f0fc2))) (q (q (w 0x238c47b80590f8a 0x402087310c46 0x18141cd89a4800b 0x21c15d824b137a) (w 0x56400788f880b3 0x196c34f811700b2 0x1cc42d5874b11ba 0x238c47b84570082)) (q (w 0x26f202ccd6f0e7a 0xaec30f824b0d0e 0x115c04380590092 0x20b468a88270b56) (w 0x20943e482bd1556 0x1cc400287e51042 0x238c020873d11ee 0x8c00080471ade)))) (q (q (q (w 0xf441f3850c808f 0xf409e8063879a 0x5f40cb80f080d3 0x3b5a035c73f0e46) (w 0x3c1a6817d0c3e 0x21e47c825703da 0x8e011860d008d 0x11e0118071059d)) (q (w 0x152045c34d0501 0x6c2ee87f7111e 0x23dc4bc824702ae 0x11c414889d11c6) (w 0x7aa00dc0230002 0x3ca02ac8e312f2 0x183400240af8c36 0xb3a002c0470036))) (q (q (w 0xf9c1e5836907c6 0x1c8401e8cdd159e 0x2e641387c911c6 0x20b415e8d1500b1) (w 0x10439880b90c1a 0x1f2441288210fca 0x11c00288271556 0x1601180010036)) (q (w 0x269c25c82e50979 0x6e45a86fd0caa 0x8e0028509149d 0x1492023c5c30011) (w 0x1fdc03c8a490116 0x22e0ab88e311ee 0x2e606980890449 0x54c05c860d007d))))))) (q (q (q (q (q (q (w 0x34c46e865b0d9e 0x22c00280010046 0x238436781530172 0x196c00280d31a9a) (w 0xfe000802311ba 0x20342d5822f0f11 0x3084391806b0b86 0x23e41a680410e62)) (q (w 0x238c47b8e4302ae 0x2a9400782768117 0x1f14311806b0116 0x1043988c210faa) (w 0x390c0ab88f9069a 0xf3a035c8e311ee 0x1834005402b8056 0x1f3c1dc856703ca))) (q (q (w 0x1c84035803d0056 0x23e419188e313d6 0x1f743ec81570fb6 0x40118005007e) (w 0x1f9410a8ac48057 0x1c08b82e31042 0x1cc401587c911c2 0x34c30580411216)) (q (w 0x1600080050046 0x24c0a9835b10c5 0x13c01e88e10d9e 0x2202003c60b1216) (w 0x1b3c1c14023878a 0xae305890b11c2 0x219c02581e701c5 0x79c13b403f809e)))) (q (q (q (w 0x1ae1d980008097 0x15d2045c5e103d9 0x54a05cc38b00e2 0x1a6c02540e9863e) (w 0x28a43058c5f01e3 0x3d6276800081e7 0x4ac64980711c9d 0x1e7c0f4837f03ae)) (q (w 0x3e634f80930136 0x1c2c62e84ff1841 0x223c44081098f66 0x29c3fb808b022e) (w 0x1a7c340890b0e62 0x54c07c860b0082 0x42ab851f063e 0x223c02388aa81f3))) (q (q (w 0x35bc0c282030fee 0x3e4002410b90c6 0x6ec05740f98fba 0x16ba057c1ed03de) (w 0x64c1fa81ef04e2 0x2ee4402864b09f6 0x104398860b0d02 0x28a438187a2825f)) (q (w 0x4bc0ae81e908ce 0x2212097c0930002 0x11a084c8970212 0x4de14885c3128a) (w 0x4bc101873d0212 0x45c04587af01a6 0x29c32d86810e62 0x182c6b780410136))))) (q (q (q (q (w 0x147c000869f11ba 0x42630680e90aae 0x5ca023c203008d 0xdfc22a84ad1b86) (w 0x12097c1e9062a 0x3e2084c0f90212 0x11c00540f98c1a 0x1f846b787d50f8a)) (q (w 0x408480f9008f 0x377a07cc0050a3e 0x55600080f90c1a 0x3e607c8001007e) (w 0x407c8155008d 0x2bb207cc0050a3e 0x7ec0aacc570516 0xc8c7058371031e))) (q (q (w 0x228c3cf848908c6 0x24c3d7808b111e 0x1b5c053809b0142 0x203c0a981170d6e) (w 0x1a0434f88dd0cb6 0x218c00080f90c16 0x42a0aec0011bbe 0x140ae80010a3e)) (q (w 0x1adc57683768217 0x1e240f7415d8c16 0x574145826f02c3 0x229c44b87a30f02) (w 0x814053809b0142 0x1a0434f808b0406 0x80c09b80010c16 0x35bc39e851f0116)))) (q (q (q (w 0x1a0400087af0d3e 0x119c27b408b8c16 0x22146d183710c5a 0xfc306808a826f) (w 0x4002810b0c1a 0x22e3ee803f81f2 0x22c023c60d008d 0xfc00080050a3e)) (q (w 0x16bc13880ae807f 0x1ac57e84fb07ea 0x2ac05387f702a6 0x1a0439880930142) (w 0x430580410d3e 0x1ac074408b8aae 0x3ca045c08b0a16 0xfc000817f023e))) (q (q (w 0x54a057c03d000a 0x1fdc09e80af0046 0x400380d30226 0x22c01e83b10a3e) (w 0x90a011c005007e 0x4444083ad07fa 0x1ac00381530226 0x404580230a16)) (q (w 0x1eca003c005007e 0x98a011c13f014e 0x110c28e8335167e 0xfbc0148c970696) (w 0xa60a980410e62 0x7d430881550da9 0x2f2c22983fd0fde 0x2bc19185a302a6)))))) (q (q (q (q (q (w 0x34c0898069027a 0x1bac4ab86b70e62 0x237430580410056 0xf4002803f000e) (w 0x408480430092 0x2ac1d880288057 0x1a7c008804902a6 0x2ac003860d0a3e)) (q (w 0xac28583b302a6 0x1e0008005007e 0x400380470fba 0xc12003c0050a3e) (w 0x182c35b8185180a 0x1f94015c0c50053 0x255c3e4882d1042 0x20a440d860d11ba))) (q (q (w 0x20a201fc0070002 0x67c1f94043800e 0x20b40a989a11d76 0x1bf439e80479a2a) (w 0x1bbc021860d1ade 0x147c0038039007e 0x76c6494005800a 0x22403880b901d6)) (q (w 0x59413640078256 0x37e408040398552 0x1c412a8a851bbe 0xe400385570002) (w 0x13b201fc0050c1e 0x10e027860b0922 0x4440b2806f0299 0x1a6141828701de)))) (q (q (q (w 0x1f72035cc050ac1 0x295c1a1403f807e 0x2be18280c48117 0x84c34f40e9980a) (w 0xfc00080071bbe 0x22741b18234800f 0x223c6ef886310e6 0x446e865b0fee)) (q (w 0x1e3ee8007007e 0x11e4233825f0f3d 0x399201fc88f108e 0x172c30384b3060e) (w 0x24c5f3803f0c42 0xbfc35688b50232 0x80c10087f7111e 0x1c1c19d87510002))) (q (q (w 0xfc05a879e81e7 0xcec447884708f2 0x3cc2e5821c807f 0x1d4401f8a570c42) (w 0x8043fb888f0e0e 0x39a079c0010406 0x3c3d940f98932 0x1b4c07c8881077a)) (q (w 0x317401f86470dfa 0x45c1758a5700fa 0x242c57682ff0232 0x1fdc44780f30d6e) (w 0x3ce000820310c6 0x52405a852f08c5 0x71c08c40f98912 0xe8c62e87071216))))) (q (q (q (q (w 0x9b407c879f052e 0x80410180f30512 0x218c3fb888f0002 0x9b407c879e81e7) (w 0xc0c52b82890536 0xfc41186ad0602 0x407981d90e0e 0xfe43187f7111e)) (q (w 0xd8c37e865b090d 0x223c4398d6f11ba 0x3ce4318ddf0fee 0x1e7c4ab81df0685) (w 0x27bc46e83630d3e 0x218c3fb888f007e 0x1adc4ab80e8807f 0x22ac30588dd058e))) (q (q (w 0x377c43180f3007e 0x4002888f0fee 0x745c74007800e 0x1644b4401d9216) (w 0x1e00387dc807f 0x22c58a40598c1a 0x23744ab833b0746 0xe8c52b82fe8117)) (q (w 0x35606a82010406 0x582074c6ad0dfa 0x80c62b866b02be 0xd34389833281e7) (w 0x79c47c8ce319e6 0x2d1207cc4fd0092 0x53c3e682870b96 0x45c049807d010e)))) (q (q (q (w 0x80410180f90d3e 0x1a0446e865b09fa 0x1043988a950c16 0x9b438a8b2281f3) (w 0xbac1448eb30cbe 0x17744cb8b7905de 0xf92080c041152a 0x1a4111861307ea)) (q (w 0x17241ea847e8213 0x39842d584e70c5a 0x33e414a803709f6 0xd8c07487a30432) (w 0x143c1028d6f0f02 0x1a043d780410e62 0x36242d5410b8c16 0x42c60285c318ae))) (q (q (w 0x1a4111805b0a1e 0x1cc404980d30f5e 0x353402186b70d02 0x1104305804109da) (w 0x42e2ab804f0a3e 0xda431684471c15 0x1bc01b825b1cc2 0x1e8c10c829919f2)) (q (w 0x24c46e86d70f02 0x42c0a984ed013a 0x3172088c043040a 0x383a095c7af0c3a) (w 0x444602812b08da 0x1a0439e80a30152 0x35bc27680430d6e 0x13c08581530c16))))))))) (q (q (q (q (q (q (q (q (w 0x172c303410b8002 0x87c17d82a10966 0x3a43d181e902ba 0x229c44b8781026e) (w 0x1ebc6b7874b04d2 0x814100860b0d02 0x142088c0010406 0x17a417d89bd02f6)) (q (w 0x23744ab8ae11562 0x30146b7874b0e7a 0x1462e1860b0d6e 0x382c0f7855f0b55) (w 0x1a24007800d01ee 0x442007cc5701e6 0x13b4049851f00a2 0x13c30586810f5e))) (q (q (w 0x446000810b0086 0x3cc62a84cb03f5 0x225c43b80a9064a 0x13c3d7807d114e) (w 0x1ebc021811100a2 0x353435b86810e96 0x42c3058d6f09da 0x1c28f805904d2)) (q (w 0x10e000804f000a 0x4ac338800d00b9 0x42e100807d18ae 0x70c14285310529) (w 0x2824233828908c6 0x4462e582eb1602 0x39e25c84cb01cd 0x1cc446e86d7001d)))) (q (q (q (w 0x182c34087af0082 0x11cc0c6400f809e 0xbec2f585d708ee 0x195c2a389a71196) (w 0x1cc4309413d8caa 0x85402080850106 0x4f408c81150092 0x395208cc2010406)) (q (w 0x232c08485eb016a 0xc0c35686b1140e 0x160c05c414990ce 0xa7c3c880b503d2) (w 0x2e643385c30292 0x52610b82d90261 0x11b41b088c10602 0x55643380b910ae))) (q (q (w 0x3640a4c14912bd 0x464069815510b2 0x1fac43385c30aae 0x576000851f10b6) (w 0x6c42c808902a9 0x408c815d022a 0x170c3f5885b0a3e 0x155c021805910ce)) (q (w 0x395200dc005000e 0x45643385eb025e 0x70c52180371cc5 0x1d2c08a828905f6) (w 0x170c0848a070e7a 0x4102877110ce 0x1d0c731894c8213 0xa646a2806f006e))))) (q (q (q (q (w 0x27423687910432 0xa9c3c8409d8126 0xdc04c81c3029a 0x36462e82170f66) (w 0x16c71588590222 0x2740a980690212 0x219c3f5885b01a6 0x410287710126)) (q (w 0x1fc0408612806f 0x12402082150e62 0x80c09e8037022e 0x216c28f80010402) (w 0x155c43385c30fd6 0x16e04480b8806f 0xa240e1810f0261 0x11b446080c7042e))) (q (q (w 0x219c2e1805b10ae 0x21644b0814880b7 0x6c049803700b6 0x10c02c88670b86) (w 0x184a003c005000e 0x12410a80850106 0x10439888e10d3e 0x7bc2ad89768037)) (q (w 0x3dc00685ab01ce 0x1cc4089807d01e6 0x1a2462e86470082 0x20465a400d98ae) (w 0x1f7c08b403780fe 0x6c01b8c5d001a 0x16e0248214801b 0x6c01b800d058e)))) (q (q (q (w 0x1adc340890b180a 0x400388610c16 0x1fac42d851f04d2 0x10c02c88670b86) (w 0x34c01d4007800a 0x172021c0011a9a 0x80462b87cd0ce2 0x17634087af049e)) (q (w 0xdc30586b7180a 0xdc02d80698036 0x1fac43385910036 0x155c021885f10b6) (w 0x5e458a40438002 0x172c175868d0b56 0x21c0ac87cd0c3a 0x2284174824f0402))) (q (q (w 0x1043988897114e 0x182c340804f0f5e 0x1fe2768d4d00fa 0x221c44d800f049d) (w 0x182c340804f0f5e 0x3e2768d4d00fa 0x1ebc03484fd007d 0xfe2e1860b0d02)) (q (w 0x143c67181590575 0x3c01f85111116 0x1f403f85c3180a 0x13c2768d4d0f5e) (w 0x2a5430586810d6e 0x16a007c0410e62 0x164401f801b006e 0x217c42d87eb10ce)))))) (q (q (q (q (q (w 0x1640038043001e 0x1e00282690002 0x1444cb8dff16f1 0x3e46e8957018a) (w 0xfe258802d01dd 0x321c14485fd1629 0x33cc0a781e304da 0x17742e5865f0e2a)) (q (w 0x80c1008041152a 0x188406240438202 0x1f543e280ae80a3 0xbbc14e805080d3) (w 0x3014034899716f2 0x237430589570d6e 0x43e787d50f8a 0x1e00380590fc2))) (q (q (w 0x399403782491101 0xbac62a8e5109b6 0x223c08582470b96 0x155c34f8117003a) (w 0x1d2c35b88dd0cb6 0x182c34087f71ade 0x54c046888080a3 0x16601e817f0022)) (q (w 0xec428f803900a2 0x183444780010fee 0x144284812c80a3 0x14600280070c1a) (w 0x3cc37780a910e5 0x12e45ac8c5508ce 0x1d2c30586810d6e 0x1f46b7888f0a3e)))) (q (q (q (w 0x1a7c46e865b022e 0x9a400e88a30236 0x164000860b0fee 0x147c1d887f7111e) (w 0x1400380510c1a 0xe540218b44803b 0x24c451889d00f2 0x1fdc02087310d3e)) (q (w 0x15f449b4059911e 0x25a447c8c870652 0x10c0f381e501f2 0x228c44e80790202) (w 0x1fdc44780590092 0x18342ee83b10002 0x1440028007003a 0x6c01b8214803b))) (q (q (w 0xde02488770b86 0x183a021c3890461 0x12f44424051803a 0x6c049830a80b3) (w 0x27ca03cc30d0002 0x1e403fc1390276 0xc34233889100b2 0x1cf446e89570dde)) (q (w 0x1e602087311ade 0xff4234834f00ad 0x22146d1805909ce 0xb1a02bc8dd12ae) (w 0x28c05482150256 0x1adc60286810036 0x15c03f801b8c16 0x1e40a980110b46))))) (q (q (q (q (w 0xec400080410e62 0x170c2f340578aae 0x1bbc2338d6f0e7a 0x119c29e805900f3) (w 0x142c37780111822 0x20646e895700ae 0x2a408980f3058d 0xf143708c550146)) (q (w 0x182c34086b71b46 0x22143fd8d6f0e96 0x147c00088a710ee 0x20e02087310b46) (w 0x21c401b800d058d 0x1a0446e865b0036 0x170c30586b7180a 0x104398807f0b46))) (q (q (w 0x404080110106 0x15c28f83b104d2 0x1c028801d000a 0x221415a803a801b) (w 0x740068011002a 0xea00dc005000e 0x21dc6d1888506ba 0x3400d8011002a)) (q (w 0x3600e8007000a 0x3a142da40158fba 0x3b342338bf702de 0x1f8419f86ef061a) (w 0x1f4431980ba8037 0x18343f08a1f0036 0x6e003800d002a 0x1f7400ec60d0065)))) (q (q (q (w 0x6e002800d0036 0x30443f0853d00f1 0x6c28580070c1a 0x5200dc015001a) (w 0x2b43e940338c1a 0x1f4401987e10022 0x1c1d8851f0036 0x52003c00d0faa)) (q (w 0x140068007003a 0x14c05e8120800b 0x2c5c70f4007824e 0x494093860b0d6e) (w 0x191402a400d800a 0x413e8193151a 0x36c173400d801a 0x14006801581a6))) (q (q (w 0x182c06e892a801b 0xb420a85da8037 0x484093803501de 0x68200ec12500a6) (w 0xb6407580ed01fe 0x255c00e8a8d0602 0x6c30586b711ba 0x53c32281ec8067)) (q (w 0x741548a8d04da 0x23744ab801b0066 0x14006860b0d02 0x3600280150002) (w 0x392200dc06102fd 0x182c54681230d6e 0x2cdc00380bd003b 0x34000801b0067))))))) (q (q (q (q (q (q (w 0x318470f401b800a 0x2a3415789e8806f 0x2cc4148037024a 0x413e8b370326) (w 0x3430586b7000a 0x1400080330036 0x560028015001a 0x12f200dc0b7166d)) (q (w 0x255c4408b370bb2 0x14008801b11ba 0x140618015001a 0x56306800d8c1e) (w 0x88c08e82d91d6d 0x24c0598973100e 0x9f4012807b0242 0x5430586b7000a))) (q (q (w 0x48424d80bc8037 0x1413e8025000e 0x54c00a88dd12ae 0xfd411f40078036) (w 0x41a019c4b306b2 0x126c56b403b824a 0x54c46e89570076 0x10942f180c880a3)) (q (w 0x2c545a884e70a2a 0x4cc1c780c1196a 0x12cc086822309b2 0xb4c16c83f50816) (w 0x940d684b11d5a 0x2dc49580e1004e 0x38b40a940278882 0x24c0588035198a)))) (q (q (q (w 0x824016812105a6 0x1c0028027082a 0x1e040078770804f 0x2e3c3d782050eee) (w 0x14c28f860b0d02 0x5401e80b7118a 0x9c00280011256 0x540284007800e)) (q (w 0x1e0138005000e 0xc8c091816b0799 0x325c1fe845300c2 0x1cf44ab80470662) (w 0x1bac00a80411ade 0x14003801111ba 0x6c05e809302a6 0x147c638827c801f))) (q (q (w 0x2cdc003801b001e 0x265a007c007000a 0xf6c1028b5710a2 0x18b4476807f1bea) (w 0x1cc402c88910076 0x1044ab86b70e7a 0x331446e860b1ade 0x405b80b10c1a)) (q (w 0x1c008800d000a 0x1c0028b37001e 0x2c52002c0050186 0x9ea003ca0503ba) (w 0x251c08b809301a6 0x13c00282610002 0x3600282610002 0xa3c40d400f973e))))) (q (q (q (q (w 0x1407240158f22 0x208406a878a8037 0xd60a5860a804f 0x2de401dc2010041) (w 0x166c49a814c808f 0x8ac038816504ca 0x14140d481cd035e 0x64c0824051800a)) (q (w 0x53c17c81ef00a7 0x6bc11581430282 0x1560008005028a 0x3d440d801505b5) (w 0x36bc0c28000802b 0x1e5c02f87a280af 0x1ebc013809b014e 0x255c35b868100fa))) (q (q (w 0x23743058d4d09da 0x4072860d009e 0x79c34f405f800a 0x1e4440d809b0042) (w 0x25cc02f885b0fd6 0x15c10080e50c1a 0x5202bc001000a 0x54c3718001000a)) (q (w 0x3a44b8401580ae 0x1f543e280579ade 0x543c287cf0f92 0xe7c04540158002) (w 0x1f543c28cf701d2 0x35bc32d800d0f8a 0x14130800111ba 0x1416f4015802a)))) (q (q (q (w 0x223c3fb805680bf 0x443188290f3e 0x18605f8e2c80af 0xb8203ccb310f75) (w 0x9cc04b81390416 0x80403c815704ee 0x25c45028cf71706 0x1a6c0028001051e)) (q (w 0x1e60208a950c16 0x1f66b780e9132d 0x8203fc60d00ad 0x1e1c3cd82ef02ae) (w 0x1e603c8b150f2e 0x85a040cb8d02d1 0x1bf456b812505e2 0x2c5416c80811ade))) (q (q (w 0x5403f8973000a 0x14141c582308103 0x32c5a14083800a 0x2074032814d0a96) (w 0x1428282950106 0x54c0198b1280cb 0x1bac6b786fd198a 0x1fc040806511ba)) (q (w 0x2de2019c01500ae 0xcc3f2881b004e 0x35bc37e86ad12e6 0xfca013c00100fe) (w 0x16458a88110bfe 0x25cc019cd6f0dfa 0x1fc0408cc502a6 0xc9c3c84027804e)))))) (q (q (q (q (q (w 0x201c656809f089e 0x5a415681930446 0x2c5439e82d91122 0x33140a980051ade) (w 0x9c03f89730932 0x5403d80150102 0x2040a98cc50066 0x1ca013c07f12e6)) (q (w 0xe940a181470032 0x4cc26c82f9062a 0xfc756840f021a 0x73c0168025003e) (w 0x405f82d3055a 0x1401380fb002a 0x27f463a85f88033 0x6bc0a6852d0baa))) (q (q (w 0x183c1618d410072 0x8ec1198507039e 0x6c161822b0186 0x1401380fb002a) (w 0x1416540198032 0x99403681be803f 0x94c13d822d0126 0x54c00280c301f6)) (q (w 0x1d9c03e4025803e 0xb646f787610eee 0x41409282530326 0x1834662802501b6) (w 0x41308015003e 0x5600280270032 0x6600282db0001 0x4002828f05b5)))) (q (q (q (w 0x54c3ee88290f3e 0x541d882610036 0xd0200fc60d000a 0x1e1c3cd80258526) (w 0x4400a40278136 0xce01e8062805b 0x2bf4312840d092d 0x394019869f0126)) (q (w 0xcfc6b78a050dfa 0xce00280010dde 0x1ab431f890b00ed 0x1f94410878b13ae) (w 0x1b8c16d8d6f0c16 0x4016803302a6 0xec4130801f12e6 0x2482019c005002a))) (q (q (w 0x1c7401085fd09e2 0x35bc46482010012 0x1f84005886919ee 0x1f543c287c90cfa) (w 0x428f80330f8a 0xec4130801f12e6 0x1a7a005c005002a 0x43058b7901e2)) (q (w 0x1a7c28e805a8043 0x1f94410881f105a 0x25cc000802d0042 0x541d88261003e) (w 0xcb447e402d800a 0x172019c0930822 0x8543058b1505d6 0x20944168099012a))))) (q (q (q (q (w 0x9c3f288210f16 0x155c01680331732 0x7c00589730002 0x1400a83b104c2) (w 0x20b423d8b58804f 0x9dc3c5881f005b 0x45bc869f03ce 0xec4130860b0d36)) (q (w 0x1e1c1704033800a 0x26c05080170f2e 0x1e2a00bc0050002 0xcc5cc8017005a) (w 0x2de458a82010406 0x401385070946 0x98400f800b12e6 0x5e00280150762))) (q (q (w 0xb1402480850429 0x20b44eb869f11c2 0x1b8c00c87e51042 0x25cc000801702a6) (w 0x541d88261003e 0xec12e4017800a 0x1400087d50f8a 0x1f840ab80198f92)) (q (w 0x5c3e480278fb2 0x400f89730016 0x1400a83b104c2 0x18474a82b08017) (w 0x183474a879f013e 0x1ec00080cd02a6 0x541d882610016 0x3440034017800a)))) (q (q (q (w 0x2c54052843705b2 0x1bbc19f801b011e 0xec413080010766 0xb6408e4007800a) (w 0x17fc316401f962a 0x4d43cb83390012 0x201c1398cad013e 0x1a6c101801f0446)) (q (w 0x35bc3058b1516f2 0x147c000800702a6 0xec4130807b12e6 0x540058017000a) (w 0x49463084ea800f 0x1ec6b786ad006e 0x400283b104c2 0x5e30680150016))) (q (q (w 0x225c3fd8d5b008d 0x1e200fc0050002 0x2c003801712e6 0x400283b104c2) (w 0xbc46264007802a 0x1c5028b150ed6 0x984000801712e6 0x2c00280150762)) (q (w 0x13b40a5885e800f 0x2e00080050c16 0x5600280350001 0x5e0a980ab0015) (w 0x58a016c0830089 0x11ac23487df1776 0x1a7c28e828d0516 0x46b782db02ea)))))))) (q (q (q (q (q (w 0xce25c80ab000a 0x2ac01ac0151139 0x6c0a98829006f 0x207a01cc7dd00be) (w 0xb6c0a9403b809a 0x9400a403d991e 0x445087fb110a 0x50408282f8804b)) (q (w 0x8ac21380710286 0x3ec00380010556 0xe43078051000a 0x180a01fc60d0073) (w 0x25744d38e0b1c56 0x53c13c86970d26 0x88c2bd854b146e 0x271c1b485c1029a))) (q (q (w 0x8c457380310b7e 0xeb4191845b00e2 0xa5400081810126 0x219a018c0050a0a) (w 0x2ac27688590c66 0xb4000803102a6 0x1d62018c03f0072 0xd8c2f185df0406)) (q (w 0x36dc20f8b59030a 0x207c416881b19ba 0x401887e51042 0x10c01f802d0aae) (w 0x217a018c0050a0a 0xae44387f30056 0x24b4288813905c1 0xac021c1570322)))) (q (q (q (w 0x188c05082010406 0x2c0718b1512ae 0x9414888dd0082 0x2e00280010aae) (w 0x237401489570189 0x1f94410882d1036 0xa400580168053 0xfc018802d0002)) (q (w 0xf7c2c18b528017 0xa44010809301ae 0x142ab8007004a 0x37c02d805c802f) (w 0x107c1a0860b0b9e 0x208440f8825105a 0x155c00080170fca 0xfc0188039005a))) (q (q (w 0x18cc43e400b8016 0x5e05580151142 0xc400581530076 0x9a005c03f005a) (w 0x2c3e48c3919a6 0x2e0028001007e 0x74403785851c45 0xa9c15181cd1a1e)) (q (w 0x25e435680550512 0x340278659116a 0x14413080070002 0x360058039000a) (w 0x173c2f180690605 0x107c31686ad0dfa 0x2fdc3f087d31ade 0x984306800d0faa))))) (q (q (q (w 0x401680390016 0xba005c557000a 0x3604880050ae2 0x12416b81e71c91) (w 0x35bc305869f0d5a 0x1400d81530156 0x265a010c60d0002 0xcd40f386c914ae)) (q (w 0x34b444787f705ae 0x11a414681fd0092 0x2384305869f08d6 0x142768e2d05b6) (w 0x24407e851f0932 0x1404882b30002 0x1834010800d02a6 0x56c1d084d8801b))) (q (q (w 0x14320841115d6 0x8401b81528043 0xd2010c00d0a0e 0x1401080910566) (w 0x944005860d001a 0x4fc1d38880801b 0xb5c0f3899705de 0x196c024888f0fee)) (q (w 0x182c34f828d0516 0x54c05582db11ba 0x3400080050036 0x18343ee82510c1a) (w 0x1b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,986354844686344214),(2,115),(3,152),(4,1020099166657300736291293691938),(5,1925278),(6,16711598238),(7,1499167),(8,1794255),(9,113260167364686),(10,56628540071958),(11,9150621008326839164959),(12,6715326478095613214750),(13,1966295),(14,1080951332012163119),(15,9150620988537844465719),(17,16617195782774502693846629036859809815),(25,571990863750769434203634548767),(30,614090802930751675456171663391),(32,420),(33,573087015934150881465297655016492733104146),(37,93693817303194937204064271),(41,100615850967083),(45,36573695603845150709792783),(51,8892285521558575898671),(53,53171574250574189495738474921969541126),(58,986406528108871734),(72,14698127515),(97,1302683),(103,1286299),(113,8120623152),(121,3367558182780851576965540416536485095205355526),(125,12282388594),(129,1085485721925050566),(139,157232243359758),(143,1040449725315358862),(148,100616455241842),(155,614084153875493171257078833166),(169,1753174),(183,119311441690777),(186,8523328055558881402902),(202,11142315362309238022189),(206,120960977617053),(226,7342531893376476957884493351698472),(236,15975330754186642186254),(267,1277980),(274,8486484176829505855514),(302,819742001720590366),(304,12281856078),(317,100615649935474),(345,8080367521303252688919),(356,481935193209561105),(358,8523382168583600185458),(363,1072090531616979522691889545222),(365,4206249492763375951903),(377,1085485170155028534),(403,299615947840974684677510651946),(416,118203607146522),(433,5302231054),(496,20106601902536183983818464085584109591),(508,819741454112309264),(549,1540279456911474758),(593,1117016967100424306),(619,986407080079573106),(630,43433863667734),(643,15705358563),(666,1000370411501817269607763140642),(719,70730241089731879131857010),(773,432),(785,3449143),(790,753752),(813,3514655),(847,2080555022),(852,819739254552182812),(885,3514711),(887,127008090284239),(910,3416427),(967,1020099166066955370942114816029),(983,166029410197518),(985,14942272545964605792262),(995,16711401502),(1003,222657816272968),(1060,450385803542257681),(1076,1116992773749702686),(1124,416),(1134,428),(1137,424),(1139,66527433523256),(1212,3481903),(1232,1117010367546597430),(1235,3416445),(1336,66526627987487),(1368,31738066224962816346284066),(1392,193522167308361),(1405,720925),(1452,745560),(1535,100615783858237),(1538,21475827765),(1550,127008023118031),(1564,1116992773749678110),(1578,208928684867637),(1582,14905419600110645796898),(1591,193522167373853),(1611,1117012560395837527),(1666,968375087236792473),(1677,175929981108279),(1702,43433863667738),(1719,413),(1745,136354072559709),(1784,11807033199946923212847),(1813,119860592615502),(1818,1117005969499996217),(1820,539769061058762446553242501160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568065 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x14000801b0079 0x38a00dc829001a 0x1a7c4338e350096 0x86020862309da) (w 0x2442338d4d0025 0x24c15984d701a6 0x400680050042 0x1bbc166816e8027)) (q (w 0x4e00380050026 0x2ac00880210001 0x46006801302a6 0x301402d80f303b1) (w 0x1ab44bc80a90146 0x35bc471860b0006 0x209c416807502a6 0x400887e51042))) (q (q (w 0x147c006800b000a 0x219c02781368023 0xf8471c4013914e 0x239c2f484730a2a) (w 0xd8c5708c051562 0x35bc39e86fd0d5a 0x38c10182010522 0x9647189790f5e)) (q (w 0x38ac42d87b30a69 0x1ebc08b802510b2 0x238c4bc8d6f0d5a 0x2162012c0e3014e) (w 0x9402781130682 0x196c01080930026 0x446488dd134e 0x2c008851f001a)))) (q (q (q (w 0xcfc24181028027 0x6c00380130dde 0x4d444b80328027 0x5d416b8291192e) (w 0x14000860b05b6 0x2ac34f80490156 0x54c05580210002 0x4400680010026)) (q (w 0x206c16483f88027 0x19c60e4021800e 0x84377811f0906 0xbcc000881f000e) (w 0x12e453882f10f56 0x4c413882d103e 0x34005801b0022 0xc00a88a08023))) (q (q (w 0xca43eb40138156 0x7641fa8c5d0896 0x1eac602805b033a 0x1bac35680a30966) (w 0xc305862d15f6 0x20944d088dd1ade 0x4c3f28821105a 0x141c00284a302a6)) (q (w 0x34008800b0002 0x315414680228007 0x7c00a81950682 0x1fec45388851b46) (w 0x35bc35688971142 0x54c00088e312f2 0x12c34f4013802e 0x21f40358224802b))))) (q (q (q (q (w 0x35bc35688870fe6 0x1402180008037 0x284053801b0c46 0x346c1008203002a) (w 0x54c009829101c6 0x1ab446489a7002e 0xc02086231ade 0x34008800b0002)) (q (w 0x11dc3c786a88023 0x207c4248b590ed6 0x443f28821105a 0x1c00080031ade) (w 0x17f40e24003801a 0x78c100871d0012 0x23246b7815102ae 0x1f1400c825d10d2))) (q (q (w 0x30e43e480010faa 0xc00587db0fc2 0x167c0944003801a 0x1407d8007016a) (w 0x33c5ff82fe8013 0x2d4682827b0512 0x3600280fb000e 0x1e92007c00f0005)) (q (w 0x1bf4637832700a6 0x126400487d11ade 0x1f6c3ea800504c2 0x343e840098fc2) (w 0x35bc5ac86ad08da 0x1f1c00487d30fc2 0xe0058003001e 0x1c00081270039)))) (q (w 0xbc46f840098006 0x46b786ad024e 0x1c0918217000e 0x600180090c1a) (w 0x405880c304f5 0x380050006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h31 h32 h48 h55 h56 h59 h61 h62 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4020,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u32 Z1184 32),Z2080,(R u62 Z3197 62)⟩,⟨⟨(R u1 Z421 1),(R Z4129 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),Z2252,Z3543⟩,⟨(R Z695 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2512,Z3760⟩,⟨(R u82 Z997 82),(R u69 Z1887 69),(R Z2776 u56 56),Z3916⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4042,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R Z1234 u96 96),(R u34 Z2125 34),Z3328⟩,⟨⟨Z524,Z4156,Z524,Z524⟩,Z1418,(R Z2300 u61 61),Z3591⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3806⟩,⟨(R Z1048 u5 5),(R u98 Z1936 98),(R Z2908 u119 119),Z3937⟩⟩,⟨⟨⟨Z307,Z4062,Z307,Z307⟩,(R (R Z1282 u73 73) u81 81),Z2170,Z3437⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R u62 Z2339 62),Z3639⟩,⟨(R u82 Z906 82),(R (R Z1794 u67 67) u97 97),Z2656,Z3860⟩,⟨(R u18 Z1083 18),(R Z1984 u55 55),Z2965,Z3958⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4109,(R u69 Z341 69),(R u69 Z341 69)⟩,(R u82 Z1325 82),(R Z2220 u123 123),Z3489⟩,⟨Z634,(R u62 (R u32 Z1504 32) 62),(R u63 (R u48 Z2392 48) 63),Z3704⟩,⟨Z948,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨Z1129,Z2041,Z3086,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1199 32),Z2089,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,Z1394,Z2259,Z3553⟩,⟨(R u80 Z711 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u81 81) u97 97),Z3765⟩,⟨(R u82 Z1007 82),(R u69 Z1894 69),Z2795,Z3922⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4046 u56 56),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1242,(R u34 Z2134 34),Z3339⟩,⟨⟨Z530,(R Z4162 u56 56),Z530,Z530⟩,Z1429,(R Z2324 u111 111),Z3596⟩,⟨(R u80 Z814 80),Z1754,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u69 Z1057 69),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨Z317,Z4083,Z317,Z317⟩,(R u18 Z1290 18),Z2185,Z3449⟩,⟨(R u80 Z592 80),Z1479,(R u48 Z2344 48),Z3651⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z2679,Z3868⟩,⟨(R u18 Z1094 18),(R Z2006 u111 111),(R u62 Z2971 62),Z3964⟩⟩,⟨⟨⟨Z353,Z4114,Z353,Z353⟩,Z1341,(R u48 Z2224 48),Z3496⟩,⟨(R u69 Z646 69),(R u32 Z1512 32),(R u63 Z2399 63),Z3719⟩,⟨(R (R Z964 u67 67) u81 81),Z1852,Z2732,Z3900⟩,⟨(R (R Z1151 u31 31) u55 55),Z2053,(R (R Z3093 u59 59) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4030 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2102,Z3317⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4146 u56 56),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1401 32),(R Z2271 u112 112),Z3572⟩,⟨Z724,(R u34 Z1726 34),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z1021,(R u34 Z1906 34),(R Z2805 u126 126),Z3928⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4053,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1254,(R u98 Z2148 98),Z3382⟩,⟨Z544,(R Z1441 u96 96),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z1766,Z2636,Z3837⟩,⟨Z1064,Z1958,Z2946,Z3949⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4095 u56 56),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u18 Z1302 18),(R Z2195 u59 59),Z3458⟩,⟨(R u80 Z604 80),(R (R Z1495 u95 95) u125 125),(R (R Z2376 u112 112) u126 126),Z3670⟩,⟨Z922,(R u34 Z1811 34),Z2696,Z3879⟩,⟨(R u82 Z1108 82),Z2011,Z2989,Z3970⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4119,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1355,Z2233,Z3517⟩,⟨(R u69 Z653 69),(R u62 (R u32 Z1516 32) 62),(R (R u48 Z2456 48) u64 64),Z3733⟩,⟨Z970,Z1866,(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨Z1161,(R Z2062 u112 112),(R u128 Z3110 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4036,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1227,(R (R Z2116 u73 73) u97 97),Z3323⟩,⟨⟨Z517,Z4150,Z517,Z517⟩,(R u32 Z1407 32),Z2276,Z3578⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨Z1032,(R u34 Z1918 34),(R u128 Z2902 128),Z3933⟩⟩,⟨⟨⟨Z288,Z4058,Z288,Z288⟩,Z1262,(R u98 Z2157 98),Z3417⟩,⟨(R (R Z559 u67 67) u73 73),Z1453,(R u62 (R u48 Z2332 48) 62),Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨Z1076,Z1971,(R (R Z2959 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨Z334,Z4104,Z334,Z334⟩,(R u82 Z1316 82),Z2205,Z3464⟩,⟨Z622,Z1500,(R (R Z2381 u112 112) u126 126),Z3688⟩,⟨Z936,(R u98 Z1826 98),Z2706,Z3883⟩,⟨(R u82 Z1119 82),(R u48 Z2026 48),(R Z3016 u126 126),Z3975⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4125,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2241 48),Z3536⟩,⟨Z660,(R (R Z1552 u96 96) u126 126),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3741⟩,⟨(R u18 Z981 18),Z1880,(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨(R (R Z1179 u95 95) u119 119),Z2067,(R Z3121 u123 123),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4022,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1187 32),Z2083,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2253,Z3545⟩,⟨(R Z697 u16 16),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2513,Z3762⟩,⟨(R u82 Z998 82),(R u69 Z1888 69),Z2782,Z3918⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4043,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1235,(R u34 Z2128 34),Z3333⟩,⟨⟨Z525,(R Z4158 u56 56),Z525,Z525⟩,Z1423,(R Z2302 u61 61),Z3593⟩,⟨(R u80 Z804 80),Z1746,(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨Z1051,(R u98 Z1937 98),Z2912,Z3938⟩⟩,⟨⟨⟨Z308,Z4063,Z308,Z308⟩,(R (R Z1285 u73 73) u81 81),Z2172,Z3439⟩,⟨Z581,(R (R Z1471 u31 31) u61 61),(R u62 (R u48 Z2341 48) 62),Z3641⟩,⟨(R u82 Z907 82),(R (R Z1795 u67 67) u97 97),(R Z2670 u56 56),Z3861⟩,⟨(R u18 Z1087 18),Z1985,(R u62 Z2966 62),Z3959⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4110 u56 56),(R u69 Z342 69),(R u69 Z342 69)⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z637,(R u62 Z1507 62),(R u63 Z2394 63),Z3706⟩,⟨Z950,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨Z1130,Z2043,Z3087,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1205 u56 56),Z2091,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4143,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1395 32),Z2265,Z3559⟩,⟨(R u80 Z712 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u81 81) u97 97),Z3773⟩,⟨(R u82 Z1009 82),(R u69 Z1898 69),(R Z2800 u126 126),Z3923⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4047,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1247,(R u34 Z2135 34),Z3341⟩,⟨⟨Z531,(R Z4163 u56 56),Z531,Z531⟩,Z1430,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R (R u80 Z824 80) u96 96),Z1763,Z2623,Z3830⟩,⟨Z1058,(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z318,Z4088,Z318,Z318⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3451⟩,⟨(R u80 Z596 80),Z1481,(R u62 (R u48 Z2345 48) 62),Z3661⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2680,Z3873⟩,⟨(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),(R u62 Z2972 62),Z3965⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4116,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1343,(R u48 Z2228 48),Z3498⟩,⟨Z647,(R u62 (R u32 Z1513 32) 62),(R u63 Z2401 63),Z3722⟩,⟨(R (R Z966 u67 67) u81 81),Z1854,Z2736,Z3901⟩,⟨(R (R Z1153 u31 31) u55 55),Z2056,(R (R Z3094 u59 59) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4031,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1215,(R (R Z2112 u73 73) u97 97),Z3318⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1403,(R Z2272 u112 112),Z3574⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨Z1023,(R u34 Z1910 34),(R u128 Z2899 128),Z3929⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4054,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1256,(R u98 Z2151 98),Z3385⟩,⟨Z545,(R Z1446 u96 96),Z2329,Z3617⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1768,(R (R Z2641 u119 119) u123 123),Z3840⟩,⟨(R u69 Z1065 69),Z1959,Z2947,Z3950⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4097,(R u69 Z328 69),(R u69 Z328 69)⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3460⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2377 u112 112),Z3680⟩,⟨Z924,(R u34 Z1812 34),Z2697,Z3880⟩,⟨(R u82 Z1109 82),(R u48 Z2013 48),Z2994,Z3971⟩⟩,⟨⟨⟨Z402,(R Z4120 u56 56),Z402,Z402⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2235 48),Z3521⟩,⟨Z654,Z1532,(R u48 (R Z2457 u16 16) 48),Z3735⟩,⟨(R u18 Z971 18),(R Z1874 u5 5),(R Z2749 u119 119),Z3907⟩,⟨Z1167,(R Z2063 u112 112),Z3111,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4038,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1230 u96 96),Z2117,Z3324⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,(R u32 Z1411 32),Z2283,Z3579⟩,⟨(R u80 Z751 80),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨Z1038,(R u34 Z1922 34),(R u128 Z2903 128),Z3934⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4059,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1265,(R u98 Z2158 98),Z3424⟩,⟨(R (R Z560 u67 67) u73 73),Z1455,(R u48 Z2333 48),Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨Z335,Z4106,Z335,Z335⟩,(R u82 Z1319 82),Z2211,Z3465⟩,⟨Z628,(R u32 Z1501 32),(R u63 (R u48 Z2385 48) 63),Z3692⟩,⟨Z937,(R u98 Z1827 98),Z2707,Z3884⟩,⟨(R u82 Z1120 82),(R u48 Z2029 48),(R Z3017 u126 126),Z3976⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4126,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1370,(R u48 Z2242 48),Z3538⟩,⟨(R u69 Z664 69),(R u32 Z1617 32),Z2488,Z3756⟩,⟨(R u18 Z982 18),Z1881,Z2753,Z3913⟩,⟨(R (R Z1180 u95 95) u119 119),Z2070,(R u62 Z3194 62),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1190 32),Z2086,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3546⟩,⟨(R u80 Z700 80),(R u34 (R u1 Z1663 1) 34),Z2525,Z3763⟩,⟨(R u82 Z999 82),Z1892,Z2783,Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4044,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1236,(R u34 Z2131 34),Z3335⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,Z1424,Z2311,Z3594⟩,⟨(R u80 Z805 80),Z1751,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u69 Z1052 69),(R u98 Z1942 98),Z2922,Z3940⟩⟩,⟨⟨⟨Z309,Z4079,Z309,Z309⟩,(R (R Z1286 u73 73) u81 81),Z2174,Z3445⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),(R u48 Z2342 48),Z3642⟩,⟨(R u82 Z909 82),(R (R Z1796 u67 67) u97 97),(R Z2673 u56 56),Z3863⟩,⟨(R u18 Z1088 18),Z1997,Z2968,Z3961⟩⟩,⟨⟨⟨Z346,Z4111,Z346,Z346⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨(R Z639 u5 5),(R u62 Z1509 62),(R u63 Z2396 63),Z3716⟩,⟨Z952,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨Z1132,Z2044,Z3091,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1211,Z2093,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z484 u2 2),Z4144,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1399 32),Z2269,Z3560⟩,⟨(R u80 Z713 80),(R u34 Z1714 34),Z2541,Z3774⟩,⟨(R u82 Z1011 82),(R Z1899 u97 97),(R Z2801 u126 126),Z3924⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4048,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1248,(R u34 Z2137 34),Z3357⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1436,(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),Z1764,Z2624,Z3833⟩,⟨(R u69 Z1059 69),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z319,Z4091,Z319,Z319⟩,(R u18 Z1297 18),Z2192,Z3452⟩,⟨(R u80 Z597 80),Z1490,Z2362,Z3665⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1802 34),Z2681,Z3874⟩,⟨(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R u62 Z2977 62),Z3967⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4117,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1344,(R u48 Z2229 48),Z3500⟩,⟨Z648,(R u32 Z1514 32),(R u63 Z2402 63),Z3724⟩,⟨(R (R Z967 u67 67) u81 81),Z1855,Z2745,Z3902⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2059 u112 112),(R (R Z3096 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨Z184,Z4032,Z184,Z184⟩,Z1218,(R (R Z2114 u73 73) u97 97),Z3319⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,Z1404,(R Z2274 u112 112),Z3575⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z1025,(R u34 Z1916 34),(R u128 Z2900 128),Z3930⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4055,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1259,(R u98 Z2152 98),Z3397⟩,⟨Z548,Z1447,(R u48 Z2330 48),Z3618⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨(R u69 Z1069 69),Z1962,Z2948,Z3951⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4099,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u18 Z1305 18),Z2198,Z3462⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),(R (R Z2378 u112 112) u126 126),Z3684⟩,⟨Z926,(R u34 Z1813 34),Z2699,Z3881⟩,⟨(R u82 Z1113 82),(R u48 Z2016 48),Z2995,Z3973⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2236 48),Z3524⟩,⟨(R u69 Z658 69),Z1534,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3738⟩,⟨(R u18 Z972 18),(R Z1875 u5 5),(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R Z1176 u95 95),Z2064,(R u128 Z3115 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4039,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R Z1232 u96 96),(R u34 Z2119 34),Z3325⟩,⟨⟨Z519,(R Z4154 u56 56),Z519,Z519⟩,(R u32 Z1412 32),(R Z2297 u61 61),Z3582⟩,⟨(R u80 Z752 80),(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R Z1044 u5 5),(R u34 Z1924 34),Z2904,Z3935⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,Z1268,(R u98 Z2160 98),Z3427⟩,⟨(R (R Z562 u67 67) u73 73),Z1464,(R u62 Z2335 62),Z3633⟩,⟨(R u18 Z894 18),Z1780,Z2647,Z3858⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z336,Z4107,Z336,Z336⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z630,(R u32 Z1502 32),(R u63 (R u48 Z2388 48) 63),Z3697⟩,⟨Z940,(R u98 Z1828 98),Z2710,Z3885⟩,⟨(R u82 Z1121 82),(R Z2034 u56 56),Z3071,(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,Z2243,Z3540⟩,⟨Z671,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2499,Z3758⟩,⟨(R u18 Z983 18),(R u69 Z1882 69),(R u62 Z2761 62),(R Z3914 u56 56)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2076,(R u62 Z3195 62),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1196 32),Z2088,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3547⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2537 u81 81) u97 97),Z3764⟩,⟨(R u82 Z1000 82),(R u69 Z1893 69),Z2789,Z3920⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4045,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1239,(R u34 Z2132 34),Z3337⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1428,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R u80 Z808 80),Z1752,(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨Z1053,(R u98 Z1943 98),Z2932,Z3941⟩⟩,⟨⟨⟨Z310,Z4081,Z310,Z310⟩,Z1288,Z2179,Z3447⟩,⟨(R Z590 u16 16),Z1478,(R u62 (R u48 Z2343 48) 62),Z3644⟩,⟨(R u82 Z910 82),Z1799,Z2678,Z3866⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),Z2969,Z3963⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4112,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u82 Z1334 82),Z2223,Z3495⟩,⟨(R Z643 u5 5),(R u62 Z1510 62),(R u63 Z2398 63),Z3718⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨Z1135,Z2047,(R (R Z3092 u59 59) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1212,Z2096,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨⟨Z497,(R Z4145 u56 56),Z497,Z497⟩,(R u32 Z1400 32),(R Z2270 u112 112),Z3561⟩,⟨Z722,(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u82 Z1012 82),Z1905,(R Z2804 u126 126),Z3926⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4051,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1251,(R u98 Z2145 98),Z3372⟩,⟨Z536,Z1440,(R Z2327 u125 125),Z3615⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1765,Z2630,Z3835⟩,⟨(R u69 Z1063 69),Z1955,(R (R Z2938 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z320,Z4093,Z320,Z320⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3456⟩,⟨(R u80 Z598 80),(R Z1494 u95 95),Z2364,Z3668⟩,⟨Z917,(R u34 Z1810 34),Z2682,Z3875⟩,⟨(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u62 Z2978 62),Z3969⟩⟩,⟨⟨⟨(R u80 Z388 80),Z4118,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1349,(R u48 Z2230 48),Z3505⟩,⟨(R u69 Z652 69),(R u62 (R u32 Z1515 32) 62),(R u48 Z2446 48),Z3726⟩,⟨(R (R Z969 u67 67) u81 81),Z1860,(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2061 u112 112),(R u128 Z3109 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4034,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1224,(R (R Z2115 u73 73) u97 97),Z3321⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R u32 Z1406 32),(R Z2275 u112 112),Z3577⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z1027,(R u34 Z1917 34),Z2901,Z3932⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,Z1260,(R u98 Z2154 98),Z3412⟩,⟨Z557,Z1452,(R u48 Z2331 48),Z3619⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,(R Z2644 u123 123),Z3847⟩,⟨(R Z1071 u81 81),Z1965,Z2958,Z3953⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4103,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u18 Z1306 18),Z2200,Z3463⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R (R Z2379 u112 112) u126 126),Z3686⟩,⟨Z935,(R u34 Z1814 34),Z2700,Z3882⟩,⟨(R u82 Z1115 82),(R u48 Z2020 48),Z3001,Z3974⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2240 48),Z3525⟩,⟨(R u69 Z659 69),(R (R Z1548 u96 96) u126 126),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3739⟩,⟨(R u18 Z974 18),(R Z1877 u5 5),(R Z2751 u125 125),Z3910⟩,⟨(R (R Z1177 u95 95) u119 119),Z2065,(R u128 Z3116 128),(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4040,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R Z1233 u96 96),(R u34 Z2122 34),Z3327⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,(R u32 Z1413 32),(R Z2299 u61 61),Z3589⟩,⟨(R u80 Z755 80),(R u98 Z1742 98),Z2594,Z3805⟩,⟨(R Z1046 u5 5),(R u98 Z1932 98),(R u128 Z2905 128),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z305,(R Z4061 u56 56),Z305,Z305⟩,Z1274,(R u98 Z2163 98),Z3432⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1469 u31 31) u61 61),(R u62 Z2337 62),Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,Z2655,Z3859⟩,⟨(R u18 Z1082 18),(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4108,(R u69 Z340 69),(R u69 Z340 69)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z631,(R u32 Z1503 32),(R u63 (R u48 Z2390 48) 63),Z3703⟩,⟨Z941,(R u98 Z1829 98),Z2719,Z3886⟩,⟨Z1126,Z2040,Z3085,Z3978⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,Z2247,Z3542⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2511,Z3759⟩,⟨(R u18 Z985 18),Z1886,(R u62 Z2762 62),Z3915⟩,⟨Z1182,Z2077,(R u62 Z3196 62),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
