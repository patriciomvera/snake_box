import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2575694 : Store4 := (node (node (node (node (node (lf 548871) (lf 32438747504683) (lf 118211795902611) (lf 3342661)) (node (lf 3154239495) (lf 97318457376912) (lf 12765570287405265141786) (lf 3473791)) (node (lf 84122774184073) (lf 172627285393450) (lf 15503769766) (lf 12483584058)) (node (lf 6509830175) (lf 8560262142083443769480) (lf 208914994790492) (lf 14630559834))) (node (node (lf 2617434119) (lf 129205167055019) (lf 14564368595) (lf 3342681)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 6510321749) (lf 10200834072)) (node (lf 32437673615371) (lf 21475295264) (lf 129758144315562) (lf 100067235512366)) (node (lf 1466531) (lf 1053962173196812426) (lf 3547567) (lf 128658296356966))) (node (node (lf 900812294652502150) (lf 15906250925) (lf 12617996333166656798742) (lf 3424615)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 778331) (lf 100066027552796)) (node (lf 981886983751221386) (lf 1745101) (lf 202317387923504) (lf 12214599734)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 3309863) (lf 88858040197222780681601030))) (node (node (lf 13624500363) (lf 96768768688270) (lf 12691760790363645214744) (lf 3309941)) (node (lf 30238650327047) (lf 100617260679318) (lf 1876069) (lf 12482723870)) (node (lf 18144022454295) (lf 1035937878814244998) (lf 7852679221) (lf 14631329882)) (node (lf 7046766631) (lf 663569) (lf 3211577) (lf 7046766631)))) (node (node (node (lf 1335431) (lf 58827831894059) (lf 120410953375891) (lf 3244363)) (node (lf 79174434898054) (lf 63225610018867) (lf 120960977617050) (lf 85771570872336)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 13282128667113555558440) (lf 14362632278)) (node (lf 6509830169) (lf 7181393995) (lf 3129438) (lf 133055537627226))) (node (node (lf 13355786375) (lf 8633859947400709554314) (lf 14832836821) (lf 3490139)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 6510321693) (lf 102264782405656)) (node (lf 85232590831888008332066826) (lf 614467) (lf 893035) (lf 117659421818926)) (node (lf 1417385) (lf 6241787981) (lf 3277083) (lf 1417385))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 119311441649815) (lf 3309929)) (node (lf 117108525703317) (lf 16443154581) (lf 778271) (lf 117658213859356)) (node (lf 103914654638235) (lf 1630279) (lf 63228563054643) (lf 128655075131446)) (node (lf 127005338443943) (lf 5033746447) (lf 3326251) (lf 127005338443943))) (node (node (lf 112709673787531) (lf 3288719405) (lf 14564384969) (lf 3187075)) (node (lf 84023517546404981246148614) (lf 3825655833) (lf 958565) (lf 14630469662)) (node (lf 10551960966121102983190) (lf 7047028807) (lf 1103514964915290292) (lf 1597541)) (node (lf 11879653543) (lf 14027423944) (lf 3350935) (lf 11879653543)))) (node (node (node (lf 1597579) (lf 90068884532266470469812234) (lf 8929188018558074372242) (lf 3457359)) (node (lf 88520417992841) (lf 63225610002451) (lf 1810525) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 1049465172316979368) (lf 1335392)) (node (lf 10805805200) (lf 99740291233316286277107722) (lf 3227907) (lf 15704342624))) (node (node (lf 11208417415) (lf 7315234859) (lf 16443416725) (lf 3375457)) (node (lf 10403094675) (lf 3825639475) (lf 121510666338508) (lf 10201333784)) (node (lf 102814874558603) (lf 1663171) (lf 130307833233612) (lf 15369355310)) (node (lf 1876141) (lf 14832738507) (lf 3473695) (lf 1876141))) (node (node (lf 10403029131) (lf 1360113478899417102) (lf 118761685827734) (lf 3285391)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 12986944728738600517712) (lf 15369207836)) (node (lf 121508719730837) (lf 5839052807) (lf 1666395090623021106) (lf 12483035194)) (node (lf 100617059360903) (lf 1504253957554880526) (lf 3457327) (lf 100617059360903))) (node (node (lf 1171471) (lf 3288719377) (lf 14564270233) (lf 3416479)) (node (lf 118207768879239) (lf 101717107974297) (lf 1892455) (lf 15435874334)) (node (lf 1318945) (lf 14027399367) (lf 16443580633) (lf 16241279043)) (node (lf 12416589993) (lf 50033618231379) (lf 3506497) (lf 12416589993)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 6241853525) (lf 3342675)) (node (lf 7674566190327676371080) (lf 100617462112403) (lf 53332555816989) (lf 9664462864)) (node (lf 50029859676187) (lf 103916332548268) (lf 1630362445917274154) (lf 15436374118)) (node (lf 417827) (lf 129207314768011) (lf 3350935) (lf 15704342629))) (node (node (lf 92919001391241) (lf 12684992683) (lf 48934106587159) (lf 3539297)) (node (lf 14161207443) (lf 12416622771) (lf 6510338139) (lf 10469228572)) (node (lf 120409073868939) (lf 1745091) (lf 7315529777) (lf 102266795671606)) (node (lf 30239724216359) (lf 15906513101) (lf 3227941) (lf 30239724216359))) (node (node (lf 11476787339) (lf 96218744414351) (lf 53332287348809) (lf 3482023)) (node (lf 47832447000599) (lf 100617327796375) (lf 63229100089443) (lf 286750)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 134156727763122) (lf 128655343566906)) (node (lf 6715398561535624495238) (lf 6510223433) (lf 3359031) (lf 6715398561535624495238))) (node (node (lf 25840603750411) (lf 97318524526737) (lf 50033349713947) (lf 3359103)) (node (lf 819738705199775878) (lf 12416639129) (lf 128108608413863) (lf 11678277678)) (node (lf 2214846489) (lf 14564335817) (lf 1908921) (lf 14362124374)) (node (lf 15637881001) (lf 63227757748243) (lf 3195205) (lf 15637881001))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827026571307) (lf 133605361361107) (lf 3342663)) (node (lf 3154370575) (lf 97318323159184) (lf 121510733439179) (lf 3506559)) (node (lf 119307280507029) (lf 172627285393434) (lf 1908841) (lf 1597475)) (node (lf 2214830097) (lf 1663051) (lf 25502318700) (lf 15369715802))) (node (node (lf 4764917767) (lf 129204361715851) (lf 14832804051) (lf 3359067)) (node (lf 1204243) (lf 133603213631667) (lf 53332555767837) (lf 10939990040)) (node (lf 50029859659787) (lf 21475229728) (lf 129758144315562) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3383707) (lf 133056342933606))) (node (node (lf 1138699) (lf 12684992653) (lf 12617996332616565440534) (lf 3457383)) (node (lf 86321931657363) (lf 12416622741) (lf 6376087583) (lf 102265050841116)) (node (lf 1286173) (lf 1876173) (lf 202317119488048) (lf 12214640694)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 3162411) (lf 88859811120682653817520134))) (node (node (lf 7453250302387237781643) (lf 96768768655502) (lf 12691792317210304249880) (lf 3342709)) (node (lf 47830836371463) (lf 1515577) (lf 827491) (lf 548894)) (node (lf 18144022454287) (lf 1646665) (lf 13724904574675183108148) (lf 786499)) (node (lf 3825606697) (lf 6510223437) (lf 3359035) (lf 3825606697)))) (node (node (node (lf 1597575) (lf 58827026554891) (lf 133605092909203) (lf 3342667)) (node (lf 95667176464522) (lf 63225878454323) (lf 120960977551514) (lf 9663922192)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 15638257865) (lf 14630469667)) (node (lf 6509830161) (lf 6107521035) (lf 3162371) (lf 827488))) (node (node (lf 10134610055) (lf 8633913990596238000266) (lf 16443449557) (lf 3244381)) (node (lf 3422773267) (lf 8929043885775664726162) (lf 105180088500219139439820828) (lf 13087473688)) (node (lf 85232590957988797898440714) (lf 680003) (lf 7315742765) (lf 119858445107246)) (node (lf 1482921) (lf 5436448781) (lf 3490077) (lf 1482921))) (node (node (lf 2885902347) (lf 1433647) (lf 118211661586583) (lf 3342697)) (node (lf 954862087250813074) (lf 1499191) (lf 53332555800657) (lf 119857237147676)) (node (lf 103914386186381) (lf 5839069255) (lf 1666395641519816786) (lf 13087752250)) (node (lf 100616656707719) (lf 1504253957957566534) (lf 3359023) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 3288719401) (lf 119311441666201) (lf 3219847)) (node (lf 100615582834835) (lf 3825639449) (lf 1908965) (lf 786462)) (node (lf 10551960966121102983182) (lf 5973352521) (lf 2007273) (lf 1876163)) (node (lf 12416524455) (lf 14027423888) (lf 3375425) (lf 12416524455)))) (node (node (node (lf 1335443) (lf 102816082665643) (lf 8929206032956583854226) (lf 3490127)) (node (lf 97317584773263) (lf 63225878437907) (lf 53332555817045) (lf 13087408144)) (node (lf 1269787) (lf 102816283967642) (lf 1925227) (lf 1876003)) (node (lf 1335331) (lf 129207314784459) (lf 3260675) (lf 16241279072))) (node (node (lf 13355901063) (lf 3288702989) (lf 9003002018649834406036) (lf 3408225)) (node (lf 12013707411) (lf 7852171315) (lf 121510666338460) (lf 10201374744)) (node (lf 120407060603019) (lf 1728707) (lf 130307833233580) (lf 126455514972206)) (node (lf 1876149) (lf 15906480331) (lf 3490079) (lf 1876149))) (node (node (lf 11476770955) (lf 1360113478899384334) (lf 118211594469526) (lf 3375473)) (node (lf 17044108140551) (lf 1396146674501730326) (lf 12986944728738600517664) (lf 126454307012636)) (node (lf 121508719730829) (lf 6912794631) (lf 134706483585203) (lf 12483076154)) (node (lf 127005875364007) (lf 1712209) (lf 3506479) (lf 127005875364007))) (node (node (lf 1140973575) (lf 401453) (lf 1794139) (lf 3473789)) (node (lf 118209782161559) (lf 12416639157) (lf 1612345848116297798) (lf 15704342558)) (node (lf 18144022470673) (lf 14564270279) (lf 16443580601) (lf 16241942642)) (node (lf 11879653513) (lf 63227757764691) (lf 3522881) (lf 11879653513)))) (node (node (node (lf 1543626759) (lf 129205167038635) (lf 7852466261) (lf 3424599)) (node (lf 7674638247921714299016) (lf 133602945179827) (lf 6241869909) (lf 128652524994576)) (node (lf 50031738724379) (lf 103915929829532) (lf 1630361895557480490) (lf 15704342563)) (node (lf 811043) (lf 1053962173263995074) (lf 3449251) (lf 15705350250))) (node (node (lf 110511187435657) (lf 15906218155) (lf 48934106488855) (lf 3162467)) (node (lf 12013756563) (lf 12685058227) (lf 6510338135) (lf 10469269532)) (node (lf 837755303000948874) (lf 1679561) (lf 7047094321) (lf 13087719478)) (node (lf 30239724199943) (lf 14027432077) (lf 3309861) (lf 30239724199943))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 53332287348761) (lf 3506545)) (node (lf 30238650327059) (lf 101167352135846) (lf 106993846205060452603936802) (lf 1335326)) (node (lf 8117414157133615939724) (lf 127007083520135) (lf 16309174450) (lf 133053390143546)) (node (lf 8486285992611741450374) (lf 663625) (lf 3424567) (lf 8486285992611741450374))) (node (node (lf 2080497675) (lf 97318524493969) (lf 12765570287955625001034) (lf 3383707)) (node (lf 963853893275631750) (lf 12416622745) (lf 15571148998) (lf 12214255651)) (node (lf 53328528793625) (lf 15638077641) (lf 1777849) (lf 15369683030)) (node (lf 15637749897) (lf 102158438020455122562727954) (lf 3227973) (lf 15637749897))))) (node (node (node (node (lf 1138823) (lf 58827831877675) (lf 120410819158163) (lf 3162443)) (node (lf 96216999387275) (lf 1466419) (lf 120410684874907) (lf 3539327)) (node (lf 101715094462601) (lf 172627285327898) (lf 7047274569) (lf 1597603)) (node (lf 6509830173) (lf 6107537483) (lf 25502318684) (lf 126458467762266))) (node (node (lf 9597689991) (lf 129205167022219) (lf 16443416787) (lf 3391835)) (node (lf 1812127763) (lf 133602945163411) (lf 6510321741) (lf 95667712540696)) (node (lf 50031738740763) (lf 175925618933792) (lf 15772237994) (lf 11677491246)) (node (lf 1417379) (lf 5436448843) (lf 3211543) (lf 133056611369066))) (node (node (lf 1812062219) (lf 15906349229) (lf 119311441748167) (lf 3178857)) (node (lf 117108257235091) (lf 12685058197) (lf 778327) (lf 10469531676)) (node (lf 10478164982626875818004) (lf 1876181) (lf 1990771) (lf 15369420854)) (node (lf 100617059377319) (lf 5436432399) (lf 3244331) (lf 100617059377319))) (node (node (lf 86321394720907) (lf 96218677297294) (lf 14564384981) (lf 3252619)) (node (lf 47832447049751) (lf 3825655861) (lf 860261) (lf 1597470)) (node (lf 18144022421519) (lf 5436416071) (lf 16443662549) (lf 1597536)) (node (lf 7046832169) (lf 6510223433) (lf 3391803) (lf 7046832169)))) (node (node (node (lf 1204363) (lf 90067113590792198824411146) (lf 133605361344659) (lf 3359055)) (node (lf 95667176464518) (lf 32439284424723) (lf 990912328639266970) (lf 95667175669776)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 15638257833) (lf 14631067738)) (node (lf 88521223381137) (lf 7181262859) (lf 3187075) (lf 1876064))) (node (node (lf 11208351879) (lf 8633913991695749628042) (lf 16443482325) (lf 3342685)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 121510733455517) (lf 117657945423896)) (node (lf 102814874558611) (lf 811075) (lf 893005) (lf 11677728814)) (node (lf 1876137) (lf 7315628109) (lf 3359007) (lf 1876137))) (node (node (lf 5033385995) (lf 26941189349415) (lf 118761685926086) (lf 3391851)) (node (lf 954862087519248530) (lf 31339772796951) (lf 53332555800609) (lf 10469769244)) (node (lf 121508719730843) (lf 6912811079) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 127005875314855) (lf 1504253957957566478) (lf 3408175) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 3288719377) (lf 14564384921) (lf 3375485)) (node (lf 118207768879251) (lf 3825541145) (lf 1941733) (lf 827422)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 2007257) (lf 15436636262)) (node (lf 11342766217) (lf 14027391120) (lf 3408193) (lf 11342766217)))) (node (node (node (lf 1597587) (lf 96218878664843) (lf 5973385299) (lf 3539279)) (node (lf 114910844559497) (lf 92487031301390908245950482) (lf 53332555817037) (lf 117657408552976)) (node (lf 17044376608779) (lf 103916399665309) (lf 1630362445917470794) (lf 1335397)) (node (lf 319523) (lf 120410282221707) (lf 3293443) (lf 15435874405))) (node (node (lf 13356032135) (lf 7315267629) (lf 1761367) (lf 3490145)) (node (lf 10403111059) (lf 3825639445) (lf 121510666272924) (lf 15369175064)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 130307430383788) (lf 128654538260526)) (node (lf 1026919682631073954) (lf 13758980237) (lf 3522847) (lf 1026919682631073954))) (node (node (lf 13624254603) (lf 1360112928808026126) (lf 1777753) (lf 3408241)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 12986944728738600452128) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 16376553682) (lf 15369453626)) (node (lf 127005338427527) (lf 6510223437) (lf 3522863) (lf 127005338427527))) (node (node (lf 2080514063) (lf 401449) (lf 51133398278171) (lf 3506557)) (node (lf 118209782145171) (lf 101717107875993) (lf 1612345848116068390) (lf 16241279006)) (node (lf 2214846493) (lf 15638012103) (lf 16443449529) (lf 119861129461846)) (node (lf 15637815465) (lf 63228026216531) (lf 3547567) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 129204227498123) (lf 5973385237) (lf 3490135)) (node (lf 7674638256168252850316) (lf 102816485367955) (lf 6241869901) (lf 85772107743256)) (node (lf 32437673615379) (lf 3825606689) (lf 15839617226) (lf 15704809578)) (node (lf 1368227) (lf 981896882577490058) (lf 3482023) (lf 16241279077))) (node (node (lf 900803498022609030) (lf 12685025453) (lf 12617996333166656897094) (lf 3309923)) (node (lf 14161240211) (lf 12148170901) (lf 794719) (lf 10940022812)) (node (lf 981886983818403986) (lf 1745097) (lf 202317388120144) (lf 117659958689846)) (node (lf 56628540203047) (lf 15906611405) (lf 3326245) (lf 56628540203047))) (node (node (lf 11476885643) (lf 96768768688294) (lf 53332287332377) (lf 3539313)) (node (lf 47830836371475) (lf 101167352135830) (lf 106994141352965631956762658) (lf 11677319198)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 2007157) (lf 14362001475)) (node (lf 8486322021408760414342) (lf 794705) (lf 3506487) (lf 8486322021408760414342))) (node (node (lf 25840603750407) (lf 97318457409704) (lf 12765570287955625000986) (lf 3408255)) (node (lf 963870385950048390) (lf 12416524441) (lf 15571148966) (lf 12215148598)) (node (lf 2214846481) (lf 14027399305) (lf 134155989614776) (lf 128657222615126)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 3260741) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204359) (lf 32438747488267) (lf 133605361377491) (lf 3195211)) (node (lf 96216999387271) (lf 32439284441139) (lf 120960977617098) (lf 83572547584016)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 7047274537) (lf 14362001443)) (node (lf 2214797329) (lf 7181279307) (lf 25502253148) (lf 128657491050586))) (node (node (lf 11208302727) (lf 6862972516324592599178) (lf 14295916693) (lf 3473755)) (node (lf 3422740499) (lf 133603213598867) (lf 53332555702301) (lf 100065759117336)) (node (lf 85231410240267290920763402) (lf 581699) (lf 1941613) (lf 13087653934)) (node (lf 1482915) (lf 6241755211) (lf 3244315) (lf 1482915))) (node (node (lf 2885804043) (lf 15906218125) (lf 119311441748119) (lf 3211625)) (node (lf 99516339658901) (lf 16443220149) (lf 6376054815) (lf 13087506460)) (node (lf 10478164982626875817996) (lf 1026937276964864194) (lf 64329148555315) (lf 126456051843126)) (node (lf 96218610196615) (lf 5436399631) (lf 3309867) (lf 96218610196615))) (node (node (lf 95117487743115) (lf 1450033) (lf 119311441764505) (lf 3449251)) (node (lf 47832446984199) (lf 3825655849) (lf 893029) (lf 14362001438)) (node (lf 17044242358287) (lf 5973286983) (lf 16443662517) (lf 1876035)) (node (lf 7046897705) (lf 6510223377) (lf 3522875) (lf 7046897705)))) (node (node (node (lf 1335435) (lf 90068884478223274941366282) (lf 8043744303020015894674) (lf 3440975)) (node (lf 95667109314694) (lf 63225878470707) (lf 120410617757850) (lf 100065222246416)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 15638012073) (lf 786467)) (node (lf 10805805208) (lf 58829979607051) (lf 3195139) (lf 15435874400))) (node (node (lf 13355835527) (lf 3288703019) (lf 14832803989) (lf 3318163)) (node (lf 10134659219) (lf 1482805) (lf 121510733389981) (lf 119856968712216)) (node (lf 120407060603027) (lf 1630403) (lf 130307900154029) (lf 11677769774)) (node (lf 1482925) (lf 14027432139) (lf 3408159) (lf 1482925))) (node (node (lf 9597722763) (lf 1360113478899417126) (lf 118761685926038) (lf 3457387)) (node (lf 1237015) (lf 1396146674501828646) (lf 53332555735073) (lf 10469810204)) (node (lf 121508719763613) (lf 6912925767) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 127004935774343) (lf 1504253957957533710) (lf 3440943) (lf 127004935774343))) (node (node (lf 918828892453707914) (lf 401455) (lf 14564368537) (lf 3391869)) (node (lf 100615582834823) (lf 11511025036863824265240) (lf 2007269) (lf 1875998)) (node (lf 10551960965571011592206) (lf 7047159881) (lf 2007225) (lf 15705071722)) (node (lf 15637749927) (lf 1728595) (lf 3473729) (lf 15637749927)))) (node (node (node (lf 873787397950750854) (lf 129204361732267) (lf 6241820755) (lf 3277139)) (node (lf 6493974569610265067656) (lf 102816619602099) (lf 6510321755) (lf 119856431841296)) (node (lf 32437673631771) (lf 103916399599773) (lf 1630362445917470762) (lf 15435874339)) (node (lf 352291) (lf 129206375243915) (lf 3326211) (lf 15436914790))) (node (node (lf 84122371432583) (lf 11879686315) (lf 48934106587207) (lf 3514795)) (node (lf 12013723795) (lf 7852204085) (lf 121510263619740) (lf 128653061865496)) (node (lf 120409073868947) (lf 1679555) (lf 7315726385) (lf 133052584837166)) (node (lf 1368103) (lf 14832771277) (lf 3178789) (lf 1368103))) (node (node (lf 10403045515) (lf 97318524510375) (lf 53332287348821) (lf 3457393)) (node (lf 47830836387863) (lf 101717107957911) (lf 12986944728738332016672) (lf 133051376877596)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 16376553650) (lf 126456320278586)) (node (lf 127005875298439) (lf 663629) (lf 3162419) (lf 127005875298439))) (node (node (lf 3154255887) (lf 401425) (lf 51133398212635) (lf 3539325)) (node (lf 118209782145159) (lf 12416639145) (lf 1612345298024710182) (lf 11677319203)) (node (lf 53328528793629) (lf 13490512009) (lf 1908953) (lf 14362083414)) (node (lf 12416524425) (lf 50033618214931) (lf 3178821) (lf 12416524425)))) (node (node (node (lf 4764852231) (lf 102816082649227) (lf 7852499029) (lf 3211609)) (node (lf 7674638256168252850312) (lf 133603213615283) (lf 6241869853) (lf 10200793112)) (node (lf 50029859659795) (lf 21475295280) (lf 15839617194) (lf 16241279011)) (node (lf 1400995) (lf 1053954476615417994) (lf 3514795) (lf 16242221170))) (node (node (lf 900812294115631238) (lf 11879686285) (lf 12617996333166656897046) (lf 3342691)) (node (lf 14161436819) (lf 16443154611) (lf 6510338079) (lf 95667980976156)) (node (lf 981886983818403978) (lf 1876169) (lf 202317388120112) (lf 119858981978166)) (node (lf 56628540137479) (lf 14832738445) (lf 3162407) (lf 56628540137479))) (node (node (lf 13624369291) (lf 792729753094504590) (lf 53332287234073) (lf 3424627)) (node (lf 47832446984211) (lf 101167352037526) (lf 106994141370980030466244642) (lf 12214255646)) (node (lf 8117414157133615890572) (lf 963880284776317062) (lf 7852679253) (lf 14362894422)) (node (lf 3825541159) (lf 6510223377) (lf 3522871) (lf 3825541159))) (node (node (lf 2080497671) (lf 97318457409680) (lf 12765570287955624935450) (lf 3441023)) (node (lf 1253401) (lf 1531963) (lf 127558852591782) (lf 12482723875)) (node (lf 53328528793617) (lf 15638143177) (lf 7852630109) (lf 14630518874)) (node (lf 1400875) (lf 133605092925651) (lf 3293509) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a323d3c4070899 0xf2a3d4c27704de 0xd1a3d5c3dd097a 0x19ec2d647ad86f2) (w 0x5a43d7c5eb0b5b 0x1ece33d85ea8f63 0x17ca3dac12502d1 0x167c2f845f38b42)) (q (w 0x1d423dbc5b3064a 0x11ac1a347b9824a 0x1ef633d85ca8f77 0x1efe0c084bf09ad) (w 0x16223e0c5ad0c61 0x18c23e1c5a30cf2 0x19ec33c47c58cf6 0x16243e4c6310f8f))) (q (q (w 0x178a3e6c4d70f97 0x167432145e38cf6 0x172a3e7c4f70c87 0x19ec32945cb8f66) (w 0x1f4e1e183468fa3 0x1f5607582a505b9 0x9923ebc5a10b69 0x1ef432947d98442)) (q (w 0x1f76151830c8fb7 0x1a123efc6830b11 0x16d62da85890b42 0x1f862e886590b61) (w 0x1f8e36e82210dc1 0x11423f2c0cf05b9 0x4940b547e781e2 0x1a623f5c1810fd3)))) (q (q (q (w 0x13fa3f6c18102fa 0xa9c00b47ef83aa 0x19a42eb47f18342 0xa560d182950b6e) (w 0xc042ebc5e30bd5 0x18ac33285fa8fe7 0x13f2315c4ab066a 0x1c2400b47f583a6)) (q (w 0x18dc31a47f78ebe 0x13543fdc5f10ff3 0x1ffe32c86108ffb 0x174c309c6370c25) (w 0x166e2cd85da8ba7 0x17b22edc7c109a9 0x5a400c66f0ce2 0x188a401c12f0266))) (q (q (w 0x19c42f246238cf6 0x1c04401874e900b 0x1c3400b48038e96 0x4b4098870d8ec2) (w 0x5a401c803026a 0x5a388c7110eca 0x1802380c74b0e02 0x1d2e2de83350b32)) (q (w 0x1eea403c67f0b11 0x16742e847bb88ce 0x202e2f782531013 0x4f609f800d0279) (w 0x4fe26484c50dcd 0x20361988333090d 0x17662f5867b0bb1 0x1772407c2850605))))) (q (q (q (q (w 0x199c30d45dd8b3e 0x16cc2ee82d49023 0x1cec37e80168bbb 0x174432c86808dfb) (w 0x204e12985d18b12 0x9822eac5a10ba9 0x74c1704215842a 0x205e338866e902b)) (q (w 0x6d22cfc59f0b65 0xcd22d9c77b0e12 0x16642de47098bee 0xad430085998346) (w 0x13bc2ab42b5866a 0x1dee3fd83228b7b 0xb823fdc409089d 0x114a40cc19d0342))) (q (q (w 0xc8a40dc32f0666 0x12ec26a480b9016 0x207e33d860c903b 0x19c431248218c62) (w 0x208e3ff85b08c4b 0xb1421781510199 0x10be26486dc858b 0x1e8e3d183f50f09)) (q (w 0x162419187b30cf1 0x209619785008f67 0x5a3dbc7b702d9 0x5a413c6f90e4e) (w 0x1e4240cc81b1032 0x4643bf482989b2 0x13bc2aa482b8d9a 0x94c3f0816c905b)))) (q (q (q (w 0x119c200844e905f 0x76e0ce81da88cf 0x5b2418c6370d05 0xa8416e48338b6a) (w 0x167432b483581d6 0x1dfa41cc543106f 0x14d241dc6cd093e 0x1baa41ec4ed0772)) (q (w 0x199c32f483f8992 0x14c02c80968cbf 0x210e40083209083 0xc3a0fcc1f90701) (w 0xc0a422c2b90582 0x162a2ebc3210bae 0xc2db88478cd2 0x80c10588498346))) (q (q (w 0x20fe25e883e9097 0x213612885cb0645 0x162e2c6858b0005 0x12da2c6c8170ca9) (w 0x16842f346558846 0x179e0de84f68b43 0x1492427c5e30cd9 0x1492428c05d00be)) (q (w 0x1832429c05900b6 0x16742f7460d8fa2 0x1764168459d8cae 0x140c1c045d98642) (w 0x215609b84888fa3 0x982327c6590c9d 0x146242bc239047a 0x19c432648598412)))))) (q (q (q (q (q (w 0x216e2d083008c9b 0x123a3edc7db04a1 0x181242ec3310666 0x14a42c346058cd2) (w 0x2186203848e90bf 0x1902431c5290a81 0xd422948658cce 0x10a41a348678062)) (q (w 0x21ae1d8848890d3 0x9fa436c1af0505 0x146213fc2810352 0x1f6c2a042818c9e) (w 0x1aac35180168fb7 0x168c33685868d47 0xc42385f68b47 0xa3442445f7866a))) (q (q (w 0xa8c1704847850e 0x21c617182da90df 0x68a439c2a30625 0xdcc1af474b8e96) (w 0x21de3bd84d290eb 0x12ce25983410969 0x113a25ac6370cb5 0x1eec3f3465b880e)) (q (w 0x21e621685548fcf 0x26a43dc4030912 0x123a43ec3b7077e 0xa8c2ad486b90d6) (w 0x220614c82dc90ff 0x19f2441c7cb09a5 0x162423d88858c4a 0x222625c8497110f)))) (q (q (q (w 0x222e1c2838b0bed 0x1224243805f073d 0x112c2248432911b 0x112e29485148867) (w 0x223e1fb83f10bed 0x13dc27985070381 0xe2408c847e8383 0x5ac3e084d69123)) (q (w 0xe72449c07507be 0x2256198834707fa 0x28404e80250081 0x12d625a8634804b) (w 0x160c44bc2b70641 0x14141f2853c9133 0x22761ee85409137 0x10bc44fc3dd09a9))) (q (q (w 0x20841e548a18c62 0xf7429e48a389ae 0x229e0328062914b 0x76a454c4971105) (w 0x5ec35248ab83d2 0x1624418861c915b 0x1ed2457c4411063 0x19f42c448b18b6a)) (q (w 0x22d625488829167 0x22de0e582f505bd 0x162433786710cf9 0xcd233ec5810cdf) (w 0x19b42c146018c02 0x22ee01a84fc9173 0x161a45ec5650aa9 0x1f1c45048bf9002))))) (q (q (q (q (w 0x1b740c084970b12 0x16242d186788f8f 0x130429384970b47 0x19e43e284d09143) (w 0xf742608589092e 0x187631b861c8f8b 0x1fc2457c0e5115d 0x1a042c448c1844a)) (q (w 0x1a12462c6591187 0xc1e2c483070b42 0x161a463c3610899 0x19c445948c9909e) (w 0x232e33785828ce3 0x177a466c5f30641 0xb4434285df8bea 0xcc22745f58b12))) (q (q (w 0x19d42c348cf889a 0x231a33ac6350c6e 0x228439648c7919e 0x2284243872a9143) (w 0x22f41a383bd0766 0x168a450c7310e4e 0x232418048d18a4e 0x13540c086dc9193)) (q (w 0x195e462865691a7 0x12e43e348c58a7a 0x235e1a7843c91ab 0x234246ac8d50e59) (w 0x89c09a86bf0952 0x12ec37c852500ba 0xecc29783bd0916 0x1cc43938403068e)))) (q (q (q (w 0x235439584070e52 0x5a2450c72d1142 0x2e416e48d181ca 0x14340e684fc91ab) (w 0x159c14d855691b3 0x17ee2fd833491b7 0x13ec27e803506bd 0x179633885e491bb)) (q (w 0x22b436e4671860a 0x1be400b80ed115b 0x1f2c26848df8e4e 0x231c22a87c491c3) (w 0x10bc2c447c58e4e 0x134431a86370d06 0x10bc46383dd08aa 0x1cac1c984870922))) (q (q (w 0x1cc439383470f8a 0x15d416e46358e5a 0x222c06f84428aeb 0x137c27b81bf111e) (w 0xcd42ff862f0c7a 0x1eac22c84570716 0x186c320861109a2 0x19ec33386590c62)) (q (w 0x12ec33c867f0d02 0x1c942c483dd069e 0xe8c289872f0dee 0x1ccc3988727068e) (w 0x125c39484bb0e42 0x20740bb86dc8717 0x162433c867b0c62 0x124425786bf07ba))))))) (q (q (q (q (q (q (w 0xe2c3958393090e 0x1cc439383470976 0x18d42a2872d0e52 0x70400e84f68717) (w 0x18bc31e85c109be 0x116422b83350bfe 0x190430884d1079e 0x19ec33386590c62)) (q (w 0x1c9433c867f0d02 0xd3c25d872f0dee 0x7bc288401d87ba 0x151400e85888383) (w 0xb2c39983a30a26 0x170624b87290976 0x7439484bb0b11 0x1cac1c984870922))) (q (q (w 0xe8c28985450b82 0x1ca43988727068e 0xe2c16587330c6a 0x17fc19a401d8e5a) (w 0x17061c984868717 0x18a22ffc4c30b11 0x4e424746118c6e 0xc2c18387228c37)) (q (w 0x18a607282d0860f 0x147c28e80610739 0xd0445087270c6b 0xc0a31ec01d08e6) (w 0x7fc18346418bca 0x44c2ad851f050a 0x22842aa842d0912 0x10bc31e872b003a)))) (q (q (q (w 0x17fc3e484d4803b 0x221423e4307892e 0xd3c1e545ff8b12 0x19661a787aa8c7b) (w 0x219c22780b7002d 0x15b42b584fd11ba 0x1be42ad85550e4e 0x7428f851d00c2)) (q (w 0x1d40b5401d9142 0xab60d082ac8ad7 0x103a0ecc19d03b1 0x13bc2b4440f8666) (w 0xd7e197835e8ad3 0x104a155c1a10555 0x67c11344138666 0x8ae0cf822a844f))) (q (q (w 0xe72114c19f0451 0xccc208439d8662 0x7760ce81dc8823 0xaa21b0c32f06c1) (w 0x67c11642a98342 0xe7e198839e845b 0xe821cdc3310735 0x13ac28843a18662)) (q (w 0x14d627685348a23 0x14ca298c4ed0a61 0xcbc43a453389da 0x83e0cb820e8ccf) (w 0xe421aac32706a9 0x65c10843918652 0x142627285088423 0xfea2b1c4e90ac5))))) (q (q (q (q (w 0x65c10643fb8656 0x70e0ca81c2841b 0x136a26ec19b09b9 0x66c26f44db8336) (w 0x119e076846689bf 0x22da33cc4c30f69 0x12fc3f5467b81de 0xa560cc82948cff)) (q (w 0x222a340c1971095 0x12f445146838652 0x1c8e26488928df3 0x223a3dac4b91151) (w 0x12fc18347c58656 0x16562ca8002860f 0xa2cbc5970005 0x1644001458f8b1e))) (q (q (w 0xe2c980028b23 0x68a2c9c5b70345 0x16ec0d145b78b72 0x16e62fc83348347) (w 0x162219ac5fd0669 0x18dc2d545898d0a 0x16ee334863a8b57 0x170a2dfc6690b7d)) (q (w 0x19ac30345c38cd2 0x163e335858e8bf3 0x16422dcc66b0b71 0x19942db45918cca) (w 0x17ee33285fa8b6f 0xcd2001c6510005 0x18bc2ca43358ca2 0xe2e317838a8b2b)))) (q (q (q (w 0x165a2e4c5e90b91 0x67400b45978bd2 0x69e0d38016833b 0x5a0c9c193002d) (w 0x68400b419f833e 0x6960d280168343 0x5a2f4c715002d 0x1c6400b45fd8db6)) (q (w 0x18be35e80168c0f 0x6d200bc71d002d 0x3c0da40098012 0x4e00981b4801f) (w 0x13720dac7050369 0xcb426d44dd865a 0xcb619684de89b7 0x136a26ec4e309b9))) (q (q (w 0x138c19644db89c6 0x64e3818192865b 0x6d226fc7690bd1 0x1b942fe41b58ed6) (w 0x17f63b686068bd3 0x5a303c6c70c5d 0x131c46840178ede 0x5fe0bf87228c5f)) (q (w 0xf4231bc4c7115d 0x1ffc240844302ce 0x201c46186251022 0x75c154463b9166) (w 0x18f61c4863c8ca3 0x76a08dc11b0605 0x240d04027804e 0xe2444341db801e)))))) (q (q (q (q (q (w 0xc3c11c82288ccb 0x3405e86698626 0x1a163e185ea8cd7 0x1af63e1866d0b09) (w 0x150236dc5f30645 0x16742a046578cae 0x1c5621188788e0b 0x1c662ab84250ab5)) (q (w 0xf4438ec82302d5 0x112c32788c28e47 0x3742cb476b8e6a 0x17da3e4c16d01c6) (w 0xc8a3f5c3510696 0xfbc2aa481d8b3a 0x219e45f83229097 0xb7a43ac0b9081d))) (q (q (w 0x1c14191487983ae 0x1a1634283248e0b 0x1562442c5970c31 0x6dc27f488787de) (w 0x223e2da81689117 0xf32449c3e10a81 0x1c7603a83e10e3a 0x168a3a5c2050e95)) (q (w 0x14a432b45a38a52 0x228e3ff83d08caf 0x1494454c23b0a69 0x22de0678450915f) (w 0x67245fc0d9087d 0xa143f248d1805a 0xd441a586828fcb 0x19261c586488d07)))) (q (q (q (w 0x113c46780b5104d 0x2d402f882691c7 0x113c46784870912 0x14f2473c3fd11cb) (w 0x168408d48e98a52 0xfbc1c184868237 0x204430984430796 0x113a475c8070fbe)) (q (w 0xbc22948ed87de 0x23861ee88e091df 0x1602478c1890641 0xf7446948f38a52) (w 0xd241f7844c91a7 0x104a47ac7ab08f6 0x23de228844d0172 0x114247cc35709f5))) (q (q (w 0xe9c1e548fb81e6 0x6c2cb48fd8752 0x23fe1e783cb0092 0x10f422080a907f5) (w 0xfec47f86189203 0x240e21e84410152 0x122a482c3d90696 0xcd2483c1330732)) (q (w 0xfbc30b801d06c6 0x1c94397843d1202 0x100c00e43358e6e 0x185e3988727068e) (w 0xe641c987bb11c5 0x1cc439384870912 0x242607884529203 0xf3c1e580490721))))) (q (q (q (q (w 0x242e1da80988093 0xa4352818d0f76 0x33c2cb845301a2 0x5ac0b4807100f6) (w 0xf4c1ec84cf0c02 0x1c9439787310e4e 0x1afc25084a50dee 0x1a92486c0190952)) (q (w 0xf2c0bd83491212 0x5fc346890d09ae 0x4bc36e882711c6 0x12241c1811300be) (w 0x1afc2488407090e 0x3c4456417f8952 0x1024413468d91be 0x1cc439389010fce))) (q (q (w 0x145235fc3990726 0x23921d6c3ad074e 0x166432548ad880e 0x185e1c986168c97) (w 0x14d246fc13310c1 0x1494450823b0676 0xdd427e48a18a3a 0xec431a48e38a02)) (q (w 0xd7422846358a3a 0xc4415d82aa91cb 0x176c0b449018626 0x242609883108bb7) (w 0x17ac192490d844a 0x2d405d82dc921f 0x1564089880e9223 0x3420749138912)))) (q (q (q (w 0x2fc3354915873a 0x245e27d87328cd7 0x149428e821b0a69 0x23b606788ec9233) (w 0xb6a48dc39f0915 0x12b41a3491d8546 0xef4454491f895e 0x83a454c51d0a4a)) (q (w 0x13522dbc5b70b8a 0x181438445c58f96 0xd3c1d387cb8092 0x10641ee865908b2) (w 0x192632485089243 0x7941b784a1094a 0x14f42a084d509ae 0x230c3ef88370ff2))) (q (q (w 0x249630685409247 0x19d6254867509a9 0x13f427d803503b1 0xb7c15c82ac924f) (w 0x374221492985c2 0x11941a3492b87f2 0x248426a492d88d2 0x23ac1e7816509ae)) (q (w 0x230c3ff8513069e 0x5961ee87df0ff2 0x1c242a782910b15 0x3dc22e857f0e42) (w 0x1a3441384d709aa 0x114435283ef0812 0xd3403d86bf089a 0x135a2a7c34906a6)))))))) (q (q (q (q (q (q (q (w 0x11b422a86a502f6 0x12421b854a82f7 0x1c242dd860509b6 0x135422b84590afe) (w 0x1ffc3fc852d0f7e 0x230c3ef89230cbe 0x10de0c083dd100e 0xd1c1a4850b09f5)) (q (w 0x14741c183930f56 0x230c49187ff0a4e 0x23e226dc3dd09e2 0x239c26d457f8a16) (w 0x1c9439787310e4e 0x136e394872d0e56 0x16540d182730645 0xbac06880d300f6))) (q (q (w 0xc840b4816b05da 0x122c2f987d70226 0x1efc1c986a50c72 0x136c22a892d08da) (w 0xf740c084370e52 0x1c9439787310e4e 0x1b7439687370dee 0x10de278872b0a26)) (q (w 0x136e250845709a1 0x16ee27d837311b9 0x1816238846f068d 0x1cac392872f02c9) (w 0xf342a783ca82cb 0x1c9439783830732 0x9cc2cc454f8dee 0x14f42a086010a0e)))) (q (q (q (w 0x1c94397889b1132 0x153c28e468d8dee 0x1284252868d0a4e 0x201c32f818109aa) (w 0x20dc3ff88b3102e 0x17cc3ef87f91186 0x5ec1ee87370b12 0x1cb40b2872907ba)) (q (w 0x1f7c3fc872b0dba 0x1eb20b2c4370e66 0x13520bdc429076e 0xf743ef87f90302) (w 0x1b740b284910e5a 0x1cbc0c0892282cb 0x192221bc4f10e4a 0x15041b781e583ca))) (q (q (w 0x14a421b454f8a7a 0x153221bc73507ba 0x166410685610516 0x1a9637b872f0b92) (w 0x1804250855f0b01 0x150411785070d4a 0xe1c44d85170a7a 0x1dac1ee8529071a)) (q (w 0x194c26c87250e5e 0x201c32f87c30cda 0x1ccc39a88b30c9a 0x1b743968737086e) (w 0x2ec155416582ca 0x161a21bc30d0622 0x165c30545078a72 0xf3c024807b00fe))))) (q (q (q (q (w 0x152a2c0c34f1256 0x13ea2a5c8070cbe 0x1f1c0b246a58a06 0xb1c2b441658e5a) (w 0x1c8601c810e8d7f 0x235a398c81d0a85 0x125c470476b87ea 0x1dae418876a8f5b)) (q (w 0xdcc2dd84450039 0x155a00ec72709f6 0x185c45044458aea 0x156a30bc50b0aeb) (w 0x188c47a4727881a 0x3bc43c481d903e 0x21e61db83469063 0x1cb244cc2a3061d))) (q (q (w 0x23823d6c4550f5a 0x18c42cf861302fe 0x115439687c30fbe 0x5fe0b287ad0e56) (w 0x23a22bac5750e55 0x1f0c32988a187ba 0x140c1bf85750e6a 0x15d60b287ad0e5a)) (q (w 0x184c30e84a11205 0xf741a787df11c2 0x151437b872511af 0x1ccc3d684550e5a) (w 0x1ca40b28575003a 0x24140f2401d82fe 0x238426d8541094a 0xf7429488a111ae)))) (q (q (q (w 0x184c3e186530c62 0x1cd40f2c7df0c3a 0x1eb40bf8729003a 0x151437b87250e5e) (w 0x7622a872d02ca 0x1cb20bfc7c70e59 0x15d63e1863111a6 0x1eb61a4834f122d)) (q (w 0x185c399892111ad 0x1c9439788a10e6a 0x194c39685450dee 0x1ca43ef86130f86) (w 0x1cac2ba8491115a 0x140c00e816502fe 0x182422c85fa8c2f 0x144c3d68049066a))) (q (q (w 0xcd62a287250e5e 0x7942a784cd0d19 0xf7419a87350a52 0x151437b87250e5e) (w 0x1f0c33686530bd6 0x12843ef861d0c26 0x22b4394872d094a 0x5fc39585750922)) (q (w 0x7630b801d02ca 0x89a0b2c06b012d 0x116c45f417f8476 0x1574171857c83cb) (w 0x5ac08a87c8866b 0x153e48f848a822b 0x1662062c0c50181 0x5b22bac27304ea)))))) (q (q (q (q (q (w 0xac414a45fb81ca 0xe2c3308562852b 0x19861d888688c2f 0x123a346c3ff1179) (w 0xaa237bc40d026e 0xa9c18947258576 0x176614785d88e57 0xc3a396c4b50a85)) (q (w 0xa1416d472f8fe2 0x1cd61c186588e67 0x6723d6c3dd0a85 0xad23e3c0310172) (w 0x78c11983ab083a 0x1b7a0a2c147028a 0x88418941478302 0xad624b84d48467))) (q (q (w 0xeae24b87fd0645 0x218a20ec38908fd 0x4842cb447f8b3a 0xadc2c247c9823a) (w 0x9ac2c947fd8642 0xbac190426984d2 0xc4415d831284d7 0x10ac2108554915b)) (q (w 0x22fe04382628857 0x121a246c12f0919 0x13f2469c48b017a 0x108443a48d78392) (w 0x21d61c4851a8843 0x149428f83b30739 0x23ae41083cc91cf 0x57a47ac2a7061d)))) (q (q (q (w 0x1472058c15b0162 0xdfc1a348af915e 0x1c9a47cc42b0b76 0x241639d86fd0fe2) (w 0x245e14f85670aad 0xc32490c1c904b9 0x5aa491c3110176 0x1142497c1190986)) (q (w 0x1ac22bdc2df0af6 0x1142498c2e908da 0xc6a499c44d0f8e 0x24de11e89358576) (w 0x21e249cc0b70341 0x21e6247848b0846 0x156c2aa82bf0551 0x113c1b983609277))) (q (q (w 0x24fe204893d88a6 0x156a4a0c4070ab5 0x250e2038555057e 0x101c4a182a90ab5) (w 0x251e10f8900928b 0x11fe13b847f0645 0x9924a4c1d305bd 0x7624a5c19f033a)) (q (w 0x76627d850103de 0x14d2498c9310e81 0x5fc28e494d877a 0x170c2c9417f8a4a) (w 0x254614782ce929f 0x15f22e5c5cb049d 0x22a424545118a22 0x254e12285349153))))) (q (q (q (q (w 0x2556016802f0a01 0x14024abc35708a1 0x108c24549598066 0x1e3a4adc61b0822) (w 0xef432a495d837a 0x257e291848b091e 0x14924b0c2870601 0x1a2a1d9c51f0766)) (q (w 0x724b1c0770106 0xd3c1e7442f885e 0x259e041883292cb 0x1a624aec95d0e81) (w 0x23ac26b496987c2 0x39421f48eb87ba 0x25b625484d292d7 0xe723dbc0d50f6d))) (q (q (w 0x2224375496f80be 0x25c61ee83cc9113 0xecc292848512dd 0x254c188496f8616) (w 0x16224a9c3b30a3e 0x25bc4a9485b90b6 0x1eaa4b7c5570aaa 0x147c1c18527124a)) (q (w 0x171a492c3dd0a4a 0x9724b9c20d0b2a 0x3c004819f033a 0x15c0444975836a) (w 0x97402b88d092ef 0x25e649188d184c2 0xc424bac01312e9 0xd3c378497992f2)))) (q (q (q (w 0x2400785e892f7 0x25f637780130dde 0xd7a4bfc3e10d15 0x7ac12e498191c6) (w 0xd24280498383e2 0x261e211840e930b 0x2626247886b073d 0x262e10988570621)) (q (w 0xf2a4c6c1d104c9 0x102c49e498f8712 0x264e20489889323 0x11ec1a488a30c4d) (w 0x228e0e882e08c4f 0x265624b84a90d95 0x21824cbc4d90e8d 0x1574443499980b6))) (q (q (w 0x20ee4ca883a910f 0x4dc24780bf061d 0x267629486f29337 0x267e22788cf01f1) (w 0x26864aa81d504c5 0x25f44d1c1c7117d 0x1b94109821f033e 0x21c042819c934b)) (q (w 0x1b944d2826104ba 0x269e043825a934b 0x98a4d4c27b038e 0x25f24d5c02b0062) (w 0x4cc24549ad8476 0x1ba448386b8935f 0x26c624884970952 0x26ce28f80610a39))))))) (q (q (q (q (q (q (w 0xfae1f5833b07d9 0x8ae13180590455 0x4ea1f6c03b0211 0x193428b49b580be) (w 0xe2437449b79166 0x26ee09a84889373 0x104c47b800706c1 0x231629488c4937b)) (q (w 0x13ea4dfc4970dd1 0x5fa1bfc37f06e6 0x7340e482a9001a 0x156c2b388c112fa) (w 0x13f24e0c6e50aaa 0x1c20749c38a1a 0x102c2f449c586be 0xe4c4e249c786ba))) (q (q (w 0xe642f449c5868e 0x249248ac915081a 0x26a492c6eb04de 0x954127896304ce) (w 0x258c1f083ce9393 0x22ba4e5c09b0d16 0x159419d835b122a 0x147428689ac915f)) (q (w 0xd1c4e288dd0766 0x1bbc37289c7115e 0x2702457c5670aca 0x25f428684fd006a) (w 0x89a4d6c51d0476 0x13f401a81c91182 0x2706372897d0a1a 0x249c01a82a50bd1)))) (q (q (q (w 0x46c30a49c589fa 0x1bac0ae87ab0d72 0xd242f480bb0166 0xb7c154411b850a) (w 0x15cc08d80070066 0x85c37089c509f2 0x27040d482390436 0xe4c1d883b50dd2)) (q (w 0xd1c1d989ad0706 0x159c2b286ef0dca 0x149c45c411b8ab6 0x271410b851f0f86) (w 0x14d428f48b98352 0xd5c09f88b91382 0x156c08d833b0a16 0x46e2ae8567115e))) (q (q (w 0x43430e81e50d3d 0x1b7c2bb87df0dd6 0x155c14d82b9057a 0xb7a0f2c55507de) (w 0x2fc15488af8af2 0x22e646e85550aae 0x25f445c821b12dd 0xcc46e850d03ca)) (q (w 0x17a41ad80350052 0x271c05f86e7027e 0x1b9408d85550aae 0x98449286dc8237) (w 0x147c12088530692 0x1b8209fc11b043a 0x26c40ff88c11192 0x14d437585270766))))) (q (q (q (q (w 0x1b94142813f1366 0x272209fc11b000a 0x7a40f689cb0ba6 0x14c4be883d0dba) (w 0x6dc0ff823b0446 0xd1c1ab891483cb 0x1bbc37285250766 0x1c642ad811b000a)) (q (w 0x20fc0f2435b827e 0x18428e88530692 0x8744be850d09fa 0x155c2b3811b06b6) (w 0x236c4be411b827e 0x14111821d03b2 0x46c27d850103de 0x2fc0ea85e8827f))) (q (q (w 0x245c2aa8557044e 0x8ec4be81e58ace 0x46c27d850103de 0x6bc0f2435b827e) (w 0x79609f811b0a02 0x1c2b982dd03b1 0x85c2128553081e 0x13ec0f781e512fa)) (q (w 0x4fc08d85010f8e 0x19442f445738dca 0x15ca36ec0bf0ca3 0x15c41a383931266) (w 0x1b742ab87190a16 0x147409f86ef0dca 0x7944be821b06b6 0x46c27d850103de)))) (q (q (q (w 0x1c15281d886b7 0x156a2b8c5010ca2 0x85c10d857106b6 0x7bc09f81e512fa) (w 0x4fe08d84fb0a02 0xfbc29283831111 0x15942aa84030dd2 0x46c27d850b068e)) (q (w 0x1b94377813f0766 0x4fe02f81408237 0x7960c482e90d09 0xd6e26c87cf1185) (w 0x9722b8c8190fed 0x2dc156457380b2 0x98a328c2df05b6 0x46c37a45738ae6))) (q (q (w 0x1244244883a8d0b 0xc9c1a586488dbb 0x40e1464989ca 0x191432385bf0b72) (w 0x627281e10a12 0x1fb4345818b0dd5 0x78602a806e8387 0x5b22dfc0c70221)) (q (w 0xccc3e346458106 0x108622384208f8f 0x70235fc42d0d7d 0xcc433041c189d6) (w 0x76e00981da8cc3 0x228a3e7c4c712d5 0x130444847ed81ee 0x18f6260863c9033)))))) (q (q (q (q (q (w 0x136a2b5c4c90ad5 0x130c3f444bb8976 0x1fa6263892a89b7 0x1f7a2fdc4c70bf5) (w 0x2c3f3483d897e 0x2226406888c8fcf 0x1daa30bc4e90c2d 0x217443c476b8982)) (q (w 0x22360cb897290f3 0x1c72324c34f0c91 0x12e41d5471d8992 0x18ee264863a8757) (w 0x2322c0c4c90b01 0xe72045c08b000a 0x23628e851f00c2 0x25c20edc1b503b5))) (q (q (w 0x12f444f4891897a 0x228e25e88ea913f 0x238245cc00d128d 0x130433248c1897a) (w 0x232601588ee8ccb 0x4ea470c1d11251 0x122209dc005000e 0x22ec1af48eb8922)) (q (w 0xaec16e48bb89f6 0x18cc40b885e91df 0x249602e88d0922b 0x147c28e8061044d) (w 0x192e3258508844f 0x14d2495c34909fd 0x252a4a3c51f0766 0x2604280496b8026)))) (q (q (q (w 0x25c607982dc92df 0x6724b9c29703b5 0x10942b449818026 0x26b61108978884b) (w 0x246619883371231 0x233a4d8c4070aa9 0x245444f49b3880e 0x34e0698596922b)) (q (w 0x218a4e0c1350915 0x25ca2c6c85f0b1a 0x27161898311062e 0xb724e3c08704c9) (w 0x2726151891d0062 0xc40e5897305b9 0x27362ba86009397 0x17a24e7c0870bd1))) (q (q (w 0xdcc43449d180ae 0xdce22784531036 0x21a6016802b05bd 0x15a615182970ad1) (w 0x147a4e8c02b13a1 0x1a2a4e9c9470482 0x25fc2a1427184e2 0x275607a82dc92ff)) (q (w 0x23aa4ebc1d305b5 0x221c2c248eb87de 0x1844336888788fa 0x23424ecc7df0f86) (w 0xd3c27b49db826e 0x240e1a7890289ef 0x46e37a811b0de5 0x277602e806110c1))))) (q (q (q (q (w 0x67a491c2131245 0xb6a4efc0130012 0x45c36549e18532 0x27961c4877e93c7) (w 0x1ab24f1c12513c5 0x1c42356c0e501aa 0x279e00780130012 0x1cf24c7c4c1131d)) (q (w 0x1a9e35686a701ae 0x17f2356c78d13cd 0x1e5c00780130012 0x9442e983cc8e7b) (w 0x21ac1b984888ba7 0xde43d34797880e 0x1324391437986e2 0xd3c04183d08e47))) (q (q (w 0x27a607282d293cf 0x1baa2b7c56f0ab1 0x9bc19149eb8106 0xba40bc832093db) (w 0xa3614682d493df 0xc04181804b041d 0xf061e08534841f 0x13a40ef82b70345)) (q (w 0xbec17980f88347 0x20ba0efc00d000a 0x1b4258482f8106 0x9f24f8c15902aa) (w 0x7cc13e49f383e2 0x113a0f9c09d0132 0x90404e49f5816e 0x20fc3e149f7848e)))) (q (q (q (w 0x27ee0c086e693f3 0xc8a1c5c4a10715 0x15d433149fd93f6 0x2806153872693ff) (w 0x17cc501c83f0b11 0x17124fec77713fa 0x141e3e1866d0a0e 0x17ac19184cf10bd)) (q (w 0x1f0c32988630cda 0x128430047c3907e 0x27fc2b14a05894a 0x7fc4a349ff856e) (w 0x28261cc8524940f 0x83a1c5c4a50715 0x27ec19082b10bca 0x1ddc13782730aea))) (q (q (w 0x17243838779107e 0x282e2a286508bcb 0xf94462836f0f99 0xc8415b8575140a) (w 0x19b44fd885f0b06 0x1d744fc883f0eee 0xc8c29487070ef2 0x2372383c77713f6)) (q (w 0xc3a46ec4fb06e2 0xc8a506c12d053a 0x7fc4b04a0f8bd6 0x27e42f587069423) (w 0x284e1b380488e0f 0x1f3250ac40d10a9 0x180430583dd1426 0x125c25284a10bca))))))))) (q (q (q (q (q (q (q (q (w 0x162428387ff0be6 0x20fc3bc875d1186 0x16264fe877713f6 0x2fc42a84910a0d) (w 0xc1c3ba89db0626 0x2143fb86e707ba 0x88412e8261005a 0x1ddc4fd85890e9a)) (q (w 0x1ca4133875f107e 0x27f413b869504de 0x88c13045078efa 0x141e38385068b13) (w 0x145a10ac0850429 0x165c50245e58c9e 0x165c30183548d2b 0x74c171873286ab))) (q (q (w 0x21a40e882628c07 0x1ca6090858a8e0f 0x270a399c3dd0f99 0x14a44db474d8392) (w 0x156c38c840e8eef 0x1c661338260881f 0x1de640b8625110d 0xad2443c1b704b5)) (q (w 0x3842c542b587ce 0x97e0ff825e936f 0x474090807f0b15 0x49424b85da93f7) (w 0xf8c4e649fd897e 0x16d62da856a939b 0x1ca2509c26f0f65 0x14a429f4729823a)))) (q (q (q (w 0x26de06d89b6942f 0x93a50cc20910b5 0x2fc1544a1b8402 0x287e35386e6943b) (w 0x1de23f0c7e104a1 0x4944078497024a 0x16e430f8460901f 0x8dc12085229443)) (q (w 0xc0405582949447 0xf641e54295860a 0x182c3008391069a 0x289e145820e944b) (w 0xb6c2b989ab1271 0xc0a514c1d31292 0x16b42f186790fca 0x28ae09283230bd6))) (q (q (w 0x146a516c03b0219 0x28be26c88b30c9a 0x28c62d6808309b5 0x2162393c2a50e4d) (w 0x71432848598712 0x242610f89089467 0xc3c18982390635 0x16442d3812a946b)) (q (w 0xc9c19584428257 0x28e624b8584946f 0x179a297c52f0a45 0xb942c94a3b869e) (w 0x1ec03f812a947b 0x271e11089c6947f 0x15a2520c50d09fd 0x1d4419442d885a))))) (q (q (q (q (w 0x1af624b86bc9487 0x1a7a495c1b71255 0x36621a86a701b2 0x291613d81c504c5) (w 0x277e0da800f13bd 0x10e6308843908f9 0x249a409c1bd1025 0x73c4714a4783d2)) (q (w 0x1f7c21c888e839f 0x11d421f44399106 0x1f7c441888f0c3a 0x1e7e416879e88eb) (w 0x9b613680771099 0x148a416c26f1139 0x67416d484d8732 0x20b425a889e913b))) (q (q (w 0xf74396889e9493 0x1a5e24b86968e5b 0x292e0ed89df0625 0x128e25384a30c01) (w 0x190221cc1250871 0x73432844a7850a 0x6dc17182de8ca3 0x1cfa526c253064a)) (q (w 0x17da527c77501ca 0x73448e4a51823e 0x295619784fa94a7 0x55a52bc2190621) (w 0x2c409f4a5980da 0x3240ab40b18786 0x68444e413f895a 0x1c8617a8720913b)))) (q (q (q (w 0x952074c5a501d1 0x31c08545a58ba2 0x29761b6861694b7 0x297e098812d0e21) (w 0x13f2530c0650131 0x2c40ad4a6383d6 0x299614786408163 0x2b42c885a7024d)) (q (w 0xc5c18a897c824f 0x11bc064810a8b4f 0xa3c1fa855094cf 0x9e0f6802694d3) (w 0x55a535c4970f0d 0xd1a121c3190486 0xfcc2fb4a6d8a1e 0x126624c881894df))) (q (q (w 0xe3e091838f0901 0x1c7240cc23713bd 0x103a38ec3890232 0x149c3ed4a7183b6) (w 0x62434f47db83fe 0x35c23a4a738302 0x4c538447588b6 0x29d6015886e94e3)) (q (w 0xb7c22980351279 0x228e04188a294ef 0x2602328c1ab0ca1 0x260600781b50012) (w 0x199a53cc2bf0559 0x1d3a224c0330892 0x220208cc6c30232 0x14a433e466781d6)))))) (q (q (q (q (q (w 0x22061fc812a8cfb 0x1b2253dc3e70d11 0x27da53ec69d08b6 0x14c629985310772) (w 0x102464c4071191 0xdf604b809d06fa 0x68a123c2470781 0xc5450641a3832a)) (q (w 0x85613c82148783 0x259206cc2cb01b1 0x130c1c74965898a 0x130e26289e6871f) (w 0xad2417c4c9105d 0xb0447742b58972 0x192e272864a91df 0x153a0b9c1730e39))) (q (q (w 0x12fc2ed454f90ba 0x176e0cc8846897f 0x16d238ec4c912cd 0x131c08a44c98992) (w 0x131e25c880e822b 0x10722dac0b513a1 0x12e435e441d8982 0x12f625e8a248973)) (q (w 0x256a260c4c51205 0xd0448d44c580b6 0x1af64c484110846 0x8a211dc23b13bd) (w 0x14a43c84237846e 0xf861f08964901f 0x251a3aeca370eb9 0xa840d04847848a)))) (q (q (q (w 0x88448c89789207 0x259e1e485189237 0x28ca45bc349116d 0x101c24349d18356) (w 0x27de08b830293cf 0x2752115c22b04b9 0x23444cc4a0d8542 0x16224ccc9dd04c2)) (q (w 0x67c4a34589810a 0x28961ee896493bb 0x1aa2127c26f049d 0xa840cf4a338312) (w 0x1ae251bc311061e 0x172c1914a7f8262 0x30c0c681068b97 0x28261118a089503))) (q (q (w 0x1ae2541c18d02a9 0x1bc2542c1850302 0x6042f44a878302 0x2a2e542812d1513) (w 0x15420aec2bd02b9 0x98215ec1990336 0x1bca546c85313a6 0x88c5464a8f8cca)) (q (w 0x184006895a951b 0x2a4642e8a370622 0x156a46ac0bf11a9 0x231a549c0bb017a) (w 0x107437944298852 0x2a140988a8a952b 0x2a5e26c88749517 0x1bba54cc7150961))))) (q (q (q (q (w 0xfe45374a9b8302 0x131e40284c694df 0x10ba54ec21f0625 0x4e44ad4a9f84ca) (w 0x3d449f495b801a 0x2a861ca8486927f 0x2a8e199832f0899 0x2a961ca81390915)) (q (w 0x2152553c26f04a5 0x2a8444448558812 0x2aa6137853e9543 0x2aae4448399090d) (w 0x10ba421c8430b05 0x36450f4aad8442 0x287e119842e81b3 0x1ba4eec1a513b9))) (q (q (w 0x1be04c809f047e 0x24ea11fc2771125 0xe6a449c333002a 0x217c3c34aaf8762) (w 0x205c312847d1563 0xac2284ab3907e 0x5d43444ab5805e 0x2a3c3744ab782fa)) (q (w 0x20fc092847c951f 0x2aee0c087909573 0x1bca55ec1810dd1 0x20fc2d14abf9576) (w 0x220e41f88828b47 0x276203bc0770ba5 0x1ec2253c83f094e 0x1ec641f89ef01aa)))) (q (q (q (w 0x12c23d9c83f0f65 0x129a4ecc33b067a 0x99c3d944a7824a 0x20fc0de85a493df) (w 0x2af655e877e8b4b 0x2a6631a83bd1531 0x1bca518ca310bd5 0x124425384910b46)) (q (w 0x19be3378ab0894f 0x129e41f8491094e 0x113440f8349131d 0x199442f83ef0cda) (w 0x149c31a4ac187ba 0x22cc40b84910b0e 0x227a253c4a7107e 0xd2435246358c66))) (q (q (w 0x207c41b898f1142 0x217c1ee866d0ce6 0x1a9617c89708ce7 0x20724b8c83f0b89) (w 0x14a442c481d907e 0x2b0e1c4844a90b3 0x1baa3f3c3590fcd 0x2a1654286cd02ea)) (q (w 0x2b1606180ed0211 0x1712563c26f063d 0x12c22e2c83f07ba 0x129c564c3370672) (w 0x19942ae884a894f 0x1244337467d8cfa 0x19f641f867c8cdf 0x267a425c80113d9))))))) (q (q (q (q (q (q (w 0x242439749f593ea 0x174641f85d08e5f 0x10740228073024d 0x207c31183cd08f6) (w 0xe241ef84d50c62 0x6043704073907e 0x1b64039868a824f 0x22fa039c6f30dc6)) (q (w 0x1fc4334441d83aa 0x19403582288dc7 0x11441f78626917f 0x21ba313c83f089e) (w 0x67a565c1d701ee 0x1f7444c805d025a 0x49e0938750959b 0x1112567c6650f21))) (q (q (w 0x19cc3a844218842 0xe408844458eb2 0x7245204ad185fa 0xd740ea850095a7) (w 0x4b40cf830c95ab 0x24243978ad78fe2 0xc5c3a68a4a8e5f 0xd0c56a872f029a)) (q (w 0x111438a89170962 0x111625984a70922 0x292e41f83dd079d 0x19a256cc99d1491) (w 0x19a64cf89f5001a 0x194c519846d1039 0xf7429488631492 0x1d4400e838904de)))) (q (q (q (w 0x217a40ec83f0eb2 0x2b2c566484b9096 0xe244b4807693eb 0x1de41f87910d32) (w 0x86403b818d03e5 0x1c4407c81ff00b2 0x9bc52f88f50622 0x20c313883f003a)) (q (w 0x743c886eb0712 0x4c456b4077907e 0x154c531857c8c4f 0x1ca4cfc50d133e) (w 0x33c13781c3105e 0x7a40f6844f10fa 0x15f427e8553036e 0x277c286899f05fa))) (q (q (w 0xc443f880590432 0x124431388f5061e 0x1ce48b83430286 0x1da2a9c26f0e59) (w 0x20741df83b700e6 0x1ce41f801d0922 0x141ae89330a01 0x124440e89f500e6)) (q (w 0x70c568866880e7 0x1ab4332884b07de 0x1de41f801d0f22 0x9b40f98ac10d35) (w 0x22a136c1ff00b2 0xc4c031899f15a2 0x70c1364627801a 0x3c313805903e6))))) (q (q (q (q (w 0x7448b80770dc6 0x3a03bc317107e 0x245c03b86e311b2 0x24cc5204077862e) (w 0x1dc002835d0012 0x5340a88317029e 0xefc1db834300e6 0x1ce248881d122e)) (q (w 0x1ac413780830f6d 0x20fc3a089310dd6 0x230437586b102f2 0x20fc2368455003a) (w 0xa8c210887e803b 0x12c440e8073003a 0x129c24884450e2a 0x19ba00ecaaf0966))) (q (q (w 0x7600e8073907e 0x1e4203bc21f033d 0x53622a867d1182 0x2aec0a8c3dd060d) (w 0xfbc5678a8f0cca 0x744ec814d118e 0x10a200ec0730922 0x2a6400e40738846)) (q (w 0x1ae40c1868a803b 0x51e0a38740829b 0x1baa0c1c83f0bfd 0x1b343c8869902e6) (w 0x1743ee41738efe 0x2b2400e426d9132 0x53655b814c803b 0x7446380731379)))) (q (q (q (w 0xb8c14285d680e7 0xd0e0e9894905c2 0x5b20b4c83f02d1 0x20fc21e416d907e) (w 0x10a641f84d68843 0x5aa21ec83f09a5 0x20fc0b7416b907e 0x111641f847c82df)) (q (w 0x135223dc83f08f5 0x20fc268447d907e 0x110641f8440894f 0x10fa221c83f0885) (w 0x20fc240443f907e 0xf3641f83cc8903 0xf2a1e7c83f079d 0x20fc1e843cb907e))) (q (q (w 0x134641f883287a3 0x17d2269c83f10ed 0x20fc46544d5907e 0x175e41f880689af) (w 0x1f7a2fac83f1165 0x20fc46145ff907e 0x12641f80488c4f 0x223a334c83f11fd)) (q (w 0x20fc47e466f907e 0x19d641f86748cfb 0x1f3234dc83f0f95 0x20fc42d46e3907e) (w 0x1ede41f88c48e5b 0x152a1adc83f06b5 0x20fc0f2454b907e 0x174e41f85d283cb)))))) (q (q (q (q (q (w 0x1dda320c83f0c81 0x20fc50c4777907e 0x195e41f86568f97 0x1de23e6c83f1425) (w 0x20fc5174779907e 0x10e641f84388fbf 0x19c2403c83f1025 0x20fc5214671907e)) (q (w 0x11d641f84749027 0x25b240ec83f14c9 0x20fc45a482f907e 0x1d7641f875c9067) (w 0x22c2399c83f0e65 0x20fc322485b907e 0xae015898c8c8b 0x110241fc261085d))) (q (q (w 0x36436f48778c3a 0x98c21740d98d4e 0x21f603a816c8d4f 0x55a447c8b7079d) (w 0x117c30048b180ca 0xd241e7445d88ba 0x99c514842e9167 0xc8c4f6832105c6)) (q (w 0xa6614c89d4916b 0x11f245bc083079d 0x1092461c3d5092a 0xafe16e844f057e) (w 0x165a462c49110bd 0x4d44e248cb81a2 0x1f863f0816c91fb 0x10a247fc3dd0851)))) (q (q (q (w 0xf74498c5ad0c62 0x2b42fb49338c8a 0x12c2cb45f7882e 0x94c12880a50042) (w 0x16b43de864502d6 0x208423e40218106 0x25b60f3864a8f7b 0x26362f985d51499)) (q (w 0x1bd215fc2bf0af9 0x20c0b7499f8302 0x27560bd8110937b 0x5bc4fac59f0bfd) (w 0x4240bd80a09427 0x267e4cf87929433 0x194a514c8170be9 0x344924a2f93f2))) (q (q (w 0x12ae31684aa924b 0xf742148821079d 0x134e13784d28c5b 0x2086150830b0d79) (w 0x28ce09b80b91311 0xae3ec88210055 0xb740e882a10339 0x18341e6482185be)) (q (w 0x29060e985008c1b 0xb72521c3f50305 0xfd42404a4985e2 0x18543eb816a949b) (w 0x3c004896a8c2b 0xbf417d89de92d7 0x2996551875e94c7 0x15aa1cec00d0739))))) (q (q (q (q (w 0xf322b5c3cd1046 0x27e448746158c2a 0x2a661fa8442921f 0x2abe28e83af0119) (w 0x1ec255bc49108f9 0x127c3bc4abb82f2 0x12041c78a508ef3 0xd2c312849d0936)) (q (w 0x18ec2fa866506a2 0x138c2a5438f8712 0x66c28d449d89d2 0xc9c1c74a51832e) (w 0x29441fa863b093a 0xe3e1c485f50c9a 0x12040b783c90885 0x23364668a02893b))) (q (q (w 0x10f2140c2810c4d 0x1ebc0b44a51892e 0x6ac0d7827c9583 0x2b26041816a84fb) (w 0x135a565c64f0c4d 0x2fc15544d78a52 0x2b3e1f3847c8557 0x17fa568c5271059)) (q (w 0xe241404ad78c26 0xc5c18a89748503 0x28a6514858695b7 0x11c00d82051091) (w 0x167c337816b060a 0xc162fa88050bfe 0x212622b84590c01 0x18f22b5c0750ad5)))) (q (q (q (w 0x12a44b8463d95ae 0x21de43b85fe95bb 0x26d42444adf869e 0x5d419049b5890e) (w 0x2b06560832095c3 0x146a571c1750f65 0x7fc396451b9596 0x9440b682709597)) (q (w 0xfea138c5d50fae 0x2b962208443082a 0x28a42c1841f0ac5 0x20b22b1c9f90cda) (w 0x59c181459d8b3a 0x13543948a3c95cf 0x16842ed8ae70cde 0x18342a04a3d9406))) (q (q (w 0x242e1d7890a8c1b 0x2622459c8b308a1 0x19ae00681370cd6 0xfb22cec59d13d9) (w 0xf7425f43ed831a 0x2b9e0968154897f 0xf423e0c7c102d1 0x20c2174ae98106)) (q (w 0x99c13786a695d7 0x122c32a848e95db 0x204e0be88128cab 0x15ca577c4d10bd1) (w 0xb6404281c313de 0x2bce544876495e3 0xa840d080cf15de 0x2a2438e4aef80e2)))))))) (q (q (q (q (q (q (q (w 0x17a406788270e22 0x99c3e148278542 0x1f6400b82630e22 0x2bbc15082d9104e) (w 0x1ac40bc86ea904f 0x20a43c74aef94e6 0x1e4440843e9053 0x175c268866f1022)) (q (w 0x1dd43bf845b1066 0x28e2357c6af0dd2 0x1baa3bac3231002 0x228437948018e3a) (w 0x28e622d86869103 0x116e34f845b0e65 0x204444188eb087d 0x9bc43148eb8bae))) (q (q (w 0x29cc38e845a95eb 0x3dc07780cf0a0e 0x33c4004af7904e 0x3bc35886eb02f2) (w 0x10ba57bcaf7104e 0xb641518af70056 0x209c07b82d710d2 0x15042948a6a8057)) (q (w 0x20dc53983dd113e 0x2bde2ff87f90c4e 0x1e4c3bf838f0f21 0x1c1c1338af70dd6) (w 0x1f323ecc5070fb2 0x2bde37586b102f2 0x1acc35085971091 0x11d623a811f14a2)))) (q (q (q (w 0x1a863c4870b0d5d 0x1a8418383e308e9 0x1e42ff87f90cde 0x20443ae8a7309a2) (w 0x2bdc539845b0bae 0xbfc28387d9085e 0x21a400c82d9019e 0xac07b80ef05ae)) (q (w 0x2a62015c8270546 0xed40f04079869e 0x24b430280fa83c3 0x2b7c3d1843e860f) (w 0xf8e4078aa8876b 0x17fc30e83b50a0d 0x2a44223861a876b 0x1baa22dc0050272))) (q (q (w 0x1c7437589bf0aa6 0x154e4df86ea88eb 0x1a86322882315d1 0x1bac374826f0ee9) (w 0x2aac2ae80cf0e3a 0xa5c21285690682 0x1096151842d0056 0x2a140e181311161)) (q (w 0x2bc413246af82e2 0x1ace01582d9043e 0x15f423ac50308e9 0x33c1a28341060e) (w 0x7f438e897c868b 0x32c0ab80910126 0x112427f83b501e6 0xd1423a857d08aa))))) (q (q (q (q (w 0x22c21780cf0916 0x1baa049c311062e 0x11541a2c71d09a6 0x33c23ac4750afa) (w 0x13ac53689c489a7 0x256c25684470afa 0x124426984af0c36 0x10bc00880050126)) (q (w 0x24e027805700b6 0xedc079818f0049 0x12cc32a895b0676 0x122c41d8474804b) (w 0x24dc49a81a9004a 0xa8415184250126 0xb6416b80cf052e 0x22c027805b085e))) (q (q (w 0xac02b83110d66 0x40c2b4857c804b 0x15f2049c2d70192 0x3ec065843108ca) (w 0xb5c14b82a10126 0xf8a049c02b000a 0x184c3298965150e 0x23dc28385ff13f2)) (q (w 0x254c1e983e90682 0x7ec0fa83610142 0x15dc4e2850f0a1a 0x1abc049850309d6) (w 0x10bc00282a30916 0x13c02b805b00e2 0x5c4359808b0056 0x3ea045c025150a)))) (q (q (q (w 0x7ec2a7811100e6 0x15dc4e2850f0a1a 0x24e18882c509d6 0x11d602b84c50769) (w 0x13fc23a80f315dd 0x24c2be84550892 0x5c4542808b0d7e 0x16c02b8311004a)) (q (w 0xb5c06782a10546 0xac008800505b2 0x1e343308062804b 0x2a1453986af02a6) (w 0x122438e85528117 0xc4404583450922 0x2a141a2408b88aa 0x22c09c81311076))) (q (q (w 0x111c23484650196 0x22e22a80cf01e6 0x1e32049c1390769 0x19841a281539536) (w 0xed4244861b0922 0x11bc23884110126 0x112427f808b01f6 0x10bc00280cf08aa)) (q (w 0x109421886ae8117 0x10bc015842d0ad2 0x7d404b40938d66 0x4c44e2806503f6) (w 0x13ac0b88a850386 0x10463e6842e868b 0xf744b44345868a 0x943598344884b)))))) (q (q (q (q (q (w 0x22c2be43458056 0xa841518025068a 0xac16c82d7052e 0x25f2012c0930d66) (w 0x258c01e81fd0fc2 0x10bc0e1827f04de 0x1bac2a98ad8807b 0x27c4542408b8e3a)) (q (w 0x32c01e808b02e2 0xed4079846908ca 0x15f427e845508b6 0xf62178005019e) (w 0x22e0b880970385 0x20040c6899512e1 0xfa41a088f701f6 0x210404d83d310f2))) (q (q (w 0x1840298059019e 0x25fa065c00506c2 0x258c13887e10cba 0x7d404580cb04de) (w 0x76c287850d03f6 0xf428184eb0aee 0x864112805300c2 0x7fc02c83090616)) (q (w 0x1acc2178093004a 0x33c14b82a10546 0x9601582d905ae 0xae09c81311075) (w 0x136a01ec2210a3d 0x125c21c409393ea 0x3ee17b8a528197 0x172a0fdc0750d1d)))) (q (q (q (w 0x9c60ff81b704de 0x9fe0f5884513bd 0xa8626889fb0cdd 0x8ae4ba81c50455) (w 0x55a16bc8110bad 0x1f9432043418226 0x13e40e043458cde 0xed601282de8383)) (q (w 0x9fa016c02d14e9 0xa8c43982390b7a 0x67c199887e84ff 0xb8413f8898885b) (w 0x19aa13fc2a305ba 0xed416d42e18496 0x72e0e582f7076b 0x199a11dc4ed0475))) (q (q (w 0x1c49f42f185e2 0x10e600889248863 0x28ca224c33b0fcd 0x2a8c463445b801a) (w 0x11be52a85ba88d3 0x25aa23aca5511b9 0x65c2db41b5836a 0x12ce0088998895b)) (q (w 0x17da039caa300e5 0xcac53744c58656 0xcfe19f84488657 0x254a224c00d0965) (w 0x125c33944b38442 0x136e23689b289a7 0x70227cc1391539 0x14a433a41c186ea))))) (q (q (q (q (w 0x1b8c56e8a7c86eb 0xe6e1d7839a8ad3 0x11121d7c2e91199 0x14d4046444587de) (w 0x4f4028815e811b 0x90c0ac40518282 0x235c0fa8920827b 0x14d642881408487)) (q (w 0xa9e20582a70ab5 0x5021c0c3810fa5 0x34044414180ae 0x154c4b84089800e) (w 0x1e4440782808b6f 0x56c54245bb8efe 0x25a42b545cb82e2 0x2b222b5c6eb0d32))) (q (q (w 0x15aa2fbc5ff0b3e 0x15ae3bf87910712 0x162232ec2e50ae9 0x9dc345458984f2) (w 0x199e498816a8cc3 0x2b12335c0ed1501 0x29cc01c86738f76 0x9dc3d9467582e2)) (q (w 0x30607680c08d67 0x1082028c05102b1 0x8ec2924421869e 0x207c1e5423b8a3a) (w 0xe6446f46bf8c62 0x113c49c855a8ebb 0x279c20388cf0732 0xe9c194869a8eeb)))) (q (q (q (w 0x1ea43d947a38796 0x10a41ec8a048f53 0x8d42c947d3887a 0xc840f185870ffa) (w 0xdbc50247d98646 0x8444f88ff0e62 0x1fe42f5826f07ba 0x12b2010c9ed0be2)) (q (w 0xc0c180804b045e 0x5161b58144895b 0x8a613682290fb9 0x1f8613c827b12f9) (w 0x2cc1848983020d 0x25bc4bd40b3816e 0x9642ff861307a2 0x2a3a3f2c6e700e2))) (q (q (w 0xeec30247e787ea 0x1b94377809f012e 0x1f923fec7e10072 0x4443fe845b1372) (w 0x268c01c8a810cd6 0x8cc37983130186 0xbf43f089a5025a 0x2a1401c89a50166)) (q (w 0x1ba2059c1710fc2 0xe7c373899b0fce 0x554248806d0cea 0x17a437a80c302b2) (w 0x21c0428a8b0e5e 0x5c454286eb0dde 0x5621cfc6e5135a 0x4b406181eb13aa))))))) (q (q (q (q (q (q (w 0x1b9437789a504c6 0xe7c3f08039013e 0x5c43f08a850166 0x26b2059c1ab15de) (w 0x1b9412587e313a6 0x133c375439f85fe 0xc7432b885f08b7 0x166c08380cf05a2)) (q (w 0x17d42eb8037102e 0xa7415c86df0bd2 0x31c0b88285052e 0x1ba414086f2852f) (w 0xc3418781ff026a 0xe7c379899d052e 0x2a1405985a71212 0x273c298429795de))) (q (q (w 0x84c03582491246 0x242414b87e112fa 0x2cc2d3839f02e2 0x30c57340b3950a) (w 0x59601b81648493 0x42214bc3890799 0x462161c10f0586 0x5d4363411993c6)) (q (w 0x1ec03f87c485a3 0x19d602d83c2873f 0x20c22a0c26f0a81 0x116425146ef85f2) (w 0x72251c47d0f7e 0x1c4c846f590c2 0x1f8619885248f7f 0x286c2c947e38442)))) (q (q (q (w 0x9a617282e704d2 0x1d5a146c0df0519 0x1d223f2c75909b2 0x124456747e7932e) (w 0x184c1e847fd8ff2 0x208e2e382109003 0x1ea2413c2d70885 0x1f6c292418b8316)) (q (w 0x15dc27d47a98a3a 0x10ac1bf834689f7 0x10ae24b897086ff 0x112a3edca2f0a85) (w 0xed2418c7911052 0x1ebc33c48698af2 0x1c47047af8642 0x2f405c827e90f3))) (q (q (w 0x2e6151887f081e 0x1a2213fc1750c0d 0x25cc10a88998d66 0x1f3421781c51042) (w 0x1b1c3688025150a 0x2a141384025876a 0xed4189821f085e 0xac25f4271804a)) (q (w 0x9c40898a8b14fe 0xb7401880cf0d9a 0x220a138c3b5004a 0x2d436e8a8514fa) (w 0x181c3e38835141a 0x9416e803104e2 0x1b32012c6cd076a 0x1b74138ca850b8a))))) (q (q (q (q (w 0x227225fc91111aa 0x99c21781d10872 0x17ac542832313da 0xb7c14283030bc6) (w 0x9436186c705ba 0x10ba410c113097e 0xc8c4f682670872 0x16b40b486b88873)) (q (w 0x12fc30384390bd6 0x2a1441080cf0226 0x1b2a09dc0250276 0x11fc1d586d512be) (w 0x1b343448a7b04ee 0x2086010842e8757 0x16c02c83ab010a 0x1b3436286bb0d9e))) (q (q (w 0x28ac38c842e8757 0x1b54365883b1096 0x91c03485230caa 0x2a1435c83ab00c6) (w 0x1a601286c30276 0x1b5c38cc4d90eed 0x227636a86d311b6 0x275c45a82850fe5)) (q (w 0x854111800f113a 0xeac36386d1148a 0x1b0c09d8a850d72 0x1a441081ff004a) (w 0x1ae436286bb0d9e 0x82034c6cd150a 0x2a1436286bb0d9e 0x982363c6b90d9a)))) (q (q (q (w 0x1b1c368c42f13de 0x1ae41d5806900c2 0x122a034c13b150a 0x1b2c2f883990ffa) (w 0x11fc51583230daa 0x1a43448a7b04ee 0x4ec54280250d86 0x1c1a012c6b90d9a)) (q (w 0x181c010842f13de 0x12fc54286b9004a 0x1b3436286bb0d9e 0x1ec1b386948043) (w 0x22443d5807f11fe 0x1b3c24888d30706 0x28c36686c50d76 0x1b5c26385f4804b))) (q (q (w 0x1b343658119103a 0x1a617f80210d82 0x466076846d0cb5 0x17143ff86310049) (w 0x1b2431785b10b5a 0x1b3455d869d0232 0x9603480210d82 0x9408986dd0b89)) (q (w 0x9603486cd081a 0x176417282a10b25 0x1b5c36286bb0d9e 0x1fea08cc0210d82) (w 0x39434e850708da 0x9408c80cf01aa 0x9cc13a80210d82 0x4842ed402580d2)))))) (q (q (q (q (q (w 0x9840ff86710e5a 0x943038019010e 0x9d4139842f0d12 0x1ecc133826f04ee) (w 0x8436086c50d9e 0x9608986708033 0x6654280190d71 0xdbc13a82730c95)) (q (w 0x1edc32b87df11d6 0x1f3421782330daa 0xc4c07282af03fe 0xe0c36b86c9146a) (w 0x234c50a8855017e 0x1aec24889950dba 0x1ae401086c10d9a 0x2a143668971150a))) (q (q (w 0x1b341ee80190d86 0x1b2c0a886cc80d3 0x1ae45428069026e 0x2332034c0190d86) (w 0x11b434e82e90312 0x2fe01086c10d9a 0x99c13789ab085d 0x3c434e82e9121e)) (q (w 0x843608451150a 0x144208cc0690c0e 0x109c06681ab0592 0x4340f2869c819b) (w 0xd640148aed019a 0x1b0408c80350066 0x181c05f8ab50042 0x462066c6cd00d2)))) (q (q (q (w 0x181c05f80cd06ba 0x53444c40bf80d2 0x3360ea86c3138e 0x9dc32b86d50316) (w 0x1342086c6cd0d12 0x1b0435c808301ca 0x195c36a41198042 0x754066808715da)) (q (w 0x4345428119085e 0x1a430386cd07ba 0x6605f86c90032 0xfbc35c80e5104d) (w 0x1b2401086c1069e 0x6600c86d3017e 0x2a1405fc4550e65 0x18bc35c40cd8d9a))) (q (q (w 0x25c42cf86dd0226 0x2a1401086c10bfe 0x233c36480190d9a 0x640348607019a) (w 0x25c200cc6cd07ba 0x9bc41f4021950a 0x1b5432b806984ce 0x16c13889950732)) (q (w 0x1b341ee801900c2 0x122c542843880c3 0x17cc3668491132a 0x8400c80611406) (w 0x233200cc6cd07ba 0x2a1400c802185c6 0x1860d5886c8033 0x160a018c03112b1))))) (q (q (q (q (w 0x3bc43c40cd8a6e 0x466423851e821b 0x11a209dc56d0aa9 0x53619e846507fe) (w 0x546154872502b9 0x65c0cd88750e35 0x62e331856282bb 0x145c39685750a8e)) (q (w 0x189c327852912c2 0x79626b8a030b42 0x14fa0c5c5750315 0x1cb40f2854714ba) (w 0x193c41b89610a2e 0x107c50185a10c4e 0x14a451483a909ae 0x7941b6874a83cb))) (q (q (w 0x195c29f82e70752 0x17cc3138837063e 0x28a426b841f1406 0xfc433241e58a52) (w 0x274c48d42338936 0x1802130c2210232 0x220c371849307b2 0x17fc3fc88c308ba)) (q (w 0x1b6c137873684e3 0x1202150c99f1406 0x184408f866f0152 0x1ef41e642a98bfe) (w 0x123c24483830922 0x18c455b8486855f 0x5ac30a85ad0706 0x512157c2af0226)))) (q (q (q (w 0x20cc56e88cd0b56 0xc8a0a2c4a90bfe 0x267c3d942c984ce 0xea61ee8adc867b) (w 0x12721d5c2f905b9 0xf3a1fbc3f701ba 0x109e39983dd0876 0x10aa15cc2b91029)) (q (w 0x232c22e4439933e 0x135c15b88cc88cb 0xdbc502847f8aea 0x1dc44b886e3090f) (w 0x27e432988630f6e 0x1c7c3ce899f0f4a 0x33444b86168937 0x27e433685eb067a))) (q (q (w 0x1dc425286e30832 0x254a066c99f12e2 0x83c3ad822113b6 0x92c3b988cd0562) (w 0x144c2fa8805133e 0x8d4107c5750542 0x171c066853d0a86 0x1dc438f838b140a)) (q (w 0x25c44fc86530f3a 0x126c21c8789133e 0xa863058048819b 0x8d415085c9041d) (w 0xd9c1b7853d0a86 0x1e7438f84a5019a 0x189c3ff89f90ca6 0x144c4cf89710dc6)))))))))) (q (q (q (q (q (q (w 0x27bc21c87890936 0x3363c983dd133e 0x122a107c12502dd 0x8d62258383118a) (w 0x2b0a150cad7131d 0x98421742b189b2 0x1d4447887c84c3 0xe2e0558550867b)) (q (w 0x10e624984950e11 0xa3c4a8824d0601 0x124e4a080cc849b 0x152424ac55b0199) (w 0x291c27e449b87de 0x83e041820e893b 0x21f21f0c07507c1 0x193c15844a98bba))) (q (q (w 0x12443ec42b18c4e 0x131e39580cc897f 0x1d62288c7bf0199 0x5e434345378f86) (w 0x5f434f45478d16 0x1dba0bec547030e 0x49418141879232 0xfde08f83f68a8f)) (q (w 0x20c45b86830799 0xa3c17284ac8ab7 0x214453456383c6 0x5de0bb83748b57) (w 0x3321bac0830dc9 0x15141564407880e 0xa6e14d80cc855b 0x33214fc29f0199)))) (q (q (q (w 0x155c06645678ace 0x15562aa80cc8aaf 0x3322acc5590199 0x151420945d98fe2) (w 0xffe1ff80cc8827 0x332201c4030199 0x102c066440d881a 0xa8e15180cc8817)) (q (w 0x3322b2c5650199 0x218406642a5854a 0x177643f80cc8bb7 0x33230ac87b0199) (w 0x1c54066465b90de 0x1a0e34680cc8cc7 0x332343c7a70199 0x1bdc06646899226))) (q (q (w 0x1a564a280cc8d1b 0x24a234ec9430199 0x245c066469f8a8a 0x1b162a288b88d77) (w 0x332363c9050199 0x23d406646c991f2 0x1b3e4d980cc8d97 0x33236bc9b10199)) (q (w 0x1f7406646db9392 0x1c5648e80cc8def 0x33238fc93b0199 0x1e5c066437986f2) (w 0x1cae50080cc8e4b 0x33239bc8db0199 0x1f54066440f881e 0x19462a286508e97))))) (q (q (q (q (w 0x3323adc54513a1 0x112406647278e4e 0x1dc654980cc8893 0x33200ec01d0199) (w 0x279c066472f8e5e 0x9b613680cc8ee7 0x3323c4cacd0199 0x21cc06647939126)) (q (w 0x1af62a286bc8f2f 0x33215fc545057d 0x151421b479d94e2 0x15be2b780cc886f) (w 0x33207dc0fb0199 0x10b406647798ef2 0x1e962a28900885b 0x33226dc4db0199))) (q (q (w 0x16f4066402d805a 0x1e9e45e80cc8b7b 0x3323bac7750199 0x8a406646f58dea) (w 0x1d763ae80cc8453 0x332153c2a70199 0x151443c437f86fe 0x4362a2810c8f7b)) (q (w 0xaaa3dfc54514f1 0x53406642ab8a8a 0x2e605c80cc829b 0x33209dc13b0199) (w 0x11c451640cd9192 0x1b2c03b83108a8b 0x1f5620389888d97 0x3a3ecc4550af9)))) (q (q (q (w 0x13523eec27b04f2 0x13642f247df851e 0x213c2c145e58c4e 0xf961f289cc8fe3) (w 0x1d023f9c7330ea1 0x1fc0b747fb8e66 0xc6611e831882df 0x183629483890c19)) (q (w 0xcf23fec1471199 0x1a240ac5ad103e 0x1ecc338882183fe 0x205640a8a0e9067) (w 0x211e005801115e5 0x14fa339c0150ce5 0x27b413785ef106e 0x1dc405b8724909f))) (q (q (w 0x24b205bc6950926 0x101c43587450e76 0xf7435f847c8d2b 0x1a1c1a48741028e) (w 0x176c24883830d2a 0x20ba34ac4070912 0x1b0408986df0f82 0x33c0a389bb0912)) (q (w 0x1d0422a840708a6 0x1afe3a280b70d0e 0xa40fd818f0131 0x5ac067807108a6) (w 0x16b436f814702d2 0x136c22a843d0c62 0x1b1c1db83bf0d9e 0x44c09a8139096e)))))) (q (q (q (q (w 0x2dc20381470d2a 0x1d0433184910e8a 0x1d041ee86f88053 0xd2436386cf08aa) (w 0x122435f83830272 0x51c05b80290ee6 0x1cca014c4070e8a 0xefe3a08455028e)) (q (w 0xfce1f9841f0a95 0x10f609781330df9 0x1a62229c1470ff5 0x33c4c6454b9472) (w 0x29341c480168cc7 0x1afe1c183ca8d2b 0x842363c7350475 0xb8c1a242118462))) (q (q (w 0x16f450e879e868b 0x54c3d946f98366 0x1dce07b87bc8e6b 0x1e3424b81530b89) (w 0x1ad417487448f3f 0x111c23682ad05ba 0xb8c244857d0812 0x54c2e283210922)) (q (w 0x6cc3c684eb09de 0xb72174c9f90bd6 0x20cc17183050b6a 0x1e6c0c488f105da) (w 0x7fc35289470d6a 0x1d14142828b0526 0x44c40e86410ce2 0x1d9c38984e105d2)))) (w 0x27e42f581b10f1a 0x6263cf87830eaa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(12,1277980),(14,121510666362994),(16,1515552),(18,10402357290),(19,126455515504777),(20,986406528108871734),(21,102814740209757),(22,842273745229897842),(24,15503384711),(30,129758144192687),(36,100957481266341228285886534),(40,544759510679549847462585991314),(48,12148154512),(52,11409670193),(55,515044717463179285298995609736),(57,8486497689285307326664),(59,7158178969948368552070),(60,12618090917005437362198),(68,9866182799),(69,792711609139134497),(70,129207247667372),(73,409860003831472142),(88,39216688545572550453213186462837874828),(89,842269347316768798),(91,8412701704139933401202),(92,981902379061796978),(95,14563418144),(96,64987511238522682488291475),(98,64383048328715367900954771),(101,3579078225698459222047),(102,986406525491798130),(105,1012654900665982928595003260938),(108,117659959230487),(116,118477903405421912725274630),(125,1040434330542088306),(134,6863013050369298194547),(138,8296213655892576140887563882962958),(140,15772131498),(141,127001244287006),(147,12482723873),(149,1825580289944514897476308764278790),(157,14564343922),(158,66497783078335928956305556),(159,66196547657538609962229900),(160,981886983751221391),(162,247617326743392622542558830618),(163,12214255649),(166,126458267345010),(168,544749839051600474697813344396),(169,1876001),(174,199027308847139),(178,435807185773817442327222927495),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203079),(185,1053962170042286176),(187,481938491811553309),(189,1026942225639678146),(190,10201727009),(191,1058456975590146186),(193,50583642456090),(195,13087760490),(196,125908511309939),(197,4206344092544605233186),(201,80273610948643),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,1819518574713471015),(210,873793445264703622),(211,873797843311214726),(218,8412526041763293757582),(224,15637995687),(225,1179681),(229,102816619503751),(231,127007083274375),(236,1040440377788973190),(237,1026919683100868776),(238,1035927981128999046),(239,101716973510795),(240,111611974221965),(242,264949393987797704905515728930),(249,62870562861605474578579596),(252,65289669010057027776749704),(253,819734300642762767),(262,10994520702001000833034),(263,10551947470166701629462),(264,10994750418568285085706),(266,96218878451851),(275,1062978717159375020),(276,70729097265501268822294642),(277,579424854020289055635369484460),(278,1053944579064422538),(281,58829979705429),(282,14021155919491226230882),(283,1053939631262097546),(285,129206173728936),(287,24696946705),(289,127005338452137),(291,1941645),(292,56826413324833400894414988),(294,777520040665255826518918438959),(295,166029410254886),(303,792729752825872427),(304,15772114990),(308,7870322672225898957079418149060642),(309,175925417476121),(310,846779546564911218),(312,123314123386406113793802265),(318,12148154542),(319,5756041752418271371295),(320,59380809293866),(326,11437373171306787553299),(330,6368958896100904042723409526079528),(331,1504261105521393678),(332,968375087236817043),(333,100617462112370),(335,102816485367922),(336,58829979648070),(337,102816619585650),(338,100617327632498),(339,118210050547826),(340,409868250168680467),(341,950359589014364275),(342,837768498751094899),(343,66196436693305051794628622),(344,63229100089435),(346,1585320401255530513),(348,8523229028602338467990),(350,203417369329699),(351,70125667499463421895819379),(353,7969808679346279465096),(354,121508719665298),(356,21476286496),(360,107212852961311),(363,343),(368,1053962721878499375),(376,100617461899411),(387,68916778523802839649763462),(396,103916332548273),(405,2332724718724998253256490438705158),(406,194621209395299),(410,127557845295161),(414,827030392408698227363630276625),(415,118210990121095),(416,8117288054694178029595),(417,69822218379288214656778266),(418,6751774074693939879962),(426,2069018727022511956627962493747206),(429,517972787932479526),(431,117661167575174),(432,126457260597382),(441,8412710711340798935190),(442,13086613519),(444,986406529921523826),(446,435805674616520401644369838214),(447,8523422702079556730994),(448,2631803753350576706432392227539197707133485192),(453,13651108582383788711955),(455,517972787127312415),(456,12175328519691929477130),(461,128657491894475),(462,119860459298963),(463,2028466291749516060052333485350927),(464,128657491845258),(468,6509821981),(469,100617260572822),(470,1630361895557636173),(471,3691249689),(473,15772262570),(474,102816686727334),(479,14564114486),(480,102816485187731),(485,183623811153990),(486,183623811153934),(487,183623811121166),(488,183623408467982),(496,1504258906229301265),(497,1657453312712900655),(498,247617327407619541977706930210),(501,1712272),(502,65289410557456870878118033),(505,517967839459205205),(507,104584702257691367991140371),(509,12470512453668838203410),(511,118211795902578),(513,120410819158130),(515,120410953375858),(517,118211661160562),(518,120410684416114),(519,981902378457514098),(520,1425440),(521,981901281160478835),(526,1040428282691068039),(528,1540287703315832914),(530,1179729),(531,12322861938232738897934),(532,1585320401054597152),(533,53332421509152),(534,56524034345510701504708722),(535,1425454),(536,1035948325248360595),(537,73752592532275843088703636),(539,6936818044912748806259),(540,117269494288334069109948482),(542,8080493645739030790198),(543,1540279456911474710),(544,1540279456911376406),(545,1540278906820018198),(546,1558361475721682970),(548,8080642274973436698738),(549,199018786078794),(553,12214534198),(557,51132726779934),(558,123314123386405014953541657),(562,136129065463146919049809389030130734678022),(563,118211795427475),(564,1035946675981140168),(567,127558852747478),(570,127558852722897),(573,1558296054712647754),(574,1585320401323032608),(575,15089918592433411866656),(576,1558295504352788506),(579,17780554344248960965179897993931014176),(582,8117553796212875042963),(585,120410953105522),(586,14094319730),(588,12765628837499559469085),(589,97863179329587),(590,1044962119358226606),(593,67797767440828522424378892325744795677),(595,1585320401323098192),(596,16624574865262902214049809),(597,123313975794438577060413468),(598,6368939089060275454118814315561000),(601,129205167055002),(602,3023201),(604,7785422939),(605,1585320400987529296),(606,555396320233986056471815510634630354583562),(607,117279825469388432710320160),(608,465561775529117575924051373723523234676770),(609,12322888959833321889823),(610,2028471242300489109506482273075206),(611,842266599142613106),(612,17594266632209),(616,17594266599438),(617,127000774451291),(618,30790016974870),(619,950379),(621,986406526162886770),(622,194621209362531),(623,80273610948709),(635,1612345298024849446),(636,986391134678147211),(637,15503925446),(643,1753174),(644,1621353597059530792),(648,1035946121862733938),(653,58830449360938),(663,1058458625931321514),(664,1067481765285863566),(665,15906717868),(666,1058465771683012754),(667,1053944573896114224),(672,202317387923503),(674,7416419864085382987921),(675,1414180314733232159),(677,684626314170916880),(679,8412701696994047139994),(681,14630494238),(682,16376283250),(683,16376021106),(684,134154512908402),(685,55497297290311987246705485902222974994),(689,6368961373795883984928796530057262),(690,16443416690),(691,16443154546),(692,7895909108658951815200),(693,8634058090386116837402),(695,115461137514610),(696,6752183951195412414550),(697,96768768655499),(698,1842027226665984034),(701,968382783818088598),(703,15503909065),(704,3813882065300745560858799776979027927192846367),(708,1058442131310518411),(709,14351864145614343323654),(710,58830046756912),(711,14499438098204019736582),(712,14647012050793696149510),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,3449143),(718,59380137844768),(719,3514655),(720,3547451),(721,876636),(722,463901001343385614),(723,851283145185796126),(725,61057211016662830317445259),(726,3383583),(729,963869287847886934),(731,981838050449686558),(732,14499591248083033849922),(733,128657490968618),(734,15369388146),(735,65288783476248604570755208),(736,1058466873409683661),(737,3186987),(738,6510313504),(740,3350827),(741,990895282450432033),(744,303),(745,2951812344557387202574),(746,3547439),(747,420),(748,7158178972145177116786),(749,986406529451376754),(750,115461271773298),(751,3547447),(753,3383611),(754,517973337956999210),(755,13208332681418425950255),(756,80273610948638),(761,3547457),(762,416),(763,25840670990362),(764,3219787),(765,10551929453568162258958),(766,1035908187906162790),(767,428),(768,15052993570294320398402),(769,1040432130981044275),(770,1026940025743884441),(771,702641815480746012),(774,481935193276809230),(776,3514715),(777,3514703),(778,120410818691186),(779,35365286459720864111280180),(781,986403780672577675),(782,3514711),(785,3383643),(786,3416411),(787,424),(788,11437373169657520209951),(789,2028478672963555933725056765018140),(790,436897547064442894),(791,10551929453568162258970),(794,228704928890912),(795,396364600662482975),(797,3357699279667662995487),(798,481941791085092944),(800,3959832602),(801,3481959),(802,1288055334098952214),(804,3874208114831176294440),(805,31738066224962816010682402),(806,3416427),(807,3481963),(808,8523233532751855820915),(810,986400482137440410),(811,7181303856),(812,1504258906900848714),(813,842273746773524594),(814,15089887043596923052066),(815,3449203),(816,9664077854),(817,130872971697813208642543630),(818,58830046847058),(819,29319698112917294823981070),(820,1012735900393173226457181380626),(821,64986551913254707258335368),(823,17594266632214),(824,3959767066),(825,564565645203929936007949082760),(826,71334740861516985543000203),(828,10551947470165694996502),(829,100616656593031),(830,183624683593798),(831,10551974509357457203214),(832,2170465435547780508135207559380998),(833,14430150770),(834,129208119345182),(835,986407080079966322),(836,94909679841768689114169403),(838,986399381619105906),(842,7018293122932747845498288541982746),(843,981863890114289680),(845,55497419007053436558229601451265015874),(846,120410953130098),(847,6863013045421294633075),(848,2730433400723600564246),(849,684627416971264024),(850,118209782366361),(851,96768164479022),(854,98967590600800),(855,990894732291956769),(857,262161),(861,12550840434),(862,70730241085215083955568755),(863,183632065593414),(866,6899902034917157068915),(867,100953976718276478393655383),(868,69823878775441226970185842),(869,58639839069350577686233202),(871,986407080079450226),(872,93468018196512),(875,134155117191282),(877,842274297670066290),(878,115459191160925),(881,53332220182560),(887,127005875183751),(890,995413728706117746),(891,846779546565165170),(892,125906565120114),(894,819735405792378934),(896,837749804301860922),(898,59378997002272),(899,828762948562706567),(900,14315123807345938333762),(902,981864992377716826),(904,80273610948704),(906,842274297670320242),(908,63229100089386),(910,25840670990358),(911,945858188544196722),(912,65288746528717261354746001),(913,2730433392477196206094),(914,8412701704137785655410),(915,120408805367922),(916,117570471193471488694116358),(917,120409073803378),(918,3959832618),(919,58639839069350577887559794),(920,57179973746720),(921,6510280736),(922,1876016),(923,12282404978),(926,1035926881885814886),(933,828762947018973298),(934,15503581353),(941,6863017558368448749683),(942,8670956121169920614514),(949,517970588104065111),(952,10403078258),(953,7932937721842857205875),(954,71032509456158976296632434),(955,7181451306),(956,15385386260885707923482),(957,23689822240),(964,58639839069354975934070898),(969,107214867447922),(971,842273747041992818),(974,68916815462319288170643570),(977,6774587281134563412350251209130054),(978,6899902032168378056819),(979,14295908466),(980,8670879485751904821262),(981,183624952004678),(982,202317119627312),(983,3357573164581626568726),(984,247715573772009497),(985,393248),(986,53332421574688),(987,7181500496),(988,837722313356206107),(989,8412692696941886718105),(991,1103484175300837491),(993,7181443120),(994,2028466291749516060052333485178886),(995,116009685147786),(996,123615100291544634567647238),(997,58827831918639),(998,385056),(999,12617969311018801094687),(1000,7969930299079226622057),(1001,123323420558933362301485088),(1002,8634062633022300176498),(1003,3547423),(1004,134155989352537),(1005,6979977264),(1006,8412526042863006523531),(1007,517946396499173398),(1008,15772180650),(1009,129205704024239),(1010,8634112156672665083962),(1011,8634112154473641828406),(1012,12618090908207934595091),(1013,2028456387322249135360833805762570),(1014,968374537145409671),(1015,1044962120431952007),(1016,21140242540),(1017,102260487438368),(1018,127558852468911),(1019,963850593868234838),(1020,3514721),(1022,12214272054),(1023,3481935),(1024,235850210787342),(1025,707150362641645626),(1026,3416379),(1027,463901001410535438),(1028,3481903),(1029,216198623187435534),(1030,14765744323),(1031,15704367200),(1032,3449175),(1033,2080555025),(1034,65289926719456031157772305),(1035,3416445),(1036,1026919682966642856),(1037,14430003350),(1038,63225878470682),(1039,3383631),(1040,9529860139),(1041,14905446625006609326090),(1042,15503745190),(1043,47834259308566),(1044,1053968764360220768),(1045,981870487116439579),(1046,202317388062767),(1048,13356496678130075566154),(1050,842274297670213779),(1051,3481969),(1052,233653200879664),(1053,14631010397),(1054,28723388447),(1055,96768432914478),(1056,6494024117452704669832),(1057,63778922627104),(1058,102816753819802),(1059,13087424545),(1060,123314123386405015691821122),(1061,58830046486560),(1062,1062978719373934731),(1063,59380607606816),(1064,15771852939),(1065,15771754635),(1067,103915594293390),(1068,1630361895087595567),(1069,409860003831472150),(1070,14698438810),(1071,25502244956),(1073,202317320814640),(1074,3449191),(1075,59379802308640),(1076,128105655492774),(1077,120410617782426),(1080,100617260679225),(1082,1630361895557619754),(1083,48384350666774),(1088,1657453312712908830),(1089,53332488683552),(1090,12507189738243388162054),(1091,792729753094307879),(1092,1053963273782313164),(1093,127558852591655),(1094,163425616307353245215308726278),(1095,12323397936960361390094),(1096,183624952004622),(1098,68916704768357243251392650),(1101,1657384043413250121),(1103,193520556802080),(1104,202317321011297),(1105,3579064707751946223647),(1106,202317388120161),(1108,129207314759834),(1109,1035925232752582790),(1110,102816485294234),(1111,128105386918038),(1112,66496823744058005491163275),(1113,12323397936965059477518),(1114,1441278887372185632),(1115,1504246260704862239),(1117,127558852722888),(1119,8633859946850014077069),(1120,6510313560),(1121,1585320401255899168),(1126,458784),(1128,7158129430352400441490),(1130,116010826260627),(1132,15503646889),(1137,15503794342),(1138,1040450275608019079),(1139,129207247388810),(1140,202317321011280),(1141,66194370657973198062354454),(1142,118761684885527),(1143,103916131229846),(1145,208914994782300),(1149,972895730301067417),(1150,68916852234211894783967389),(1151,193520556769312),(1153,7158178974346951868550),(1155,1058466873409249419),(1157,7564079388915934544008),(1158,1058449279075721355),(1162,58830382399520),(1167,8412710713539151020189),(1169,846779546028318867),(1171,1044962119358202024),(1173,127558851551271),(1174,1026940026482163906),(1175,10551947455322220896270),(1177,3579064692907532607510),(1179,103915862761628),(1180,873796744135131270),(1182,1035946125889290374),(1188,1040432681274695830),(1189,7158124910807975280774),(1190,15906611372),(1191,11031603344631304355874),(1193,129205167014042),(1194,15503319175),(1195,1040450275608436886),(1198,1035927976296177703),(1201,9664061455),(1202,1504258906229702670),(1203,13355929156954108542991),(1206,31738066224965565326655522),(1207,127007955665030),(1208,53332488618016),(1209,8412557571359201657000),(1211,85221816000646),(1212,7158183480145401471146),(1213,126449676247070),(1214,98967590600734),(1216,1026919682631073959),(1218,15503507527),(1219,995415378779332754),(1220,1053962723422060682),(1221,842269349196808334),(1225,8634062633022300250250),(1230,15704367134),(1232,127005405601927),(1233,792729753027223687),(1235,6494042137350181625991),(1236,788223404620783751),(1239,990912328102027403),(1242,8117553796211801292946),(1243,117570471175457090184601610),(1246,1288055334031802390),(1247,119853277749278),(1248,990912328102273181),(1249,15503532198),(1253,68915671629080378624761991),(1260,14832845001),(1261,66195846802871445708161179),(1262,1058452574858985606),(1263,1026919682631098536),(1264,828762948898177171),(1266,119853948862539),(1268,11437373169657520111647),(1269,6442835983),(1270,21475221536),(1271,1450016),(1273,101716705263788),(1274,287),(1275,1414162721943052317),(1276,413),(1278,29319808793396580555415574),(1279,35365286531782855188946978),(1281,432),(1282,15052993577442286829634),(1283,15771992107),(1284,129207314538635),(1285,6863017558368784269427),(1288,1414224295198384181),(1289,17044175241230),(1291,202317321011248),(1292,310374242490502703344517289643383903584392),(1295,1058448728715903022),(1296,247614909629780805311978291224),(1297,129206173704365),(1298,1504258906900848654),(1299,777516413888008653463013933100),(1300,884828),(1303,369),(1304,11843219555326370250783),(1307,58639839069354975732777094),(1309,13208332681419566800943),(1310,1115127104275570395223909618900013957127421958),(1311,1825580289944514910987658006249487),(1312,127006882062511),(1313,517964540790104090),(1316,824258249557745814),(1317,183624951971854),(1319,8043744286519219970071),(1322,15571148995),(1323,846779545893945483),(1324,66498483964537087903039633),(1325,65288783476248604570755222),(1327,842259452384034912),(1328,62870046285209169762017416),(1329,1026922431410167961),(1330,14497112150),(1331,7859141725703172726934),(1332,111829881506892948957519927),(1333,1053962166686457949),(1339,8486470663287348846742),(1345,56825306493165181198278796),(1346,1277985),(1347,126450683093025),(1348,657601420891791393),(1349,842258351462817825),(1350,15772016779),(1354,12766200791903456444442),(1355,13355960682153648021546),(1359,93469629595694),(1360,1053963273782313099),(1361,14497276099),(1362,990912328303599755),(1363,166029410222094),(1366,129205167022126),(1367,129758144446673),(1368,1711496515891724378),(1369,15385638519639512858650),(1370,118761685377159),(1372,12765561280206010277919),(1374,14630469665),(1375,15704342561),(1376,252219173399379990),(1378,65289927079803932852248712),(1379,21475295279),(1381,11476099122),(1384,202326045106223),(1385,127006881996969),(1386,127008022847623),(1387,335),(1389,68915745429563624255717533),(1390,53331682918429),(1391,56630755123222),(1392,175925618794525),(1393,3221479453),(1394,846853145309220564801958363154),(1396,1504242962169978911),(1397,11677196303),(1398,11141234737),(1399,1245217),(1402,202317320814639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575694,get4 s2575694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a423f889b1409 0x1e343b3871309c2 0xa4c363879a8527 0x184c3c685c50646) (w 0x54c0d981ad0bfe 0x194c0c485b30527 0x6b439e89f90bd6 0x89a0c4c1b30362)) (q (w 0x1cd2113c4ed0362 0x1cb2174c42f04de 0x6c43aa82ed940e 0x89c3fa8745051e) (w 0x89e0c4875509d6 0xf9417187d90851 0xa3c0f282cf02a6 0x1fd427e8745036e))) (q (q (w 0x1c4c27584e109de 0x17fc3fc81890ece 0x177c26b85610942 0x89c3cd85a31406) (w 0x626174878d0eaa 0x10bc3fa82930e79 0x16f42d982850f96 0x194c3c186d70df2)) (q (w 0x168c4fc84970bd6 0x6b43c684eb09de 0x6243aa81b10366 0x16f414282ec844f) (w 0x6c40c482270f36 0x121c45041898eaa 0x13843e18733113e 0x194c3c687670e26)))) (q (q (q (w 0x25f441e87f913f2 0x6b4276803d0f36 0x6243c681b10366 0x1c4201ec2e902a6) (w 0xb5c21f41539512 0x15402f81568313 0x6b616c840e80ab 0x1baa0d8c18d1161)) (q (w 0x1bcc34587b707ce 0x1a6434b847c8367 0x5c402a8a84844f 0x218c25a82b480ab) (w 0x104c00e429387ce 0xba601e8346856b 0x2252176c03d0f75 0xf40094305807a))) (q (q (w 0x3e01e800e8027 0x24b2004c03d0011 0xf40bd4347807a 0xf9601e891e82f7) (w 0x76a223c03d0c09 0xf436441db807a 0x12d601e8972890f 0xdca270c03d1395)) (q (w 0xf43924373807a 0x13b601e89de89d7 0x298a277c03d0a9d 0xf450c454f807a) (w 0x6d601e81b48b67 0x23f22dac03d0f39 0xf456d45bd807a 0x1a5e01e88188c0b))))) (q (q (q (q (w 0x2602115c03d0455 0xf418346b5807a 0xe0601e8380860f 0x1f721bfc03d06fd) (w 0xf433946c7807a 0xf601e80b68ce7 0xfea05bc40d1311 0x209c20a80ad110a)) (q (w 0x11403f834f15be 0x27fa056c4d10cde 0x168c46687b3083e 0x2cc0e143fb89ae) (w 0xbcc27083b48167 0x2b5c3d546c9835e 0xc9e3b18329064e 0xc161c983050911))) (q (q (w 0x13b2194c90d146d 0x222237cc6c90396 0x48c0b54713896e 0x344069472580f6) (w 0x1341aa40d1864e 0x199c052802306d2 0x20c45189330c5a 0x1baa011c32707ba)) (q (w 0x22069c6b10f62 0x33c56041cb8396 0x6742b8817910e2 0x1a9419984350d46) (w 0x44c2f48495081e 0xa8c0988135025a 0x25c0be88cc82f3 0xb8c17a81f103ee)))) (q (q (q (w 0x5e401686db0012 0x5240a58315062e 0x9e44d341498dee 0x86c270819e8297) (w 0xff41744179844a 0x17a44a58aea82fb 0x63c03741f780e2 0xd56205819e80df)) (q (w 0x211a062c4010189 0x17ec39d4369802a 0xecc17443fd8dca 0xba41bf89568803) (w 0x23941aa44e19036 0x13ea1aac81b089e 0x113a2b8c8e506ba 0x206c1bf84e107fe))) (q (q (w 0x9bc4b187a886ff 0x3a04dc09b084a 0x26a270c8d90e6e 0x3c4e181e903da) (w 0x2a14427409b90a6 0x249c2ab850302a2 0x138404d81ab0ace 0x147421785270772)) (q (w 0x88c10e82250dea 0x344288053072e 0x4ea029c37f0766 0x14c0cf83550816) (w 0xdfc1d985711036 0x26e36481ca80a7 0x6540cd84f70e2d 0x5461a288cc8277)))))) (q (q (q (q (q (w 0x132c21c83670541 0xc9c3f541ab864e 0x7b64f08a0a8397 0x894292805f12a5) (w 0xc840f1829480bf 0xa562f985a10646 0xd1643b83c70dc5 0xb540d181bf0b29)) (q (w 0x68e19380e50c52 0x2821aac0ed06e5 0xeaa1b9c3d304ce 0x302152c0eb054a) (w 0xc9c340437f8816 0x132e19385908757 0x1652001c3270005 0xc9c2cb44e1864e))) (q (q (w 0x155e193870889ef 0x16e22b3c3270c01 0xc9c2c54571864e 0x163e193858e8b17) (w 0x185a2c8c3270cd1 0xc9c2c04595864e 0x165e193869a8b03 0x1f222dcc3270c55)) (q (w 0xc9c4464601864e 0x130619384c08c2f 0x12f2315c3271409 0xc9c4db44bd864e) (w 0x199e19387288c5b 0x452095c3270255 0xc9c51f4115864e 0x1176193845c8cd3)))) (q (q (q (w 0x2882340c3271479 0xc9c424469b864e 0x1a9619387d28d47 0x792251c3270945) (w 0xc9c13841e5864e 0x516193814484e3 0x119221cc3270871 0xc9c0564465864e)) (q (w 0x5260a48796815b 0x17ac08985ad02d5 0x10bc1338262864f 0xad615a89868b5b) (w 0x1d2436081770e81 0x1bac56e86b882ef 0x1b6e20384888d93 0x185a153c2a70079))) (q (q (w 0xe2443a85150462 0x1c2609984ee8a2b 0x26f238bc67d0d45 0x1fa4334472993ea) (w 0xc0a39ac079069e 0x19ba39ec3010096 0x4423a2c641059a 0x762088c2fd088e)) (q (w 0x1e4c0cf47558442 0x1d9e07286e48ec7 0x33c3b3881b0a0d 0xa3c2eb859b05aa) (w 0xcbc28081b70e02 0x5fc1164767833e 0x1cec116ca4102ff 0x67c198832f0ece))))) (q (q (q (q (w 0x1d9c11687628ecf 0x8b60cf8331065e 0x20940db85d104a9 0xcbc520842f06ea) (w 0x1ad22e8c19f03fe 0x2954280821303de 0xaba0ecc32f03b2 0x4d425b41ef87ba)) (q (w 0xcdc19c885d101a 0x1252157c19f045a 0x33c16a429f853e 0x1fdc2cd85491036) (w 0xe3c33285d70a36 0x5c0db8389053e 0x7fc3aa81d90a02 0x8b40cf832f0666))) (q (q (w 0x1c4424b85d10dfa 0x67c37282af0e1a 0x9bc3e1818683b3 0x10bc198817f0e22) (w 0x206c3fb417f833e 0x167c26883fd019e 0x290a0c3c5e90bfe 0x494338422d899a)) (q (w 0x1dbc110829f8e02 0x7fc313864f152e 0x7642fe817f033e 0x40c0ac42218e1a) (w 0x2a8c49e830b0612 0x40e199801d092a 0x1fdc07286a315bd 0x9c4355818d0206)))) (q (q (q (w 0x1264154860709ee 0x1f8c37e80170712 0x184426f8193085a 0x5fc2ff87f91186) (w 0x1c340ec85fd033e 0x1c4438681ff053e 0x1fc03d86930442 0x67c372819f00ea)) (q (w 0x1d4423819e80eb 0x40e0a287b280eb 0x1c4426f81930c0e 0x21720a2c19f108e) (w 0xbfc23981451006 0x21720a2c19f00ea 0x67c03a81450226 0x1d4012885c828b))) (q (q (w 0x51438081ff033e 0x44c544816a80eb 0x1d42ff859f10ba 0x5160cf87110bd2) (w 0x6361a788010bfd 0x13642168a89030d 0x17f41c481ff0a36 0x1f8c00b807503b2)) (q (w 0x514386817f033e 0x1d433f86e482ff 0x5fc38085ff0b3e 0x1d940cf81450e1a) (w 0x88c4264075833e 0x61e22a86e282ff 0x25b20c9c36f0d35 0xae44a4419f86de))))))) (q (q (q (q (q (q (w 0x1fc1a983d083b3 0xd9c2c584388443 0x11dc1e583cd003e 0x3a2111c725023e) (w 0xdc16140e98b1e 0x2ae43bf429f81e2 0xabe25386eb0ea2 0x164c333862d1425)) (q (w 0x81c10081b90376 0x280c2ea825104a6 0xae61ca84ee8403 0x25a161c3971445) (w 0x2bba184c09f0776 0xd640fc433788da 0x1b403582e90012 0x2ad404c40098016))) (q (q (w 0x42408780c90012 0x3c401b8337053e 0x5c45778a850386 0x7e6543878e8013) (w 0x2bba19cc5310785 0x1a5a1acc1c3006e 0x98e131826503e2 0x1a5c2978657157d)) (q (w 0x98c13381f113e6 0xba448580350612 0x32419f8ab508a2 0x5c414f810f0212) (w 0xd6400483d30016 0x2bbc07881c3150a 0x1232004caef08da 0x26bc0a940358812)))) (q (q (q (w 0xd65428009006a 0xadc18e8201085d 0x7fc2c287df0b56 0x1cb4336816302c2) (w 0x1bac14789f90c82 0x49c542870f0f16 0xd243e840f18386 0x1c413383cf0a86)) (q (w 0x7e2084c0990142 0x175440382531116 0x2b2c03142019406 0x194137820100e2) (w 0xc02100c1c3150a 0x80421785ab03fe 0xf74084837b06e2 0x280c32986130b42))) (q (q (w 0xa3c07889f90bfe 0x54c032812702e2 0x2bbc01d8a850012 0xbe408740f18386) (w 0x5c4078814701e6 0xec25782ed0922 0x70c577884707ca 0x54c09980350dea)) (q (w 0xfb2078ca850012 0x3b406183e505da 0xd425780f1002a 0xd60e18a8515de) (w 0x6c40ad80c70631 0x120c22640f180ca 0x26404b837101e2 0x4fc17682e90076))))) (q (q (q (q (w 0x5c4032805b072a 0xcc40e18a8515de 0xf9401d86728213 0xaec09e413f895e) (w 0x1024060813f02b2 0x5c408481530186 0x70c5428aef0012 0x4bc0a940c18662)) (q (w 0x2a1401a80c10266 0xdcc12940358012 0x280c30985d5079e 0xee41f440c18bfe) (w 0x4261b88035155e 0xf4c08482a1157d 0x4261a48035157a 0x2072097c3ff0899))) (q (q (w 0x1134211813f8682 0x566064812f02e2 0x16fa100c25b085d 0x256363809503be) (w 0x12041c4851f157d 0x55c1dc811300ba 0x25c01d810107d2 0x2bbc0b88085012a)) (q (w 0x2560e18a8500ca 0xabc296841b0325 0x20b425c826f0fb6 0x83c37686eb0aa6) (w 0x167c3088095085e 0x27e42ff86310ca6 0x3fc55e83d3086a 0x49c004815315de)))) (q (q (q (w 0xad41f78451019e 0xd40848337089a 0x240a9806502b2 0x51c09381c3150a) (w 0x2bbc084833711f6 0x2540768450812b 0x2565778109066e 0x28404c814101e1)) (q (w 0x1c4403842e812f 0x28404c82670d8e 0x42603280c70202 0x113c17480bd14b1) (w 0x56607680c308ce 0x6c418c81410139 0x51a0c9c06500a2 0x4260b880f30212))) (q (q (w 0x114204bc065012d 0x5041b081570212 0xec032846d03f2 0x2a140048153012e) (w 0x2540e18aef006a 0x9f40c9410982e2 0x11440ee810104ca 0x3c402e836111f6)) (q (w 0xe401d8109013a 0x2bbc2368035012e 0x2a14004815300ca 0x3c60b880950386) (w 0xd407889d900e5 0xd82039caef08da 0x3b4061845107da 0x2a140e1846d00e6)))))) (q (q (q (q (q (w 0x2afa039c00915de 0x4c11c86650a46 0xfbc05e81550582 0x2b14227810b0072) (w 0x2af406180ed02e2 0xef41d8846d006a 0x119c00a82e900da 0x11ac1f640bd8922)) (q (w 0x2f4236815881e3 0x3b400a817101e2 0x2f654281c30186 0xbe415f81c10d3d) (w 0x51c078c0f311f6 0x2f4093881d0213 0x2af40928035003a 0x1eaa0acc035024e))) (q (q (w 0x148c34d838306ce 0x149c29686130abe 0x17fc25c88c103fe 0x424147872d1452) (w 0x1bb437584d3157e 0x2af409380ff02b2 0xd400e8491017a 0x64a084c073086a)) (q (w 0x32408580510582 0x5c4079844f0826 0x70c5428095006a 0x42400480bd02a6) (w 0x25e080809682b3 0x5c40648413089e 0x2405e8153012a 0xd408481c3150a)))) (q (q (q (w 0x5c40ac8147027e 0x2f40a98065024e 0x4240e18a850012 0x4fe219812e8203) (w 0x42c09f833905d1 0x8f400782c70582 0x27429280390076 0x1440a0805d0132)) (q (w 0x2540b8815700aa 0x19401a843514ca 0x2a1400480bd02a6 0x14608081090386) (w 0xd404a8171012d 0x70c00480bd02a6 0x15654280510212 0xe405081f1021d))) (q (q (w 0x91433a809c80bb 0xba402e800f0632 0x5c402a845106ae 0x1cc21a8a65012a) (w 0x2405e815300ca 0x32406381090386 0x2c202aca8500a2 0xec00782e90482)) (q (w 0x50404c809d0072 0x31c06480550b96 0x54c032810900a2 0x10d45328a850386) (w 0x25401a800902e2 0xd6577846d017a 0xec1bc805b14c1 0x21ac1aa83e502a6))))) (q (q (q (q (w 0x4d420386db0bb6 0x2a14577800902e2 0x14601a83690386 0xdfa02ac01d02b5) (w 0x54c2ec812d0186 0x2a1457780350012 0xd402f805d86d2 0xe041ab81f880e7)) (q (w 0x7d417682e9100e 0x5c405083c304ce 0x10bc0a4814706d2 0x1abc06480710b56) (w 0xc5c18a800f0072 0x144031801d0b96 0x2a1402e80650262 0x2560e18aef006a))) (q (q (w 0x2541e9826f0c19 0x1cc55f8abd0a66 0xc5c03885ab085e 0x144031801d0b96) (w 0x70c02e80650262 0x55200eca85006a 0x1632031c0c7062a 0xe242e980830aa6)) (q (w 0x210404c826707a6 0x164217800f0072 0x2af40ff8219043e 0x18c0398abf00a2) (w 0x17409881c300ca 0x5c401a8aef150a 0xe41cd8098812b 0x3c18b8054812f)))) (q (q (q (w 0x25400e805b012e 0x4c4032807300c6 0xd40b8805100ba 0x760e18a8515de) (w 0x9240a9813114ad 0x240b8806b062e 0x70c5428aef006a 0x343d2801c80a3)) (q (w 0x7601a8a850262 0x3c00e80f30e41 0x5c457781c300a2 0x2a140988063066e) (w 0x760b8803515de 0x26413383d30cad 0x89402c8841157e 0x18c0078039003a))) (q (q (w 0x2bbc01a81710262 0x3e02881c3150a 0xe433581f10b65 0x30c03181570026) (w 0x3c0a9812d01da 0x2bbc01a800902e2 0x1441b481c3150a 0x4c14e80c4801f)) (q (w 0x30c1f6803905d2 0xbb4339812d01da 0x3c032806d02a6 0x2a140e1836900a2) (w 0xd4004817115de 0x19bc47681828013 0x132c3048390801f 0x11041b28428803b)))))))) (q (q (q (q (q (q (q (w 0xd6252862b0d46 0x1802028c11311d5 0xa3c16a405580fe 0x37421d859080b3) (w 0x18e109842e80bb 0x10ba039c98b085d 0x2b43c2409595a6 0xa1424d40978e16)) (q (w 0x6f451d82d50133 0x2c61a284d08143 0x1e3a05ec4030f4d 0x1ba2062cadf0162) (w 0x32637386f10ed6 0x3ce062897b10ed 0x1ec0b5804d0319 0x19f41ec84210656))) (q (q (w 0x38c3eb88110ffe 0x175c31388830dc6 0x4061a78adf1406 0x296a084c7b90efd) (w 0x39402c410b85f6 0xd3c33e858080b3 0x40209fc89f07ba 0x3943a180e50df6)) (q (w 0x17438b889e8283 0x3ce0a080f282b3 0x13cc2c584e50aad 0xe344b284d900fe) (w 0xf7409f867d0fd2 0x4ec44f834f0cb2 0x1ecc2b183208283 0x17d440289f90bd6)))) (q (q (q (w 0x1d241c7873e82b7 0x64e3e6815a8307 0x6c60cb819504a9 0x1e420e0c2631291) (w 0x1c3c3c581dd87f6 0x7c62a985a283bf 0x7920fac3dd0d91 0x174351420f8316)) (q (w 0xcb427b863e80bb 0x86609187c48427 0x1c40e981d90381 0x167c337816b019e) (w 0x115419e41c18bfe 0x14941d9839c83b3 0x19c414281ff081e 0x33c1a142398a8e))) (q (q (w 0x1ebc30185468483 0x90433c85af100a 0x14c2834241824a 0x10ba029c0cf01ca) (w 0x10aa0e0c5f70382 0x18b42c9424987ba 0x17cc3b088b484b7 0x139c29f42659406)) (q (w 0x129423e427d89ca 0x1174352429f87aa 0xabe14f82eb0b32 0x1b8c3eb861303b1) (w 0x13ba0ecca030bfe 0x1a8a15ac907060a 0x1fc3188601053e 0x134405889f90cde))))) (q (q (q (q (w 0x1ec03f8680856f 0x1ecc268827304ea 0x100c3b8871e8577 0x290421742bf8c2a) (w 0x122415c817c8583 0xf7c0ec417d8266 0x139427388a483b3 0xbae0cc872c8573)) (q (w 0x17ac08b874515c1 0x3840b642ed93f2 0x146028866e85f7 0x19ba180c195049d) (w 0x141a02ac4d100aa 0x221c21743058db6 0x199c3c085928613 0x1ec0b5432d824a))) (q (q (w 0x10c43b98710866f 0x81429585168673 0xf74111889e840b 0xcfe07280ac867b) (w 0xd060c681670159 0x1fb416f829b04c5 0x1a02131c0f703a2 0x1ecc03d827504e6)) (q (w 0xd1614d8a488687 0x68624a8aa10341 0x1dd2066c0cd04c5 0x23fc44f84550922) (w 0x21e043842e86ab 0x125c3da8455001d 0x122c2c584be801f 0xe0c02680a501c6)))) (q (q (q (w 0x17ac2398341015a 0xd0608989f90cda 0xf441d2804d0039 0x139c2c1401d92ca) (w 0x2ac334435989d2 0x76a1b0c4d509a2 0xb7416f829b038a 0x183c4088ae48537)) (q (w 0x474300801d0c32 0x141c1a7816102c6 0x6c1a141618012 0x24e3a082bb0126) (w 0x1dfa0b1c07f0685 0x1d44387878b0126 0xd9651782b88127 0x90445a8a31085d))) (q (q (w 0x9063a887650efe 0x22d2192c2750649 0x27e40e985eb104a 0x1d3a1b8c7cd085e) (w 0x188c22243738856 0x33c1df8631089e 0x27f440e850708fa 0x32e09280cb092e)) (q (w 0x9cc07082e50659 0x1ecc15d88cd04ea 0x32c385873f103a 0x24c1ee837306ca) (w 0x23a402440cb86e2 0x17e42b8836706de 0xf742158264824b 0xb9c19242418482)))))) (q (q (q (q (q (w 0xbee03f82fa84cb 0x1d3c3c0870b0575 0x14c1fd8786864b 0x1cfc3c0870b064a) (w 0xc9612080cb0492 0x1d0442d805303b9 0x1d44387878b0efe 0x32e0658241064a)) (q (w 0x72120c2f30531 0x3d4288401d8c26 0xd9c2c8805481eb 0x4741578461097a) (w 0x9d4139861f0242 0xc8414f812502a2 0x10643c0870b0f66 0x17fc30986e312e2))) (q (q (w 0x17ac289813f0a26 0x184c4fc86530c62 0x15638585ff0c3a 0x135c19085030669) (w 0x11640a0411d8f6e 0x4743c341418a0e 0x1b8c2f5845500aa 0x1d3c3c283dd13f2)) (q (w 0x5b202ac0cb0492 0x207c31c87d7111e 0x85411542998c62 0xbc2bd42158d8e) (w 0x1c3407b81d104c6 0x72115c0f5151a 0xd3c06e80e302ce 0x141c04b85ff02a2)))) (q (q (q (w 0x10bc3a785130456 0x763c2870b0f9a 0x1e1c385878107f5 0x32c02a8249003a) (w 0x4240a88750803b 0xf741b9401d803a 0x293c1a188b280ab 0x38422a8613019e)) (q (w 0x1cfc37185ff0576 0x924385878107ba 0x74049801d00aa 0x24e1378730803b) (w 0x17ac00e885d1169 0x32e0e0811313f2 0x13f42808033115d 0x8ec1cc89dd03ae))) (q (q (w 0xce46c87270e6e 0x1e5415b816702a1 0x7062eb88650276 0x13da080c6a30201) (w 0x19bc03f84c50716 0xeb422e80d102da 0x282422f87590fca 0x3c438086a90086)) (q (w 0x1bfc3a984310ee6 0xf74371845512e2 0x175c32f85ff0b3e 0x1874432864d0282) (w 0x10bc20c86310c26 0x27e42ff85d70bea 0xf743e689710dc6 0x1d6a021c4730eae))))) (q (q (q (q (w 0x15d431540d185ee 0x1adc135845f0f66 0x1154078811d0e36 0x17ac1ee87330572) (w 0x3c62e289f90ca6 0x1dcc0788a0913b9 0x104400e80cb0862 0x184c21384d081e3)) (q (w 0x5b60e081418bfe 0x13dc14f83590201 0x1fa40a0807f00f6 0x27e43368631069e) (w 0x5b40ebc5ff0c3a 0x141c2eb88650276 0x32c00e804301e2 0xa1401082dc8087))) (q (q (w 0x33c49e83ef0aa2 0x862eb865f09a2 0x1c0c0eb80bf14c9 0x10e06580430eda) (w 0xc0a05fc6cf0341 0xa142ae81130fe2 0x3c624a85550912 0xd5422a8491017d)) (q (w 0x3d42038733113e 0x18c400e80430196 0x164435140bf93f2 0x1cca06ec67d01ba) (w 0xf741a780ad02b2 0x27e431887530eae 0x219409d85ff0c26 0x37405641598bae)))) (q (q (q (w 0x227c15c81c1069e 0x5640a083dd0e66 0x219405f85070276 0x175c31886530c26) (w 0x32c23989f90bfe 0x1dba021c01d0086 0x5142928491122a 0x4400a8331101a)) (q (w 0x10e00e80430016 0xc1c35083490d0d 0x21ac1c180cf01ee 0x2fe203848f09d6) (w 0x1c43d988210e31 0x28243c888290042 0x1f3421783390ee6 0x10c065878f003a))) (q (q (w 0x13d429d83ca8043 0x7b424781b70706 0x2824383871111aa 0x14142dc40dd84ce) (w 0x217c279838707e6 0x3743c888291062 0x5441718113022e 0x1f3421787b30642)) (q (w 0x19340108507069e 0x175c2fa861310ca 0x27e42f5866d0bfe 0x7423980cb0f1e) (w 0x86021878b0ea2 0x16542dc82b313ed 0x32e20f83db07ae 0x74c20e85730e21))))))) (q (q (q (q (q (q (w 0x37457a842e81bb 0x1034065886304ce 0x12442ae86990d12 0x20dc42f8583047e) (w 0x17b42f785e3102e 0x1e4440788b50bd6 0x1d943a884730066 0xb0c4a640cb8f16)) (q (w 0x11240bf89b5096e 0x101c06687110eba 0xb64042825e819b 0x1a6414a80f71272) (w 0x99c13b827314ee 0x210c433867705c6 0x3c42ae84910b06 0x33440786d70926))) (q (q (w 0x3d4203878b0596 0x3363a88765029a 0x27ac05f832713d9 0x1d9407a80cd085e) (w 0x16240ee40bf8196 0xb7c14d81d1033a 0x1ac434c82f90e4e 0x33c06b842f07c2)) (q (w 0x17fc05687cd0c26 0x32c3c780bf0a0e 0x1d94387878b0042 0x8600e84730086) (w 0x128a021c3610cdd 0x1cd427b832b07aa 0x11643f4882700f6 0x3942fd862f05f6)))) (q (q (q (w 0x1d5c39c80f3069e 0x27e431887530dfe 0x2b62ff861d0b3e 0x3e205fc79902b5) (w 0x5440d8aa308da 0xd6415b40cb8016 0x3364fc866d01ca 0x38c300833709ed)) (q (w 0xa7c15b86a30fd2 0x1d1c3a180f3069e 0x27e4318813b019a 0x21942ff861d0b3e) (w 0x2b628380ad0bae 0x5aa06bc2771029 0x167c17d83430c02 0x65406640dd8bfe))) (q (q (w 0x128400040cd80b2 0x202c296889f06de 0x9bc2ce82990046 0x621a80830126) (w 0x1041f283e900dd 0x2d4076848910d6 0x10240f7844f00e2 0x1bf2011ca0913ba)) (q (w 0x10f40be84890812 0x2b54011817707ca 0x4217857f0e9a 0xefc1ee80d70d1e) (w 0x32c278801d0df6 0xdbc28440018042 0x191c01187590f6e 0x1d3456a81250afe))))) (q (q (q (q (w 0x99444f842f0942 0x1f34348829f08aa 0x11cc3a987f307ba 0x18c42f580cb09e2) (w 0x17fc30989f90ca6 0x40ec801d0042 0x144c1b281928047 0x1f3408e80be8083)) (q (w 0x1be1ee89f90bd6 0x65c0cd87770e35 0x1ccc22a806e8127 0x401180418082) (w 0xadc14f805c8003 0x1ce437d845307ba 0x184c4fc86310e86 0x197435140238bfe))) (q (q (w 0xea414f87b30086 0x27e431887530dfe 0x166c066804381ca 0x8c07280b10bae) (w 0x7423980010a0e 0x44c15a40018042 0x118414583630c82 0x187c157874905de)) (q (w 0x1b0424882730bc2 0x128409281e3023a 0xea42e287b3053e 0xefc22987fd07ba) (w 0x11cc3a187390df6 0x27e432986310bd6 0x17621a85ff0c26 0x149c06a889b0d35)))) (q (q (q (w 0x1214089851d0cde 0x27e43298469056a 0x1a6a037c455086a 0x1d62058c419075e) (w 0xd8c28287b700de 0x1b0c24884190162 0xf741d4829f113e 0x18c43a987570fe6)) (q (w 0x1be02e843513f2 0x27e42f5811d0325 0x1ba05ac73308aa 0x2b4020c05d0082) (w 0x6010801d0002 0x4010803d0039 0x8e0118506807b 0xae41a1819705d5))) (q (q (w 0x394268807f0086 0x39402889f90ca6 0x11cc01e85070046 0x8a01ec021003a) (w 0xd8c17440238052 0x1f3c1d384c48087 0x18dc460834b06a2 0x14602685ff0c3a)) (q (w 0xb8c24a87c7021d 0x6dc16a82d3050a 0x121c17488e30076 0x14201dc3990726) (w 0x47c448855b08ae 0x3942ff8a130c26 0x176007878480a3 0x1ca2037c19b0425)))))) (q (q (q (q (q (w 0x119407440ad81ca 0x1d3c0ac8304819b 0x1ccc44f833d0922 0x27e431886ff0ea6) (w 0x44c2ff86130b3e 0x8bc270882281ab 0x59c2d288070096 0x224206bc0db01c2)) (q (w 0x13603d816b009a 0x227c1a782b90f45 0x38622c845707ba 0x141a071c3dd0b6d) (w 0x1cfa076c35501c2 0x1d43f040f18856 0x1d600a800b0022 0x10ba079c1c5085d))) (q (q (w 0x74421740f7842e 0x4760ea842e822f 0x10ba08fc1c7085d 0x97421741258fde) (w 0x53610f842e8283 0x10ba0a8c1d3085d 0x92c047415984b2 0x216042842e811f)) (q (w 0x10ba0b6c1c9085d 0x9e4217417784f6 0x5fe12b842e82fb 0x249a0c9c857085d) (w 0x252c217419b8496 0x706362842e8343 0x10ba0e2c979085d 0x234421741c79352)))) (q (q (q (w 0x7463f6842e8393 0x10ba0e9c7f5085d 0x92c0f941d59246 0x7664ed842e83af) (w 0x9a0eec24b1155 0x1cbc21740278496 0x84e3a6842e83e7 0x22fa10bcad5085d)) (q (w 0x6d4217421f8496 0x8ae259842e836b 0x8da11fc605085d 0x13e421742378496) (w 0x8a6125822884af 0x10ba12cc9a3085d 0x268421742438486 0x436086842e84bb))) (q (q (w 0x10ba125c24b0939 0x1dc217425f8fc6 0x98e365842e80ef 0x10ba059c0b3085d) (w 0x2a34217414b8296 0x346068842e84cb 0x141a10ac215085d 0x138c2a6426b8012)) (q (w 0x4370427789d2 0x9dc0ad42798ea2 0xa3c28985d70cbe 0x172a0adc7cd04f2) (w 0x149c1238a290922 0x7fc089851f0232 0x49c147872d103a 0x1cf42c5415b82b6))))) (q (q (q (q (w 0x9a416a828d01ce 0x18bc1aa8506848f 0x167c3fc80d500aa 0x1e4c3a886e10bfe) (w 0xaea02ac15b0596 0x6644fc866d06b2 0x168417284ad059a 0xc843d981e31406)) (q (w 0x27e433683590bd6 0xd5401a850681ab 0x35437585750b8a 0xb942568199059a) (w 0x1ecc190835903c6 0x19b431885eb0a26 0x187450185a113f2 0x38c37540358bfe))) (q (q (w 0xd40ccc01d01ab 0x1540ad82cb0f26 0x14b42cb40358f9a 0x130426684591452) (w 0x9ac1a783dd0976 0x16e42e0804280ab 0x160c2c2852d0922 0xd64239855d0aca)) (q (w 0xb540df81608087 0x10c2ac82850c82 0x18dc41383ef082a 0xd6402a86eb01ca) (w 0x19b4318851308e6 0x184c50185df13f2 0x2a140a185ff0c3a 0x219409d81f9069e)))) (q (q (q (w 0x1652021c26b0bae 0x149c22c85231422 0x230425d8383070a 0xf7425c86591452) (w 0x18c41358181137e 0x184c50185a113f2 0x141423140558bfe 0x1ec27b84f30c42)) (q (w 0x284c0b7809907e2 0x151c1fb8637104e 0x15437580e50212 0xd3c09d8043157a) (w 0x7e40938aef01fe 0x9ac0ad82cb0f26 0x280c2d087d7006a 0x21942ff86110c3a))) (q (q (w 0xc2d440358bae 0x1cf406f80e70252 0x280c2d084d50c82 0x1684126831e8007) (w 0x1ad2021c5f30bbe 0x49c13c405583d6 0x159c1b380488133 0xf43a840498c16)) (q (w 0x1c3c3c5816281cf 0x39c029803d09a2 0xd40ad85130236 0x22a40ff802481cf) (w 0x1e4c15f803b0a4a 0xd40ad800902e2 0x39c50185df0596 0x2af40848238804b))))))))) (q (q (q (q (q (q (q (q (w 0x60450185a1004a 0x46c0e18aef00a6 0xd40ad80090a26 0x12aa012c0e7024e) (w 0x3742a88387082e 0x203c41488311452 0xb2c02082ed0e1e 0x9dc23985f50c9a)) (q (w 0x942eb865f051e 0xa7c28280b0806b 0x1bac44085c50e66 0x18c421a80350de2) (w 0xa3c13b89f90ca6 0x9404c85d70cbe 0x39438782ba806b 0x197c14782770002))) (q (q (w 0xf7405a403b8bae 0xd4283803b0dd6 0x2641478277017e 0x66401285d70cbe) (w 0x68c090881c806b 0x280c2ef8059032a 0xa01dc28f04d6 0xec36c81e5063a)) (q (w 0x17d432682050ac2 0xfe413b854d14d2 0x175c32f84d90aa2 0x2a140a1826b051e) (w 0xd455f81f9024e 0x9cc0cf4035804a 0x112c1e48aa68077 0x1f943ac81bd0bce)))) (q (q (q (w 0x219450185d50eae 0x942fa864d0bae 0x1f3401a4041806a 0x16614787ca80a7) (w 0x10c0de824704d5 0x16438d87a100a6 0xd4020828f04ee 0x17542ef85a10cbe)) (q (w 0xd60128a030bae 0x96a020c36f0c55 0x79415d82730e7a 0x280c2d0803d0e1e) (w 0x175c32f828f04ee 0x220401d88fe807b 0xf437586d90f66 0x194c318803509e2))) (q (q (w 0xb9c172802513f2 0x2644668025017e 0xc23981f0806b 0x15840f2831d0c52) (w 0x280c2ef826b09ae 0x50c2eb865f04ee 0xa3c3968197150a 0xd40938025157e)) (q (w 0xee0cb8300806b 0x1d4201ec7cd0069 0x9401a826f0a6e 0xf43e58abe8087) (w 0x10c1478035004a 0x1d4c37f83fa806b 0x49c0128759006a 0x14e402486e2807b))))) (q (q (q (q (w 0xfec2508497094a 0x24c2e2818b0aea 0xd642ff86130f66 0x233417289f90cda) (w 0xd40ef8025006a 0xa1c0014043804a 0x125c32b831d0316 0x24c29485a3099e)) (q (w 0x19b41ac81850302 0xe55f826b13f2 0xb9414386290dd5 0x1c3c3c5880f041e) (w 0x2afc50185df0006 0x9401a803d04d6 0x1bb41fd40038086 0x72012c6f30db2))) (q (q (w 0x43a0401d8046 0x289a000c0030dbe 0x9cc02485990b92 0x201420c84a504ea) (w 0x25c43d9842b0ffe 0xf7431385f50dc6 0x8436c86ed0dd6 0x8e000851304f2)) (q (w 0xc36f801d0e81 0x1ffc31880ec803b 0x189c4fc8733106e 0x1bc403a84730a26) (w 0x8437580e30d0a 0xf3a011c023003a 0x8a01ac2531256 0x11fc02040238f9a)))) (q (q (q (w 0x1bb436c87330f6e 0x267448a870507ba 0x8437583dd0de6 0x72000c0010046) (w 0x8c01280010042 0x6b44b740018002 0x3dc200401d8066 0xbc40098a670a8a)) (q (w 0x9940a980eb0186 0x34417c8a8502e2 0x2bbc0018147021a 0x1f6456f40218002) (w 0x7b428180cf0f7e 0x6dc27982df05b6 0x8455f835b09b2 0x190c1a78aef05f2))) (q (q (w 0x51c13581f90c4e 0xb7a010c0030002 0x54a011c0ef022e 0xbe401182a504ca) (w 0x1cdc10a403d95de 0x2bbc17c802302a6 0x40018147007a 0x2bbc17c80210e96)) (q (w 0x860018001028e 0xf601381dd0115 0x9c01e80710181 0x7e41a78171036e) (w 0x1964375402784d6 0x123c55e403d8986 0xfbc320811308f2 0xb6c0678285104e)))))) (q (q (q (q (q (w 0xd3c57782f905be 0x1482020c38304d6 0x8244f58abf15a2 0x49c127825303fe) (w 0x6dc020404384de 0x8401e83830086 0x189c41b88090ffe 0x51c135812703f2)) (q (w 0x2010c0030002 0x8c4b7403d8386 0xf4010800902a2 0x40a38aef05f2) (w 0x244b740418006 0x51c57780438dde 0x15c0eb40498006 0x42c0aa815f02f6))) (q (q (w 0xab40d788ef018e 0x51c17c817105ba 0x14e03280030002 0x209c43b84590655) (w 0x1f6c29681e70c92 0x2041ee882d0976 0x9f418f825313d6 0x54c02980cf04de)) (q (w 0x194c31885eb150a 0x51c57786ef13f2 0x93c10381970006 0xf40108049036e) (w 0x10413586271012 0x272024c001024e 0x2a0c09e83b70632 0x76c05d82e900d6)))) (q (q (q (w 0x23c53382dd0a8a 0x3407580c305e2 0x10454281710092 0xf401086510dde) (w 0x40a38aef05f2 0x12c42e5400d8006 0x8741cb8a670232 0x740a9853500ce)) (q (w 0x1cdc15285b50476 0x5c44b78033039a 0x2a1400682f90012 0xf40108aef0dde) (w 0x760018001028e 0x2bbc01e80430041 0xce0008003028e 0x12442be855d11e5))) (q (q (w 0x1c24245850b08e2 0xe0c39381530266 0x205c42c8519157a 0x6dc12785cd0c9a) (w 0x2afc10485290066 0xbe409386ef003a 0x84542800d0082 0xc0a38aef007a)) (q (w 0xda400040038002 0xe17f80018006 0x1792006c2610001 0x1b4a00ec78f101e) (w 0x2622010c7190752 0x22b418981c10556 0x743c840338002 0xf614e8000803b))))) (q (q (q (q (w 0x2020c3150001 0x89400040438436 0x14e55680008093 0x202cc5d90001) (w 0x4dc00040658272 0x1ae09a800080cf 0x2045c30b0001 0x4b4000408f8262)) (q (w 0x26618680008127 0x204ec3110001 0xc4c00040b5861e 0x2fe001820c8177) (w 0x2060c2a30001 0x534000406380c6 0x34618b80008187 0x206ec0031005))) (q (q (w 0x177400040e7906a 0x3de32d800081db 0x207fc68d0001 0x254c0004109898e) (w 0x43630d80008217 0x185a08cc6bb0001 0x714000411b8006 0x1ce03980008243)) (q (w 0x2093c8450001 0x1bdc0004129896a 0x4c638a8000825b 0x2099c1d50001) (w 0x1cac00041358782 0x4e60ec8000826f 0x2095c0030255 0x169c000413b94be)))) (q (q (q (w 0x5365528000827b 0x20a9ca8b0001 0x9b4000415583e6 0x57e3c4800082b7) (w 0x20b0c9c10001 0x10dc00041638f2e 0x5ee50f800082df 0x20c2c22b0001)) (q (w 0x8fc000418b8b7a 0x65e1708000832b 0x20ccc2570001 0xed400040fb81f6) (w 0x68e2168000833f 0x20d6c7a50001 0xb4000402b8056 0x6be1148000805b))) (q (q (w 0x20dfc8690001 0x22b400040b98172 0x71612f80008383 0x84203bc0770001) (w 0x98c00041cd8006 0x2ce059800083ab 0x20ebc9030001 0x26c00041d98df2)) (q (w 0x5260a480008137 0x20bcc1790001 0x17c00041dd8652 0x17e00185148003) (w 0x1afa001c00301ad 0x1b540588161069a 0xf742488add053e 0x1e6409f8733113e))))))) (q (q (q (q (q (q (w 0x1e4438d86f30f42 0x27e431884730e92 0x17fc30e86270ffe 0x12440b040d7801a) (w 0x14a428c889f0706 0x193c4fc86310042 0x35c00e80218c4e 0x7e206bc1ff001a)) (q (w 0x7fc06b8abf0e32 0x1acc34740d7801a 0x58611787b2827f 0x29c05487e70aa1) (w 0x58408d40a781b6 0xea436a40a9808e 0x36c054802081b7 0x1b340348ae28043))) (q (q (w 0x6c038806b0042 0x29c50187d702d6 0x197c01981130cde 0x7d4375401b8bae) (w 0x35c019806b0036 0x136411a401b801a 0x2afc54281f900d6 0x189c336864f0036)) (q (w 0x1f5200dc00d13f2 0x962010c4930116 0xd04317408b82ee 0x1bac3c7878b0e1e) (w 0x2a607087a0814f 0x209c054852912cd 0x314089898907de 0x11cc072862f0bf6)))) (q (q (q (w 0x1f5c4fc86530c62 0x189c32787ff1406 0x1d0c1fd87488153 0x2a401240c58df6) (w 0x29c3a040a9818a 0x7fc50187d70152 0x3406180210a0e 0x1c418440218036)) (q (w 0x76c1bb8110814f 0xba4068814f0d0e 0x3e41628713068e 0x13ac36d886b000a) (w 0x16203809d0faa 0x136c22a873301a5 0x44c03280590d9e 0x124c34e80bd000a))) (q (q (w 0x6c0068029054e 0x29c16a40058042 0x177c3eb80e50bf6 0xa141648025018a) (w 0x40c36040298176 0x7d2053c6fb0e86 0x44c03580a70c5e 0x27e42f585070052)) (q (w 0xcfa014ca030fae 0x1d04375878f0e1e 0x1428384730052 0x1600d800d0042) (w 0x514287811f03f9 0x14641c180ff09de 0xe429486270c9e 0x70c035854f02ee))))) (q (q (q (q (w 0x30c2768a8515de 0x46455f81ff00c6 0x534223810e8043 0x71c248805901fa) (w 0x76c2d182fd0072 0x27405d810901a2 0x2a1457781c300d6 0x2455f81190042)) (q (w 0x3400d800502e2 0xbdc079819e800b 0xf9c1be854a8037 0x15a428381e11106) (w 0x5fc0ac848f0dba 0x278446a801d031e 0xbcc09a82f10482 0x1dc033872709da))) (q (q (w 0x340ff806303b2 0x6200ec0050036 0x7400d818b0752 0x45c0a54021800a) (w 0x1c4434c809b0053 0x66408980670992 0xa434c409b8176 0x44c03284c903ae)) (q (w 0x193c04d8129046a 0x20a44fc86270cda 0x3401086eb0f22 0x86002801d0036) (w 0x8f408b802d0401 0x1cdc0cc831b034a 0x840608727025a 0x1400d801d0316)))) (q (q (q (w 0x8c0618144803b 0x6c17c818b01ce 0x1400e8aef150a 0x761ee80f0800b) (w 0x860ff80530b75 0x8e26880e5027d 0x1ccc44f815d0445 0x18c450187d707ba)) (q (w 0x193c2ff861313f2 0x194c15c80298c4e 0x170c05f402d93f2 0x128444d822f0aae) (w 0x13438c85290f86 0x1e143c3829f113e 0x18c450187d70f02 0x17fc30989f90ca6))) (q (q (w 0x3c006802c809b 0x17ec1e2847a801f 0x125c007850707ea 0x1f5c308804d0856) (w 0x3450185ff003a 0x226c058400f81c6 0x1ccc44f829f0a52 0x10d431887850f0e)) (q (w 0x9244fc86530572 0x39401680968137 0x1f5c04d85070c5e 0x38c006801d1406) (w 0x604007c005001e 0xfea007c00f0166 0xbec154805f1052 0x1f5c32789e50e4a)))))) (q (q (q (q (q (w 0x343c88a030c4e 0x1c3c3c586eb0e82 0x76002800f0efe 0x18ec1b583d7073d) (w 0xd3c31e8adf031a 0x394006879113ca 0x1c3c3bf801d04d6 0x1d04375878f0f16)) (q (w 0x227a007c005001e 0x24c0d3401d94d6 0x76403b4097811e 0xfdc2c8409b80c6) (w 0x230c1a780790202 0x1e843c3877d07ba 0x18c450187d70e36 0x17fc308861d0c26))) (q (q (w 0x1e64fc86530572 0x18c400e82b10099 0xb402e401d93f2 0x76071804d003a) (w 0xaa40ae801f0b15 0x1c9444f82970356 0xf7439983890542 0x194c309864f0572)) (q (w 0x1e402687d70c62 0x27e42ff8627003a 0x3400280e31406 0x1364110805e803b) (w 0xe2431d404d8712 0x2af4059834f07ea 0x1761358abf03f2 0x184c32787250099)))) (q (q (q (w 0x17fc15486270b3e 0x1e3c3bf879113ca 0x3402e801d0dd6 0x1c4034401d800a) (w 0x1ba40b58323009b 0x18cc2f987d70ef2 0x44c41d889f0c72 0x14c0bd81490032)) (q (w 0x2acc31a405d8182 0x58c0a481131076 0x3b407a83ef0136 0x74002805d0172) (w 0x134497405d801e 0x1de42f685af0646 0x5ec0a480190226 0x1992026c0c100a6))) (q (q (w 0x18c0d281630056 0x1ab407a81d107de 0x1e4408c80b901da 0x174375877f009a) (w 0x74060801b000a 0x2405c401b801e 0x14007801d0036 0x14c4c98076800b)) (q (w 0x6e0c28032801f 0x20fc54f81e90369 0xa0200ec1c100e6 0xce37986e9133a) (w 0x1360b5862f03f5 0x18c03b808b09d9 0x654068828280bb 0x1ecc03885ac80d3))))) (q (q (q (q (w 0x34402086b480e7 0x1dc10b86bc8083 0x1e602980c3000a 0x26e049808f13b9) (w 0x372054c1530275 0x44c049808f0d2a 0x843098a4a8163 0x1a8c3a040b38bfe)) (q (w 0x4542fd874308a6 0x39405387408173 0x1a8c40740a782ce 0xf1c29e40bd89ce) (w 0x7c02284f7017a 0x29c413843f0cde 0x17fc30e859f0172 0x1baa00fc9f90ca6))) (q (q (w 0xba41d1801f1102 0x194c00285030a16 0x11bc2be401f93f2 0x175c32f82bd003e) (w 0x3c1f784050a0e 0x49c05180c31312 0x2d416381350032 0x84c2768077007a)) (q (w 0x3e0298063000a 0x1d0200cc5c50041 0x6200fc749122a 0x4d400780199076) (w 0x1410984ed00ee 0x194c3d6400f80c6 0x8613389f90042 0x209c1fa8a170f0d)))) (q (q (q (w 0xcc329818301ca 0x99c281834913f2 0x13f428080790a0e 0x1c08e821704ba) (w 0xce02981ff000a 0x84c27681351509 0x1dc0078063000a 0x27bc12e400f8066)) (q (w 0x14007806700ee 0x13f428180208067 0x62010c11d04ba 0x13b40198021012e) (w 0x1400780630426 0x31c01881068033 0x70c04b854f006e 0x640b88a8515de))) (q (q (w 0x18c10984ed001e 0x6600d800f800a 0x1bcc37482930d15 0x65200dc6610dd6) (w 0x14121809d13de 0x25c40b94021801e 0x6940c98085084a 0x20aa018c83b0636)) (q (w 0x5ac55883590052 0xc4009819300e2 0x27e433685ff0b3e 0x274009c0d51076) (w 0x3c00282430042 0x3c0e08019001a 0x5bc0d2831a8033 0x86035806700ca)))))))) (q (q (q (q (q (q (w 0x840338065034d 0xe244c287228043 0x6742f4801703ee 0x14049808f01ba) (w 0x1c436840178226 0xa62ff859f02d6 0x1ba435c849f1529 0x5c2ff86110052)) (q (w 0x640108113001a 0x8f40b74019801e 0xbc04a828300c2 0x47454f8141010e) (w 0x2a14020809c8043 0x64004824312de 0xa6002800f0042 0x8400c809b1509))) (q (q (w 0x2a12018c005001e 0xc42ff86110162 0x8400c826b0052 0x8a007c005001e) (w 0x66283802500e6 0x7f4353809102ad 0x89a010c17700da 0xc8c2f888130ff2)) (q (w 0x22400d842515da 0xba406780af0042 0x15bc2b68565089e 0x1bd420583570ab2) (w 0x14286816d012a 0x1a9c03880b28037 0x840bb80188043 0xe8400d806309da)))) (q (q (q (w 0x75402c831b016e 0x30c007800d00ee 0x13b404a834902da 0x6200dc00500c6) (w 0x5b400d808b06ba 0x3403184ed012a 0x1a200cc005001e 0x164042809d0426)) (q (w 0x6e002801d0176 0x14097857f05d1 0x1a0c1744021868e 0x1bd41e1802106ae) (w 0x12a42a54021800a 0x43c0d987cf01b2 0x13ec281857905ae 0x7c1af88bb007e))) (q (q (w 0x19541f784910676 0x141c142810d0916 0x6dc01080fd0026 0x24dc0d482450282) (w 0xfac00d81910636 0x164042805b009e 0x27405d8109001a 0x3c0028019003a)) (q (w 0x1400c801d12aa 0x7610984ec8033 0x55200fc00500c6 0x5b454f402181a2) (w 0x26402c81db00ae 0x11f2011c0050636 0x194015856b0ef6 0x25dc21281330342))))) (q (q (q (q (w 0x44c133817d047a 0x4e40098120804b 0x5c01181a9004a 0x3c00f8019001a) (w 0x5e41c85b08027 0x141c00b804d0365 0x10942818577156a 0x99c0178087024a)) (q (w 0x1c08e81c9153e 0x64089801f0026 0x72006c005001a 0x4e002801b0042) (w 0x474043805d153d 0x4a003c005000e 0x2a140e180070152 0x3c08c800f001a))) (q (q (w 0x5440df81d2800f 0x1f34002c007000a 0x1344001816a800f 0x8c44a781cc8007) (w 0xa2417282ce801b 0x4e0ff80ba801f 0x4a00bc95d0009 0x5c16a824f050a)) (q (w 0x51c13580e50302 0x175c2cd86271012 0x116c2c34013800a 0xb9c023800d0a82) (w 0x9bc007824f04a6 0x1bb437881bd158e 0x51c28980130db2 0x194c2f585f5102e)))) (q (q (q (w 0x166c313880913f2 0x2afa006c0050bae 0xb9c148807d0756 0x3c12782d504a6) (w 0x60413e801713d2 0x9ac00280e504de 0x20244fc8653028e 0x3e2eb859b0c4e)) (q (w 0x1bcc0de897b06b5 0x14006800f0de2 0x36003814704d6 0x17fc2cf81b10005) (w 0x942001c6271012 0x110a007c6271012 0x198c38e40138142 0x5e13780831406))) (q (q (w 0x48c27b827101d1 0x26143f44019814a 0x12c0db81bb0256 0x27ac4de800f04a6) (w 0x17fc30e859f01ca 0xec1358a030baa 0x6042398a030baa 0x14003826f02ea)) (q (w 0x140c0e6853e8037 0xd2427084ff0b8e 0x48c41381b70376 0xfd41fb800f04a6) (w 0x39455e89eb137a 0x17fc308861d0b3e 0x27e43298a030baa 0x280c2ea803b04d6)))))) (q (q (q (q (w 0x51c0c0826f0036 0x6e2898005000e 0x3c0ff81970359 0x9bc54289eb00d6) (w 0x14003801b0302 0x2afc1c78abc803b 0x6c00e800704d6 0x51c056826a8037)) (q (w 0x6c0068113000a 0xbe40cf401b800e 0x9bc12981b7003b 0x280c2ea8aef13d6) (w 0x1c00d80050302 0x14125809e8037 0x2423a401f82e2 0xe400f4021800e))) (q (q (w 0x1c457781c30336 0x280c2ea80350042 0x1f6c28185ff0c26 0x1bac00283dd04de) (w 0x1bca00fc01b000e 0x4f40a981dd0cae 0x2a1437588d90dde 0x7c002826f15de)) (q (w 0x6c37583dd000e 0x1ba411680c8803f 0x9ac004811300d6 0x1bcc0bc810a8043) (w 0x7407381b706b6 0x3400d86f105f2 0x1bac135897b0042 0x6c0038aef150a)))) (q (w 0xd3c009400d803e 0x7657780068037 0x51417481cf09d9 0x4dc30a83930086) (w 0x4454810b0232 0x143445d401f801a 0x10c04684ed0676 0x600088e70232))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920656560242),(1,32040334496790677473714190),(2,1589294),(3,1589280),(4,1761313),(6,1589363),(7,26391433527310),(9,7261949482789720653145746348302358),(11,100608468320287),(12,136129065503736493431120983146534126411782),(13,886468442723354571916198666262),(14,1589400),(15,1058472920723505306),(19,69519396493460717311483937),(22,8633513125689851895835),(33,15772000427),(36,15771984011),(40,16617317566374386861571314966908362766),(42,101716906573991),(47,896300930824261701660527640582),(53,14698127515),(55,4206335084793312657414),(58,1925315),(96,12282388594),(101,14430003382),(102,1115169304274302409716920557152235135409668102),(123,100616455241842),(125,127005875314802),(149,27202085446041802861789190),(152,101167352037490),(158,103915124400158),(163,12214255649),(164,100616723734642),(173,103366375071858),(175,7158183477945102811250),(178,435807185773817442327222927495),(180,1288047087694594070),(195,119303521828896),(196,48384350765078),(209,6752278526787587194994),(213,117269752556264099083411545),(215,8633923003842873409583),(225,1179681),(226,15772180526),(229,247614305093047990154204168202),(247,8080619713534993096718),(252,15435874337),(268,16617195862012035563948715911994892294),(271,8633846428353745231919),(281,58829979705429),(283,1053939631060500527),(295,166029410254886),(309,704545),(319,5756041752418271371295),(331,1504261105521393678),(340,409868250168680467),(352,127006882062382),(360,107212852961311),(418,824258247879999602),(442,13086613519),(455,517972787127312415),(488,183623408467982),(497,1657453312712900655),(507,104584702257691367991140371),(618,30790016974870),(622,194621209362531),(635,1841990940500246534),(717,3449143),(719,3514655),(733,128657490968618),(747,420),(762,416),(763,25840670990362),(767,428),(776,3514715),(777,3514703),(782,3514711),(786,3416411),(787,424),(790,14351814606019314769930),(798,481941791085092944),(802,1288055334098952214),(805,31738066224962816010682402),(806,3416427),(818,58830046847058),(823,17594266632214),(829,100616656593031),(834,129208119345182),(921,6510280736),(1020,3514721),(1023,3481935),(1027,463901001410535438),(1028,3481903),(1030,14765744323),(1032,3449175),(1056,6494024117452704669832),(1059,13087424545),(1061,58830046486560),(1074,3449191),(1115,1504246260704862239),(1121,1585320401255899168),(1198,1035927976296177703),(1208,53332488618016),(1246,1288055334031802390),(1266,119853948862539),(1269,6442835983),(1276,413),(1289,17044175241230),(1298,1504258906900848654),(1309,13208332681419566800943),(1346,1277985),(1361,14497276099),(1374,14630469665),(1375,15704342561),(1396,1504242962169978911),(1402,202317320814639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x7a00dc01b0009 0x2194009401f80d6 0x3400040139022 0x1c5428009003e) (w 0x173c2cd80128003 0x9ac4f5834f04a6 0x9ac072826f000a 0x7e40c0895d028e)) (q (w 0x600280070002 0x28ec04080df00dd 0x11c00680050036 0x9ac137824f100e) (w 0x21944048005037a 0x175c313859b1022 0x1bc400381470a26 0x600680010d0a))) (q (q (w 0x3407580ef0345 0xd1402a4009803a 0x10c00480f705ba 0x3406081490092) (w 0x1c5428001003a 0x4e00d81f88003 0x4ac17280ab09a9 0x82c0dd81b90c96)) (q (w 0x26f400782530406 0x60438780e513d6 0x17fc2cf86271012 0x9bc57a836d04d6) (w 0x194c0a184f107c6 0x2afc542818113f2 0x1400381470002 0x166c072801308e6)))) (q (q (q (w 0x51c2eb88651022 0x72a009c00704d6 0xfdc1eb8ae90416 0x2afc4f285bb0466) (w 0x17d4312870f0f16 0x189c3ff85d71022 0x2af413585ff0b3e 0x2afc4fc865315ea)) (q (w 0x4c00080050302 0xf7457a4013800e 0x4c4fc86530dd6 0x140038001157e) (w 0x41442080088027 0x6dc13380f70262 0x340028255001e 0x189c40481ff003a))) (q (q (w 0x3e00680fa8013 0x6bc0af823702c9 0x52400e800502b6 0x9c098401b801a) (w 0x7433d82f5001e 0x140098149043e 0x70c0068a850002 0x4f400d400f800e)) (q (w 0x3c00480710106 0x2a140e180130292 0x34002800702e2 0x1600580018002) (w 0x2003c3330001 0x440004009865e 0x3600a80008017 0x2007c3310001))))) (q (q (q (q (w 0x1da400040118e06 0x1d9413f81ee8027 0x14003848f00d6 0x3c000800b001a) (w 0x6e03a8000802b 0x6c3b7827f1095 0x1ac40684910dca 0x2c002800d091e)) (q (w 0x6e00780070002 0x2400082c10195 0x394168866e803b 0xb0439d801d0ebe) (w 0x123c089806b0036 0x3c00480010dca 0x61c551401b800e 0x1b94028826b0ebe))) (q (q (w 0x4c008800107ba 0x1cec4238016803f 0x1d843728765003e 0x3400083750036) (w 0x199420c8188802f 0xf5c1a881cb0432 0xa5c1e8812307b6 0x184c07283891426)) (q (w 0x184430e859f07ee 0x7e00980110bfe 0x13dc31f838f09b9 0x7c03d807f00be) (w 0x1874308864d07ee 0x1d7c2ff85f50b3e 0xb0400e876f0e76 0x6c3b08017038a)))) (q (q (q (w 0x4400084f10dca 0x642fb40098012 0x9ac1a980030c8a 0x184c51288b7052e) (w 0x4c1ee85ff0b3e 0x1d9400a87610022 0xdd400080090eda 0x1d82001c0010dca)) (q (w 0x1d941ee8015052e 0x9fc4b840158002 0x123c406806b0922 0x2c00680050eca) (w 0x16003800f0002 0xaa40d5862d0199 0x25c4461802d02d2 0xe2431e826b0e66))) (q (w 0x1ec03f80050ec2 0x167c30987f9002a 0x1db43b283dd0bfe 0x7143b786e50012) (w 0x400980110006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h30 h31 h32 h39 h55 h56 h59 h61 h62 h79 h95 h96 h112 h113 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2575694 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1025,Z2094,Z3641⟩,⟨(R u39 Z319 39),(R (R Z1233 u96 96) u120 120),(R Z2302 u61 61),Z3884⟩,⟨Z593,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3986⟩,⟨(R u32 Z787 32),Z1850,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4125⟩⟩,⟨⟨(R u1 Z102 1),Z1064,(R u98 Z2145 98),Z3732⟩,⟨Z405,Z1273,(R u62 Z2341 62),Z3920⟩,⟨Z632,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z2749 u113 113) u119 119),Z4017⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1904 u103 103),Z3339,Z4153⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1115 82),(R Z2195 u59 59),Z3787⟩,⟨Z455,(R u82 Z1325 82),(R u63 (R u39 Z2396 39) 63),Z3944⟩,⟨(R Z670 u79 79),(R u98 Z1739 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z4041 u112 112)⟩,⟨Z938,(R u98 Z1950 98),Z3505,Z938⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1179 u95 95) u119 119),(R Z2247 u60 60),Z3848⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),Z2541,(R Z3965 u79 79)⟩,⟨Z725,(R Z1795 u103 103),(R u62 Z2972 62),Z4084⟩,⟨(R u18 Z974 18),(R u56 (R u39 Z2021 39) 56),Z3582,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1038,Z2103,Z3665⟩,⟨(R (R Z348 u79 79) u103 103),Z1239,(R (R Z2325 u111 111) u125 125),Z3896⟩,⟨Z613,Z1478,(R Z2671 u60 60),Z3996⟩,⟨(R u32 Z796 32),(R u39 Z1866 39),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4130⟩⟩,⟨⟨(R u65 Z118 65),Z1072,(R u98 Z2154 98),Z3739⟩,⟨(R u1 Z421 1),Z1282,(R u62 Z2345 62),Z3924⟩,⟨Z640,(R u34 (R u1 Z1666 1) 34),(R u62 (R u56 Z2755 56) 62),Z4023⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3446,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1126,Z2205,Z3799⟩,⟨Z498,(R u82 Z1334 82),(R u63 (R u39 Z2402 39) 63),Z3950⟩,⟨Z700,Z1746,Z2932,Z4045⟩,⟨Z950,(R u39 Z1971 39),Z3525,Z950⟩⟩,⟨⟨Z277,(R u32 Z1184 32),(R u124 Z2257 124),Z3866⟩,⟨Z536,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),(R Z3971 u79 79)⟩,⟨(R Z747 u31 31),(R u34 Z1802 34),(R Z3016 u126 126),Z4089⟩,⟨(R u82 Z997 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3613,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1048,Z2114,Z3684⟩,⟨Z384,Z1251,Z2329,Z3902⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R Z2696 u120 120),(R Z4000 u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1877,Z3321,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R u98 Z2163 98),Z3758⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),(R Z3931 u112 112)⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),(R (R Z2800 u120 120) u126 126),Z4027⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3464,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1153 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3823⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),(R Z2456 u64 64),Z3954⟩,⟨Z716,(R u39 Z1764 39),(R (R Z2938 u59 59) u61 61),(R Z4056 u112 112)⟩,⟨Z960,(R (R u39 Z1984 39) u55 55),Z3540,Z960⟩⟩,⟨⟨Z300,(R u56 Z1192 56),(R u124 Z2269 124),Z3875⟩,⟨Z547,Z1423,Z2594,(R Z3975 u79 79)⟩,⟨Z777,(R u98 Z1826 98),(R u124 Z3111 124),Z4097⟩,⟨(R u82 Z1007 82),Z2065,Z3618,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨Z88,Z1057,(R u34 Z2128 34),Z3706⟩,⟨Z401,Z1264,Z2333,(R Z3909 u112 112)⟩,⟨Z622,(R (R Z1548 u96 96) u126 126),(R (R Z2724 u55 55) u61 61),Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,Z3328,Z4143⟩⟩,⟨⟨Z184,(R u82 Z1107 82),Z2174,Z3764⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R u63 Z2385 63),(R Z3940 u79 79)⟩,⟨Z664,(R u98 Z1732 98),(R u56 Z2875 56),Z4034⟩,⟨Z922,(R u98 Z1943 98),Z3491,Z922⟩⟩,⟨⟨(R u65 Z232 65),Z1167,Z2228,Z3830⟩,⟨Z522,Z1381,Z2499,(R Z3961 u79 79)⟩,⟨Z720,Z1781,(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨Z964,(R u39 Z2016 39),Z3572,Z964⟩⟩,⟨⟨Z314,Z1211,Z2294,Z3880⟩,⟨(R Z559 u79 79),(R u124 Z1430 124),Z2630,Z3982⟩,⟨(R u32 Z783 32),(R u98 Z1836 98),(R u128 (R u124 Z3115 124) 128),Z4116⟩,⟨(R u82 Z1011 82),Z2080,Z3633,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1027,Z2096,Z3651⟩,⟨(R u39 Z320 39),(R (R Z1234 u96 96) u120 120),Z2307,Z3885⟩,⟨Z595,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2647,Z3990⟩,⟨(R u32 Z791 32),Z1852,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4126⟩⟩,⟨⟨(R u1 Z103 1),Z1065,(R u98 Z2148 98),Z3733⟩,⟨Z406,Z1274,Z2342,Z3921⟩,⟨Z633,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3341,Z4155⟩⟩,⟨⟨Z194,(R u82 Z1119 82),(R Z2196 u59 59),Z3789⟩,⟨Z486,(R u82 Z1328 82),(R u63 Z2398 63),Z3945⟩,⟨Z671,(R u98 Z1740 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4042⟩,⟨Z941,Z1955,Z3517,Z941⟩⟩,⟨⟨Z244,(R (R Z1180 u95 95) u119 119),(R Z2249 u60 60),Z3849⟩,⟨Z530,Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3967 u79 79)⟩,⟨Z726,Z1799,(R Z2989 u60 60),(R Z4085 u112 112)⟩,⟨(R u18 Z981 18),(R u56 Z2025 56),Z3589,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,Z2106,Z3670⟩,⟨(R (R Z350 u79 79) u103 103),Z1242,(R (R Z2326 u111 111) u125 125),(R Z3897 u79 79)⟩,⟨Z614,Z1490,(R u124 Z2681 124),Z3997⟩,⟨(R u32 Z797 32),(R u39 Z1867 39),Z3317,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1074,(R u98 Z2157 98),Z3745⟩,⟨(R u1 Z423 1),Z1285,Z2351,Z3927⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),(R u62 Z2762 62),Z4024⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z3456,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1129,Z2211,Z3800⟩,⟨(R Z509 u66 66),Z1341,Z2446,Z3951⟩,⟨Z705,(R u39 Z1751 39),(R (R Z2933 u59 59) u61 61),Z4052⟩,⟨Z951,(R (R u39 Z1979 39) u55 55),Z3536,Z951⟩⟩,⟨⟨Z287,(R u32 Z1187 32),Z2258,Z3868⟩,⟨Z541,(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z748 u31 31),(R u34 Z1810 34),(R u128 (R u124 Z3108 124) 128),Z4090⟩,⟨(R u82 Z998 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3614,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1051,Z2115,Z3686⟩,⟨Z387,Z1254,Z2330,Z3905⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2700,Z4002⟩,⟨Z830,Z1886,Z3323,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1088 18),Z2166,Z3759⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),(R (R Z2378 u112 112) u126 126),Z3932⟩,⟨Z653,(R u98 (R u65 Z1694 65) 98),(R (R Z2801 u120 120) u126 126),Z4028⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3465,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3826⟩,⟨Z517,(R (R Z1366 u31 31) u59 59),(R Z2458 u64 64),Z3955⟩,⟨Z717,(R u39 Z1765 39),Z2948,Z4057⟩,⟨Z961,Z2011,Z3542,Z961⟩⟩,⟨⟨(R u39 Z307 39),(R u56 (R u32 Z1197 32) 56),Z2276,Z3877⟩,⟨Z548,(R u124 Z1424 124),(R (R Z2615 u55 55) u59 59),(R Z3976 u79 79)⟩,⟨Z779,(R u98 Z1827 98),(R u124 Z3112 124),Z4098⟩,⟨(R u82 Z1008 82),Z2067,Z3619,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1058,(R u34 Z2131 34),Z3719⟩,⟨Z402,Z1265,(R u62 Z2335 62),Z3913⟩,⟨Z628,(R (R Z1552 u96 96) u126 126),(R (R Z2726 u55 55) u61 61),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1899 u103 103),Z3333,Z4144⟩⟩,⟨⟨Z185,(R u82 Z1109 82),Z2179,Z3765⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R u63 Z2388 63),Z3941⟩,⟨(R Z665 u79 79),(R u98 Z1735 98),(R u56 Z2878 56),Z4037⟩,⟨Z934,(R u98 Z1944 98),Z3495,Z934⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),Z2230,Z3831⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),Z2511,(R Z3962 u79 79)⟩,⟨Z721,Z1782,(R (R (R Z2964 u113 113) u123 123) u125 125),Z4062⟩,⟨Z966,(R u56 (R u39 Z2017 39) 56),Z3575,Z966⟩⟩,⟨⟨(R u39 Z315 39),Z1214,(R Z2297 u61 61),Z3881⟩,⟨(R Z560 u79 79),(R u124 Z1436 124),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3983⟩,⟨Z784,(R u98 Z1837 98),(R u128 (R u124 Z3116 124) 128),Z4117⟩,⟨(R u82 Z1012 82),Z2089,Z3635,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1032,Z2097,Z3661⟩,⟨Z329,Z1235,Z2320,Z3886⟩,⟨Z599,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u56 Z2653 56),Z3992⟩,⟨(R u32 Z793 32),(R u39 Z1854 39),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4127⟩⟩,⟨⟨(R u65 Z115 65),Z1069,(R u98 Z2151 98),Z3735⟩,⟨(R u1 Z417 1),Z1277,(R u62 Z2343 62),Z3922⟩,⟨Z634,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z2752 u113 113) u119 119) u125 125),Z4020⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z3424,Z4159⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),Z2198,Z3793⟩,⟨Z489,(R u82 Z1331 82),(R u63 (R u39 Z2399 39) 63),Z3947⟩,⟨(R Z694 u30 30),(R u98 Z1742 98),Z2912,Z4043⟩,⟨Z948,(R u39 Z1962 39),Z3521,Z948⟩⟩,⟨⟨Z275,(R (R Z1181 u95 95) u119 119),(R u124 Z2252 124),Z3854⟩,⟨Z531,(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),(R Z3968 u79 79)⟩,⟨Z729,(R u34 Z1800 34),(R u124 Z2994 124),(R Z4086 u112 112)⟩,⟨(R u18 Z983 18),(R u56 Z2028 56),Z3591,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1044,Z2109,Z3680⟩,⟨(R (R Z351 u79 79) u103 103),Z1247,(R Z2327 u125 125),Z3900⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u124 Z2682 124),Z3998⟩,⟨Z814,(R u39 Z1868 39),Z3318,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1075,(R u98 Z2160 98),Z3749⟩,⟨(R u1 Z424 1),Z1286,Z2362,Z3929⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),(R u62 (R u56 Z2767 56) 62),(R Z4025 u112 112)⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3460,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1130,(R (R Z2217 u111 111) u123 123),Z3803⟩,⟨(R Z510 u66 66),Z1344,Z2448,(R Z3952 u112 112)⟩,⟨Z707,(R u39 Z1752 39),(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨Z952,(R (R u39 Z1982 39) u55 55),Z3538,Z952⟩⟩,⟨⟨Z288,(R u32 Z1190 32),(R u124 Z2259 124),Z3873⟩,⟨Z542,(R u32 Z1411 32),(R u98 (R u82 Z2586 82) 98),(R Z3973 u79 79)⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),(R u128 (R u124 Z3109 124) 128),Z4092⟩,⟨(R u82 Z999 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3615,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1052,(R u34 Z2119 34),Z3688⟩,⟨Z398,Z1259,Z2331,Z3907⟩,⟨Z620,Z1532,(R (R Z2721 u55 55) u61 61),Z4003⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,Z3325,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1089 18),Z2170,Z3762⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),(R (R Z2379 u112 112) u126 126),Z3933⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u120 120) u126 126),Z4029⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z3467,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1155 u31 31) u55 55),Z2223,Z3827⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R Z2459 u64 64),Z3956⟩,⟨Z718,Z1770,(R (R (R Z2959 u113 113) u123 123) u125 125),Z4058⟩,⟨Z962,(R u39 Z2013 39),Z3543,Z962⟩⟩,⟨⟨(R u39 Z309 39),(R u56 (R u32 Z1200 32) 56),Z2283,Z3878⟩,⟨Z554,Z1428,(R (R Z2619 u55 55) u59 59),(R Z3978 u79 79)⟩,⟨(R u32 Z780 32),(R u98 Z1828 98),(R u124 Z3113 124),Z4114⟩,⟨(R u82 Z1009 82),Z2076,Z3620,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1059,(R u34 Z2132 34),Z3722⟩,⟨Z403,Z1267,(R u62 Z2337 62),Z3918⟩,⟨Z630,(R u32 Z1623 32),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u103 103),Z3335,Z4147⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1113 82),(R Z2191 u59 59),Z3773⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R u63 (R u39 Z2390 39) 63),Z3942⟩,⟨(R Z667 u79 79),(R u98 Z1736 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4039⟩,⟨Z935,(R u98 Z1948 98),Z3496,Z935⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1177 u95 95) u119 119),Z2236,Z3832⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),Z2512,(R Z3963 u79 79)⟩,⟨Z722,Z1792,Z2965,Z4081⟩,⟨Z967,(R u56 (R u39 Z2019 39) 56),Z3578,Z967⟩⟩,⟨⟨Z317,(R (R Z1230 u96 96) u120 120),(R Z2299 u61 61),Z3882⟩,⟨(R Z564 u79 79),(R u124 Z1440 124),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3984⟩,⟨(R u32 Z785 32),(R u98 Z1838 98),(R u124 (R Z3121 u123 123) 124),Z4119⟩,⟨Z1021,Z2091,Z3637,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1037,Z2102,Z3663⟩,⟨Z332,Z1236,(R (R Z2323 u111 111) u125 125),Z3895⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R u56 Z2654 56),Z3995⟩,⟨(R u32 Z794 32),(R u39 Z1855 39),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4128⟩⟩,⟨⟨(R u65 Z117 65),Z1070,(R u98 Z2152 98),Z3738⟩,⟨(R u1 Z420 1),Z1280,Z2344,Z3923⟩,⟨Z639,(R u34 (R u1 Z1663 1) 34),Z2753,Z4021⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z3445,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),Z2200,Z3794⟩,⟨Z497,(R u82 Z1332 82),(R u63 Z2401 63),Z3948⟩,⟨(R Z695 u30 30),(R u98 (R Z1745 u66 66) 98),Z2921,Z4044⟩,⟨Z949,(R u39 Z1965 39),Z3524,Z949⟩⟩,⟨⟨Z276,Z1182,Z2253,Z3861⟩,⟨Z532,(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),(R Z3970 u79 79)⟩,⟨Z735,(R u34 Z1801 34),(R u124 Z2995 124),Z4088⟩,⟨(R u18 Z985 18),(R u56 Z2031 56),Z3596,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1046,Z2112,Z3683⟩,⟨(R (R Z352 u79 79) u103 103),Z1248,(R (R Z2328 u111 111) u125 125),Z3901⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u124 Z2693 124),(R Z3999 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1872,Z3319,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1077 18),(R u98 Z2161 98),Z3756⟩,⟨(R u65 Z434 65),Z1288,Z2364,Z3930⟩,⟨Z651,(R u98 (R u65 Z1689 65) 98),Z2789,Z4026⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3462,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3806⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2450,Z3953⟩,⟨Z713,(R u39 Z1763 39),(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨Z953,(R (R u39 Z1983 39) u55 55),Z3539,Z953⟩⟩,⟨⟨(R Z298 u66 66),(R u56 (R u32 Z1191 32) 56),(R u124 Z2265 124),Z3874⟩,⟨Z546,(R Z1418 u60 60),(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79)⟩,⟨(R Z750 u31 31),(R u34 Z1813 34),(R u128 (R u124 Z3110 124) 128),Z4094⟩,⟨(R u82 Z1000 82),Z2064,Z3617,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1053,(R u34 Z2122 34),Z3703⟩,⟨Z400,Z1262,(R u62 Z2332 62),Z3908⟩,⟨Z621,Z1534,(R (R Z2722 u55 55) u61 61),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,Z3327,Z4142⟩⟩,⟨⟨Z172,(R u82 Z1103 82),Z2172,Z3763⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),(R (R Z2381 u112 112) u126 126),Z3935⟩,⟨Z663,(R u98 Z1731 98),(R u56 Z2872 56),Z4031⟩,⟨Z917,(R u98 Z1942 98),Z3488,Z917⟩⟩,⟨⟨(R u65 Z231 65),Z1156,Z2224,Z3829⟩,⟨Z519,Z1370,(R Z2460 u64 64),Z3958⟩,⟨Z719,Z1780,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4059⟩,⟨Z963,(R u56 (R u39 Z2014 39) 56),Z3553,Z963⟩⟩,⟨⟨(R u39 Z310 39),(R u56 (R u32 Z1202 32) 56),Z2285,Z3879⟩,⟨Z558,(R u124 Z1429 124),(R (R Z2620 u55 55) u59 59),Z3981⟩,⟨Z781,(R u98 Z1829 98),(R u128 (R u124 Z3114 124) 128),(R Z4115 u112 112)⟩,⟨(R u82 Z1010 82),Z2077,Z3632,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1063,(R u34 Z2134 34),Z3726⟩,⟨Z404,Z1268,(R u62 Z2339 62),(R Z3919 u79 79)⟩,⟨Z631,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4011⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u103 103),Z3337,Z4148⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1114 82),(R Z2193 u59 59),Z3774⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u63 Z2392 63),Z3943⟩,⟨(R Z668 u79 79),(R u98 Z1737 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4040⟩,⟨Z937,(R u98 Z1949 98),Z3498,Z937⟩⟩,⟨⟨(R u65 Z238 65),(R Z1178 u119 119),Z2241,Z3837⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),Z2513,(R Z3964 u79 79)⟩,⟨Z723,(R Z1794 u103 103),(R u62 Z2971 62),Z4082⟩,⟨(R u18 Z972 18),(R u39 Z2020 39),Z3579,(R u18 Z972 18)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1232 u96 96) u120 120),(R Z2300 u61 61),Z3883⟩,⟨Z565,Z1447,(R (R Z2645 u119 119) u123 123),Z3985⟩,⟨Z786,(R u98 Z1839 98),(R u62 Z3194 62),(R Z4124 u112 112)⟩,⟨Z1023,Z2093,Z3639,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
