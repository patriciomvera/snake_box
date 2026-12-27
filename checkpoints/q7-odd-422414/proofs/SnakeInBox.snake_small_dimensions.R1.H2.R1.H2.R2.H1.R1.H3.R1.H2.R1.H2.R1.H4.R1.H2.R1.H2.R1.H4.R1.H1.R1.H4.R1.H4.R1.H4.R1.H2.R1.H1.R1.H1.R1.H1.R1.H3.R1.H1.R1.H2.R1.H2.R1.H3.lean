import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 548899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 6510206993) (lf 1666395641519816786)) (node (node (lf 9731956875) (lf 15436636262) (lf 9731956875) (lf 9731956875)) (lf 797232803100295312) (lf 118211594469526) (lf 3326221)) (node (lf 14429659287) (lf 1116994424628740264) (lf 6510321693) (lf 3162451)) (node (lf 6509830173) (lf 598087) (lf 127008761233574) (lf 3506557))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 102158438002440724053245970) (lf 7852679221)) (node (node (lf 7600842263877932630150) (lf 131955220676686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3557187605) (lf 123709622509781) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 175925618933792) (lf 6376087639) (lf 3408225)) (node (lf 434217) (lf 58829979639883) (lf 136905372803273) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 11677769774) (lf 900812294115631238) (lf 900812294115631238)) (lf 25841409253391) (lf 5973385237) (lf 1693419988130267192)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3359031)) (node (lf 6107127819) (lf 1745091) (lf 63229100089443) (lf 3457387)) (node (lf 56628003282983) (lf 630859) (lf 15906726059) (lf 10201096216))) (node (node (node (lf 9887797121270329483274) (lf 128655075131446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288719401) (lf 52232775720983) (lf 25502318700)) (node (node (lf 117108525703317) (lf 16108003440) (lf 117108525703317) (lf 117108525703317)) (lf 3825655833) (lf 121510733373595) (lf 3506497)) (node (lf 846763051944411276) (lf 56630687883271) (lf 2007269) (lf 3277173)) (node (lf 6715398561535624495238) (lf 6375989323) (lf 1974385) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 13825064995) (lf 1597575) (lf 1597575)) (lf 7181017131) (lf 7584096329) (lf 16443662563)) (node (node (lf 96216999387271) (lf 16107724912) (lf 96216999387271) (lf 96216999387271)) (lf 7717953587) (lf 48934106603545) (lf 3162391)) (node (lf 118209782145171) (lf 3422904347) (lf 123709890977949) (lf 3408215)) (node (lf 6509830161) (lf 860233) (lf 66527500755017) (lf 3408255))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 12416622771) (lf 136904298930391) (lf 3326247)) (node (lf 119309428007061) (lf 614467) (lf 1843297) (lf 3162467)) (node (lf 1417379) (lf 120410416455883) (lf 9150666052578913616040) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 14832804051) (lf 136904835801273)) (node (node (lf 10403094675) (lf 15033213024) (lf 10403094675) (lf 10403094675)) (lf 101717107859607) (lf 9150593986187843141784) (lf 3522871)) (node (lf 14698127515) (lf 1745101) (lf 133606435250403) (lf 3309933)) (node (lf 56628003266567) (lf 893005) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 13825065027) (lf 112710479093899) (lf 112710479093899)) (lf 3288702993) (lf 103366625961301253300994070) (lf 3162371)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 14698504347) (lf 3195205)) (node (lf 10403111055) (lf 127007486189767) (lf 1612345848116297798) (lf 3375481)) (node (lf 3825541159) (lf 113813078204559) (lf 7584161841) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 50033618231379) (lf 16309313715)) (node (node (lf 113811198713999) (lf 16644595832) (lf 113811198713999) (lf 113811198713999)) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3391773)) (node (lf 118209782145159) (lf 172626681348122) (lf 123709890863261) (lf 3359067)) (node (lf 352291) (lf 13490512009) (lf 66528037642281) (lf 3539327))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 8043744303020015894674) (lf 1103514964915290292)) (node (node (lf 96766755192972) (lf 128657222615126) (lf 96766755192972) (lf 96766755192972)) (lf 12416622741) (lf 136903762043033) (lf 3359023)) (node (lf 972878684850667668) (lf 1663171) (lf 6510288929) (lf 3408231)) (node (lf 1876137) (lf 120410282221707) (lf 58830516477995) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 13087719478) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 16443449557) (lf 136904768684216)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 101167352135830) (lf 50033349713947) (lf 3473723)) (node (lf 14698111115) (lf 1630279) (lf 1876069) (lf 3441009)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 7584194637) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 7583703057) (lf 119311441748167) (lf 3326211)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 8120639529) (lf 53332555817037) (lf 3162439)) (node (lf 1261710) (lf 127008023109831) (lf 128108608643271) (lf 3539321)) (node (lf 7046897705) (lf 13893157006) (lf 132506990739632) (lf 128653330300956)))) (node (node (node (node (lf 2617319431) (lf 1876003) (lf 2617319431) (lf 2617319431)) (lf 783720904639398026) (lf 50033618214931) (lf 2007157)) (node (node (lf 11745222791) (lf 13825253454) (lf 11745222791) (lf 11745222791)) (lf 819754100241744018) (lf 53332287332377) (lf 3178789)) (node (lf 31338296188951) (lf 3825606689) (lf 995415378645057692) (lf 3539291)) (node (lf 1400995) (lf 1663051) (lf 132506789404873) (lf 95667175669776))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 5973385299) (lf 66528306077753)) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 136904298930377) (lf 3522863)) (node (lf 50029725442067) (lf 630857) (lf 1843420) (lf 3309929)) (node (lf 1026919682631073954) (lf 8043708269824413548682) (lf 1630361895557480490) (lf 10200834072))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 1761367) (lf 1925339)) (node (node (lf 15944596496403) (lf 15436914790) (lf 15944596496403) (lf 15944596496403)) (lf 3825655861) (lf 12765561280206010400794) (lf 3375425)) (node (lf 10478164982626875817996) (lf 56629748359175) (lf 958565) (lf 3359091)) (node (lf 100617059360903) (lf 14832738445) (lf 132507057873069) (lf 136349643374616))) (node (node (node (lf 43433863553039) (lf 1876035) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849705) (lf 118761685926086) (lf 3482023)) (node (node (lf 10268893331) (lf 133057014022256) (lf 10268893331) (lf 10268893331)) (lf 101717107875993) (lf 6241869901) (lf 3342667)) (node (lf 2214830105) (lf 7896134315035445444742) (lf 127558852821158) (lf 3391869)) (node (lf 15637749927) (lf 5302231057) (lf 1990771) (lf 11677319203))))) (node (node (node (node (node (lf 1138823) (lf 1597475) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 7583948817) (lf 1666395641519816754)) (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 1080961228892078224) (lf 1777753) (lf 3211535)) (node (lf 118209782161559) (lf 1116994424628740248) (lf 6241755165) (lf 3277139)) (node (lf 2214797329) (lf 5973286983) (lf 1908841) (lf 3539325))) (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 102158438020455122562727954) (lf 8121131093)) (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 136903762043093) (lf 3326245)) (node (lf 119307280507029) (lf 175925618933792) (lf 6376087631) (lf 3490145)) (node (lf 434221) (lf 50033081278475) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 900812294652502150) (lf 15369355310) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417126) (lf 7852499029) (lf 1693419988130136120)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3408183)) (node (lf 10404368996933625331722) (lf 1679561) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 56628540153895) (lf 6241755211) (lf 15772442795) (lf 13087473688))) (node (node (node (lf 9887797121271134789642) (lf 131953610063926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288719377) (lf 48934106488855) (lf 25502318684)) (node (node (lf 954862087250813074) (lf 16241279077) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639543) (lf 14832853147) (lf 3522881)) (node (lf 990878240020267148) (lf 98530627489893313900199942) (lf 1892455) (lf 3309941)) (node (lf 8486285992611741450374) (lf 5302214671) (lf 7584194665) (lf 13087506460)))) (node (node (node (node (lf 1204363) (lf 13825761358) (lf 1204363) (lf 1204363)) (lf 3154468875) (lf 6510157841) (lf 16443662547)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 53332287348809) (lf 3490073)) (node (lf 12282159239) (lf 21072592938) (lf 121510733455517) (lf 3424599)) (node (lf 10625756950164750401552) (lf 7047159881) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 133605361377491) (lf 136905641320629)) (node (node (lf 82208726765350394861289480) (lf 14362124374) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12685058227) (lf 123709622509721) (lf 3162411)) (node (lf 119309428007049) (lf 680003) (lf 6510321753) (lf 3309923)) (node (lf 1482915) (lf 129206509478091) (lf 1925227) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 133052584837166) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 16443416787) (lf 136905574121688)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 9150593986187708924056) (lf 3359035)) (node (lf 120407060603027) (lf 1876173) (lf 8634112179769926238370) (lf 3285391)) (node (lf 56628540137479) (lf 630797) (lf 7584194667) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 13826023502) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 12617996333166656897046) (lf 3187075)) (node (node (lf 30238247673863) (lf 128658296356966) (lf 30238247673863) (lf 30238247673863)) (lf 3825639449) (lf 990912328639266970) (lf 3260741)) (node (lf 10335993998) (lf 113812943986823) (lf 1612345848116297766) (lf 3408249)) (node (lf 7046766631) (lf 13893189830) (lf 1657386792527921200) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 14631067738) (lf 1597587) (lf 1597587)) (lf 96218878664843) (lf 63227757764691) (lf 16309182643)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (lf 100617462112403) (lf 48934106505241) (lf 3490077)) (node (lf 7896026202252887867526) (lf 12685050028) (lf 1008927827197329612) (lf 3391835)) (node (lf 417827) (lf 15638143177) (lf 108807456308923179341512744) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 8929188018558074372242) (lf 1117027413064843444)) (node (node (lf 96766755192968) (lf 131955757547606) (lf 96766755192968) (lf 96766755192968)) (lf 16443187381) (lf 136904298930389) (lf 3408175)) (node (lf 972878684850667656) (lf 1728707) (lf 12986944728738600517664) (lf 3424615)) (node (lf 1482925) (lf 129207314800843) (lf 1630362445917470794) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 113261912113206) (lf 10403045515) (lf 10403045515)) (lf 96768768688294) (lf 14564368533) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 133055940280416) (lf 14161240211) (lf 14161240211)) (lf 101167352037526) (lf 12765570287955625001034) (lf 3506491)) (node (lf 981870491076804746) (lf 47834058006599) (lf 827491) (lf 3457393)) (node (lf 100617059377319) (lf 15906480331) (lf 7584194605) (lf 128653061865496))) (node (node (node (lf 43431850270731) (lf 14631329882) (lf 43431850270731) (lf 43431850270731)) (lf 97318524526737) (lf 119311441748119) (lf 3350935)) (node (node (lf 47832446984199) (lf 131957099724906) (lf 47832446984199) (lf 47832446984199)) (lf 8120639513) (lf 6510321755) (lf 3342663)) (node (lf 1228942) (lf 118211393151111) (lf 128108608413863) (lf 3187075)) (node (lf 11879653543) (lf 113813011087502) (lf 16175169712) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 1335397) (lf 1543626759) (lf 1543626759)) (lf 1053936882281627786) (lf 63227757748243) (lf 8121131123)) (node (node (lf 13892706439) (lf 15369617486) (lf 13892706439) (lf 13892706439)) (lf 1089970077883973778) (lf 66526963769417) (lf 3195173)) (node (lf 48930482233367) (lf 21475295280) (lf 6510338139) (lf 3318163)) (node (lf 1466531) (lf 50033081294923) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 117659421818926) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 6241820755) (lf 66528305946681)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 123709622395033) (lf 3162419)) (node (lf 1946378251) (lf 11953940565911115726914) (lf 1843416) (lf 3342697)) (node (lf 1368103) (lf 8634004080183119200394) (lf 15906726115) (lf 10939990040))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 52232775721043) (lf 16242262234)) (node (node (lf 46731190542357) (lf 15704342629) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 12765570287405265141786) (lf 3408193)) (node (lf 86322065875085) (lf 56630687948871) (lf 1876195) (lf 3391859)) (node (lf 127005875364007) (lf 1062970472097464460) (lf 132507057627309) (lf 10940022812))) (node (node (node (lf 43433863536651) (lf 1597541) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849681) (lf 972895731106496662) (lf 3514795)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 6241869853) (lf 3408207)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 1044962122311188646) (lf 3416479)) (node (lf 12416589993) (lf 6510207049) (lf 64329148555347) (lf 11678277678))))) (node (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 7584096333) (lf 1666395641519685682)) (node (node (lf 113809185431691) (lf 15705071722) (lf 113809185431691) (lf 113809185431691)) (lf 1466419) (lf 53332287348821) (lf 3375377)) (node (lf 12282159251) (lf 1116994424628641944) (lf 123709890978005) (lf 3293523)) (node (lf 53328528744465) (lf 7047028807) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 120410953392339) (lf 8121131061)) (node (node (lf 2214731791) (lf 136353267253326) (lf 2214731791) (lf 2214731791)) (lf 3825639445) (lf 119311441764505) (lf 3162407)) (node (lf 119307280507017) (lf 1597507) (lf 6376054863) (lf 3514795)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 8855486620552901755048) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 126455514972206) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 7852433429) (lf 1693419987324829752)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 9150593986187843240088) (lf 3424567)) (node (lf 10537361555) (lf 1745097) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 30239724199943) (lf 7315497035) (lf 15772246187) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 133053121708086) (lf 86321394720907) (lf 86321394720907)) (lf 7583703087) (lf 52232641470487) (lf 25502253148)) (node (node (lf 954862087519248530) (lf 16242221170) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 120410684874907) (lf 3547567)) (node (lf 990895282651873428) (lf 98531217785703672605851654) (lf 57731273482279) (lf 3342709)) (node (lf 8486322021408760414342) (lf 52232104501263) (lf 62129722695729) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 7181033515) (lf 7584096273) (lf 134706483716307)) (node (node (lf 11745239183) (lf 16241942642) (lf 11745239183) (lf 11745239183)) (lf 7717969971) (lf 66526963769431) (lf 3162395)) (node (lf 14429642887) (lf 21072592922) (lf 121510733389981) (lf 3490135)) (node (lf 1335331) (lf 14564270279) (lf 57731273269289) (lf 3473791))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 120410953375891) (lf 134706483601589)) (node (node (lf 792713258540826760) (lf 15369683030) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154611) (lf 136903762043081) (lf 3244331)) (node (lf 828746454143238280) (lf 811075) (lf 53332555800609) (lf 3342691)) (node (lf 1417385) (lf 113813212455051) (lf 59930565173323) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 136351119769646) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 14295916693) (lf 136905574121656)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 828762948696850582) (lf 1794139) (lf 3391803)) (node (lf 120407060603019) (lf 1876181) (lf 8929260084949279064226) (lf 3375473)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 7315742797) (lf 10201374744))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 8120639541) (lf 1810525) (lf 3293509)) (node (lf 10335993998) (lf 127008023060679) (lf 1612345848116068390) (lf 3424633)) (node (lf 3825606697) (lf 113813011087502) (lf 132507057856689) (lf 15369207836)))) (node (node (node (node (lf 873787397950750854) (lf 15033172003) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361732267) (lf 63228026200147) (lf 133605898215603)) (node (node (lf 13892706443) (lf 119860592590926) (lf 13892706443) (lf 13892706443)) (lf 133602945179827) (lf 66526426882073) (lf 3522845)) (node (lf 1253401) (lf 12685050012) (lf 1008927827197329564) (lf 3440987)) (node (lf 811043) (lf 14564270217) (lf 108807751488355205353373736) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 8929206032956583854226) (lf 2039929)) (node (node (lf 96766755176584) (lf 133055269191766) (lf 96766755176584) (lf 96766755176584)) (lf 12685058197) (lf 123709622493337) (lf 3440943)) (node (lf 1269787) (lf 1859779) (lf 15101296856) (lf 3457383)) (node (lf 1876141) (lf 120410416439435) (lf 1630362445917470762) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 96768768688270) (lf 16443482325) (lf 1990891)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 100617260679318) (lf 12765570287955625000986) (lf 3522875)) (node (lf 1286173) (lf 56630151028807) (lf 860261) (lf 3482023)) (node (lf 127005338443943) (lf 13758980237) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 25839664226311) (lf 15033172035) (lf 25839664226311) (lf 25839664226311)) (lf 132503030849709) (lf 119311441649815) (lf 3416479)) (node (node (lf 10256632912558071889926) (lf 133056611369066) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101717107974297) (lf 53332555816989) (lf 3162443)) (node (lf 10335993998) (lf 127007486173319) (lf 127008828350631) (lf 3219847)) (node (lf 12416524455) (lf 6510207053) (lf 16175136944) (lf 133051376877596)))) (node (node (node (node (lf 2617368583) (lf 1876131) (lf 2617368583) (lf 2617368583)) (lf 1053937981793255562) (lf 63228026183699) (lf 66528306159669)) (node (node (lf 113811198697607) (lf 126457662455886) (lf 113811198697607) (lf 113811198697607)) (lf 1482805) (lf 53332287234073) (lf 3227941)) (node (lf 48932092911641) (lf 21475295264) (lf 6510338135) (lf 3342687)) (node (lf 1859747) (lf 58829174317131) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 119858445107246) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 7852433491) (lf 66527500640313)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 31339772698647) (lf 136904298930329) (lf 3309875)) (node (lf 6107144219) (lf 1646787) (lf 15101296856) (lf 3359083)) (node (lf 30239724216359) (lf 8634058123378647646346) (lf 130307900334251) (lf 95667712540696))) (node (node (node (lf 13624500363) (lf 15369420854) (lf 13624500363) (lf 13624500363)) (lf 3288719405) (lf 48934106587207) (lf 7852630109)) (node (node (lf 10182981059645284720658) (lf 15705350250) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524279136309) (lf 121510733439131) (lf 3440961)) (node (lf 121506572230805) (lf 47834057990151) (lf 1908965) (lf 3424627)) (node (lf 127005338427527) (lf 1695823) (lf 1067481769849749676) (lf 95667980976156))) (node (node (node (lf 43433863536647) (lf 1876163) (lf 43433863536647) (lf 43433863536647)) (lf 132503030833297) (lf 118761685926038) (lf 3547567)) (node (node (lf 10268893319) (lf 136355683172466) (lf 10268893319) (lf 10268893319)) (lf 136901614297241) (lf 6510321749) (lf 3457359)) (node (lf 2214830097) (lf 8486466154191170060422) (lf 1044962122311188646) (lf 3441021)) (node (lf 11879653513) (lf 7583948873) (lf 64329148555315) (lf 12214255651))))) (node (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 3154485291) (lf 6510190609) (lf 1666395090623021106)) (node (node (lf 9731956871) (lf 16107044931) (lf 9731956871) (lf 9731956871)) (lf 3691421747) (lf 66526426882133) (lf 3227925)) (node (lf 14429642899) (lf 1116994424494424216) (lf 123709890977997) (lf 3359063)) (node (lf 6509830169) (lf 729161) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 133605092925651) (lf 112434528969722038816768052)) (node (node (lf 3288473615) (lf 119861129461846) (lf 3288473615) (lf 3288473615)) (lf 7852204085) (lf 123709622509769) (lf 3309863)) (node (lf 119309428007063) (lf 581699) (lf 12913153249393756520526) (lf 3539297)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 9150634525732254580904) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 128654538260526) (lf 2885787659) (lf 2885787659)) (lf 1360113478899384334) (lf 14564368595) (lf 136905641107641)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 101717107957911) (lf 9150562459341049888920) (lf 3506487)) (node (lf 10537361547) (lf 1876169) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 56628540203047) (lf 761933) (lf 1062978719843958954) (lf 117657945423896))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 62125695688721) (lf 12617996333166656897094) (lf 3129438)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 14698569883) (lf 3178821)) (node (lf 990895282651873420) (lf 118211393167559) (lf 57731273252903) (lf 3252619)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 7584194609) (lf 117658213859356)))) (node (node (node (node (lf 1597579) (lf 14362632278) (lf 1597579) (lf 1597579)) (lf 7181000715) (lf 1728595) (lf 16309313747)) (node (node (lf 13892722831) (lf 16643981379) (lf 13892722831) (lf 13892722831)) (lf 7717937171) (lf 53332287348761) (lf 3375389)) (node (lf 14429905047) (lf 21072527386) (lf 123709890928797) (lf 3539287)) (node (lf 319523) (lf 15638012103) (lf 66528037642313) (lf 3506559))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 133605092909203) (lf 136905641074869)) (node (node (lf 79724123619464) (lf 126458199326806) (lf 79724123619464) (lf 79724123619464)) (lf 12685090997) (lf 119311441666201) (lf 3309867)) (node (lf 972861642219094152) (lf 1630403) (lf 6510321697) (lf 3359079)) (node (lf 1482921) (lf 129207314784459) (lf 59930564976683) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 14832836821) (lf 136905573990584)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 101167352135846) (lf 52233044189267) (lf 3440955)) (node (lf 14698111123) (lf 1026937276964864194) (lf 8929278099347788546210) (lf 3408241)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 7315742765) (lf 15369175064))) (node (node (node (lf 112711552868493) (lf 14362894422) (lf 112711552868493) (lf 112711552868493)) (lf 7583703081) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 3825541145) (lf 53332555817045) (lf 3342661)) (node (lf 1261718) (lf 118210990497927) (lf 1612345298024710182) (lf 3449251)) (node (lf 7046832169) (lf 13893189774) (lf 16175169768) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 63228026216531) (lf 1099011914909499570)) (node (node (lf 113811198697611) (lf 123159127523406) (lf 113811198697611) (lf 113811198697611)) (lf 133602945163411) (lf 66526963769429) (lf 3293473)) (node (lf 48929945346069) (lf 12684984476) (lf 1008927827197264028) (lf 3490139)) (node (lf 1368227) (lf 15638012041) (lf 136905372803303) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 8929206034056095482002) (lf 66528306077785)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3457327)) (node (lf 1946378259) (lf 598083) (lf 15101296856) (lf 3211625)) (node (lf 1876149) (lf 129206509461643) (lf 1630362445917274154) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 96768768655502) (lf 14832803989) (lf 1990875)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515577) (lf 12765570287955624935450) (lf 3350935)) (node (lf 10478164982626875818004) (lf 56630687899719) (lf 893029) (lf 3539313)) (node (lf 127005875314855) (lf 15906611405) (lf 132507057873101) (lf 133051108442136))) (node (node (node (lf 43431850270727) (lf 15033983072) (lf 43431850270727) (lf 43431850270727)) (lf 97318524493969) (lf 118211661586583) (lf 3449251)) (node (node (lf 10256777027746147745798) (lf 136355146301546) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136901614297269) (lf 6241869909) (lf 3244363)) (node (lf 18143888220177) (lf 127008023044231) (lf 127558852821190) (lf 3375485)) (node (lf 11342766217) (lf 7583948877) (lf 132506990739632) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 102157552558725185994768402) (lf 7852679253)) (node (node (lf 13892968591) (lf 128656685744206) (lf 13892968591) (lf 13892968591)) (lf 3825639475) (lf 66526963769369) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 21475229728) (lf 6510338127) (lf 3375457)) (node (lf 368681) (lf 58829979623499) (lf 136904835915945) (lf 13087408144))) (node (node (node (lf 92919001391241) (lf 123156980039726) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 7852466261) (lf 1693419988130267224)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828646) (lf 136903761928345) (lf 3326259)) (node (lf 6107127827) (lf 1679555) (lf 1859683) (lf 3391851)) (node (lf 25841275035655) (lf 1679437) (lf 15906726091) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 126456051843126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 52232775721031) (lf 208914994790492)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 3825655849) (lf 14832853195) (lf 3473729)) (node (lf 121506572230797) (lf 56630151012359) (lf 1941733) (lf 3539315)) (node (lf 127005875298439) (lf 5302214727) (lf 1080994217999302828) (lf 100066027552796))) (node (node (node (lf 9961593089371192508422) (lf 15435874371) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030800529) (lf 118761685827734) (lf 3383707)) (node (lf 12282175639) (lf 833265998702641304) (lf 6510321741) (lf 3490127)) (node (lf 53328528777233) (lf 1646665) (lf 127558852591782) (lf 3473789)) (node (lf 15637815465) (lf 7584096335) (lf 64329148424243) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fe13882650f31 0x15a2480c3ff1149 0x15aa481c327065a 0x11e2482c18f032a) (w 0x1cba483c56906a2 0x1dbc35a472f8f0e 0x242e02a83ee9213 0x2436466858511a9)) (q (w 0x1b62487c49f0fa1 0x127c3ea49118f0e 0xfba489c8fb11a2 0x19f437149158122) (w 0x23c448788cc8dc7 0x245e3b7876c921f 0x1dbc3a849198dba 0xb41f847518eda))) (q (q (w 0x246e13883208edb 0xd3a48ec5490aed 0x1e1c35844af895e 0x24862c2863e923f) (w 0x248e33f87850ccd 0xfba492c7870ed1 0x1e1c3c2492780e2 0x24ae333871f1253)) (q (w 0x1a82365c7870d95 0x24b60d286ed0e36 0x19e439a492f8676 0xb42498c56f0e6b) (w 0x24a43b4493383ea 0x248449ac6671253 0x1ac648886b0926f 0xb42492c9250d81)))) (q (q (q (w 0xdc41f5493985ae 0x24f60fc85a89277 0xb4249fc7870e99 0xfba4a0c0fb052e) (w 0x22c1f8494380a6 0x251e0e38242928b 0x252646184f50fe5 0xfca4a5c78f0ccd)) (q (w 0xd441f8494d86a2 0x25460dd82d4929f 0x95a4a9c0fd02e5 0x14744534955813e) (w 0x148445c49578a36 0x9124abc9571152 0x1dcc35d4959841a 0x1aee0d282910d32))) (q (q (w 0xafa4adc10f02e9 0x15cc2d3495d85c6 0xeb41f5495f871e 0x258e159863292c3) (w 0x90c4b2c6b10635 0x19824b4c26512cf 0xa4021496b8c4a 0x19143a885ea92db)) (q (w 0xa623a8c5cb0b0a 0x1b2c36c496f8552 0x1a1e3b3868692e3 0x14ea4b9c1db0af1) (w 0x1dec39049758976 0x12f429d47218ef2 0x25e6080817292ef 0x20ec4bdc10102dd))))) (q (q (q (q (w 0x3fc080885492fb 0x27c0b8497f82de 0x21bc40780149303 0x214a4c2c0931307) (w 0x1c8a4c3c833013e 0x262637087238e4a 0x1bfa37ec7550df9 0x19dc36246ff8e4a)) (q (w 0x1de43bd86da9317 0x1c424c7c31f131b 0x264e38f89918f0e 0x1b3233dc67b0da5) (w 0x19ec38b49958ef6 0x21cc40980148cf7 0x265e4bd89569027 0x524ccc9910eed))) (q (q (w 0x199a40bc81710ee 0x1294257478b8f16 0x20f404f8894895f 0x148c29288a69337) (w 0x204c04a8894933b 0x268633c86b6933f 0x225a4d1c6df048e 0x524d2c817012a)) (q (w 0x21bc4078893012a 0x22a24d3c9a50a3a 0x269c4d4c51f0a4a 0x26ae48f8776934f) (w 0x26b644b809f107d 0x1474449809f1075 0x148442b49af935a 0x148445e49b190aa)))) (q (q (q (w 0x207400a49b3915a 0x524dac34f103b 0x229c4dbc14f02a2 0x148c292886f101e) (w 0x1b063c386c09373 0x1b624ddc9190c85 0x26fe16189bd8d82 0x1c1a385c76f0e15)) (q (w 0x270e3b489c18f0e 0x271642887ff0029 0x199c35b87550f19 0x1ae24e3c2470d6f) (w 0x272612386b98cfa 0x272e42a82e3116d 0x219a4e6c1db05a9 0x273e42c8855091a))) (q (q (w 0x193a4e8c77b0ef1 0x7e40dc49d38962 0x1c1e488870693ab 0x275e42c82e311a9) (w 0x5c24ecc09f02e9 0x27c12a49db812a 0x22b440781b893bb 0x277e373833a901f)) (q (w 0x19ce0d286730d45 0xa9619d82a51259 0x5ba351c09302e1 0x18ac4ea492d81f2) (w 0x65c32786510ac2 0x27864c4831e93ab 0xb524f1c42d08f9 0x5d24f2c1970336)))))) (q (q (q (q (q (w 0xccc24049e78126 0x265436149e9865e 0x5ba4f5c2c5061a 0x53c00a49ed829e) (w 0x1c4e3bd871293df 0xfc24f8c4d50e12 0x1ccc2b649f386e2 0x165c45746778cee)) (q (w 0x242436249f59166 0x24261e885388d8b 0xdf24fbc09f07de 0xf441a749f9865e) (w 0x27ee29c83eb0662 0x1744fec1db04b1 0x25c1f883ef06fa 0x280620b88be93ff))) (q (q (w 0x24443c24a0391de 0x16023c2c667063e 0x15b2502c32f066a 0x20dc00a4a078b0a) (w 0x279400a4a098ff6 0x57407249e593d2 0x52072c0c908ae 0x233a0aec86b1016)) (q (w 0x10a423e480b8a82 0x78e0cb81e29417 0x19323c7c7250f1d 0x17d2506c55d0ac2) (w 0x19e43a94a0f8726 0x20ec246884c9423 0x1fac27d88b89427 0x285e3c3873c942b)))) (q (q (q (w 0xdd41f84a198ed2 0x28762c185f49437 0xc0a50fc20d061d 0xc82181c305035e) (w 0x268c190430584c6 0x1dbc3ae4a2184c6 0x24fe49f873c8ebb 0x17ca3c3c7870eb1)) (q (w 0x17242f84a238b92 0x289e1b983f0944b 0x1cf249fc93f0b69 0x7ec140473d9222) (w 0x71c51087a49223 0x146c44a899b011e 0xfaa514c0710a3e 0x52515c32f0662))) (q (q (w 0x263418e4a2d8136 0x71c45f4a2f8cc6 0x71c5104a3190ae 0x16cc50b87769467) (w 0x28de0a2816e946b 0x5251cc7690c89 0x22ca51dc10d020e 0x28f62e485cb0be6)) (q (w 0xfc251fc55f0bb9 0x27443b54a41806a 0x291636c831c9487 0x291e18e89710619) (w 0x292644b85231171 0x1a64525c7730cd1 0x2692526c1a50002 0x1dec3ad4a4f8136))))) (q (q (q (q (w 0x190c23082c094a3 0x19fc33a87690d86 0x190a230c7590eb6 0x119422d82c1124a) (w 0x17ca230c4610c0a 0x834124446584b6 0x1d662e485ee8ceb 0x1cc63ad877b0e61)) (q (w 0x1d6e12286b1063d 0x19a40004a5384c6 0xed41f746698cd6 0x29560a481708cd7) (w 0x19823a7c9d10e9d 0x186c3024a578c32 0x296e0a7881694b3 0x249616189250c89))) (q (q (w 0x1aca52ec22d0435 0x1b363668a5f8ef6 0x298617082e30fb1 0xc74531c971061d) (w 0x299e106884c94cb 0x228a534c2e31065 0x214a535c8d30a3e 0x2252536c8590a3e)) (q (w 0x2926524851b0a3e 0x922537c28d0621 0x19f436a4a71838e 0x1b5630d86628cfb) (w 0x5d2539c09b144d 0x27c1f74a7581ce 0x29e604d83ee94ef 0x153253dc1c70add)))) (q (q (q (w 0x1dda2a6c19d0ab6 0x26c0b94a7d8d96 0x2a061d983ee94ff 0x1186146861b08c1) (w 0x2a0e44b851d1125 0x2a164d489570766 0x28e2543c40d1141 0x16143224a398b0a)) (q (w 0x1d4c33c86de9513 0x1d4e1468a468cf3 0x181a523c2e31121 0x1540b84a8b851a) (w 0x26a45414a8d80b2 0xc744de82c09507 0x1d063aa8740951f 0xc323aac1f304a9))) (q (q (w 0x8342db4a91851a 0x2a563bd873e9527 0x2a5e40b851f02b9 0x1cfa54cc67d0615) (w 0x254516473f94be 0x1ffe42887ff14da 0x26c4d2851b133d 0xafa516ca4907ba)) (q (w 0x96c2fa4a5f838e 0x233428d88be9537 0x1c063b98700953b 0xcec20f8a9f8dce) (w 0x2a8e2c185689543 0x1b9c37ac7730de9 0x27ba552c33b074a 0x28224f7c8c71122))))))) (q (q (q (q (q (q (w 0x254a553c09b013e 0xe5405a49538136 0x212413187b09553 0x2ab611e82651557) (w 0x1992555c8ff1555 0xe3429d4aaf8b96 0xcc0b94ab1869e 0x2ad6082816e9567)) (q (w 0x2ade253836708fd 0x2ae622384490a69 0x78a399c76f0e65 0x141c1a7476f9266) (w 0x2aee28285349267 0x2af601980370901 0x11fa55fc44f069d 0x11f2560c033006e))) (q (q (w 0x53c0ba4ac3871a 0x17cc0ff85a6958b 0x129c1a74ac78bde 0x12e41a74ac98942) (w 0x2b362e484649597 0x2b22567c1ad060d 0x11241a74ad19212 0x1944159863095a7)) (q (w 0x14144994ad58c96 0x2b66069816e95af 0xb5456dc0d102dd 0x2b7e24a864295bb) (w 0x141c570cac90a75 0xb5c2c1865095c7 0x193c10085a495cb 0x85c12c4ae78c96)))) (q (q (q (w 0x28d651a866495d3 0xfaa575c7410b6d 0x26ac3324aed865e 0x26ae10685cb048a) (w 0xfca577c08f07d9 0x14844c14af1813e 0x1dbc16a4af39026 0x5bc57ac0d10edf)) (q (w 0x1eec00a4af7820a 0x12a429d47bb8f86 0x226c29188bc95f3 0x19fc3bb866495f7) (w 0x2bf602180ae8cff 0xcec0008a4b0dcd 0x36401d80391497 0x5dc08f812101b6))) (q (q (w 0xa1c1458a4c8073 0x229429188c68077 0x47e239853a81b7 0x572090c1a70029) (w 0x2b520d3c8130a46 0x5c257fc64b0ac2 0x148c4294b018102 0x148c3e44b0390ae)) (q (w 0x100c4614b058f8a 0x131c29d4b078f4a 0x224a584c3430692 0x2c2e4ce88950a42) (w 0x5ca537c6cd14dd 0x149444d4b0d8196 0x14944c14b0f915a 0x12e429d4b1182ba))))) (q (q (q (q (w 0x21bc292886a9627 0x14e42828507069e 0x227c29288b0962b 0x1e8c29287a0962f) (w 0x20e4292883a9633 0x22cc29288a09637 0x229c09e87e6963b 0x22bc29088be963f)) (q (w 0x20ec290883c9643 0x1f1c29087c89647 0x172c27d8664964b 0x22cc29088c2964f) (w 0x152e2ad854a9653 0x14ca595c38d06f1 0xd2428b49e193c2 0xecc1f545158a2a))) (q (q (w 0x2b0e56184808a2f 0x2cb616089bd0641 0xb42597c5750a99 0x24a43214b318526) (w 0x2cce30d89298cce 0x1e22495c92b0a65 0x199c2698b358e26 0x2ce628d84f3166f)) (q (w 0x2cee1cd83a31495 0xc7259ec4a908f9 0xf5c2ee49bb9376 0x134c33f87108bbb) (w 0x1c462e585b28cff 0x2cfe01583910085 0x292a5a0c5970be9 0xd3a5a1c4190822)))) (q (q (q (w 0x287225ac4bb096a 0xc8432284bb84b6 0x12cc5654b4585e6 0x17bc11c85dc9597) (w 0x9c02145dd8bea 0x12025a3c0b50162 0x13cc26b4b4986e2 0x1d563aa82589697)) (q (w 0x14ca4a1c05b1285 0x1be24c9c4d51326 0x41d386710dae 0x2d3e0478172969b) (w 0x5aa5a8c3ff107d 0xffc4244b538102 0x5ec0a387dc96ab 0x75c2cd857896af))) (q (q (w 0x20403280ae96b3 0x2d76276892a96b7 0x1c325afc1f303c5 0x11b43c7c6670f1e) (w 0x1e243334b6186b6 0x2d96280892a96c7 0x2d9e3bc877b16c5 0x13cc4954b698cbe)) (q (w 0x1de43bd878896d7 0x1bbe377833a8ef3 0x5d23c4c09507dd 0x26343324b6d812a) (w 0x61c5b8c31d16df 0x1c36392870c96e7 0x1de633387790cc9 0xc445bac67d0f21)))))) (q (q (q (q (q (w 0x1b9436443118cce 0x199c16087910d93 0x2de607782e916ef 0x26de41b87fb136d) (w 0x2dee23c803508f9 0xfca5bec2fd0c9d 0x120c29a4b7f806a 0x2dec1bd84789703)) (q (w 0x2e1604787989707 0xdf61f58a7906f9 0x20fa5c3c4a90a69 0xcc0f14b898a72) (w 0x14e25c5c2cf05a2 0x1dcc3734b8d87ae 0x15a2373c33b0e52 0x33c1684b8f8b0a))) (q (q (w 0x15e40fa86509723 0x75c2bc4b938b3e 0xfba5cbc59f172b 0xdc1bc4b99811e) (w 0x16025cdc5770af2 0x24f42c04b9d86ea 0x165c325493d8aee 0x20dc3fd8a3a973f)) (q (w 0x2e8e1d5837c9743 0x14e25d2c4830a75 0x7e42d24ba789da 0x2ea630c86628b4b) (w 0x14f25d5cb511091 0x40c2654bad89da 0xcea5d7c4790902 0x1e3433346ed8dda)))) (q (q (q (w 0x15bc0f585948f1b 0x6245c24bb18ad2 0x5140438014970b 0x1e640a38a3b02e6) (w 0x6040c4897d0fba 0x1fee22c88370ff6 0x193a51dca9f0675 0x1c9438b4a9f896e)) (q (w 0x2dd65ba86668e2f 0x2ece42289371091 0x13525bacb750619 0x14ea59ac667166a) (w 0x18fa5dac539089e 0xdc423c4bb78b06 0x2eee2cb85ee9773 0x15aa5dec13502dd))) (q (q (w 0x14c0b94bbf8376 0xbcc4dd4bc182de 0x2f1617083209787 0x25b22a6c3350a99) (w 0xcbc597496d83ee 0x152e0ce854a965f 0x78214dc19b0535 0xccc21841e1832e)) (q (w 0x18c62b086308863 0xde22a7c19d0a9d 0xccc21a4379865e 0x8660cc8218886b) (w 0xee210dc1990435 0xccc21943b98662 0x10de19984368867 0x257a0f2c19703c9))))) (q (q (q (q (w 0xcbc1bd495f8aba 0xa660cd829886f7 0x18ca4b1c56112c5 0x66410e46338ac2) (w 0xef619883bc843b 0x16a21ddc3310775 0x157c2ef45a98aba 0x169e2ae85a68bbf)) (q (w 0x2a9a4b7c19b12dd 0x66452e4aa7812a 0x2cae1978b2a94bb 0x164a108c1910421) (w 0xca41d345938aaa 0xe9619483a4874f 0x189a2cac5550b29 0x64c14846278ab2))) (q (q (w 0x7360c781cc8523 0x108a2eac5570ba9 0xcac20f44238656 0x10861958420883f) (w 0x73a0e8c18f03a1 0xc9c1b241cf831e 0xd8e193836286cb 0x150a2a2c1950a89)) (q (w 0x6542a34543832a 0x2ba60498ae88a8f 0x27ba5a5c51b1695 0x64c35d49ef9062) (w 0x2d361948b4c8d77 0x2cea4ffc00f13fd 0x146c5b54b3b8652 0x2d0e1958b42978f)))) (q (q (q (w 0x27ea4c9c51b1325 0x19bc0004bc98686 0x19c633880008cdf 0x692000c66d0001) (w 0x1a6c0d2466d8d32 0x1a6e34e81a48d33 0x69234ec69f0349 0x1ba419d41a58d42)) (q (w 0xcee375833a8d3f 0x199a293c71d0a4d 0x1dec34846678f22 0x1a2e392868a8d23) (w 0x1a52349c7250d25 0x1dcc39446958dca 0x1b963b986f08d43 0x1a32344c7730d11))) (q (q (w 0x1dcc352468d8ee6 0x1aae3b986aa8d4b 0x1a62000c7750001 0x1dd434f46998eea) (w 0x1a6e3b3869a8d3f 0xcea34ec74b0d39 0x1c6c34b433b8e96 0x1ba638d87048d2f)) (q (w 0x1bb2337c71b0cdd 0x1b5c34046eb8e36 0x1aa636b86a88d03 0x19c235fc6d70d7d) (w 0x65c00a46718dae 0x6ae0d58014832f 0x520cec19d0029 0x66400a418d831a)))))))) (q (q (q (q (q (q (q (w 0x66e0cd80148333 0x520d4c1a90029 0x206c00a46d7900a 0x1bc641080148ddb) (w 0x52382c82d0029 0x1f6c00a471b9052 0x1c9641880148e3b 0x52394c8250029)) (q (w 0x1c0dc40158f2e 0x3600681b8800f 0x6e2008c0110371 0xcb42a241b9900e) (w 0x150e19685428a8b 0x15122a3c32d0a8d 0x154c2a145458aa6 0x151e2a985468a87))) (q (q (w 0x152a3a5c87d1039 0x156c2a74767866a 0x1dce0fc895e8a9f 0x6320cec3350339) (w 0xc9436b418d9006 0x1bb643d86ec8daf 0x26ba0dcc87d0371 0x220437847759352)) (q (w 0x1c1644687048de3 0x1c7238dc8890e35 0x2244392471d8fc6 0x1ca644287288e4b) (w 0x27fa00ac79f0029 0xd2c5e4477b8006 0x1e5e1e885348f23 0x8e40d685a70be9)))) (q (q (q (w 0x201656387db947e 0x20dc4218bb5069d 0x206e09e830c900f 0x2d8c40ec9d10cc1) (w 0xa601481e29043 0x66a412c03106f5 0x14e2414c00d000e 0x206c3ee882d8a22)) (q (w 0x2c8c418cb63132a 0x344553495f907a 0x27ec23a817302de 0x210c41885231072) (w 0x257c29d82850692 0x20dc2a58617050a 0x20c632a883d100e 0x144426a813d0fb9))) (q (q (w 0x252c38b853909da 0x11c43cb495f881e 0x10bc55383f107de 0x257c2918b231072) (w 0x1e5e41e88071062 0x2cda418c71316c5 0x290c490495f8742 0x1f744248b271353)) (q (w 0x211442185110bba 0x162c49749af908e 0x26bc29c49ff8b12 0x120c31981af0b4e) (w 0x201c1a4884d0a76 0x1e5c30c8655107a 0xb3c0858b5e935f 0x13b43314b3785a2))))) (q (q (q (q (w 0x248c3bb853916bf 0x26bc29d84a91646 0x1dba3cbc7970c32 0x1b624d7c005019e) (w 0x6ec1694bc99246 0x2f361d68a089797 0x201c5e7c5070a71 0x270c23547978f2e)) (q (w 0xea41be49c38c86 0x2f4e09a817097a3 0x15c1de4bd580e2 0x2f661f883eb17af) (w 0x17bc2fa8239147d 0x1c443a0878c97b7 0x135a5eec8471092 0x13ec09e86651332))) (q (q (w 0xd741a98a4a97bf 0x5c4027816297c3 0x13b43bc404f828e 0x2f965b7831e97c7) (w 0x38a5f3c0cf0861 0x58c0b380c7056a 0x1d3c33040c782de 0x2fa65e483208e9f)) (q (w 0x1aea5f5c1790639 0x24643224bed83da 0x96c2c18bef8642 0x28225f8c5f30bde) (w 0x2fce0068011000e 0x2fd62c181bb0afd 0x24ba5fbc00502a5 0x172c3bc4bf98412)))) (q (q (q (w 0x2fee42388490ef3 0xc3a5fec83109ad 0x2d8c5f189950b5e 0x2ff428887dd027a) (w 0x14443ee813d09da 0x14e432a8847100e 0xa5c08282d097c7 0x30062cb85dc97ff)) (q (w 0x2f9249cc2851271 0x17bc2fa85c904b6 0x172c4244c038b2e 0x301e2f78848980b) (w 0x201c5f18bcf1079 0x41c217848097c7 0x20e41b883f1154e 0x2c8e41e8b230a46))) (q (q (w 0x2c8a604c3770901 0x1e5e3cb8be30cae 0x2cea591c9d10cc5 0x172432f4be3883a) (w 0x3036371831c9817 0x270a4ccc99909a9 0x2f2418e49c381de 0x30465118664981f)) (q (w 0x1e144e88c1384b6 0x26643314c1596c6 0x2c8c5b14999827a 0x305e4c884d49647) (w 0xc8e3c186e30645 0x15c00189f907e1 0x206c2ff84d49833 0x26543898c1b8cc6)))))) (q (q (q (q (q (w 0x4f44918b630eee 0x307e2ec85f2983b 0x5c2610c5ff0cc5 0x3bc2354c23954e) (w 0x309e0178196984b 0x1ce24e1c2e91385 0x1bac3a44c298dd6 0x1cdc2c947498baa)) (q (w 0x15c5044c2b8d32 0x30be0438172985b 0x15044908a190e21 0x42c0b94a198c36) (w 0x30ce52081729863 0x5ca4ccc4fb1331 0x17444974c3581ce 0x39c0b745d18ba6))) (q (q (w 0x11f261cc135186f 0x17642f84c3b881e 0x30fe30c864e987b 0x4f460d4c4185ae) (w 0x263c5934c1b89f6 0x26be06a89ae931f 0x2fca593c0310901 0x28ec2104bf39086)) (q (w 0x119c1ef84d28843 0x1e2c5b1870b0e26 0x164e0f885929477 0x28ea621c9290c7e) (w 0x40423e4c45882e 0x31264af840f188f 0x2e0c423840f12bd 0x11fc41281729897)))) (q (q (q (w 0x313613e8bf2904b 0x313e26d8c3908d5 0x197a628c1870639 0x1fec3de4c538b96) (w 0x11e4067843498ab 0x31661b68c5788fe 0x316e5b189d10da9 0x1d1c2ea4c5d909a)) (q (w 0x1d1e2c187588bab 0x317262fc18718a9 0xdb42bb4c6189e6 0x3196080847e98c7) (w 0x3124633c655108d 0x212c241849f0f7a 0x31a632a884a9893 0x21346308c491425))) (q (q (w 0x312462f892a9893 0x11b400d83e698bf 0xd6c2a24c6b86ba 0x12402583e70b72) (w 0x277c3958c6b0cd2 0x135c1fd83f50dd6 0x1c2c3898a950dfe 0xe843c58b631296)) (q (w 0x10642088c69108e 0x317c51dc83b1476 0x31843fc88351082 0x732624c4f31892) (w 0x2fc21142bd857a 0x310a05fc46708da 0x1a7c39b878b122e 0x18fc2c986428847))))) (q (q (q (q (w 0x1a7e34f87370b27 0x180c30080c5083d 0x1984114831e883f 0x210429782ed034a) (w 0x162c2c486eb0ff2 0x2104599861b0c7e 0x245c33386e3106a 0x13fc5b189d10f16)) (q (w 0xfec1ff842309fa 0x13f427f88351082 0x213432b884b0c36 0x3022211cc49107a) (w 0xd4423f4c098222 0xf341e185b29887 0x3174295842298bf 0x318632b883c8847))) (q (q (w 0x108e2118c491096 0x14ca624c7210a65 0x314a636c31d1312 0xe3c2bc4c538c36) (w 0xddc23f4c6f8b02 0xdbe1b7834e98e3 0xb42639c6d90641 0x108c5c44c7581a2)) (q (w 0x31de1c98bda9713 0x2d8c4e88b5f1711 0x2d7e426884b0c36 0x2e2613782f10635) (w 0x14ea63cc65516bd 0x2d7c3cb834318ee 0x2d7e63c8423107e 0x2e9c5af8c7917f5)))) (q (q (q (w 0x119a211c423107e 0x18ec3314b5f86b6 0x302e60585ee98ef 0x174263cc35b08d9) (w 0x198c31286231712 0x129c29d4c7b8cca 0x31661a28c5898fb 0x2f6a63fc4a70a69)) (q (w 0x31e2640c3430b32 0x142c1a74c7981ce 0x1ab4108450b8a1a 0xe3c56a46ad8d36) (w 0x2040c287989907 0x25f40b88ba10f7a 0x20f24bec83b02de 0x19742d94c858cb2))) (q (q (w 0x31066208662990f 0xf4c56a847109d5 0x17bc5ed8b9b0692 0x153c2cb85771902) (w 0x15dc01b89b71913 0xf7442185970af2 0x2d5441b854f0846 0x41c41d4c8b907e)) (q (w 0xb4040835b1412 0x1ce40b781711762 0x20d442084fd0dd6 0x1e641fa83ff07f6) (w 0x123c3de4c8d8802 0x282408380f91076 0x5bc0b8802d0102 0x18d4646892b191f))))))) (q (q (q (q (q (q (w 0x1e643c587330846 0x140460a4c8d8802 0x212464681490fba 0x322c422854107fe) (w 0x211c41f883d1096 0x39c5b04c15990a 0x25f4644816f108a 0x21240c087dd0292)) (q (w 0xf74421853107fe 0x5c25b0c8370846 0x2d8460a4c8980e2 0x2d86642883f107a) (w 0x15e42bb803703c1 0xb4c154829a982b 0x42c0ef8c8b85aa 0x11fc1ad883a9923))) (q (q (w 0xb540dd80370ade 0xa1414688330216 0xffc60088489927 0xc3264ac4231086) (w 0x120c09a89b71926 0x1e2c399892b191a 0x5ba646cb63132a 0x1f740a4897d18f2)) (q (w 0x1c2c64685310302 0x325442285410f16 0x193a63cc4ed108e 0x324e16b8c8d8906) (w 0xc8264ac31d1256 0x31e45b04c9785ae 0x20f441f884b190a 0x11f40838a0896c3)))) (q (q (q (w 0x175c2f74c7996f6 0x326e2d0834e9933 0x128e25684a3069d 0x318a64ec59d0aed) (w 0x444638459d8b3a 0x15dc1c68b9a98c7 0x12fc25b834e993f 0x115622a8ad49943)) (q (w 0x2b52651c597173e 0x107a652c3450b42 0x2ec41ad83df190e 0x329e29d8b60990f) (w 0x32a63c5875d0c01 0x2b2a551c5411545 0x20dc4218cab979e 0x2d842118ca7107a))) (q (q (w 0x329e0fd85f496c3 0x2fca656c2f70c9d 0x17bc2dd85d91726 0x165c5cf8ad50c5e) (w 0x20fc2118b551086 0x135461c846e995f 0x1c5c386841706b6 0x32c64258b611296)) (q (w 0x4d44be8c8f178d 0x32945c1840f09aa 0xffc20088490f32 0x108c1ee8843106e) (w 0x32c441d894b0e2e 0x32bc5b084f3108a 0xbec3284c8f907e 0xa02658c59f195f))))) (q (q (q (q (w 0xd244034cb3845a 0x14ec6474cb5868a 0x12c2e68a4a991f 0x16e42d9835f06aa) (w 0x165c42285410ad2 0x1ccc54a8b4b16aa 0x2d8c20a841d0e2e 0x21044af894b0f16)) (q (w 0x212c21187f9106a 0x2d8427988470742 0x165c5aa435f8b06 0x17242e58c06883b) (w 0x1ddc32586190cbe 0x13cc42384231246 0x323c41f835f16c2 0x20fc20e842286bf))) (q (q (w 0x257c2fd865e883b 0x248c5ee8777175a 0xd7c5b083a11096 0x323c42388490b96) (w 0x108c4218ad50b2e 0x20ea2e6c35f196a 0x17ee1a8835b18ae 0x17ec2b4858315fd)) (q (w 0x21142a0878b0e66 0x211c42584cd0b9a 0x32d42118b61191e 0x10545f1435f86be) (w 0x187c0608b3a882b 0x105620a86010c0e 0x1ef42e6c187178d 0x108c622883b0962)))) (q (q (q (w 0x13cc1af84831096 0x2d7a2fdc83f16c2 0x187c3734aff882e 0xa1430386050a86) (w 0x3bc1a9883305a2 0x2bfc235846701ce 0x252c3c5870d0eba 0x120c41a88410c92)) (q (w 0x20dc4218acb077e 0x20ec20b84bd0f7a 0xd7c21185fb0952 0x105230fcb611096) (w 0x134c26a80ed06a6 0x1c5c3ae846b08ce 0x105c4a5878b0e1a 0x2cec5de84da882b))) (q (q (w 0x39c07480ed06a6 0x1c5c27b846b08ce 0x14fc4a584150e1a 0xf743fc8841193e) (w 0x12f43de88370906 0x17ec254883b082e 0x2d84425835f0846 0x2bfa074c5ab0c3e)) (q (w 0x3a442240ed8f1e 0x17ec254883b01da 0x212c5b0835f0906 0x1c5c62740e98846) (w 0x211c1d0894b0e1a 0x12a441d841701d2 0x2d841af84830bf6 0x32b2074c4231096)))))) (q (q (q (q (q (w 0x2e4c60a435f8c56 0x17ee2ed8bf2882b 0x1c5c5a5813512f9 0x211c1d0894b178e) (w 0x20fc07484590caa 0x1954074461f8906 0x13cc30f8a3a8dcf 0x17e43fc88351082)) (q (w 0x3184241883f01d2 0x1ddc605461f81d2 0x18644918a3b89e6 0xffc4248597173e) (w 0x2bfe41f861f0846 0x2eac2d086551895 0x108c07483dd106e 0x20ec41f84f30c3e))) (q (q (w 0x7ec6264aff95fe 0x212420085f70f32 0x18ac32f85c916a2 0x2bfc32586510c32) (w 0x108c07489230eee 0x2bfe41f84f30c3e 0xfd4024801d1495 0xf9c208841907f6)) (q (w 0x13cc1d0895f1696 0xd6c4a587170dfe 0x1ccc1ad856d18ce 0x160c20e878b108a) (w 0x3a43fc88351082 0x192c211441d907e 0x28ec424461f8c3e 0x197c37388470b96)))) (q (q (q (w 0x248c3bb861f0c32 0x2bfc20e883f09e6 0x1e5a20ec0e918c2 0x108c074841d1626) (w 0x151c350866c81d3 0x108e0478170883b 0x30e426a461f826a 0x252c386871708d6)) (q (w 0x28ee41d86e7882e 0xea457fcb8507dd 0x2a9a5a8c4b7069e 0x175c1a74b55828a) (w 0x2d861b8857696bf 0x2d5c0478ba102e5 0x25f60c2897d0f32 0x116425887bd178e))) (q (q (w 0x3a441c8a3b0906 0x5242114a3b8906 0x6143ee879916af 0x12fc5a84b9382f6) (w 0x210c41b8b930f7a 0x20f449580e91072 0x12fe241884b1476 0x2f6c1e989b709d5)) (q (w 0x103c42185ef0bba 0x12fc41f49b788ce 0xfac1c6837c897f 0x25f622c897c9477) (w 0x3a441c8b519256 0xd925d0c4b10f7a 0x19c45a686f30672 0x1354011804d0176))))) (q (q (q (q (w 0xce6235846709a6 0x134c5d5c40f18f1 0x21142a08568975b 0xfac49d8be386a2) (w 0x2ee45f1847897e7 0x2fcc1cc8b39081e 0x301e0838a3697c7 0x3a441c83ef154e)) (q (w 0xedc5d58b389817 0x30743ee8c0b0732 0x2eae42380e91072 0x160c074883917c6) (w 0x2f8e425878b0e66 0x11fa317c62f0c9d 0x2eaa3b6c3730eda 0x17242f788490b96))) (q (q (w 0x212c49187770cbe 0x2eae5f1864b0c32 0xd3a5f1c5e90641 0x2eac41f4c0b8896) (w 0x1bd41d34bab897e 0x21042d583c113be 0x78a60ec04d106a 0xb4c622c5a30b2e)) (q (w 0x103417e88490ca2 0x23c07987991066 0x11bc07380bb0cd2 0xfac1f78a7906a2) (w 0x3a441c87f9106a 0x3074423839f13be 0x122c07488351082 0x123c3de870d090a)))) (q (q (q (w 0x135402683990dce 0x105c4a5871709a6 0x20fc5d5883b1096 0x145c41c439f897e) (w 0xea45f946e781d2 0x1e2c1a785830e66 0x211c2a7859d16c2 0x2ee41b884250dce)) (q (w 0x212c42188371076 0x30922cec0e91072 0xe7c64246e7891e 0x194417e84149757) (w 0x2fce1378672882b 0x1ef420a859717f5 0x105260ec48f082b 0x20e460e892b1726))) (q (q (w 0x16745d5854f01d2 0x20f425f883f106e 0x2f6c6024415873e 0x2b5430c83490cbe) (w 0x167642388430c96 0x17cc12d8b85063d 0xe645ee85b30b92 0x15a41a883eb07e2)) (q (w 0x3a441c859d0b06 0x248c3bb86d90a82 0x2d8c54a878b0e66 0x211432c884b108e) (w 0x20fc1cf8415107a 0x30b41f8439f897e 0x10561b8893b0eda 0xd9225fc6190ca5))))))))) (q (q (q (q (q (q (q (q (w 0xd9623584670046 0xdc420a80cf08fd 0x105c19c44159772 0x167630d8bb28673) (w 0xe7e1cf8c5d1095 0x2fca329c76d1411 0x70c2b54ad584d6 0x3e461141c38b16)) (q (w 0x2e4e14f86ba8b17 0x1d8e37587630c4d 0x2fea5d5c3d1157d 0xfba5d9c39f0caa) (w 0x42423e4bdd876e 0xf4c2f74bf3885e 0x30162cb893b17f7 0x1ef21d6c3ad0f11))) (q (q (w 0xd245ed478996a2 0xf4c57f4b518986 0x2d4425b834f0bde 0x20dc32a8c811806) (w 0x2e8407488391086 0x2ecc2cb883f073e 0x2a9c07c87bc896f 0x1e640b78171030a)) (q (w 0xe6426b81350c3e 0x14cc4a587171476 0x195c491883d0e3e 0x2bfe0748839106e) (w 0xe7c41f84b71742 0x2ee43068b60896f 0x185a306c597173e 0x18a423e864f058e)))) (q (q (q (w 0xeb43294b51884e 0xd3c2d08bda8ca7 0x3076217847c9743 0x20fc495897d18a9) (w 0x2e8a4bec0e91072 0x7ec2fd4ba38686 0x17bc2fa8bdb0c56 0x17ee2cb8b9f0ca2)) (q (w 0x1f7455380f9018d 0x308e0c0816f02e2 0xf5441e84d7026a 0xdf45e8839907a2) (w 0x309641b83430692 0xdf460c86570779 0x309460ccba1068a 0x17ec495894b0e2e))) (q (q (w 0x20e432a8843106e 0x20fc25b897d01d2 0x2e8225bcbb3073e 0x2fcc5a88a09075a) (w 0x183441b854b1086 0x120c3b6884d0caa 0x241a4bec0e91072 0x194c5d6842f0b5a)) (q (w 0x160c32b883d075a 0x1ddc33285c90bde 0x1ccc4a587171246 0x211c30688450f16) (w 0x20e442684830caa 0x3344b743ad81d2 0x18a423e864f0c2e 0x25f41d68ba1084e))))) (q (q (q (q (w 0x20dc32a854b1086 0x20e442684830c1a 0x6405543ad81d2 0x19c40318c23003a) (w 0x187c0a0813d0f32 0x4d434087f9106a 0x11742c1825b0ada 0x135c2f785f30832)) (q (w 0xf4c1ea85cf09a6 0x199441e839907a2 0xefc5e8837d0dde 0x210441b83430692) (w 0x20ec242848b106a 0x1c5c3998c19108a 0x252c3c586850eee 0x195442385fb1246))) (q (q (w 0x120c1d68843106e 0x12dc0748839109a 0x2ecc426839f107e 0x132c3fd892a8033) (w 0x18d441f83430692 0xfc2031c4830032 0x2ae1b8893b17ae 0x20dc03184af0f11)) (q (w 0x3a441c883f1086 0xd2426040638906 0x2d540b743ad8686 0x11b43ee80e702e6) (w 0xa1436589c11036 0x206c02787dc88bb 0x11b4504870f0cfa 0xdd41a880e7019a)))) (q (q (q (w 0xb4c534404f850a 0x1da432282d7009e 0x15c43b9861708ba 0x2f6c2c18bd906a2) (w 0x195431a80e91072 0x5c2027c657107a 0x12de1f9845d80b6 0x113c2238453009d)) (q (w 0x2bfc64084c108a2 0x2ecc1cf883f0caa 0x18c1d6883b0906 0x1992027c0190c6a) (w 0x18d44218ac70b92 0xd0c1b38bd880c7 0x1954491877700c6 0x3a441c84150cae))) (q (q (w 0x10561e987da80c7 0x2f32229cb8507e1 0x1ef41f7817301f2 0x114c1ba8187170a) (w 0x13064a1817088a7 0x114c5c283ef077a 0x284c07488391256 0x114e32b86550c6a)) (q (w 0x2b1a2a5cbfb17b5 0x17ee1be8415882a 0x20e4421883708a6 0x114e32a863501d2) (w 0x2f6a306c0ff05a1 0x195c32a8bd9071e 0x18c229861f8686 0x2ecc1cf883f009e)))))) (q (q (q (q (q (w 0x6600c80e91072 0x11b2027c3d115a5 0x24d4322406386a2 0x27044c88338873f) (w 0x2f6a19cc5330e3e 0xea42b484538b06 0x194e1f883ef06a2 0x1a1624083e909d5)) (q (w 0x1a7e31f83890d3d 0x10b434247898ed2 0x5240b88aa7020e 0x1f6e20688488d0b) (w 0x165c4a5870d136d 0x165c2bb835106ea 0x1e643ed88370a9e 0x1a1441d81490846))) (q (q (w 0x20e427685010fba 0x13cc41e865901d2 0x5d21bac83f0032 0x103c07384eb07d2) (w 0x2a9c55a81e08ff7 0x16041f8859b005e 0x20dc2a781490aee 0x1fec23348498cb2)) (q (w 0x2704424835108da 0xdd4426861b0f12 0x178441a88410ac6 0x52421187990fb6) (w 0x14043ee86851076 0x20f4074883909da 0x13cc27e84ff1096 0x16e21bac83f0032)))) (q (q (q (w 0xfac3388399041e 0x2cca3c4c35106c2 0x2ec401081eb057a 0x1e242b7856908da) (w 0x2a9c3548739016e 0x102c32986ef0dd6 0x1e2c3868a950e66 0x21142a0894b16c6)) (q (w 0x1fe441a884106ea 0x1e643ed85e1108e 0x1a1441d81490846 0x20e427685010fba) (w 0x212c41e865901d2 0x6427984fd09fe 0x162c0b741eb907e 0x20ec0f5848f0f7a))) (q (q (w 0x3a441c84ed0d0a 0x1f74279883d0292 0x195c41f80190a02 0x20fc00c84f3107a) (w 0x7ae04783f08033 0x2ee215ec4470869 0xdd61b8847f019e 0x162e06980cb1691)) (q (w 0x1a162bb83931279 0x1912354c3691939 0x248c48b86d917c6 0xdac1f847898f16) (w 0x1e6620b846a86d7 0x5b23edc4af18c9 0x105c23347dd828a 0x15a43a385b28ff3))))) (q (q (q (q (w 0x1fee30d89ba8e8f 0x270a420c5390031 0x28e2422c61b082e 0x211463448479246) (w 0x2a9c0a28ab51066 0x1ef44268483107a 0x2b2c564883b096a 0xe341f8850917b2)) (q (w 0x210428888070a76 0x210c07488390032 0x1e3c3fc4837906e 0x2134563859c8f1f) (w 0x20e400c84a906e2 0x1676241884301d2 0xd442ce878f1075 0x14641a1879107ae))) (q (q (w 0x32d429d85390906 0x20f407488390032 0x19ec187459d906e 0x1e4626f83ea8f1f) (w 0x642838807071a 0x14e42ce80e91072 0x3a600c853b0032 0x20dc65a85190a71)) (q (w 0x3a442587970686 0x3a442586570032 0x3a614282ce8033 0x17ba2cec67d061d) (w 0x18c2403c34f07ae 0x41414d483788a2 0x5ca41cc2cf05a6 0x188c2e8484181fe)))) (q (q (q (w 0x101437748438c4a 0x212609e84d4908b 0x65a483c9d70c81 0x214a49ac033019e) (w 0x13cc4f0496f8802 0x26de1ff885292fb 0x89c1e584410549 0x89e0ac815703da)) (q (w 0x11fa152c1451389 0x100c3cd43cb8956 0x100442c444190a6 0x284e200879a9387) (w 0x261e4198987011a 0x1efa51cc2f310cd 0x1640cc4a698202 0x273c24f8a6895a7))) (q (q (w 0xc6a534c52910ce 0x26dc4314aff9792 0x163c2c885d0936f 0xa960a382a496a3) (w 0x2d5624f82f318d9 0x19b25c2c2ed0639 0xc7a5d6c25d04c2 0x143c1a74a6394c6)) (q (w 0xbac18e450f8a22 0x97413081a49767 0x4400689c4979b 0x13d44c94bd790ba) (w 0x2f5e0038bd69327 0x952044c08904ad 0x3e40ba4be384ea 0x111c2184bfb829e))))))) (q (q (q (q (q (q (w 0x1d540f282589833 0x309629c88589847 0x27c63fc841713e1 0x24ca616c0c50d75) (w 0x297412c4933889e 0x32645654c4b84ae 0x313e2e085f2989b 0x1e6a62ac09f07e1)) (q (w 0x111c5f349c39386 0x13141a284c897cf 0x132642e8bd6898b 0x2bc05881fd167d) (w 0x9942c28bee97af 0x80c1cb8b4697df 0x7e40f24397816a 0x5cc018847e98bb))) (q (q (w 0x31961eb8ac698c3 0x1f2a633c13d143d 0x31a617089d70962 0x29f650f8a7d155d) (w 0x192a4a2c3731289 0xa34301445588aa 0x1cc6398860098db 0x31e623c893508fd)) (q (w 0x16042c181bb1249 0x8fc2da49258aee 0x1cd43a085eb0ad6 0x27b23bfc77f1422) (w 0x24c54b89ed820e 0x8f43ba809f1492 0x19641dd47758132 0x2b160838ac4990b)))) (q (q (q (w 0x2af4647c6591895 0x29245628151152e 0x292427387751506 0x2a3e1708a8e993b) (w 0x32763ba8c9d02e1 0x32b640b83b514ed 0xc82596c2e11659 0xaf423f4cb5937e)) (q (w 0x32e6066819a996f 0x312a656ccad1939 0xd40198af1150a 0x5c2542c003021a) (w 0x2a146568cbb8196 0x2bc2656c775193a 0x323e647803709d2 0x5d40a8814f102e))) (q (q (w 0x32b664e8775195a 0x32f612c80591895 0x198265fc77502e5 0x26fc18e4cc18b9e) (w 0xdc461149bf85c2 0x5c402d805915e2 0x43c08388171987 0x32b44ab8cbf150a)) (q (w 0x2a5a3bac775193a 0x5cc0b8810d02a2 0x2a165418a49158a 0x11f4562c38d06f5) (w 0x33162168cad8902 0x1c42663c4030f4d 0x53c54b43e187c2 0x13aa664ca4902a2))))) (q (q (q (q (w 0x76c16943bb8776 0x33364c08c9c9997 0x333e0cc819704b1 0x2bc6197833115e1) (w 0x2bc40a78c8f199d 0x327404f8ccd02a2 0x289e04f8a26991f 0x204a666c09f02e5)) (q (w 0x32fc08781071986 0x27c28e88a7144e 0x1dd428d8c8f193a 0x289e1708cb48eeb) (w 0x204a25bc095096d 0x28b2647c10d020e 0x323c0b9816f0b16 0x255c5248371096e))) (q (q (w 0x16040fc81e0993b 0x51c40941e18aee 0x404623816d01a6 0x1e943e487e9011e) (w 0x32d60c481870302 0x11f465fc0d31459 0x4044cb84b102e6 0xb8417187c9118e)) (q (w 0x26fc3e4499792ae 0x28a40b980e70202 0x330e23a8b4e9453 0x28a40c48cb50f4a) (w 0x61c3e4437386e6 0x28a60808a29196b 0x5cc0b78cbf0901 0x71c4cb83731452)))) (q (q (q (w 0x20f445c89571492 0xdce64e8a9d0eea 0x5bc516809b15e9 0x29243ba810f02e6) (w 0xc3a41ecc9d12ae 0xdcc42b49978d9a 0x8344674373907a 0x41c2c5816e907b)) (q (w 0x327608681729453 0x12dc5148a2d102e 0x146c4ab8a4906e2 0x5e44df44b786e6) (w 0x21640a381c70fd6 0x40408788170f96 0x5cc0b880e7021a 0x146c41f8957145a))) (q (q (w 0x12dc54e877506e6 0x71c16a8858937f 0x1b6448f82470376 0x1fac131817d063e) (w 0x23c0a280d10f4e 0x41c0b9816f00e2 0x292425b8a9d137e 0xdcc28d883f12ae)) (q (w 0x5f418f43738eea 0x255e6348858896f 0x296a48dc1831235 0x293c0b849bf82a2) (w 0x30c2514c3dd156a 0x28a44df8a2d8136 0x196441e4a2986e6 0xc8436c891f048a)))))) (q (q (q (q (q (w 0x3e43e582e10306 0x28a442c837302de 0xf7404d89a500e2 0x20fc04787a704c6) (w 0x14fc2dc483d8eea 0x20f641e81709453 0x30ca524c09b1435 0x20f41b989bf0136)) (q (w 0xa3416a8a6c907b 0x1b64365830d050a 0x98c21584b714d6 0xbc01887a70902) (w 0x33240b487eb010e 0x1dd441f81350292 0xa345964a4f9506 0x195c131818314d6))) (q (q (w 0x1f2c54b80810f4e 0x434080810714da 0x293c0b780e7021e 0xdcc41e8a83150a) (w 0xc2a41ec775107e 0x912366c2450d9a 0x1cfc2db483f94de 0x29c436282c48e7f)) (q (w 0xe4c2bf46c5838e 0x296e1318b2c949f 0x29b63e381070f75 0x5a40878ab5134d) (w 0x29c61b8858094df 0x27aa54bc15102e1 0x2a760b88135051a 0x53c2748b7f1305)))) (q (q (q (w 0x2cb60b8817302a2 0x3e43e3818514a5 0x1e8c4d3814f02de 0x2cb4038808f0136) (w 0x2a0c41d88b1041a 0x196441e851d0eea 0xdc40f049a786e6 0xa3436286f11507)) (q (w 0x1dd40738a6f0ffe 0x195c382819d00e2 0x2a9c32c8729041a 0x269c4f6809b012a) (w 0x98c41f46c586e6 0x5bc4f281350ffe 0x54382820d0d8a 0x254047809b0e52))) (q (q (w 0x27b432b8659154e 0x1b160388373134e 0x5a466484e7164d 0x5a636289a706e6) (w 0xa343d08185151d 0x5743ff87c50102 0x39c0168a6f0202 0x1b14535816902de)) (q (w 0x27b432b883d0a3e 0x1bc20b4c373134e 0x1c141b88a9d038e 0x43450483f3138a) (w 0x54427480e7021e 0x5a4542817102e6 0xdcc32b89a713da 0xa6c16841698eea))))) (q (q (q (q (w 0x322c0f181af03ea 0x7240e08a4c83eb 0xdce2a086008383 0x17aa274c28d0c09) (w 0x193c2c186190e9e 0x2834474451f8ca2 0x1d3e1328a268d8b 0x90a3baca510c09)) (q (w 0xa3415f47ff8d72 0x15745b088d8907b 0x9945e2483f8ab6 0x1ac63588242934f) (w 0x282619685531499 0x11fa526c5ef11c1 0xafa535c393071e 0x2992537c6d90d82))) (q (q (w 0xc45624a85840a 0x15b254ec48108fa 0xbc6454ac58702 0x120c6214b2d83ea) (w 0xbc018858096ff 0x30ce30d8640978b 0x260a621c263063d 0x44a634c10b020a)) (q (w 0x5d265fc0030016 0x6ec0744cc998d2 0x1ae433e82430616 0xb3c0858cb881d3) (w 0x290c3304cd185a6 0x33560e388cc99a7 0x335e5ed838f07e1 0xc2a66cc5970af1)))) (q (q (q (w 0x3bc5134cdb850e 0x3f44094a278306 0x14ec0b44cdd81f2 0x338641684b499bf) (w 0x338e439816919be 0x91c672c07102e5 0x5f418f86d9123e 0x1f2466e8ce30fd2)) (q (w 0x289e29089b3144e 0x338e0478cdd02e5 0x57e0af8bd707e1 0x5c40658a411025) (w 0x1e940478b4f1616 0x289e2908b0b144e 0x2cc1f88203167d 0x2ca40478ce30bea))) (q (q (w 0x96c13182650f4a 0x80e2908b0b144e 0x5a425e82e3118d 0x339e064816e944f) (w 0x1f2466e8a270262 0x2eac29c4a2785c2 0xfbc1f883690a76 0x7f42f94ce982d2)) (q (w 0x4b453e80411652 0x195409a80c91182 0x5a429c84ed02de 0x12f44638461118a) (w 0x33a40478a2719ba 0x71c5908a4915e6 0xd3c1eb8b0b0406 0x14e4439844f1366)))))))) (q (q (q (q (q (q (q (w 0xe2230c52102d2 0x1b34363820b0d16 0x1954462828d0582 0x204445d89ab1182) (w 0x2eec594826710e2 0x118459284c701de 0xefc28883d70fd2 0x1e940388a27069e)) (q (w 0x29245798ce9011e 0x21cc10181c71642 0x120c2908b0b1366 0x5a429c844f09da) (w 0xe41b48a4e8073 0x80c0e38b210376 0xe60b4853b1616 0x80e0828adb05a1))) (q (q (w 0x80c409809b1565 0x2c2c01c885719a2 0x2bca01cc52110e6 0x2312230c10b020a) (w 0x1b6425b468b8c36 0x1e940388247123e 0x6ec0a287e9011e 0x267c0b780d105aa)) (q (w 0x5cc04d8521133a 0x1e941318b0b08c2 0x2c2c2308173011e 0x195446044b78a42) (w 0x1d4c3ad88c5041a 0x4d40a287e902fa 0x5bc038809b133e 0x98c585899d02e6)))) (q (q (q (w 0x195414688c48d9b 0x5c409a8a628ea7 0x2304106824500e2 0x296c36c891f0ea6) (w 0x337459281830642 0x148413186cd01ce 0x12dc4d8803905ae 0xf645eb83ec8d9b)) (q (w 0x14e41818acb07a2 0x1e940478ce30a76 0x2c2c4d981690d9a 0x12dc01c852110e6) (w 0xc0e29c81688073 0x12de2f98a0f16bd 0x27e2366c28d151d 0xe344fc4753871e))) (q (q (w 0x26c604a845c933f 0x26ce04a83ef1616 0x5c201ccb0b0072 0xd44094a27828e) (w 0x5c406583f11286 0x2674290899b02e6 0x55a01ccb0b0072 0x180a06cc13901b2)) (q (w 0x16842f7499b8a82 0x1ade35b8248949f 0x21624e3c1c7138d 0x270c4294a5b99aa) (w 0x297e52f80189387 0x17aa53ec5010a65 0x2a643334a8f84ca 0x34003870495b7))))) (q (q (q (q (w 0x2640b94af391ca 0x24b2594c0fd1643 0x65c1294b5f829e 0x6e400680070332) (w 0x94c0298c2699ab 0x4466a4c2784aa 0x1374224843499ab 0x13ec1918aae89bb)) (q (w 0x334c320432382fa 0x338e017817299a7 0x33a604980990355 0x95c10980990331) (w 0x5ba675c27504a6 0x31bc1bc4ced81fe 0x33c62a4858099df 0x5d2679c4011141))) (q (q (w 0x10045434cf58132 0x33de2158152950f 0x5ca67cc3ab14ed 0x76c0504cfb821e) (w 0xffc4614cfd953a 0x127c3db4cff912a 0x127c3e44d018fee 0x29ac2d34d03918e)) (q (w 0x19cc396854494d7 0x341e4168ae09a0b 0x26404680930029 0x342e1ff87b09a13) (w 0x279267ac10d19e9 0x21c4f24d0d821e 0x1eba687c10f0102 0x10043d24d118802)))) (q (q (q (w 0x10043da4d13912a 0x14043f44d15914a 0x100444a4d1789e6 0x346e30d88a29a33) (w 0x1eca68ec61b11e9 0x150442f4d1f8c36 0x348e29d88589a43 0x34961d1839b1685)) (q (w 0x2342693c4030f89 0x1e82663c897198e 0x331c543ca871a16 0xd0c1a285189a17) (w 0x285668b8a149a53 0x2e02695cd290a71 0x77412b4d2d89da 0xc6a698cbc51a5f))) (q (q (w 0xcc12b4a6f94de 0x19542a64d33805a 0xe4c2d24d358b8e 0x194269bc64d0c9e) (w 0x18c422883450b4a 0x16142f545a59a6e 0x17c269cc2650c63 0x1d743034d3b8b2e)) (q (w 0x34fe2d185f49a7b 0x16d26a0c2790be9 0x8346a1cb63152a 0x351e1d084d69a8b) (w 0xdea398c7310ad1 0x315e21a8c57000a 0x25f6294816912f9 0x8046a4c3930b51)))))) (q (q (q (q (q (w 0x6841484d4b8c92 0x19bc35386bd03a2 0xc2c187801d0182 0x247c3658243048a) (w 0x686106831b0db2 0x1b2c1228049061d 0x68436c86bd923e 0x1af20d0c20d0636)) (q (w 0x8342da46bd841a 0xe4c1c6891c9a9b 0xc540d98316923b 0x27e41e88bd8862b) (w 0xb845f4431786fa 0x24c43c64d4f830e 0x4f45fe49318a82 0x1eec24a872497fb))) (q (q (w 0x354e0cb8cd09aa3 0x355624684950f95 0x35543ec848f11a9 0x22a424f87c69aaf) (w 0x2b760828adc9ab3 0x65a6adc4550a69 0x22da6aec14f02a2 0xb3a6afcd571ab2)) (q (w 0x27944c14d61855a 0x141c1d884ea9ac7 0x11e41c78b828763 0x1f5c24788d2871f) (w 0x95c02a82529acb 0x359e25a853a80ab 0x35a60ff81f904ad 0xfc26b5c107199d)))) (q (q (q (w 0xd0c66b4d6d8ea6 0xd0c1de83ee99af 0x35c628485389adf 0x24ca6b9c5111acd) (w 0x2c0c42a8d75894e 0x217442883dd0a4a 0x3f44e24d7782d2 0xcd42a74d7981f2)) (q (w 0xe622c80388a9f 0x2f9a49ac3331269 0x34c26e4be788e6 0x31a60878c6889bb) (w 0x2eaa6aacd551ab1 0xccc0274bab8662 0x356607f8d78809f 0x1e62414c0111051))) (q (q (w 0x3f461747998a42 0x35ee10a8be29af3 0x3322652c3471949 0x6545044cc992b6) (w 0x108619584209413 0x1d8a648c0051921 0x148c07647638ab2 0x35f60bc86cc81db)) (q (w 0x31aa69bca0d1a6d 0xd0c5e84c6b8a4a 0x17462ab85d097a3 0x210a5a8c55516a1) (w 0x63c0e048438aae 0x27fe2aa89fe8383 0xce267ec02f19f9 0x6e441443398a36))))) (q (q (q (q (w 0x1b9e28e86e69053 0x257a3fcc5210ff1 0x61c5aa495f8a46 0x148629089f096ab) (w 0xee2191c2710645 0xb459349f1990a 0x32160ec8c8a964f 0x15aa6bfc3b31229)) (q (w 0xc5fb4d818a82 0xdc2b98c5c97ef 0x73601281cc9b07 0x36163ca84010fc9) (w 0x94c02a82330435 0x28fe1a18a3e9b0f 0x15b26c4cacb0a75 0x4145984d8b86b6))) (q (q (w 0x30f62c18c3c9b1b 0x78e14d800503c5 0x17c62ae855f0be1 0x17ca6c7c37b08fd) (w 0xb41694d919b0e 0x169e51f85a69b27 0x34da51fc1451569 0xa5c16a4d9583b6)) (q (w 0x35bc4fc4d97820a 0x1741f74d6f98aa 0x309e02c8c269b33 0x16a62bc8c6f0b51) (w 0x366e45284030f69 0x526cec4011149 0x1e9a6cfc15d0806 0x2eac29c4da187fe)))) (q (q (q (w 0x36966c680109b47 0x19326d3c08d02e5 0x2cb44ad4da98b2e 0x26c1b54dab821e) (w 0xd841ab8b4286d7 0x33440ec81969b5b 0x4140858cce9b5f 0x36ce04e8a409b63)) (q (w 0x36d632682ad05a1 0xa543158d95059d 0x23bc2c288fc9b6f 0x36ee0088cce9b73) (w 0x1c00680110e49 0x33bc2c04dbd91d2 0x31d60828c7499df 0x27c6d78db113b2))) (q (q (w 0x18442a74dbf95e2 0x370608281748c23 0x244c18c6913d1 0x371630d88b49b87) (w 0x16e26e3ca7719dd 0x18b430b4dc98742 0x372e08281728c5b 0xb426e6c21504a5)) (q (w 0x105c3004dcf8206 0x374e2888ac89ba3 0x3756474861b11c9 0x44392861b15e5) (w 0x2bce6ea8007001a 0x375e3d984031145 0x1c00680110339 0x440cb4dd98ab6))))))) (q (q (q (q (q (q (w 0x377630d88f89bb7 0x377e3fb84fb118d 0x37863fa84fb1189 0x1136226844b056d) (w 0x2e3a6f1c61b10cd 0x2bb451d4de58a82 0x92e12583ee9477 0x952576c5850c81)) (q (w 0x10244214de784f6 0x37a656a86ee9087 0x12044f4838d157d 0xfdc3774abf88fa) (w 0x37b624a87989bd7 0x17ca6c9c02f1b25 0x17d26f7cacb0bb6 0x42416845a78b4e))) (q (q (w 0x37ce0ed82ce9be3 0x1b526faca230cc1 0x2c8a390c5330e42 0x20dc3284df78c32) (w 0x124431f48378c9a 0x19826fcc5d116a2 0x172c30d85850efe 0x37ee0878cca8eff)) (q (w 0x27f4625805d1b8d 0x32440ed8cef013e 0xa341604dc78a9e 0xbdc17d8dd89bfb) (w 0x252c37f83e69bff 0x8144cb82449c03 0x4f44d587d31a6a 0x23c3ea879304ce)))) (q (q (q (w 0x1f3c1f78ac700e2 0x1edc53b87bd1276 0x2b245d583d70a22 0x1f245828b25094e) (w 0x18d427687c30f9e 0x1d5c0e389c89357 0x2ad413385eb0f7e 0x1eec3c985850b96)) (q (w 0x26c04787bd0faa 0x177427083b500e2 0x1f4451d83f118aa 0x1f1428b87d30f9e) (w 0x1eea270c7c70a4a 0xf4404a8ac906ea 0x1f3c1b8893b07e2 0x1d5e52481690f86))) (q (q (w 0x141c1a783690f21 0x1f3c3ab8b250a0a 0x1f623abc1690f86 0x2b2c1c6839309c2) (w 0x14141a7875719be 0x5a428387c30f9e 0x1384571816889c3 0x5a2270c7c30f9e)) (q (w 0x1d5e2708b2515f2 0x1d5c3ec89ab0a75 0x1b52270c16909c2 0x337a3abc31f131a) (w 0x1f3c58285071592 0x14943e387c302d2 0x29b2270c4e10f8a 0x1eea3c8c459021a))))) (q (q (q (q (w 0xc6a4c6c1050216 0x259412249a39346 0x44003819892cb 0x34003815c9357) (w 0x214a4e4c89b0022 0xb3a571c89d038e 0x1cfc4ac4b258526 0x157c2f7473f841a)) (q (w 0x30a42ca4e038aba 0x3816323853a9853 0x94a703c5971829 0x2182704c1bb040a) (w 0x1c40b4e0b841a 0x1e4a706c00d0022 0x52707c17f02f6 0x232c7064e11801a))) (q (q (w 0x4400386f09c1b 0x2e2a709c8d9001a 0x1ffc3334e15850a 0x219c0e388f08fff) (w 0x38661e38a4a9c2f 0x5ba70dc45112c5 0x99418f4e1d805a 0x388614582c49c3f)) (q (w 0x12c1084e238176 0x3282712c30b061a 0x389e3288bbb0bae 0x1d92274c41709d1) (w 0xa8c14886270d7e 0x1afe30c8c8c8523 0x32362b0855d0c95 0x256443081c711d5)))) (q (q (q (w 0x2dbc18d4e29848e 0x38ae2e58d4c96df 0x1f9c288886f0969 0x2fa2716c4ab115a) (w 0x1546684be985c6 0x379e0468de69c5f 0x135a567c1b3159d 0x2ac41f5478f8f1e)) (q (w 0x5ba558c8ad10de 0x3fc6664e3198d2 0x186c312841c9c67 0x198c3328229083b) (w 0x18ec11486609c6b 0x1bac5c2831d034a 0x274471a84ff0a5a 0x125c3338b630dc6))) (q (q (w 0x13f43754e358936 0x38e61798c509c6f 0x260a71dc52d0cc5 0x38fe5948e3d828e) (w 0x1d92720ce3d02e1 0x179c3304e4395aa 0xc7c2978aae9c8b 0x1bba723c7770db2)) (q (w 0x189a724c4ff09fa 0x38da721c2a71c86 0x17e441c4e3789fe 0x186c3128d049c97) (w 0x2e72727c6611c9b 0x10247244b9d83ba 0x91400e81d09ca3 0x840e741d18486)))))) (q (q (q (q (q (w 0xb9c16e8672839f 0x13f41ff8aa485bb 0x2abc20484f309fe 0xb9e18f86db13a2) (w 0x18e62f586390cc1 0x742552c1451259 0x31b20e8c66d0d4a 0x2a82636c8b51b8a)) (q (w 0x286a267c4cf0876 0x2340b8408b8116 0x2e3c0e6856a9437 0x85c12a41cd8b0a) (w 0x1cbc35281cc9543 0x2b5442241cd8cda 0x21163a085b48d4b 0x1f9a5c7cbc519dd))) (q (q (w 0x207436d4bc58a02 0x394e6bc8982903b 0x248c3bb8c771255 0xfec3398e4918ef) (w 0x2c0272acb85063a 0x31dc5224e57828e 0x1b6472a4a459246 0xed449a4c779246)) (q (w 0x39660498dae9cab 0x175272dc4bd0c9d 0x172c6a145d58d36 0x16762ce86669a87) (w 0x21bc1be83451561 0x397612d831a9563 0x289633085831449 0x37d63bb825b1be9)))) (q (q (q (w 0x359a72fc5c91775 0x38b43e3482d905a 0x34b45174e618a76 0x398e45a8dc50ff6) (w 0x22ca732c13513b1 0xdc62a4e679806 0x814734c2591846 0x1f9a735cbd3061e)) (q (w 0x60c0be87c7154a 0x26404987a31306 0x1644c14e6d811a 0x39c659487c69cdf) (w 0x260a3eec0f90fb9 0x39ce04c809316be 0x1e14102825b04a9 0x27c7354e7595b6))) (q (q (w 0x39ae36589231616 0x2f1c35fc6bf0cc5 0x1f1c4bb88a909e6 0xc7416b89cb05c2) (w 0x34cc7374e7790aa 0x1f9a737c0cb04aa 0x22a44c18181028e 0xb843e389771652)) (q (w 0x39bc12d831b1396 0x39b40b981710196 0x39ac36c87771cee 0x39ae32b88a710aa) (w 0x27c73ccb0b1245 0x30d661a82c29cf7 0x299410282590376 0xc7436c86c117a6))))) (q (q (q (q (w 0x13cc5578e669cfb 0x19942d784d69ccf 0x1b6473d8e7c8b5f 0x399a73dc855063a) (w 0x25dc0b488a916ce 0x39ec4e582e10f8e 0x22c432b88a710aa 0x1f9a5b3ce6b0caa)) (q (w 0x60c0be87c71c7e 0x39b40b981710196 0x13cc29c88a89c7f 0x2dbe2e58b6f09da) (w 0xadc4c181470629 0x18ac3e381231652 0xb5c4e582e10a3e 0x22cc40785cb16de))) (q (q (w 0x1e8c13d827304ee 0x32c737825b1c7e 0x2d9c736817302e2 0x195c32a88a71162) (w 0x30e4186412390aa 0x1b6436086cb1bfa 0xade45a828d063a 0x39cc36c8e77114d)) (q (w 0x2d8c73a892313a2 0xb843e3897702d2 0x22d414682b71396 0x39c44c142b790aa) (w 0x9646fe805905c2 0x27ac36781bb1316 0x39c09a80cb061a 0xadc736817302e2)))) (q (q (q (w 0x215409188b5051a 0xade0dd82508247 0x26744dc8e7302e1 0xb84160451f9652) (w 0x16662cc85f493d7 0x39ba5b3c4ed1751 0x5c40b987a304f6 0x32e2733ce6d1c7e)) (q (w 0x2ca40b781710126 0x39c612d831e9cd7 0x33a402c86d904aa 0xc3414c89830d96) (w 0x39ac594813501a2 0x39ae091828510de 0x5c406680990225 0x1b2c186813502de))) (q (q (w 0x1f1c170831d0db2 0x48c14288551cd6 0x24545858b749cd7 0x2ca465c805b02a2) (w 0x5c409a817310de 0x27ac3e34915850a 0xc34367898b122a 0x5cc3d1813501ce)) (q (w 0x39ac7368e3f02e2 0x48e091828510aa 0x212248ac02f18b9 0x1c412a49eb89ea) (w 0x38fe12d878498bb 0x5bc0b880f91309 0x1f745948e40930b 0x24c0a289829c83)))))))))) (q (q (q (q (q (w 0x26165948e41130a 0x39060b98e6f02e1 0x17d2735c28d16e9 0x1e12737c8b313ea) (w 0x172452b4e7384ca 0x35e40a28e3c94af 0x1f9c3e387a30846 0x38f60c081870312)) (q (w 0x151a73ac4f31821 0x8c124856f041a 0x1a8434480f70036 0x20f4143828b175a) (w 0x39de0e382bf0586 0x39d632b8e75114d 0x22d46368e351665 0x22ac43685ab1cea))) (q (q (w 0x248c3bb88a9101a 0x2bfc12d878b0eba 0x37244534e3582d2 0x108c32b85451126) (w 0x2eb409a88b50d42 0x2b6c66d830f051a 0x19f471a88b1041a 0x1e8c1308b63152a)) (q (w 0x1b8c6288e7704c6 0x1b243c587331152 0x22ac40686670d72 0x5a457f82651166) (w 0x48c41d88b71396 0x35e44fc4e3590aa 0x23c3e385a107e2 0x96c3d182e10bea)))) (q (q (q (w 0x1b8c3c28c43063a 0x99445949f98cce 0x39d671e878513f2 0x15ac5e3838b0b29) (w 0x17e432b8547114e 0xfec2ca4e7b8c6a 0x3dc0118e7d8ada 0xa3454882c51c46)) (q (w 0x1a2439d8e7b116a 0xb845d686730d42 0xc74130825d05b2 0x18d440688ab0f0a) (w 0x19f436486e3038e 0x3de3c587330cce 0x229c145813f16e9 0x1f43368a550cd2))) (q (q (w 0xb64105820700e2 0x2bfc121824705be 0x71c40688ab10da 0x39da39dc6670d72) (w 0x61c3f3873b0632 0x1ae440688ab0302 0x1e2c39986670d92 0x1e1413280f68e77)) (q (w 0x16ac73a88930e76 0x38f44fc40f7915e 0x22cc334807d1126 0x9941458bad0092) (w 0x2b6c66d830f0492 0x3dc458820d0486 0x71c40688ab10da 0x22bc333867d0d72))))) (q (q (w 0x199c3718c9481ef 0x15bc1c285948e77 0x99473745958ad6 0x32563c289f984b6) (w 0x389a711c2650635 0x21bc45688b313ea 0x2bfc16b83ff0ac6 0x1f1c71e889313f2)) (w 0x3dc2b18c95030e 0x13eb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(20,1035923583082487945),(28,14630510679),(29,2028404385074964498368057458114566),(39,1026942225236975816),(42,96768768655499),(49,12618469214426132832278),(68,792729752825897095),(69,127007485730951),(85,8634116677871190270156),(95,6937420966373282454330931436748870),(99,8117522241875204046988),(108,85837127803393394184757267),(109,1117012568180719711),(114,121508115734677),(116,15975709130772443422762),(118,4243215057748501389391),(123,616563660694390582471670816815),(143,123709488259223),(144,873791246241448070),(145,117659959418966),(174,927821796849270862),(175,66800789192905141506941070),(180,1835103),(198,80273610948643),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(208,2312459644814741122330857843318818),(210,14905419600110310195234),(211,8043708237934213775455),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(224,2089335797133173826439968242941962),(225,13208413748962376736809),(230,4605268598939598189212183455571010747722170402),(231,10847144907794660253719),(232,411078048925814595148352666896638757109794),(240,8523413684433464967302),(241,73148498399705322359160999),(242,1035927981128999046),(245,13893157009),(250,73148498413213370851410054),(257,12349530259),(264,10994736874783114616842),(268,95669055742090),(269,128654404575370),(270,128654538793098),(275,3166841946426044125748029917888472985054191642),(293,932356185419800747),(328,36272091640008663909163026),(332,100067639189650),(333,133052988022930),(338,819741454247182390),(347,792729753094307879),(350,1089990971155439762),(366,123617129618052973334986786),(371,2292177234607770325807155986563082),(385,1802335),(386,1441182670238515217),(392,51680402292762),(394,1548444),(395,4746653366473757432138642799214726),(401,4169446095850024706065),(412,1282437145588709876344517400990511179273355296),(413,14794739153262386675778),(431,1121529912375042229),(433,12027664488512367419398),(434,6937391252185562137352696987500616),(437,13893181575),(439,68916704772860842610278535),(441,13651113095330943262802),(442,1040450275608486035),(444,963883583378350214),(445,1035941177416278150),(446,8486466158039662133442),(455,70428415467721786926940354),(459,1049435480402305164),(463,544992735825428536),(466,12175256455500821782538),(467,12175328513094859710474),(470,1117015867454570701),(472,8302021236950171861131),(476,981897982156300426),(477,579422437386256546727319519370),(478,1053962173263995018),(485,1013428126947156118),(496,13355951674954057769039),(522,74962293200719308780036296),(526,299616854498445912446888902690),(527,916177787583101432530488442964),(528,282280555275775397087943393298),(529,13892796561),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(544,927841588461051958),(550,7859263338288086687922),(553,132506856292457),(554,9187568547375831818456),(558,13624262795),(560,8043744287073070301279),(562,16175169585),(593,9187505488733838868674),(599,8412692696941886718105),(602,8412728726838417309849),(603,72846451628436077546062000),(605,16174096433),(607,1121523865061097589),(608,13892698251),(610,1117015867454570648),(612,819754099772031030),(615,2028476197083329784508317662986258),(622,133055739748507),(624,121506236194840),(628,13651113095329869389879),(645,8412710713539151020189),(647,8412728729037172129949),(650,123160135155868),(651,129207314800838),(655,7895994677601493499983),(656,34760011924706101771681818),(659,15052975561944064507982),(673,194620672491619),(674,194621209362531),(675,194621209395299),(677,132506856521931),(678,16242229475),(679,16242262243),(709,1040449725315375251),(713,931039717331005828323848421448),(714,891425031574052344718489354278),(716,132506654941360),(718,6308577306),(722,616567288431679170616388649127),(723,614091106010991057464523587752),(724,9150666051479267508390),(727,940939005888312295069405503514),(742,53332421574681),(744,279807395206457740615961870370),(746,2271899778577775211286597128749090),(750,1085496168627863773),(751,131957301805228),(760,16175112368),(765,5030634339535196795099509488681154),(774,101167352135833),(776,15705333939),(783,133606837706953),(787,13724918087124272185396),(790,8966135550450710519986),(791,1121515068766748853),(792,13577348635934797389872),(793,136355885252788),(796,114861530212025706394099760),(809,886437914543026686858997063778),(819,3539038),(820,14351864145614343323654),(821,120410415939723),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,1360145914492403726),(827,1896072624640409638),(828,3023169),(829,2842939),(830,3547451),(831,3984920108869878431818),(832,3350797),(834,74962256293719262833090758),(835,3252501),(836,3186967),(837,1089990964712218714),(838,3186971),(840,3416349),(841,3514653),(842,3547421),(843,3318049),(844,14499591230488700059682),(845,14647165183078376472610),(846,14794739135668052885538),(847,62476170260689030679343862227705364546),(848,3187043),(849,11745312907),(850,2292159902540046336915620455915554),(852,1121523315976560841),(853,3186987),(854,2150183021712667094620374800023562),(856,1445681871819456550),(859,423364206314962958),(860,3547439),(861,282280554095039643588122443794),(862,1860045473197711371),(863,1711504759947231321),(864,3383607),(866,15369437304),(868,3547447),(869,3383611),(870,517944195865059350),(874,208915330392156),(875,80273610948675),(881,3547457),(882,3187015),(883,12618009843415447429145),(884,3318099),(885,14942313105852063088706),(886,80273610948709),(887,15052993570294320398402),(888,1035908187906162790),(890,3187019),(894,3481935),(895,3514703),(896,3187027),(898,1089951383434608754),(899,2810177),(901,3449175),(902,3514711),(904,1630365194696540234),(905,3416411),(907,3514715),(909,1080944184179867760),(910,702641815480746012),(912,36574249231380332807913504),(913,3514721),(914,1116972981198831736),(916,1053922586415644778),(919,3383655),(920,35063091988392191936053318),(921,3449191),(922,3481959),(925,9187577480349058039840),(926,2974017),(927,3984978645766543630350),(928,3481963),(931,896376796195283413657660768326),(932,2271899778577775247328590166507564),(933,125903880405126),(935,34154183757651457591156758),(936,36574175489444981777039408),(937,1049465171377447046),(938,96218677321870),(939,544998783004835872),(940,16175136877),(941,216198623455870990),(942,3449203),(945,297140974714950986839901093940),(947,15705358563),(950,118761685901447),(951,8486326530506415587462),(953,136355079839911),(954,1878064824006098994),(956,62129588387932),(957,7896138818633998917771),(959,36574249303445074409701423),(962,6308626464),(963,3383667),(964,4464621024278556901408),(965,3440734),(966,3473502),(967,3468402267055859253274),(968,968357492902936600),(971,1094498417932353582),(972,12618090910408166268950),(989,684627416971264024),(1005,8412683683694915371161),(1006,86321931640974),(1020,12618090910408166268998),(1021,544998782736465952),(1023,423364756406353958),(1026,74962293200719308780044488),(1027,72846340947973834312057026),(1029,8634085096041432768608),(1031,963869287847886934),(1033,981864992377716826),(1035,1008886590141939808),(1037,172629432877085),(1038,21542895724),(1040,7785513054),(1042,8486475169637231820950),(1044,1026919683100868776),(1046,1026944423119003801),(1048,2842718),(1051,1121529363692978356),(1052,1089972277175812262),(1054,1396179110161997862),(1055,125908511481958),(1056,12282175630),(1057,299616854756740860777433727010),(1058,1914089222441812010),(1059,4464621029226762141752),(1060,12765570287955625000989),(1151,95667176218673),(1152,1117005965339533409),(1153,196819561537603),(1154,196819561537571),(1155,931005871208383140415272714336),(1156,15101173963),(1157,113813010866315),(1158,9150621011627119288416),(1159,9150621011629736509529),(1160,833263249520951440),(1161,9150666047626010296409),(1162,1049465169229701263),(1163,3449209),(1164,3088705),(1165,1441214006923829265),(1166,1094503917571219657),(1167,3383599),(1168,13872496542763753201752),(1169,3383390),(1170,571996609764109550677930729494),(1171,13893189647),(1172,544999332895195192),(1173,436900847076180000),(1174,10336018579),(1175,2028448957264014187371642338213922),(1176,4243233078744483151910),(1177,68917073748282960992862402),(1178,116009685147786),(1179,4464634545523806421080),(1180,100615380738099),(1181,127008023109834),(1182,74962256293719262832951494),(1183,1661887643309064234),(1184,1094475876802961555),(1185,13892804747),(1186,118211392708743),(1187,11142297321521979711530),(1188,8855419025868775497821),(1189,3506270),(1190,113813010628679),(1191,13892698183),(1192,100617260548135),(1193,13892788359),(1194,113811266068646),(1195,8265118744350733107257),(1196,1360145914559586318),(1197,118209782169742),(1198,1396182408629731366),(1199,481935743771099215),(1200,113813212414091),(1201,136355885252793),(1202,252227970566275086),(1203,252227970566275110),(1204,508937547372904486),(1205,208915330334773),(1206,109962371203209),(1207,927841585306451985),(1208,2629947),(1209,1044962122311065775),(1210,15101141145),(1211,16711950489),(1212,14429659278),(1213,14429667481),(1214,436899197539975200),(1215,84672663699510),(1216,13892968602),(1217,963850593868234838),(1218,963866538062061654),(1219,819733753772818478),(1220,2892097),(1221,3449143),(1222,824242304827080728),(1223,4169446095849487859741),(1224,3383643),(1225,29319808829438021958082586),(1226,3416379),(1227,20334329882),(1228,522469239929061405),(1229,13651113095330943262770),(1230,119861129502799),(1231,1035947225669755014),(1232,3481903),(1233,252227970566242318),(1234,8264798949191549976654),(1235,11806425144171730042905),(1236,14056963983500848717912),(1237,68915929865476964667949194),(1238,1008884938055467054),(1239,1035943925054292115),(1240,13893197963),(1241,981902380403613791),(1242,64080595611984007657504902),(1243,1080977172481187894),(1244,963855541401804879),(1245,544999332492279840),(1246,2629943),(1247,1008926723457204320),(1248,3383639),(1249,1008919578443644982),(1250,819735405792378934),(1251,3800452647788931833870),(1252,927840490828922958),(1253,1117010367546572857),(1254,1040432131183337622),(1255,9150593984536427307062),(1256,3416445),(1257,1121530462063755417),(1258,9187573042176412975271),(1259,1117015865104793657),(1260,113811198787734),(1261,13892796555),(1262,113811266068650),(1263,14315123807345938333762),(1264,3579091739248066691104),(1265,986407080079573139),(1266,7932924192900087103622),(1267,96217603424395),(1268,14430003350),(1269,12765583799854018740253),(1270,14698602643),(1271,9150283194377475915866),(1272,113263389532298),(1273,127008023109774),(1274,616565171851665100758139199535),(1275,123708951339183),(1277,8412728724089839616198),(1278,1040432130981970062),(1279,2454431560583041301546289728946210),(1280,8486484121853924925523),(1281,8929260079443331440723),(1282,15503745190),(1283,13208413754460270542886),(1284,29922832695026112912244742),(1285,972895731307430035),(1286,16711983288),(1287,132505715417264),(1288,3481969),(1289,819734303528837174),(1290,123159933321309),(1291,3383659),(1292,36574249303445074409619530),(1293,11745312913),(1294,16174678121),(1295,172630506594330),(1296,2066247026330824744974),(1297,16174678125),(1298,1711500361364045929),(1299,10537255051),(1300,1630427866859126826),(1301,1695939),(1302,13893034119),(1303,63777848885280),(1304,8486484158686758821927),(1305,31131906138136776894717966),(1306,486447590205521994),(1307,10537320595),(1308,1116992766971658265),(1309,1035947225669820618),(1310,963867084596273238),(1311,12282208403),(1312,113809588076679),(1313,3121529),(1314,544988887534764064),(1315,136352528539703),(1316,15503843463),(1317,2028448957264014187361744988487686),(1318,129757943210096),(1319,136905372827849),(1320,3416435),(1321,211692274378219534),(1322,14698127502),(1323,25503375597),(1324,1666398390298755122),(1325,8486511180284925698087),(1326,128654740119690),(1327,93698170950993854387904562),(1328,136349642858551),(1329,26391097901082),(1330,30789144412186),(1331,1116988373153439787),(1332,9150404798711757217846),(1333,9150634525731381903510),(1334,5608490317826732245016),(1335,252231819058348070),(1336,1040455773166624934),(1337,14430101639),(1338,10335928343),(1339,13893189807),(1340,13893189767),(1341,13208332681418425950255),(1342,12986944728738331623453),(1343,13892763783),(1344,129207314800782),(1345,69823804979453883109982342),(1346,94012002533402),(1347,131955220938849),(1348,13872496541113814548536),(1349,1666395090623021111),(1350,1400971),(1351,1657386792527921199),(1352,172631043530778),(1353,1630362445917274159),(1354,3416427),(1355,14698004619),(1356,29058547754),(1357,16175136817),(1358,8486470663288824971407),(1359,1121530461929537689),(1360,1058442681200525451),(1361,13208918158718316372038),(1362,10537345171),(1363,113809252540462),(1364,977391631870337164),(1365,131953073455153),(1366,131951059410991),(1367,208914793455708),(1368,69521536626558480246456406),(1369,11208343687),(1370,12282183827),(1371,1013428127551529110),(1372,15101239507),(1373,123709756735701),(1374,118211594215559),(1375,8412710711340798935190),(1376,118761685573767),(1377,118211594494102),(1378,1612345848116092966),(1379,9150670557827942875336),(1380,8412728726839155589314),(1381,9187505493132019597506),(1382,16174129201),(1383,136351858401432),(1384,8412728726839155581122),(1385,873792346357121158),(1386,15089945614031377539106),(1387,8412728729038447247554),(1388,14161199251),(1389,6308642858),(1390,12282282131),(1391,13872496542762007986201),(1392,1026944424528675010),(1393,8486430115490425069607),(1394,136903694032953),(1395,75264635363109006095352008),(1396,129204361674891),(1397,1914089222441615402),(1398,13872496542763753201720),(1399,113813011087505),(1400,13893132463),(1401,9150675030637351862389),(1402,69519986919883712622649478),(1403,1035928531287302278),(1404,16711950551),(1405,125908712800351),(1406,60452489771367092628586630),(1407,6308692016),(1408,10335953035),(1409,981897980679020598),(1410,981897978665754648),(1411,1080983767000760399),(1412,1117016417008984216),(1413,119861130412127),(1414,10403078286),(1415,125908444364895),(1416,7896134285344537362527),(1417,16711950537),(1418,68917073739273012220854367),(1419,1053959974374162527),(1420,963883579619401744),(1421,963883581632667694),(1422,1080981572138434655),(1423,981902376980627483),(1424,11745280135),(1425,7785398364),(1426,828762948898177171),(1427,118211594018951),(1428,11745304711),(1429,977398780709625990),(1430,73148498413213370851410063),(1431,133056142303399),(1432,828762948898046099),(1433,544998783139381304),(1434,423388948615282714),(1435,8486331036855090684078),(1436,53332421525578),(1437,2028466290842674116885172300431366),(1438,1121520016703504534),(1439,109412682498185),(1440,136905372786864),(1441,2028466291749516060052333485178886),(1442,113650834045416353091026969),(1443,7379490355387416322188),(1444,1040449725517127830),(1445,1558298803491651610),(1446,262466865186225991416331452422),(1447,13892763793),(1448,299615645683329272013247643682),(1449,84672462856331),(1450,544988887534764057),(1451,120410416062609),(1452,1085494518957400233),(1453,86321394704520),(1454,995348850271780896),(1455,14698094739),(1456,1044962122311327951),(1457,3407966),(1458,436900846807285789),(1459,25503375581),(1460,63778922938460),(1461,436900847009071136),(1462,113809789468811),(1463,64681700795478512884973616),(1464,59379802374176),(1465,486442092244434969),(1466,6308642842),(1467,423369154989801494),(1468,4464535452035131523097),(1469,118761685926023),(1470,1121530462130856089),(1471,118207567044679),(1472,15101296729),(1473,69521204589670402503540930),(1474,175929981050912),(1475,136904298954967),(1476,175929981542441),(1477,8486331036855090659496),(1478,15906644173),(1479,8523413693231168536719),(1480,950360688727310483),(1481,282280554205729115229634494482),(1482,1044962122311065769),(1483,1121523315976364201),(1484,13893189777),(1485,70126220951341723301773506),(1486,1040455772629491847),(1487,1121530463808970968),(1488,75264524655621865488351426),(1489,8671005660219421860034),(1490,1843289),(1491,1843293),(1492,25503375452),(1493,1026942225639629000),(1494,14315123789751940145186),(1495,614085967264501865862003212471),(1496,7302553858654636807934968194465862),(1497,175925417476121),(1498,1843413),(1499,1693481561117065304),(1500,1040450275608510671),(1501,136905372827879),(1502,1228827),(1503,1612380482799722594),(1504,1228939),(1505,544999332492083225),(1506,963856088674574422),(1507,53332421574688),(1508,2629726),(1509,101167351906343),(1510,14905419600110645796898),(1511,15101288653),(1512,8486488679886425268418),(1513,1163291),(1514,221199),(1515,896299898462388364),(1516,1053962173465329862),(1517,132506856521932),(1518,129206508961931),(1519,486440442910031901),(1520,16617114724944771795730637837180223498),(1521,1085463729074946190),(1522,59379802308640),(1523,119861331779735),(1524,544987235649716256),(1525,175925618778137),(1526,2312442300053332916468614301057042),(1527,36574175471422334782791712),(1528,8892393559566422835232),(1529,1094493471136735379),(1530,127006881423399),(1531,119857237680263),(1532,17780452892580513814275791073520713762),(1533,120406792102030),(1534,423388948615217181),(1535,133603012305043),(1536,9187564044875917459677),(1537,1121528813869301792),(1538,9187564043225576104141),(1539,14429692051),(1540,1040449725516931207),(1541,9039931532844889342146),(1542,29058596896),(1543,6308692000),(1544,208923383955548),(1545,208923383267377),(1546,8560329705972183711912),(1547,15237433993832704917530),(1548,981904030141407378),(1549,114860719424482289828716573),(1550,1094493471136465043),(1551,132506923172013),(1552,1711431086494081075),(1553,8486322025257252274310),(1554,120958493655094),(1555,7158129430351393734795),(1556,2434166482744992868098160277864488),(1557,2271889873848535090615370251567138),(1558,282280555164959807612756787240),(1559,10067517575),(1560,12282085511),(1561,1693419988063158328),(1562,1396193953568972838),(1563,1261591),(1564,221207),(1565,118761685434451),(1566,1085496714625130601),(1567,136903694680181),(1568,1711504762094714937),(1569,175925014822929),(1570,9187564044322335940742),(1571,118761685926041),(1572,14056855885013754511392),(1573,1053938531213361290),(1574,616566986015765833424005963970),(1575,132506923172011),(1576,175928370462745),(1577,14020070494803673833564),(1578,13893157039),(1579,4908912642396202648349303235002568),(1580,8929264583050610270409),(1581,66528171769948),(1582,96768768688143),(1583,1630361895557636173),(1584,118761685434503),(1585,1040450275608289415),(1586,74962293182703810289180872),(1587,1414189112973713437),(1588,100615448510550),(1589,103375480398456633684475911),(1590,111834567502321721371443255),(1591,127008761258150),(1592,1040450275608019079),(1593,226503153811488),(1594,101167351947411),(1595,20106601917395998037720019041360560160),(1596,7969961822627082592394),(1597,7708107967586952862389626926022690),(1598,15101255881),(1599,123709823836361),(1600,132506856513737),(1601,75264561522081818073440455),(1602,8929048386624566739079),(1603,152227352245898735853383168925775443311276603399633691749269495880),(1604,1261583),(1605,1089971726278901906),(1606,16711983320),(1607,981902926401323098),(1608,133056410607751),(1609,136905572950073),(1611,175934275977248),(1612,132506923630797),(1613,75264524651118265860980930),(1614,14429569159),(1615,70126220951343373106135234),(1616,9187505488733100589209),(1617,75264561580636860640370904),(1618,1121529364297220297),(1619,132506721919145),(1620,522480785271013458),(1621,9187505493132153921730),(1622,8486470663288824971398),(1623,1121523865061089449),(1624,1121523315305275561),(1625,797232803033186448),(1626,981868288160776225),(1627,73148055835491134084399250),(1628,873796744135131270),(1629,10134642830),(1630,1053938531213467790),(1631,963870386017198219),(1632,208914994782253),(1633,977399330532548753),(1634,69521315270132641979064454),(1635,1080987069696835680),(1636,824243403734728790),(1637,1040432681274695830),(1638,13892968598),(1639,7158124910807975280774),(1640,873799495061913738),(1641,544999333834850360),(1642,8412526042313250930856),(1643,1085496166949920910),(1644,1121528813870399654),(1645,172627016982570),(1646,981868841540862042),(1647,1769567),(1648,8412728726837745918105),(1649,11208409223),(1650,1228815),(1651,10067550355),(1652,873797845257437327),(1653,8892204438074592379026),(1654,12282183833),(1655,8523413693231168536710),(1656,1094503917571063974),(1657,1080977167783567377),(1658,118209245298823),(1659,73450176591885711155806346),(1660,129206509478063),(1661,14429905038),(1662,4361238061868040971532107659731082),(1663,1080983771161567322),(1664,9150287705671201398812),(1665,9150566928848098377817),(1666,282281160255261575416230772770),(1667,1026944424528593053),(1668,96217066496016),(1669,131956429406352),(1670,968374534997622918),(1671,968374534997680271),(1672,1053921484756230223),(1673,981897978128900186),(1674,1117005966950203489),(1675,119857237205085),(1676,981897974974726161),(1677,1089984367642452046),(1678,1089999760805240938),(1679,1089950282781990928),(1680,8486321992267675230262),(1681,118759470399542),(1682,2028466291749516073564784185065478),(1683,927825093705531409),(1684,121510666248348),(1685,123709689503900),(1686,15100256345),(1687,1040428282691043463),(1688,1040455770549117063),(1689,96768768532615),(1690,1062978720112394410),(1691,9187577558973266985127),(1692,13577348635934797389871),(1693,1121528814205984944),(1694,1896078671618916402),(1695,136905372336297),(1696,132506721837225),(1697,508965588342390826),(1698,486447590205538351),(1699,104576031423286146071388186),(1700,1117024664621359272),(1701,131957033476281),(1702,1630362445917470767),(1703,436900844592824345),(1704,74959009283906837427200087),(1705,7158165463545855164550),(1706,1008923974476701785),(1707,1117015863091470423),(1708,84122774093878),(1709,9187568547375831851224),(1710,986394982230483078),(1711,1117015867252736089),(1712,1103483076057931942),(1713,6752183951195412414550),(1714,8929233021562488823895),(1715,1026944423790395545),(1716,128104850071694),(1717,64986920929199874894807174),(1718,8597218683924583137414),(1719,4746653365566915461932287771361414),(1720,15101288605),(1721,8412728729036769173657),(1722,68917073748282960992985282),(1723,8154438261760695328822),(1724,10268844167),(1725,1085496714558021774),(1726,517944195663732758),(1727,1058466322848276625),(1728,13208386729564038815782),(1729,128106460790951),(1730,927827294809759772),(1731,1067481766359851174),(1732,1121521666641985730),(1733,13208337187767973437478),(1734,101167352160403),(1735,69521204589668203077222534),(1736,1085496164869333158),(1737,101167351849095),(1738,75264635363083714307678375),(1739,133602945056915),(1740,113810930253963),(1741,1117005966950203505),(1742,1117005965339402257),(1743,7600716163088030679153),(1744,1008885488952139792),(1745,1026944424662884552),(1746,8412544060559849750675),(1747,11745280145),(1748,1121530463808970936),(1749,73148498557333508340269202),(1750,2089335804690251633263741172465674),(1751,7158165463547801387146),(1752,7158160955548516860042),(1753,113811198763143),(1754,9187523484988258820246),(1755,75264598469595566888624303),(1756,9150675058121249792105),(1757,4624869764775942602002249773301894),(1758,1116991675178483832),(1759,932346290217803914),(1760,100615649910926),(1761,878302542450212950),(1762,1089988765688963158),(1763,8929278100996183482543),(1764,13355924648408021327914),(1765,12282126478),(1766,1058442681200779430),(1767,968375087236792473),(1768,13651113095330339184727),(1769,68917073748281861346967709),(1770,136355684065397),(1771,1089984369185931377),(1772,124806650757288),(1773,564559297457987292910505246854),(1774,1090003059340124272),(1775,1117012564825276509),(1776,1089990967061004381),(1777,1116992770998689846),(1778,108203325485551235583762502),(1779,132502896590993),(1780,2292159898610742275262896285294626),(1781,123314603015258981706301506),(1782,103367622207080622914215958),(1783,616566985757479885145285984429),(1784,968375087236792467),(1785,1040432681274720431),(1786,226515569508401),(1787,16442441820),(1788,511804786775567017320404041085301027045410),(1789,1040449723772100783),(1790,1396179110161997846),(1791,1121521114201645228),(1792,423381800648753166),(1793,1974501),(1794,136905641173177),(1795,75264524642109965081100456),(1796,96768767647783),(1797,1053942371987087403),(1798,1008905284121591904),(1799,684626314707345437),(1800,564555065922452710034360025104),(1801,1035926881885814886),(1802,8486331036854822174771),(1803,9150620988537844391975),(1804,2028471242602572963435951522136070),(1805,136355885293753),(1806,10335936647),(1807,175929444130848),(1808,1396146123604934675),(1809,175929444204591),(1810,11585897409256026914860),(1812,91282533493058971835424782),(1813,1630365194696540207),(1814,8302030247994227081244),(1815,7158165463547868733606),(1816,100615649837142),(1817,113811735830681),(1818,1117015867252981846),(1819,14942313113000029519938),(1820,175929981411353),(1821,1711431636585488417),(1823,11879039008),(1824,963867089025744982),(1825,2434178864865948503441732438204450),(1826,208914994831409),(1827,1855545176065056816),(1828,15052993577442286829634),(1829,828762948831068275),(1830,299616854350871959857212489762),(1831,7707615263521902538926897058086946),(1832,15053052125886978695234),(1833,7895895594564756521046),(1834,8080624277619236724887),(1835,10537279627),(1836,7158165463547801387151),(1837,1121530462734844057),(1838,21476286520),(1839,136905372786797),(1840,8302030246340462870552),(1841,73148314085355080850538528),(1842,113811198754843),(1843,1085485169685217313),(1844,8486434619096563007630),(1845,63228227280922),(1846,963866537121988641),(1847,9187442415792154263638),(1848,21476286496),(1849,62128715587616),(1852,227063782621390),(1854,59822521210098784730589738204687302694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae457f82bb0485 0x35324fccadb0cce 0x1a8469d85450b92 0x96c1328bad1166) (w 0x2b6c66d828d13f2 0x2a544fa88b1041a 0x22ac3338b630cfa 0x38d407b8563101a)) (q (w 0x20ec42a81691152 0x151c0e140f78246 0x19a4337866d0e56 0xb0c10582070036) (w 0x247c360872f0486 0x1b6414682870516 0x71c18d8a6f1346 0x2ed425b853a8387))) (q (q (w 0x22b412d82651166 0x82c33844b790de 0xc2c0e280bb0e5a 0x20f46fe8a910a86) (w 0x21b445a8c6d051a 0x1b2c3c38655101a 0x70c18d86d90d82 0x22ac40680f7096e)) (q (w 0x22dc4e585ab10da 0x70e42a81231076 0x283c4fac3d7069d 0x14e429d89f98be6) (w 0x325612d8c6d976a 0x71c4b488b312ce 0x22c4106886f115a 0x173c2a28d4c92d3)))) (q (q (q (w 0x19a4337866d0e56 0xc2c66d828d0516 0x6f43658a170d7a 0xc6c4b386d9038a) (w 0x27d429c4e27841a 0x22cc64085f3176a 0x22bc713825b04ca 0x272c0e188b112d2)) (q (w 0x203445688ab10da 0x3dc41d885510de 0xf941b141c38246 0x151c2b5856f0b1a) (w 0x19c4336872b0de6 0xb0c00d86690cde 0xa1c14586c10e5e 0x1b641058207051a))) (q (q (w 0xc6c4b38a6f1346 0x198a00dc1c715fe 0x90c35989d1187e 0xb844bb87c686c7) (w 0x22ac436801b07cb 0x6e25b85ab101a 0xc2c14686551169 0xc6c36c86cb10aa)) (q (w 0x150c31086028b1b 0x19c4337872d034a 0x37f40e281bd0176 0x22d4548828d107a) (w 0x163410582070caa 0x1b6436086cb0f0e 0x2034455886d0636 0x6c1f285ab10aa))))) (q (q (q (q (w 0xd8a00dc855096e 0x1f1c25e853709da 0xd8e4b382d705c2 0xf5c1ec83970bed) (w 0x14ec29c8acb097a 0x99413188b30f46 0xe5e43788ad04b6 0xd8c0e383e51c4d)) (q (w 0x6c458820d072e 0x22ac43680f70386 0x48c41d8855101a 0x3de640834e8037) (w 0x14d42f78483176d 0x1b5433084ed0b92 0x1b3c36589170eee 0x151c2b541238616))) (q (q (w 0xd8e27986628387 0x36221f2c20d15b5 0x1ace29c858d8a0e 0xc0c367c5111b11) (w 0x1b3e36785388de7 0x2e9c36a48558fce 0x25a66268d5a92cf 0x180a4e5c6551161)) (q (w 0x1cac0d285430c3a 0x27d610382428c3b 0x29124fcc44f13f1 0x1f1c4c287e70302) (w 0x5a445384f316aa 0x2102537c6571152 0x22da5dbc7c71cda 0x5146b14a6f94de)))) (q (q (q (w 0x3fc4bf87e7028e 0x1e8c3e381811af2 0x1b641318e39063a 0x5a415c892315fe) (w 0x22dc61fc01b1152 0x260a537ca6f1076 0x356e0b58b53010e 0x5a45aa8bb7145d)) (q (w 0x1fea5dbc01b1152 0x22a43e38d5f030e 0x26145e24e27916e 0x20ea4c2c8a9176e) (w 0x37147138985187e 0x261645b8a6f116a 0x391a2a4c54919dd 0x38dc5e64a6f9246))) (q (q (w 0x1f9c0a4897e976f 0x2f162798501114e 0x1e8c04380531ac5 0x29140c4897f02e6) (w 0x22a40b482b9178a 0x6c5ff801b01fe 0x261417987c705ae 0x2f1462d4a45916e)) (q (w 0xbcc3e38a45116a 0x6c15c88b7130a 0xc3a4c2c8a902d2 0x1b2c4c889d10b5e) (w 0x17ca522c6d90db6 0x10042e487a304f6 0x27441ff86651166 0xbec4074c3f8db6)))))) (q (q (q (q (q (w 0xb9c2db4e2785ee 0x285c10685cb0d7a 0xb9e132831f0db2 0x17cc2fa85db1935) (w 0x193452b85f68bb7 0x9d45118b728d7b 0xb5c17e8e270f8e 0x288e4c288a90036)) (q (w 0x25f4407848306bd 0x6c12d827504f2 0xb2c5f3861694af 0xb2c14a82d08597) (w 0x84c40789d50c56 0x38bc69f82cb84aa 0x2ffc6d7809314ae 0x21bc32a87671446))) (q (q (w 0x195c45384f31806 0x27564c288a90036 0x1d24511c20d0615 0x10fc3b181a30546) (w 0x274433286630792 0x1b6436d83870d96 0x68e279831f12fa 0x1d2636d89d11821)) (q (w 0x168c40782951715 0x17662f985f50bb2 0x8343c182851531 0x168c45886651716) (w 0x17cc2fa85d90b92 0x96c3a4831d05ae 0x300c4ea883b0346 0x21b432b88a709e6)))) (q (q (q (w 0x261431a88a91156 0x17662f0801b0bf2 0x31a23a4c1690f09 0x27560b781710102) (w 0xc3c18580c11725 0x356c0a38e5294af 0x1e8c17e80ff17fe 0x61c0c487e70f8e)) (q (w 0x261445485d90302 0x2abc4e545d98036 0x203a54cc6db13a2 0x34240e982550426) (w 0x36dc5ff8e2f1b5e 0xc7c16b825b04e2 0x22cc4378a99063a 0x195c45384f30bb2))) (q (q (w 0x2a66454801b130a 0x2a6441d82e71395 0x22cc45488ab10da 0x2ea469b49cb8bb2) (w 0x260c36581df0eee 0xa1409a8147061a 0x2ffc16882d31ab6 0x1e8c17e80ff178a)) (q (w 0x61c0c487e70f8e 0xae42ec89cb0302 0x176600d89851152 0x1cea4e5c1691c7d) (w 0x38dc39c473b9752 0x24c42b58595070a 0x2a846d74a998a82 0x74c4078da519d2))))) (q (q (q (q (w 0x272c60f8e271c5e 0x6c4c2886f115a 0x5a416b8c0e96e7 0x1cec0f68a989727) (w 0x1b643bb8733063a 0x6ec3c289230f16 0x272c5c98e2f1cde 0x21b42f08b731162)) (q (w 0x22a40b4886f1156 0x22d400d89850c6a 0x2c24e5c83b0bb2 0x1f9c046827300d6) (w 0x27442068c1b0f46 0x1b6436d86cb1322 0x6c16b8e27063a 0x176445a898502d2))) (q (q (w 0xedc6df406b9152 0xc7c61f889314ee 0x6c32c88a709e6 0x37dc6ca4a999152) (w 0x1ac54c825b1c5e 0x21bc32c88a709e6 0x6c4c288a902d2 0x1ae4e588b31076)) (q (w 0x22c4454816914dd 0x29be4e588b300d6 0xb3c02a8d331971 0x350a54cc1db1996) (w 0x76c10288af0a82 0x1e8c046825704aa 0x22c4537825b04e2 0x20ec4e588b300d6)))) (q (q (q (w 0x176445a81690036 0x158c70a83e480d7 0x1d2412d8d3f1cde 0x26140b488b31726) (w 0x1766458823d0036 0x13cc49187770e75 0x5a44548659114e 0x1ac2ec873b930a)) (q (w 0x1ac39d88b105ce 0x1ae45488ab10da 0x5a45ba813512fd 0x3fc16882850572) (w 0x61c3e3801b05fa 0x1ae454898500d6 0x94a2ecc5410c0d 0xc8239dc0550436))) (q (q (w 0x3ec4c147499536 0x26161008b949153 0x1b6417886cb14ad 0x272e106831f0342) (w 0x2562537c659163d 0x16e25b9c6b919ca 0x2e4e2a08b63152a 0x19841e682290ba9)) (q (w 0x195445a8dc518b6 0x1ddc5c2831d05e2 0x17843c289230db2 0x2e562d5880d1156) (w 0x371462d8d2d126d 0x2e544598655116a 0x39025cac8af00d6 0x21bc5ff8ba99cb2))))))) (q (q (q (q (q (q (w 0x28f43304bc58036 0xc7416b8bc51b8a 0x248c12d86d90eee 0x22dc5ca88b10f0a) (w 0x96c16b8a98972b 0x2f245e2c31f063a 0x2e5600d886f172a 0x13b4608c53900d5)) (q (w 0x22dc36d89d10daa 0x2c2a60fc655116a 0x1f1c32c8c3f9c66 0x22dc60f831d05e6) (w 0x3fc6d34c1f8036 0x307e60f8b949937 0x195c585861f0bf5 0x18fa2fdc86f115a))) (q (q (w 0x133c1c1c5690706 0xa2462f85cf13fe 0x1b54330843b018a 0x274448b83731336) (w 0x1b743978a170f0e 0xdce2a086d90db6 0x14d41cc84ed1469 0x2f4451e84b51562)) (q (w 0x224a267c86f115a 0x1f1c61f84cf0a3e 0xc7c18e825b05e6 0x22d46e2854106e6) (w 0x2034455886d0bf6 0x2e5400d88b700d6 0x133e60f88b1115e 0x954508825b0c61)))) (q (q (q (w 0x299418e82050dbe 0x27c3e38bd305e6 0x147e00d8b0b187e 0x2e243bb826b0399) (w 0xdcc3308b85063e 0x195c45a8dc50a82 0x133c45985cb0a3e 0x21b44578c1f1162)) (q (w 0x22dc15c880d1156 0x73641d8b950036 0x260c66481450fcd 0x324404f8ae909f6) (w 0x22d44538b0b0daa 0x6c0ed86550cb2 0x27f41798a84899f 0x30fc04f87c717a6))) (q (q (w 0x371a28fc01b1616 0x133c28f86df8cae 0x7345e286db13a2 0x6c437883b172a) (w 0x10742b541cd916e 0x186c52b820d047e 0x17d42e485830cc2 0x1ccc18e88b30be6)) (q (w 0x96c132826104ba 0x1e2c36c87770cfa 0x22bc49186670f0a 0x6c15c880d1156) (w 0x2c043d1441d916e 0x5bc3ad8c6904c6 0x4d400d8bd300e2 0x173c23289ca899f))))) (q (q (q (q (w 0x2034455886d0b92 0x3532232c01b0572 0x9743a087771c9e 0x298c36886cb04c2) (w 0x1194267820d061e 0x83473988b308cb 0x22ac2fc86551162 0x10742b188b7101a)) (q (w 0x37d43c2441d839a 0x371473988b31246 0x10760e688b7083a 0x172c18f86791a71) (w 0x22bc2fd88b304ca 0x22c420e81cd116e 0x22ac232451f8caa 0x119610685f9101a))) (q (q (w 0x994267c4cf14c5 0x147c2b184651166 0x22dc32a88b1041a 0x2e9c3ab4465839a) (w 0x73445a806b096e 0x22ca25bc8b708ca 0xdcc3bf831f192a 0x22b4455886d0a82)) (q (w 0x1e8a1b9c86f101a 0xfbc038808514a6 0x77c07d8983076a 0xa1416782d10f8e) (w 0x398c09182d705e6 0x48e00d88b500d6 0x1e8a28fc6b1063d 0x6ec28f826313aa)))) (q (q (q (w 0x224c64889b919de 0x8342a7865b0246 0x12dc4588373115e 0x107423288b51b8a) (w 0x6c03588b7039a 0x172c40e831e8247 0x22c409188b304ca 0x7342328dc5096e)) (q (w 0x16fc5584123916e 0x7364378ba30be6 0xb5c3f38a3f1751 0x19f438b831d1836) (w 0x199c4a586d90eee 0x196445381cd1cf2 0x1e1412d88b510de 0x736035801b0caa))) (q (q (w 0x22b40e6859712d1 0x1954091806b10de 0x1e8c0468e40839b 0x22cc3c2825b04e2) (w 0x11840b941cd839a 0x1964585809f17ba 0x1e120e6c01b039a 0x20ec091806b072e)) (q (w 0x1d44d14373839a 0x37417781bf00c2 0x1be4343869b0d02 0x13645a683a70dee) (w 0xf3c023822b0bfe 0x1994144828f088a 0x55c0ac8a630cc6 0x1f9c53784fb1036)))))) (q (q (q (q (q (w 0x264434889d10de6 0xc7c36c86db0d96 0x1964453899d072e 0x22b44558655116a) (w 0x48c035886f101a 0xdcc0e6883b0b56 0x1862e588b2808f 0x4d45e980931c61)) (q (w 0x13ec42a40758036 0x37643788ad148a 0x36bc0e980930595 0xb5c3b38bff1c5e) (w 0xc7c18e8bc504b6 0x21bc32d807501ba 0x22c400d812300d6 0x133a06ec8a7008e))) (q (q (w 0x37441d820d072e 0x11c458812300d6 0x361c2c18bbe81bb 0x19820dfc5f30d7a) (w 0x193430c85f500c2 0x1ddc399856b0b06 0x150449181bb0f16 0x96c16b88af1c5e)) (q (w 0x2f2418f831d178a 0x21bc41d8657116a 0x11c458801b0246 0x17246a2406181ba) (w 0x22cc73785f30a82 0x2f2418f825b04ca 0x11c4588123116a 0x18606e80610cae)))) (q (q (q (w 0x55c33184450521 0x1a444e8830d01b2 0x13ec36c86db0d96 0x9546cc8dbe81b3) (w 0xc7c18e825b05ae 0x1f1c2fc87e701b2 0x196c03a809f0de6 0x22b44538b0b187e)) (q (w 0x18d403582b910de 0x6c0918061008e 0x27c3358cc880eb 0x193c5b3853481b3) (w 0x12cc21983b081bb 0x73643788ad1596 0x389c6d28daf01ba 0x21bc456827504f2))) (q (q (w 0x1b6450b83e081bb 0x37bc55d85da8457 0x6fc43788ad1c4e 0x224c11588b301ba) (w 0x274436c872f01b2 0x22c445785410db6 0x36600d8657116a 0x5446348c851305)) (q (w 0x1aa06ec01b029e 0x36632b80dd01b2 0x1aa0dfc6df0035 0x7346d7422b8a76) (w 0x37bc2d241cd90de 0x8ac0e68d8d1b4a 0x96c16b8e2f03a6 0x6fc06c831f063a))))) (q (q (q (q (w 0x22b403a865701ba 0x6c091806b10de 0x298a03ac061008e 0x22b41cb86f3163e) (w 0x1e429340d990de 0x2c0414787a30ce2 0x743658cc90616 0x1b6409a80710092)) (q (w 0x298c3ad851f116a 0x13341cb8657063e 0x1d441d820d01b2 0x48c02388b100c2) (w 0x14a400d880d10da 0xe84549401d80d6 0x1860e98838808f 0x1e8a03aca171c55))) (q (q (w 0x38b41f7817d011e 0x22d430f84c71756 0x2ed427688b718b6 0x1ac45685390a76) (w 0x2eec51d40d9803a 0x36456583d707a2 0x21bc456853b0a72 0xbcc4b240d980d6)) (q (w 0x2f4c4bf80710f8e 0x8341d0878f026a 0x316c45a86551162 0x37600d88a70572) (w 0x8142d08bab0b8d 0x1864074864d0c9e 0x199433182d70b92 0x248c3bb8aff0cce)))) (q (q (q (w 0x6c27688ad0a9a 0x165c6268ca28247 0x21bc45686550246 0x399c41d806b0a72) (w 0x1b3c58f4123803a 0x22c410683a10f1e 0x20ec06e88b70246 0x22b429c84ed1cce)) (q (w 0x224c00e806b10de 0x256206cc8a701b2 0x1f1a091c20d132e 0x1f9c1a7817912ea) (w 0x6fe28485050a0e 0x73643788ad0a72 0x96c43788ad18d9 0x1ac00e81cd01b2))) (q (q (w 0x60c0be8e6081b3 0x224a0e6c01d00d6 0x5cc41d808f01ba 0x37600d80ff1b4e) (w 0x274432a86d51169 0xc6c5b786db1162 0x1e8c06e87c705e6 0x13b406c88b3039a)) (q (w 0x5e442a40dd914e 0x21bc45689770f8e 0x21bc45681be839b 0x20ec7368e40837f) (w 0x6fc06e825b04ca 0x1ac60881cd116e 0x36606c88b3003a 0x1e8c51f817d0fcd)))))))) (q (q (q (q (q (q (q (w 0x29fc029808f1306 0xae407f897f02e6 0x37629c81bf1616 0x1f9c047815f0845) (w 0x1f1c0c181790f46 0x14e40df8b0b01ba 0x74035801b01b2 0x1ae30d87f4803b)) (q (w 0x215a06cc48d1b39 0x13cc46340dd978e 0x6fe3cc870482bf 0x199206cc0d90a65) (w 0xb645e686eb0792 0xc9c195846e839b 0x18e03183ec8457 0xc82148c09d1a5d))) (q (q (w 0xd6c53d426d84da 0x9fe13f8d3e8597 0x364299848d0f69 0xdce2808d8481b3) (w 0x165c43140d981b2 0x10043d9439790be 0x167c2bf43a79146 0x248c36c8304879f)) (q (w 0x14cc2798d1887c3 0x10762798b2287db 0x1efa222c27304a9 0x26aa232ca611472) (w 0x17ba259c1b9001a 0xb8c3cd44b78b46 0xc7413184cf8f6a 0x13cc3d244d9863e)))) (q (q (q (w 0x21c44af88828a3f 0x30c33445278656 0x1ec1f184d709a6 0x4f43f243e380fa) (w 0x75c41c454d912a 0x187e1c080be8bf7 0x19ae2ac85550c7d 0xc840dd82d705a5)) (q (w 0x165c3284671848e 0xcd419785768cf3 0x1c4c1e084d68d03 0x2ba1e0c4f116c6) (w 0x44708468782b6 0x96c05a4691800e 0x1ac653388f68d37 0xcd4004832f03c1))) (q (q (w 0xbd414a8dce8d7b 0x1b7e1fd8e488da3 0x1e52379c3890ec5 0x191237bc1810312) (w 0x15ba37cc2e3091a 0x21c0b5472f86b6 0x172c450416b81fa 0xb8c4524757913e)) (q (w 0xb8c6de477f90a6 0x4438e44c98992 0x2d4a3c3c00d000e 0x6043c247e7828e) (w 0x21561068dc89077 0x3400380110e35 0x22b60c087e490df 0x259614684170c0d))))) (q (q (q (q (w 0x22ec4088871125d 0xa60fb802892d3 0x58a0fbc4f31181 0x2c24bfc3130476) (w 0x18ac6d4499780a2 0x26ae1ff815c933b 0x7824dcc1410cdd 0x4fc4dc49cb86a2)) (q (w 0x26e62098a4a827f 0x227a4eac22d0965 0x2bb447b4a359a22 0x23da51cc8eb11e6) (w 0x319c4634a3d841a 0x23ca522c8f70fee 0xa143064a53841a 0x298e0c387d48c1b))) (q (q (w 0x4400680071025 0x21be470886e94cf 0x2292537c35b11d9 0x299a542c7c5093e) (w 0x127c3c94a67917a 0x14cc54284010f6a 0x1a463d58690950b 0x383c3db81850f29)) (q (w 0x14a450a892a9527 0x2aee28087f69563 0x1fca57fc5010fc9 0x13cc5424b1f8a02) (w 0x1f140bd87e49647 0x2d9e5fe87f2969b 0x2dbe3ea817b0fe5 0x19925a6cb4d07fe)))) (q (q (q (w 0x115c0714b958eae 0x147a22bc16102ce 0x340c1f64ba9881a 0xfb65428b230a3e) (w 0x132a542c68508fd 0x1940584b238692 0x5360a684ea977f 0x23e25e2c20d0ffd)) (q (w 0x20fc5424bc99666 0x24843f74a8586e2 0x395449d4bfd80d6 0x1a1449e8bb918b2) (w 0x16a42b18371107e 0x2a162b18a849823 0x26bc645803703e9 0x30fe23e847f183f))) (q (q (w 0x15da2fdc1af0bf5 0x2f2447d4c598aba 0x31b61b8847e9793 0x325641480070edd) (w 0x340dc80071bb5 0xa6e156829a9993 0x20e2598c0fb1661 0x20e22d2ca0d0b4a)) (q (w 0x34720f1cb8b03c6 0x120c5ae48398b96 0x2da62e58b6896bb 0x22ca3c3c7ed0f0d) (w 0x230a672c7d5091e 0x51c4ed4d11955e 0x347654682189a33 0x5cc0a38d931aa5)))))) (q (q (q (q (q (w 0x2545434d2f82de 0x354a6a2c1711a6f 0x34be5ff8d2f0216 0x33426adc081152d) (w 0x11726cacd5303be 0x42c617445d8102 0x2d365a6892a9b33 0x33ea6cec61b126d)) (q (w 0x18542be4db79a1e 0x2842c589e48afb 0x53c55a458b80a6 0x1c94423871a8c2b) (w 0x51c0b74dbd8de2 0x5bc2c581729b8b 0x2cb40b9458b821e 0x1ed403c88a49b8f))) (q (q (w 0x1e4608087909b93 0x370a4c6c0ff1319 0x146c4f54dc3801e 0x2f4619f8bd093d7) (w 0x36d25d1c33f1745 0x6547264db585ee 0x17562ab85d49bb7 0x176a01dc1930075)) (q (w 0x148c70045db836a 0x36628e80d89bdf 0x194a1f1c52307c5 0x4c6e1451d9502) (w 0x351e2918d468ca7 0x27e26e1c5591bb5 0x9f42ed49f98be2 0x107628d841c9bb7)))) (q (q (q (w 0x228444e8d1b1241 0x37d604a819a8a37 0xc9c44587f910d9 0x2c9c0188cb69bef) (w 0x12ce11984b2996f 0xb324c9c13d1325 0x4f43f842cd8376 0x80c6c989e49c03)) (q (w 0x43c0b7817300a6 0x38462e588ce9c1f 0x1eba70ac5971535 0x389e1068a5304ce) (w 0x305a715c2031b29 0x395c40b4c17826a 0x14ec5da84c69c5b 0x38ce6a88dbc9c63))) (q (q (w 0x316a71ac05709d5 0x38f646a88d3142a 0x359e29c85071acd 0x11b43cc835b117d) (w 0x349e69387929c83 0x2d1a723c22b10d9 0x33ba554c53b1552 0x1c0068011032e)) (q (w 0x4f445f4b478372 0x76c2d44e4d8fde 0x172c49f86309c9f 0x1f443eb893f8a82) (w 0x22d449f88ae9ca7 0x1f5249fce53092a 0x2ccc6dc4e53892a 0x12543e84db9873e))))) (q (q (q (q (w 0x281454c4e55915e 0x169c2f94e5983b6 0x398604b8bdc8b4f 0x29525e4cdb91791) (w 0x7e439d4db9811a 0x2eba731c5f50b4e 0x1eb25d7c32f0682 0x100c3d74e678806)) (q (w 0x384a737c89f1cdb 0x21bc57986410b0a 0x39de08782d09ceb 0x317c2218621125d) (w 0x3a2310c6650cc2 0x34043f5492f841a 0x954102830e9a03 0x92e1258d349cf3))) (q (q (w 0x3042030c1af00c1 0x2d845388a8503f2 0x36dc0a7865a835f 0x3244087816f0b16) (w 0x1467b8b2683f3 0x386c30b458b80a6 0xa5c2408575150b 0x358c2178add17e6)) (q (w 0x5bc0b980530b16 0x383c2bac459021e 0x352c2be82d48b17 0x2c9c63881df06ee) (w 0x5bc0a381731ac6 0x11640878e0f147e 0x30ea2bece0f0aea 0x141c07b4c118906)))) (q (q (q (w 0x205a07bc6590a0a 0xc424d5c71b1356 0x12344684c71841a 0x360267bc8fb1166) (w 0xb5c7074d4b8376 0xcf41998bae9c37 0x39ee6748a26975f 0x37c273fc1d300a9)) (q (w 0x20c5504e81852e 0x1f5c2c28c329543 0x127c48789130ed2 0x278a619cbc91246) (w 0xbcc5f749e38212 0x1bc438d87bb17df 0x3a1617987ba9d07 0x1eea743c1891a11))) (q (q (w 0x186c4904e89830e 0x1da43ea87d10fae 0x3a2e619892305e6 0x2852746c5291abe) (w 0x3a3e294892b1cae 0x2ad4719ce851c65 0x7432b8ba91d1e 0x14a46af8e8d1256)) (q (w 0x3a4e71c87d49d23 0x2ea474781451c65 0x3a4c7488657142a 0x74491892b0db2) (w 0x2ea674685291abe 0x2d3269bc0811a6d 0x345c02d80e700c6 0x34dc513817102e6))))))) (q (q (q (q (q (q (w 0x14a46af894b0e1a 0x5446ad8d4480c7 0x38ca5a6c01d00c6 0x2d3600e8b4d15ee) (w 0x18e0498a9700c5 0x28fc0b9808d1525 0x2d340318e33020a 0x3a2a031cba9003a)) (q (w 0x172c3304a938a52 0x18ec24f89130fa6 0x248c6198a930eee 0x2f044f24b4d8a52) (w 0x186c20e4ba9821e 0x2a4c24f8d030fae 0x2ea2549cb4d0cb2 0x211a5a6c06315ee))) (q (q (w 0x13cc45f87c905e6 0x24ac36c8e930cae 0x34c54e4ba99246 0x5cc0b7809f1d0e) (w 0x2a4c5a68ba9021e 0x2e1456a406380c6 0x31ec377852d0f0a 0x248c36c8777080a)) (q (w 0x244c3e687b90f82 0x18c24f84970936 0x3a1c0b940638a52 0x3674378491381fe) (w 0x2f343c24a938e0a 0x174254ec92b1c6e 0x358a5a6c8231106 0x37a43184ba98206)))) (q (q (q (w 0x1014415888b11de 0x125c2ac861b1072 0x172c41048398936 0x23d2458c8b11867) (w 0x39246294c339866 0xb5c1908a3915aa 0xcb42a982851b9e 0x30cc3008605032a)) (q (w 0x22c4081847d081e 0x12342418b851072 0x1da43a686d90936 0x2d8c52889230eee) (w 0x5cc0298a929073 0x2ff407f8a3f02de 0x33b2458c2651076 0x81c51cc30f026a))) (q (q (w 0x18fc27f84fd13fe 0x221c4768ddd0cc6 0x2f2417688b1104e 0x1ddc3b4801900c6) (w 0x22c6333867d1246 0x123400e8103187d 0x22c603188b10906 0x23bc3c2861b1c89)) (q (w 0x1bbc56a87849527 0x240c48289370886 0x10243358a930b0a 0x1ddc39982ed080a) (w 0x1e2c5e4892b0ed2 0x28fc4894a939246 0x2a4c3b4818117fa 0x22c603188b11246))))) (q (q (q (q (w 0x19844ff82251471 0xbb427f84fd0c7e 0x316c3b487770cfa 0x209c49186671792) (w 0x23e46ee88ed110e 0x13cc6248362844b 0x18c458822486c7 0x22c631d831c844b)) (q (w 0x107433184ff12d1 0x22c43c28b8904d6 0x125c41c8b850cb2 0x248c3bb86d90936) (w 0xb5406a8c8a9073 0x20e430d8e3a9163 0x1ddc3998a0711de 0x11fc1a889230f16))) (q (q (w 0x120c23e88b10376 0x18c246801d0206 0x10744614839844a 0x23e449888f30cb2) (w 0x6ec41c88ed1bba 0x11f423f83511162 0x120c246801d0206 0x18c2112c063044a)) (q (w 0x240c48289371086 0x1ccc491874d0b0a 0x395c37848398f16 0x210e3f787ad15ee) (w 0x20e251cc08f1081 0x210c41cc84705e2 0x99473981810312 0x2145ee48438032)))) (q (q (q (w 0x2e1432b8968810b 0x13f4204826f04d6 0x2f1c3c286d909fe 0x20e2549c9231256) (w 0x1eb241cc8470632 0x2a4c0c488391936 0x20e603182251086 0x210e5e386571185)) (q (w 0x2bdc549ce570e35 0x6040c487f30f62 0x20c5df4bfd9086 0x62464d87b0977f) (w 0x18c41c8bfd1086 0x2b5464b4839844a 0x154c0dd86ef05a6 0x24142b48a07080a))) (q (q (w 0x10165c285851206 0x22fc47584f3155d 0x210c29884049087 0x1e2c36c87770e66) (w 0xd4424d84971246 0x74081848308fe 0x11f42158655091a 0x120c246801d0206)) (q (w 0x101603182251072 0x18dc33285ad0ad1 0x1e2c20e87770e66 0x19544798b391246) (w 0x101447688c309e6 0x11fc207842b06a2 0x123400e810308fa 0x18c11288390906)))))) (q (q (q (q (q (w 0x8965788cce80c7 0x22a2202c08f02e9 0x33b43dd442b8206 0x123423e801c8b5b) (w 0x31a44f248398906 0x10ac3dd4843829e 0x3fc3db442b8196 0x6040b988a9828e)) (q (w 0x3fc3dd4bfd830e 0x2ea43dd4c338196 0x6ac08a83069753 0x2ebc5d48d530242) (w 0x61c2d64ba988b2 0x244e4898e88975f 0x1ed261fc67d1cf1 0x18c47d840d1602))) (q (q (w 0x325e55a87249893 0x37a2624c0631892 0x2dd42048439053e 0x27ac18e892b0782) (w 0x1b6427a883b027a 0xf064a587171246 0x276221cc09312b5 0x304426a4c9b820a)) (q (w 0x30464a587171256 0x74c1588129060d 0x3a045f982d501ae 0x345e0848297085e) (w 0x231c1e081470fed 0x544473888f105e 0x34de03188fb1892 0x20bc1e081450fed)))) (q (q (q (w 0x23ec46388e7111e 0x18c6248d370e4a 0x18c69b8725029e 0x395c3924c499892) (w 0x1fdc3da8a3f1a6f 0x18c62481810312 0x31261ad88a280c7 0x10d41a284471b1d)) (q (w 0x242e02e890a9a8b 0x2a722ecc4170bb1 0x186c5c2863f0b12 0x248c36c878b122e) (w 0x11b462488ee9b1f 0x33b43eb4c498f32 0x2c08781f49b3b 0x11ac4158dac9b9f))) (q (q (w 0x7d26d6c79908da 0x36b44774de98016 0x39c6f44dad8f32 0x245c278866b1b5a) (w 0x252c3c5892b0e1a 0x37a600e848d008a 0x37a26a2cd451959 0x39c4f34de99b9e)) (q (w 0x245c278866b1b5a 0x252c3c5892b0e1a 0x36b600e848d008a 0x36b2136c2f104d9) (w 0x25626d6cde90872 0x12345e34de984c6 0x1dba71dc01d1c67 0x38ec08788390c26))))) (q (q (q (q (w 0x726d6cbc71b5a 0x36b66d68e330872 0x6fa722c2791cfd 0x3d20dfc0e7020a) (w 0xe044ef8689168a 0x3d63cc87f90046 0x3672344cdf70cd6 0x2dc3448d9d968a)) (q (w 0x1b6415c81bf03ea 0x13bc4a5870d0ed2 0x248c38f853309e2 0x6fe0318dad003a) (w 0x1a263e98de90f25 0x14a40df8ab51751 0x307c41c41bf9b5a 0x123400e810f08fe))) (q (q (w 0x2fca0dfc1bf0906 0x3a0414b89af150a 0x123400e8c1f9752 0x1d9c6d68529178e) (w 0x186c1b14de9837e 0x37a432a81be86c7 0x1b645a285ac837f 0x16b624689230ed2)) (q (w 0xd0c1a583d3158d 0x3d26f4cbd907d6 0x367405b866b0572 0x13bc2788df70b5a) (w 0x24ac36c87690e1a 0x123403189231296 0x1c1207acdad003a 0x29ac3a4436386c6)))) (q (q (q (w 0x22c46f881d305ae 0x42464d8cad01aa 0x14a45d489230db2 0x36b40df80f500c6) (w 0x16b61798ade81eb 0x38ec3a4cd171751 0x14a46d681bf01ea 0x198411489fe81eb)) (q (w 0x186c3c28b850c7e 0x1ddc3b486d909fa 0x6fe49583c71246 0x231445f881110e2) (w 0x94a535c01d091a 0x2eda64dc27903a6 0x1e145c28c5b0936 0x2ede49186d91b1e))) (q (q (w 0x126c27f82f112d1 0xc743308229092e 0x1e140df8b8518b6 0x1b6440888710c36) (w 0x231445f89230eee 0x1ba430f41bf81ea 0x13f45c28bcd153a 0x1b64246892b0f0a)) (q (w 0x21c44a5870d1246 0x8a62fc88111176 0x21c44ff8ac512d1 0x2efc3d2461f9022) (w 0x1540dd861f04d2 0x250440946e984b6 0xb5c17887c90dd2 0x13f45c2831d1c72))))))))) (q (q (q (q (q (q (q (q (w 0x1b643998a1509fe 0x248c3c5892b0f0a 0x123411480190a52 0x187a114c8bf003a) (w 0x9741308a57047e 0x1e145c284fd063a 0x1ccc49186d91176 0xf1c333867d0f16)) (q (w 0x22fc2fc82b91256 0x18ec71b866289ff 0x1e145c2831d179a 0x126c49187770db2) (w 0x22ec438801909fe 0x10e43a4449b9022 0x3d40df82290936 0x363c45a40f58a52))) (q (q (w 0x11ac72388af101a 0x222c4158c76837f 0x2a7227fc61b1a36 0x18fa30fc88b1056) (w 0x10e45d446e9944a 0x1ee45db474993c6 0x6fa406c7d70f82 0x26bc0fa80e7021e)) (q (w 0x1c3400c84eb081e 0x248c3b4866b1296 0x187a0dfc92b09da 0x18fc20a861b06fe) (w 0x2e142a585830aba 0x1b64031866b037e 0x3d432c89230ed2 0x1f3440641bf8032)))) (q (q (q (w 0x278c0fa8103121e 0x120c246849f003a 0x3d42948019037e 0x1dcc1f584fe8207) (w 0x17d4374821f1b0e 0x96c1788e630be6 0x1ddc36c8785063a 0x6fe49187690cd6)) (q (w 0x39242db82090ce5 0xdfc445882b11ea 0x1054178865d0c36 0x160c2ae839f0c7e) (w 0x19ac0df83990a96 0x1b643b48a95170a 0x6fe4918b631256 0x6fa10fc0d51721))) (q (q (w 0x18c07a81030cb2 0x12343a4801c837f 0x40c29481bf0906 0x3d607a865701ea) (w 0x204a081c10f1a89 0x51455841bf86c6 0x2d9438e41bf837e 0xd8e0a8814f0292)) (q (w 0x7427fc1511085 0x3d432d8363091a 0x187e5b58a6a86c7 0x3984081465d9b9e) (w 0x2c30f865d0207 0x373c00e461f86c6 0x74081861f091a 0xd8c005861f091a))))) (q (q (q (q (w 0x6fe07a81bf0207 0x10ac41c80d31751 0x6fc246849f003a 0x196407a85290206) (w 0x2ea44c1410386c6 0xd8e4a18d44837f 0x6fa215c3a11139 0x74294810f06c6)) (q (w 0x116427f4363891a 0x51c63887f089ff 0x2f1c114461f850a 0x8a6081801d091a) (w 0x43c60f861f0edd 0x13d400c8767026a 0x3d409a810f1822 0x40c24d85290452))) (q (q (w 0x16471f82548937 0x8a407a8ba900a6 0x37c224dc49b0a52 0x34c5f9861f950a) (w 0x3d4114849b01a2 0x40c32b87670206 0x1e4a07ac1030caa 0x2c04081c189030e)) (q (w 0x2ad40b78baf01fe 0x2ff224dc0f50453 0x2d3c0ae465d80a6 0x61c07680151866) (w 0x1bc440987050312 0x1f921b1c65d06c6 0x1fbc3ca80ed011e 0x6040c487e90fea)))) (q (q (q (w 0x1234065814502e6 0x358a1b1c0f506c6 0x19741b18c6915ea 0x1ca21b1c49b01ea) (w 0xd6c1f383a10caa 0x1bf4038808f02ba 0x54619878d02e6 0x1bc44098189030e)) (q (w 0x14a432e8af7037e 0x6fe07a83630936 0x5241b1c1810e39 0x6fc30a82290cba) (w 0x23437b41bf81ea 0x244c065814502e6 0x6fc07a849b0cba 0x6fe04883f081eb))) (q (q (w 0x39c07f8d5f0f31 0x22dc68a809502ea 0x1e2c3858dab0a52 0x3d439288c711fa) (w 0x126c2fc81a28937 0x18c2f087b504c6 0x231c11488e7111e 0x1c9458080f5109a)) (q (w 0x357c5e3449b81ea 0x126c21c89e701fe 0x231c11485290e4a 0xb5c166449b81ea) (w 0x126e55a849a859b 0x213432ecc430f69 0x8a449186d91602 0x26e2374c0f50e4a)))))) (q (q (q (q (q (w 0x11ac1b083570836 0x24ac38683c708da 0x223c41788fd1296 0x22dc02288f111ce) (w 0x279c07f8d5f01ce 0x1ba432b84390a52 0x126c11480f50e4a 0x8a430a849a8453)) (q (w 0xc7449c830c8453 0x312a1abc6e10da6 0x19646458439805a 0x126e00280030cae) (w 0x1b860b484a918c5 0x1b863708a491615 0x1b8637086571921 0x42c37080051b8d))) (q (q (w 0x1b860858b210cae 0x2c2c001846114fd 0x3182370c6e108c3 0x5a437081110952) (w 0x195c6718c8a8dc3 0x10ca374c10b000a 0x117c39847499572 0x274625445b88b6)) (q (w 0x139c4ad409d83b2 0x76424d445f957a 0x139e3fd884a8937 0xdba230c6e908c1) (w 0x2b245bd847f084e 0x29fa1b7c00902d2 0x5ca398c4610222 0x2302406c4610222)))) (q (q (q (w 0x2282408c8c30ea2 0x2044291889f0ea2 0x22fc291889c9023 0x120c17988109087) (w 0xc41e5847f160a 0x1e5c556817302d2 0x3664230811102d2 0x1ba442186e101b6)) (q (w 0xdbc1a187311642 0x32da3cbc4610222 0x210e4068811800a 0x118408886e90f2e) (w 0x1e5c3988afa8f2f 0x148c45047318dd2 0x195439847979186 0x22be40881728e63))) (q (q (w 0x118408886e90e62 0x8045c685f68e63 0xa546cc8c951222 0xc46c983cb159e) (w 0xdbc406802f05aa 0x118437081690222 0x80640680990e62 0xd2c57d83bd14f1)) (q (w 0x148c345436f8006 0x80445743cb9a36 0x118408886e906de 0x44437488430caa) (w 0x183c2c0420188c2 0x318c1bb84a1086a 0x118410081df1812 0x8060b480050dd2))))) (q (q (q (q (w 0x1c721b7c15113b5 0x27c112437782fa 0x31a4292815c844b 0x54435144358402) (w 0x183e01c801c88c3 0x18b2345c47507d5 0x43c307462d852a 0x12844b146e18cae)) (q (w 0x2fcc74086170952 0x1ba60b48297085e 0x358c04a894312b5 0x80432a87670dd2) (w 0x195c30786e10072 0x10bc5e08d628e63 0x1b8401c860f195a 0x1b8632b87310402))) (q (q (w 0x28ba398c4a91919 0xe6451d480d85e6 0x11e2421c4831432 0x2292457c333065e) (w 0x1c12489c8b70a4a 0x1c9439486f11086 0x3fc18348438e36 0x65c0cd8d5305aa)) (q (w 0x14d2183c1ab0242 0x18541b781691086 0x210e37086590402 0x16142a0845b1351) (w 0x1c1430d85cb0cbe 0x260c39287290de2 0xfbc04a86150e36 0x196442184ed09be)))) (q (q (q (w 0x5ba22dc6e10402 0x2506087884389fe 0x5a222dc20108b6 0x2a5c58847498e92) (w 0x258e22d82010c2a 0x2c7449f84030a35 0x1ad448b8913162e 0x2c5c07f820d12b2)) (q (w 0x2c6c32c826703ea 0x2c644b180710126 0x185458881511602 0x116c3708201163a) (w 0x1dda22dc2011282 0xfbc3328aa700ea 0x1c142e5854109be 0x196438d87290de2))) (q (q (w 0x804181836f09da 0x362203ac6150dc2 0x3c0a887490762 0x185458781691622) (w 0x1d422d86e10402 0x1094641837a8763 0x12a46568c8d08fe 0x116c03a83b1021e)) (q (w 0x1d6370820102d2 0x27c57b43b19366 0x260c212c20102e6 0xe41d88c690402) (w 0x10944f243b180ea 0x10961d8810f0402 0x256c02d8a7703e9 0x43c212800b012a))))))) (q (q (q (q (q (q (w 0x16e37082010762 0x32b46a280d31569 0x1d402d8b0b021e 0x152a02dc2010dc2) (w 0x201203ac4150aba 0xf5c1d8cbdb0aba 0xd9e6f48367158e 0xecc03a83930a95)) (q (w 0x14d456584159476 0x1d4c1f5833109be 0x2f4432c8bdb0aba 0x183c02d81690402) (w 0x43c1008842884b 0x196a28dc42508b7 0x1dbc04a819b0dd2 0xf4c3b38a7707de))) (q (q (w 0x12a45648ac70bae 0x2adc701851b0402 0x11643298169021e 0x37d228dc05b084a) (w 0x29dc1f7876f135e 0x146c29a847d009e 0x43c3298ab71c06 0x16c100842508b2)) (q (w 0xe4c1d8404f82d2 0x5a429c85070bba 0x10d2212cb0f1616 0x24cc0b78615001e) (w 0x109425c830309c6 0x2c2c0b4805b0cb2 0x2c42212c04f161e 0x14ea21ac00f0026)))) (q (q (q (w 0x3312212c169084a 0x116c212451b8212 0x129c6328ac88d6b 0x2bec1818cdf0952) (w 0x5a402d86530d6a 0x13e2128459009e 0x26d202dcc590d09 0x2541978369156a)) (q (w 0x137c27183ef07d6 0x1414283804f0402 0x2f72212c30302d2 0x109430744e3812a) (w 0x14ec595805a884b 0x13c32b86590a9e 0x5a410084251616 0x141c282834f1626))) (q (q (w 0x2c3c58581690606 0x1a161008425086a 0x10d434280f70a71 0x5a42128b0b161e) (w 0x29c2212c04f0402 0xdc41ba8c79033a 0xdd42538da286eb 0xdc41f8833100ae)) (q (w 0x8040b4883f1276 0x10d6212804f0ac6 0x347222dc45b0849 0x7e455485c7045a) (w 0x75c0ed8b2f19fa 0xf6424089e515ba 0x13740298bab07ae 0x5cc25584a71592))))) (q (q (q (q (w 0x8040b4853b02de 0x116c329810f15f6 0x13c2128459086a 0x12a42be41f98606) (w 0x10940b481f90a76 0x148c3f44201809e 0x15cc16a422d8fca 0x10d623e847f0c26)) (q (w 0x2b2470785110ae9 0x19542ee8c01086a 0x43c329830303f2 0x5a4701842508b2) (w 0x17ea027c201009e 0x32c1dd41f9930a 0xeac56442018016 0x22441a743bb8662))) (q (q (w 0x109625484a711d2 0x237473a8a4318a5 0x6d447088e511d2 0x138221ac1b70362) (w 0x120c25a864305d2 0x320420a445b82d2 0x2aa20ac38d0a2e 0xd9c291c93b07a2)) (q (w 0xf5c49d8ac686cf 0x1fec477457387a2 0x110622088628aeb 0x69a1e5c3cb1375) (w 0x69e004800f0026 0x1fea2bec5cb1699 0x23e43ea868582f2 0x1b860be87928d6b)))) (q (q (q (w 0x1eda374c10d185d 0xf2a3a4c06b1786 0x2c1417484830caa 0x13c58181690956) (w 0x12ac582817901b6 0x35dc42943cb82d2 0x5e44dd4805809e 0x1c72421cdd50fda)) (q (w 0x3c009888d0d0a 0x120c42189330012 0xba432b81690a12 0x141c21284ab09c2) (w 0x21a2342c1690942 0x2abc41145278a4e 0x2fc43cb484396a2 0x188c1eb85271086))) (q (q (w 0x274433289bb0c4a 0x245c32284ed0db6 0x8b40bc831d0dba 0x2bec0d38ac90a22) (w 0x1a1406d82e90906 0x20140b484ab09c2 0x144411683cb0606 0x5a457d81a71592)) (q (w 0x337c18188050d0a 0x69e0808da681b7 0x2c52116cad70a71 0x2c2c0b48303961e) (w 0x12543e240db81b6 0x5e40c187948797 0x185c30c880d0a4f 0x23c04a815301a2)))))) (q (q (q (q (q (w 0xfbc238876702de 0x27ec287893b0d16 0x13845da84ed1756 0x28ac0b4853b0956) (w 0x9c45a787aa8d17 0x21bc5ec875108ea 0xd2c41f88dd1c06 0x1a2c0db81b1036a)) (q (w 0x11940b4853b0906 0x13c0b4853b0956 0x11945f5468b81b6 0x1b8c29d84ab09c2) (w 0x23ec3fb8aaf0f06 0x23a447b83670a1e 0x28ac02781690d16 0x5a429c84ed01b6))) (q (q (w 0x23d419188c48d17 0x1ac30d8d1f1bba 0x23c5eb406b945e 0x149c035432395de) (w 0x13b428c83d90646 0x143c027846509c2 0x14e425583671756 0x28ac0b4853b176a)) (q (w 0x263a035c68b01b6 0x21343da817704ce 0x23ec53b87f70646 0x2eac270850f07b2) (w 0x14e42558ac906ce 0x1ac46388f70a76 0x1ae06d8a2b02d2 0x13841748e030869)))) (q (q (q (w 0x14ec29c84ab09da 0xd2c474885d0156 0x36c027816900d6 0x41c60e406b8d16) (w 0x99e37087b68157 0xc8e3d881830fa9 0x23c442681831465 0x28ba1b3c7d90f6a)) (q (w 0x2fbc35a44359a3e 0x149c3a4857509ce 0x5a4270850f0ae6 0x119432a80db1456) (w 0x2b242418539009e 0x23c53b893b1456 0x12ac06d83bb07de 0xd9c433457382d2))) (q (q (w 0x12ac02784650ae6 0x23c0388a771276 0x36c0b483bb07de 0x23c66183f086cf) (w 0x15cc48d87aa8ae7 0x236454487710dc6 0x1f3c4378b6105d2 0x1574474885d1c06)) (q (w 0x6dc2ad81b1036a 0x337c24184ab06ce 0x36c035804f02d2 0x5a4499853880d7) (w 0x337c03580db1456 0x2174342853886cf 0x13c0b48cdf06ce 0x8b2035c60f00d6))))) (q (q (q (q (w 0x1ac06d81691456 0x245c171864281b7 0x23946ea8c530efa 0x196447088dd0cae) (w 0x217447484831c06 0x337c29c84ed009e 0x1ae06d806b02d2 0x36e0cb81210b51)) (q (w 0x8b60358c7d02d1 0xe601c804f0036 0x228a1b3cddd0cc5 0x2012292c8b50a4a) (w 0xd1c1a1833d08b6 0x15ce32b803888b7 0x2c746298659162d 0x274432f85c90bde))) (q (q (w 0x149430d845b0ed6 0x14e41c984ed0ae6 0xe4035816919be 0x15d222dc22d1226) (w 0x105429d45259512 0x116c01c806b02d2 0x60c00a4415845a 0x15ec29283668aeb)) (q (w 0x1b740dd89d1122e 0x139c1908a210db6 0x153c2938aab086a 0x145c62a8071011e) (w 0x120c1c9838d07e2 0x105422d803900d6 0x1424276853b0ae6 0x35f21b3c03902d2)))) (q (q (q (w 0x219c47e87f701de 0x13c2328367116e 0x5a42848573045a 0x5a429c84e10072) (w 0xe60b4806b12ea 0x192c16b8619145d 0xbfc506406b8ca2 0x2182116c1b70362)) (q (w 0x165c64f4367943e 0x10d67018ba0882b 0x165c2bc81f31a7d 0x12a418141f39c0e) (w 0x5a401c853b0972 0x116e1168ad68607 0xe429d84a90c1d 0x28ac22d44e182d2))) (q (q (w 0x12e425e84e10606 0x5a401c853b0a72 0x4346304039809e 0x2384444834e809f) (w 0x99e293826682d3 0x2302181c0391245 0xb423f445b9a22 0x1dcc16a44e18062)) (q (w 0x139e23e847f0c26 0x11062208a610639 0x9d43b1829d1391 0x25f400c849d0932) (w 0x17cc517825b0346 0x193c1df83d705ae 0xe3c224860b0a26 0x22940358c030b46)))))))) (q (q (q (q (q (q (w 0x21a444a87c516aa 0x17e427688971132 0x68e01c85e10a76 0xdea273c10f09cd) (w 0x43c4ad847f09c2 0x5bc2078c1686f7 0xc740808c470db2 0x1e840c4877f0346)) (q (w 0x14ec2768897112a 0x257c40941a38072 0x10bc27081470e52 0x311c0b9816f081e) (w 0x17ca270c6550202 0x1c642e486e31cba 0x145e01c84d30cfe 0x1b643bb8c130635))) (q (q (w 0x138423285259246 0x13b427381a309c3 0x195470185dd0a2a 0x312a0d1c0390a76) (w 0x33a473d8173126a 0x65a2b9c1b30502 0xdec16a81471582 0x404412437b821e)) (q (w 0x17cc2b9837b05fe 0x182c289864f07ae 0xe3c21784490c26 0x68c60085a30b42) (w 0x380c2ee853b0a2a 0x1dfc29241a38caa 0xe427082ff8072 0x2b8c5e2437b89ce)))) (q (q (q (w 0x145a270c039113e 0x138439488130742 0x17cc6f3825b0032 0x193c1eb821b05ae) (w 0x182c6db85131bb6 0xe3c207842f0892 0x68c72b837b1802 0x19542768e030bba)) (q (w 0xe4027853b0a2a 0xe44eb85248347 0x225c0c487a086f7 0x13860c487a4871f) (w 0x26aa273c1890f5d 0x2ac0278d0b1cae 0x13e29d81a30a2a 0x225c0ae8e57150d))) (q (q (w 0x4040c287d48347 0x51c72b816f0f62 0x27442d745178e36 0xc7436c86db1322) (w 0x143c179854d14ca 0x12ac25388a50f8a 0x227c44d88950952 0x15ce01c84ed112e)) (q (w 0x96c2bdc0390f09 0x183e02789f90c17 0x184e12d86e3063d 0x1a8c083810d0e39) (w 0x197e09a813d02de 0x1b8c220810f06ad 0x197c6a387190e2e 0x2d9a220c57b1556))))) (q (q (q (q (w 0x2c4046801904ca 0xf642bd825b0882 0xe41d084ed0a32 0x172c1798b708883) (w 0x5a421287cf0cff 0x13b422085110a1e 0x129c25584a9089e 0x231c33f87c88883)) (q (w 0x12a427684411186 0xbcc60744418956 0x12ac22088f70fa6 0xe432a804f0952) (w 0xb5c70789568883 0x2abc3c186e3063a 0x13b422088cf11a2 0x183c32a804f0ae6))) (q (q (w 0x1f140bc87e48883 0x226c25584a70a1e 0xe42924573912e 0x19fe0bc87f08c1f) (w 0x119430746858fa6 0x143c2f68ac70b16 0x129c70185dd13f2 0x195427684a90956)) (q (w 0x68400c458b809e 0x158c70682d704ea 0x2b1c36882b91c1e 0x232c2fc84cb06f6) (w 0x1954467881510ea 0x14921bdc03904b6 0xdec3248e0f12ae 0xf5c2ee89f903fe)))) (q (q (q (w 0x162c28988cb0686 0x13c227865509da 0xe4418437b8072 0x172c132873e8a4b) (w 0x5c43f9801900e2 0xe409a813d0cbe 0x14962928d468b17 0x1fa22c5c3a10b16)) (q (w 0x162c2f6c7c902f2 0x14443bc81688b17 0x12ac22784ed0b16 0x19fa0b4c039094e) (w 0x5a446e87d30a1e 0x620b4c4ab094e 0x351c02381351436 0x2abc3bb8991142e))) (q (q (w 0x233c4688cc70b96 0x13b41bd81691172 0x13c22085730caa 0x4f43c741698072) (w 0x11061d0837b8072 0x272425886d105fd 0xe3c0c3827d0f8a 0x14a4241889512fa)) (q (w 0xe45ae427d84b6 0x6246bc87ae85ff 0x3a1c00c81230e52 0x1c409a8147028a) (w 0xe4080817302de 0x3a1c71480188ae7 0x5bc0b8810700e2 0x61c3e9458b8072)))))) (q (q (q (q (w 0x4d465a8d470c1f 0x199c38b86b90b16 0x30043248e0f1296 0x13b417f85730996) (w 0xd2c2ee83430a2a 0xe422785290a26 0x27e412d81ff04fa 0xd2c32a84ed0bba)) (q (w 0x13c22785290a26 0x5140d141ff82d2 0x1f143c88d7902de 0x14cc1c781871cae) (w 0x14a45ca87810e46 0x120c49541a38072 0x35e4555427d8072 0x5141ff85171d0e))) (q (q (w 0x4042b9817302de 0xbfc1ff8a6285ff 0x13b40ff81a304fa 0x14a428a84830caa) (w 0x2492027c169009e 0xec46de416985d2 0x43c4e282e902d2 0x39c25484ab0f86)) (q (w 0x27a428984250906 0x3c009833f115e 0x2419e832f0682 0xe432a804f066a) (w 0x5a61068440809f 0x68e1a183450a25 0x1e9a0ffc4e7119d 0x40e08187cb0306)))) (q (q (q (w 0x1ada13ec187102d 0x32ba17fc039038e 0x2044da438f8b46 0x132e67f88b88883) (w 0x2b9a273ce570e51 0x38444684513991a 0x145e0468bd28a2b 0x36da2b9c2e114ad)) (q (w 0x172c023458b947e 0x19fe1d087108cbf 0x233a2f8c25b0be1 0x9ec12b460f8c1e) (w 0x166613d85988d17 0x1fa235ac17d0f49 0x6043f946b78302 0xe449588ad07fe))) (q (q (w 0xe42328c0e8da3 0x1b86255853a8dbb 0x1eea044c1dd0111 0x7541e7473f9cae) (w 0x11242278b8283ab 0x23b40e38862879f 0x1d2601c878a8893 0x1fc23a8c03917d1)) (q (w 0x22b444b476b8302 0x1fcc0c088d08ee3 0x1dfe01c8b348ef3 0x315a3c0cbe705a1) (w 0xf3e0278b83079e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(13,14362787926),(14,1753174),(20,126455515504777),(28,95),(29,247607957162471252242194317318),(35,13355929156955451023407),(39,1094496220117393614),(42,96768768655499),(45,9150666051479267909830),(48,1089972277175771305),(49,74962256289190918019096670),(53,1121523865060343840),(58,9150670556728431042760),(66,129206508986507),(68,1040428282691068039),(69,127007485730951),(78,8634008572235994972295),(85,133605160050835),(95,6937420966373282454330931436748870),(99,8117522241875204046988),(108,871584748658485019619367772192),(109,614090803558139176332473483398),(110,8043600124601765904416),(114,121508115734677),(116,15975709130772443422762),(118,4243215057748501389391),(122,74961887142613322434355294),(123,72846304054487886520344770),(129,123155504037921),(143,123709488259223),(144,873791246241448070),(145,481911551562039310),(159,14942272563556993163270),(166,8117553796212875042955),(174,927821796849270862),(175,1117012562409168989),(180,3948017612972643180573),(181,84672664182919),(198,80273610948643),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(208,2312459644814741122330857843318818),(209,123160135155913),(210,14905419600110310195234),(211,118209245290641),(212,873793445264703622),(213,873797843311214726),(215,74962330121229603585056975),(220,107214464712872),(223,113812742463633),(224,2089335797133173826439968242941962),(225,108211921663782136115421222),(230,517245814935963455138394303790344781029410),(231,10847144907794660253719),(232,411078048925814595148352666896638757109794),(234,1121523314097250473),(240,8523413684433464967302),(241,73148498417721920294600872),(242,1035927981128999046),(245,13893157009),(249,9187564043226314096814),(250,73148498413213370851410054),(251,1053962166686457949),(252,1089998118584770729),(255,1053965467771551777),(256,579422437386256546727319494803),(257,12349530259),(264,10994736874783114616842),(268,95669055742090),(269,128654404575370),(270,128654538793098),(271,116010826260627),(274,932341339932147846),(275,3166841946426044125748029917888472985054191642),(276,74961887142624318423048286),(277,1540282755446235158),(278,136904567079064),(293,71335294362919492103053487),(307,85772108693537),(310,1441218403963764753),(318,8264798946442770391065),(319,136905372278929),(328,1040445325188653191),(332,100067639189650),(333,134706416214162),(338,819741454247182390),(347,792729753094307879),(350,1089990971155439762),(357,108202661326189092844003375),(358,824256598410469415),(366,123617129618052973334986786),(371,34156102457758341510062112),(383,463901001343385614),(385,413),(386,1441182670238515217),(387,9150458859502760444038),(392,51680402292762),(394,1548444),(395,4746653366473757432138642799214726),(401,1080947483117223969),(412,1282437145588709876344517400990511179273355296),(413,14794739153262386675778),(427,1927641255895105562),(431,1121529912375042229),(433,5756041752418271895585),(434,6937391252185562137352696987500616),(435,11585609220661585502234),(437,13893181575),(439,14698537099),(441,927827294809759837),(442,69823436044572409723961478),(443,5756041752418271371281),(444,963883583378350214),(445,414381198463549469),(446,8486466158039662133442),(449,931039112868096016611281748041),(455,1121528812863414441),(459,9187527987483609186358),(463,544992735825428536),(466,12175256455500821782538),(467,1089984369185931361),(470,1117015867454570701),(472,9150670556728431050952),(476,981897982156300426),(477,71032804631086303169601739),(478,1053962173263995018),(480,2292159902540415357365486358888477),(485,7600743172038122463310),(487,569519219266561946583702241474),(496,423369154452783121),(497,7890714018136336792444254701240335),(498,58830180728879),(502,7140022264638931450027755482890272),(514,113809789468817),(522,616566985868164853188513087682),(526,7785422939),(527,916177787583101432530488442964),(528,282280555275775397087943393298),(529,13892796561),(530,8302012232500166361208),(533,8486430074260350001227),(536,981902380739747986),(537,1089988771796639890),(538,9187564044874642194626),(539,1089990970954113170),(540,8633864447700459667591),(544,524948239253372990730749993094),(546,788225053955334286),(548,8855473083357954695207),(550,7859263338288086687922),(553,132506856292457),(554,9187568547375831818456),(555,56826155056903920744022156),(557,14020606488587319083098),(558,13624287371),(559,8080642278821190549639),(560,14698274955),(562,136351656902713),(589,120408805597319),(593,9187505488733838868674),(599,8412692696941886718105),(601,1067478468093370536),(602,8412728726838417309849),(603,136905372827817),(605,16174096433),(607,1121523865061097589),(608,13892698251),(610,1117015867454570648),(612,9150404814659709632569),(613,1080987070502649946),(615,1116992772810154000),(620,11807033199946923106336),(622,133055739748507),(624,981863890114265121),(625,15772278923),(627,8633783371911648034922),(628,13651113095329869389879),(639,986406528176316550),(645,8412710713539151020189),(647,8412728729037172129949),(649,9187577558973267247304),(650,1080992568462647392),(651,11745239067),(653,69521315270132644193656966),(654,108207753172554966517997666),(655,981863890114289680),(656,34760011924706101771681818),(657,8634116679520659103951),(658,481935743771074586),(659,85771570913305),(673,194620672491619),(674,194621209362531),(675,194621209395299),(676,73450914551752541345202310),(677,132506856521931),(678,981897978934050843),(679,16242262243),(697,777460802746683373680874291225),(698,5387097863744825597977),(701,393248),(702,70726329902555008782991400),(709,118209782194321),(710,9187505493132288155842),(713,931039717331005828323848421448),(714,891425031574052344718489354278),(716,1085494517279613073),(718,6308577306),(722,75264561576132708304085172),(723,74962293200719305290121384),(724,9150666051479267508390),(726,1693419988130127897),(727,940939005888312295069405503514),(742,53332421574681),(744,279807395206457740615961870370),(746,277331515939561726010775109666),(748,111829881547431942942285874),(749,9187564032778806100141),(750,1085496168627863773),(751,131957301805228),(758,981870490875019297),(760,16175112241),(765,1089998115766198441),(773,1450016),(774,101167351930931),(775,1053965468308422689),(776,15705333939),(777,29059588128),(778,14698340499),(782,549957784193497929607120731413282958934050),(783,5030639288877022623496438497558675),(784,4237634335697963120381636660080641146035175458),(787,13724918087124272185396),(790,8966135550450710536373),(791,1121515068766748853),(792,13577348635934797389872),(793,136355885252788),(796,114861530212025706394099760),(809,13087727702),(814,11807033179054591565856),(815,13355951674953587875887),(819,3539038),(820,14351864145614343323654),(821,206716307021912),(822,14315123789751604543522),(823,14942159955973048975366),(824,792372905794208177751364730894),(825,15089887040847405711394),(826,1360145914492403726),(827,1896072624640409638),(828,1121528813870317752),(829,2842939),(830,3547451),(831,13355951674954057736271),(832,15571148995),(834,1053928084913078305),(835,5792975779010389852296),(836,91282533141757310112301070),(837,1085463728604979342),(838,3186971),(840,810742502202146832),(841,3514653),(842,3547421),(843,3318049),(844,14499591230488700059682),(845,79723989368881),(846,14794739135668052885538),(847,62476170260689030679343862227705364546),(848,3187043),(849,11745312907),(850,2292159902540046336915620455915554),(852,1121523315976560841),(853,3186987),(854,2150183021712667094620374800023562),(856,1117021362126258219),(857,1121521666642108610),(858,981863889644036125),(859,981870487184031777),(860,3547439),(861,282280554095039643588122443794),(862,127006680727726),(863,1711504759947231321),(864,3383607),(866,15369437304),(868,3547447),(869,3383611),(870,517944195865059350),(871,1121521666641903773),(872,8855364982672240377944),(874,208915330392156),(875,80273610948675),(878,136351656902688),(879,15052993577442286886978),(880,15101255833),(881,3547457),(882,3187015),(883,12618009843415447429145),(884,14429593735),(885,14942313105852063088706),(886,80273610948709),(887,15052993570294320398402),(888,1035908187906162790),(889,297140974715045566830390820916),(890,3187019),(891,85771571437601),(892,13872496536165609562167),(894,3481935),(895,3514703),(896,3187027),(898,1089951383434608754),(899,2810177),(901,3449175),(902,3514711),(904,1630365194696540234),(905,3416411),(907,3514715),(909,1080944184179867760),(910,702641815480746012),(912,36574249231380332807913504),(913,3514721),(914,1116972981198831736),(916,1053922586415644778),(919,13208332681419566997542),(920,136904567431383),(921,3449191),(922,3481959),(925,1053939081573400742),(926,2974017),(927,5792962266562240233496),(928,3481963),(931,896376796195283413657660768326),(932,420),(933,125903880405126),(935,34154183757651457591156758),(936,66524144861216),(937,1049465171377447046),(938,96218677321870),(939,1080992567254687822),(940,16175136877),(941,216198623455870990),(942,3449203),(945,297140974714950986839901093940),(947,15705358563),(949,1053928081825996833),(950,118761685901447),(951,8486326530506415587462),(952,1008919576698273825),(953,136355079839911),(954,1878064824006098994),(956,1080987066341130273),(957,7896138818633998917771),(959,50583642456090),(960,8043757813267330162866),(963,810742502202245148),(964,4464621024278556901408),(966,3473502),(968,118207634554904),(972,12618090910408166268950),(989,684627416971264024),(1005,8412683683694915371161),(1006,86321931640974),(1011,86321730297995),(1020,12618090910408166268998),(1021,544998782736465952),(1023,423364756406353958),(1027,72846340947973834312057026),(1029,8634085096041432768608),(1031,963869287847886934),(1032,8929206034601757237383),(1033,981864992377716826),(1035,1008886590141939808),(1037,172629432877085),(1038,21542895724),(1040,7785513054),(1044,1026919683100868776),(1046,1026944423119003801),(1051,1121529363692978356),(1052,945838393240854617),(1053,53332622573597),(1054,1396179110161997862),(1056,12282175630),(1058,1914089222441812010),(1059,4464621029226762141752),(1060,12765570287955625000989),(1066,13355924648408021327919),(1108,6752206471942394576920),(1111,14497276099),(1112,1089987120582672534),(1151,95667176218673),(1152,1117005965339533409),(1153,196819561537603),(1154,196819561537571),(1155,931005871208383140415272714336),(1156,15101173963),(1157,13892935819),(1158,9150621011627119288416),(1159,9150621011629736509529),(1160,833263249520951440),(1162,1049465169229701263),(1163,3449209),(1164,3088705),(1166,1094503917571219657),(1167,3383599),(1168,13872496542763753201752),(1170,571996609764109550677930729494),(1171,13893189647),(1172,544999332895195192),(1173,436900847076180000),(1174,10336018579),(1175,15975709130776402853935),(1176,4243233078744483151910),(1178,116009685147786),(1179,4464634545523806421080),(1180,100615380738099),(1181,127008023109834),(1182,74962256293719262832951494),(1185,13892804747),(1186,118211392708743),(1187,11142297321521979711530),(1188,8855419025868775497821),(1189,3506270),(1190,113813010628679),(1191,13892698183),(1192,100617260548135),(1193,13892788359),(1194,113811266068646),(1195,8265118744350733107257),(1196,1360145914559586318),(1197,118209782169742),(1198,1396182408629731366),(1199,481935743771099215),(1200,113813212414091),(1202,13651108582384393183287),(1203,208922309763187),(1205,208915330334773),(1206,109962371203209),(1207,927841585306451985),(1208,2629947),(1209,1044962122311065775),(1210,15101141145),(1211,16711950489),(1212,14429659278),(1213,14429667481),(1214,436899197539975200),(1215,8117418671728359587988),(1216,13892968602),(1217,963850593868234838),(1219,819733753772818478),(1220,2892097),(1221,3449143),(1222,100615448510488),(1224,3383643),(1225,3579078226249758539805),(1226,3416379),(1227,792718756300308619),(1228,522469239929061405),(1229,13651113095330943262770),(1230,9187573055923462537397),(1231,1035947225669755014),(1232,3481903),(1233,252227970566242318),(1234,8264798949191549976654),(1235,11806425144171730042905),(1238,1008884938055467054),(1239,1035943925054292115),(1240,13893197963),(1242,64080595611984007657504902),(1243,1080977172481187894),(1245,544999332492279840),(1246,2629943),(1247,1008926723457204320),(1248,3383639),(1249,1008919578443644982),(1250,819735405792378934),(1251,3800452647788931833870),(1253,8523413675636834746439),(1254,1040432131183337622),(1255,9150593984536427307062),(1256,3416445),(1257,1121530462063755417),(1258,1026919682966642856),(1260,113811198787734),(1261,13892796555),(1262,113811266068650),(1263,14315123807345938333762),(1264,3579091739248066691104),(1267,96217603424395),(1268,14430003350),(1269,1558298803491717149),(1270,14698602643),(1271,9150283194377475915866),(1272,113263389532298),(1273,127008023109774),(1274,1360113478899441702),(1275,123708951339183),(1276,1085489020795371696),(1277,8412728724089839616198),(1278,1040432130981970062),(1279,2454431560583041301546289728946210),(1280,8486484121853924925523),(1281,8929260079443331440723),(1282,15503745190),(1283,13208413754460270542886),(1284,29922832695026112912244742),(1285,972895731307430035),(1286,16711983288),(1287,132505715417264),(1288,3481969),(1289,819734303528837174),(1290,123159933321309),(1293,11745312913),(1294,16174678121),(1295,172630506594330),(1297,172630506618927),(1299,10537255051),(1300,1630427866859126826),(1301,1695939),(1302,13893034119),(1304,8486484158686758821927),(1306,1053955572166901857),(1307,10537320595),(1308,113811735650449),(1309,1035947225669820618),(1310,1117021358501781547),(1311,12282208403),(1312,113809588076679),(1314,94909827478771120194125871),(1315,136352528539703),(1316,15503843463),(1317,2028448957264014187361744988487686),(1318,129757943210096),(1319,136905372827849),(1320,3416435),(1321,1080992560945946667),(1322,14698127502),(1323,777460802746683379178566664232),(1324,1666398390298755122),(1325,8486511180284925698087),(1326,128654740119690),(1327,93698170950993854387904562),(1328,136349642858551),(1331,981883686357368922),(1332,9150404798711757217846),(1334,5608490317826732245016),(1335,8855473044873370263623),(1336,1040455773166624934),(1337,14430101639),(1338,10335928343),(1340,13893189767),(1341,13208332681418425950255),(1342,12986944728738331623453),(1343,13892763783),(1344,129207314800782),(1345,69823804979453883109982342),(1349,1666395090623021111),(1350,1400971),(1351,1657386792527921199),(1352,172631043530778),(1353,8855144300796162654320),(1354,3416427),(1355,14698004619),(1356,8523269561548874842287),(1357,16175136817),(1359,1121530461929537689),(1360,1058442681200550027),(1361,13208918158718316372038),(1362,10537345171),(1365,131953073455153),(1366,131951059410991),(1367,208914793455708),(1369,11208343687),(1373,1116978477548707933),(1374,118211594215559),(1375,8412710711340798935190),(1377,118211594494102),(1379,9150670557827942875336),(1380,8412728726839155589314),(1381,9187505493132019597506),(1382,16174129201),(1383,136351858401432),(1384,8412728726839155581122),(1385,873792346357121158),(1386,15089945614031377539106),(1387,8412728729038447247554),(1388,14161199251),(1389,6308642858),(1390,12282282131),(1391,13872496542762007986201),(1392,1026944424528675010),(1394,136903694032953),(1396,129204361674891),(1397,1914089222441615402),(1398,13872496542763753201720),(1400,13893132463),(1401,9150675030637351862389),(1403,1035928531287302278),(1404,16711950551),(1406,60452489771367092628586630),(1407,927827291655610446),(1408,10335953035),(1411,1080983767000760399),(1412,1117016417008984216),(1414,10403078286),(1423,1080949679992873053),(1424,11745280135),(1425,9150593986187239162008),(1426,828762948898177171),(1427,118211594018951),(1428,11745304711),(1430,73148498413213370851410063),(1432,828762948898070675),(1433,544998783139381304),(1435,8486331036855090684078),(1436,53332421525578),(1437,2028466290842674116885172300431366),(1438,1121520016703504534),(1439,109412682498185),(1440,136905372786864),(1441,2028466291749516060052333485178886),(1442,113650834045416353091026969),(1443,571997215260455925765106925736),(1444,1040449725517127830),(1445,1558298803491651610),(1447,13892763793),(1448,299615645683329272013247643682),(1449,84672462856331),(1451,120410416062609),(1452,1085494518957400233),(1453,86321394704520),(1455,14698094739),(1457,3407966),(1458,436900846807285789),(1460,522479686363365468),(1462,113809789468811),(1463,8855139800492855271457),(1465,1950141109204549679),(1466,6308642842),(1467,423369154989801494),(1468,4464535452035131523097),(1470,1121530462130856089),(1471,118207567044679),(1472,15101296729),(1473,69521204589670402503540930),(1474,175929981050912),(1475,136904298954967),(1476,175929981542441),(1477,8486331036855090659496),(1478,15906644173),(1479,8523413693231168536719),(1481,4243233078744483184682),(1483,1121523315976364201),(1484,13893189777),(1485,70126220951341723301773506),(1486,1040455772629491847),(1487,1121530463808970968),(1489,1058472370632253645),(1490,1843289),(1491,1843293),(1493,1026942225639629000),(1494,14315123789751940145186),(1496,7302553858654636807934968194465862),(1497,175925417476121),(1498,1843413),(1500,1040450275608510671),(1501,136905372827879),(1502,1228827),(1505,544999332492083225),(1507,53332421574688),(1508,614091408353108351236677763128),(1509,101167351906343),(1510,14905419600110645796898),(1511,15101288653),(1512,1035948325181448397),(1514,221199),(1517,132506856521932),(1519,486440442910031901),(1520,16617114724944771795730637837180223498),(1521,1085463729074946190),(1522,59379802308640),(1523,119861331779735),(1525,175925618778137),(1526,2312442300053332916468614301057042),(1529,1094493471136735379),(1530,127006881423399),(1531,119857237680263),(1532,17780452892580513814275791073520713762),(1533,120406792102030),(1535,133603012305043),(1536,9187564044875917459677),(1537,1121528813869301792),(1538,9187564043225576104141),(1539,14429692051),(1541,9039931532844889342146),(1542,29058596896),(1546,8560329705972183711912),(1548,981904030141407378),(1549,114860719424482289828716573),(1552,1711431086494081075),(1553,8486322025257252274310),(1554,120958493655094),(1555,7158129430351393734795),(1556,2434166482744992868098160277864488),(1557,2271889873848535090615370251567138),(1558,282280555164959807612756787240),(1560,12282085511),(1562,1396193953568972838),(1563,1261591),(1564,221207),(1565,118761685434451),(1566,1085496714625130601),(1567,1950155407419883546),(1568,1711504762094714937),(1569,175925014822929),(1570,9187564044322335940742),(1571,118761685926041),(1572,6937183316948720518830955654995990),(1573,1053938531213361290),(1574,616566986015765833424005963970),(1575,132506923172011),(1576,175928370462745),(1578,13893157039),(1581,66528171769948),(1582,96768768688143),(1583,1630361895557636173),(1586,74962293182703810289180872),(1587,1414189112973713437),(1589,103375480398456633684475911),(1590,1040450275608486038),(1591,127008761258150),(1593,226503153811488),(1594,101167351947411),(1597,7708107967586952862389626926022690),(1599,123709823836361),(1600,132506856513737),(1602,8929048386624566739079),(1603,152227352245898735853383168925775443311276603399633691749269495880),(1604,1261583),(1605,1089971726278901906),(1606,16711983320),(1607,981902926401323098),(1608,133056410607751),(1609,136905572950073),(1611,9150409303963403862136),(1612,132506923630797),(1613,1085468127255675049),(1614,14429569159),(1616,9187505488733100589209),(1617,75264561580636860640370904),(1618,1121529364297220297),(1619,132506721919145),(1620,522480785271013458),(1621,9187505493132153921730),(1622,8486470663288824971398),(1624,1121523315305275561),(1625,797232803033186448),(1626,981868288160776225),(1628,873796744135131270),(1629,10134642830),(1630,1053938531213467790),(1631,963870386017198219),(1632,208914994782253),(1636,1026919682631073959),(1637,1040432681274695830),(1638,13892968598),(1639,7158124910807975280774),(1640,873799495061913738),(1641,544999333834850360),(1642,8412526042313250930856),(1643,1085496166949920910),(1644,1121528813870399654),(1645,172627016982570),(1646,981868841540862042),(1648,8412728726837745918105),(1650,8855401009271242760281),(1651,10067550355),(1653,8892204438074592379026),(1654,12282183833),(1655,8523413693231168536710),(1656,1094503917571063974),(1657,1080977167783567377),(1658,118209245298823),(1659,9150666047630171045977),(1660,129206509478063),(1661,14429905038),(1662,4361238061868040971532107659731082),(1663,1080983771161567322),(1664,9150593952648576835612),(1665,9150566928848098377817),(1666,282281160255261575416230772770),(1667,1026944424528593053),(1668,96217066496016),(1669,131956429406352),(1670,968374534997622918),(1671,968374534997680271),(1673,981897978128900186),(1674,1117005966950203489),(1676,13892821131),(1677,1089984367642452046),(1680,8486321992267675230262),(1681,118759470399542),(1682,2028466291749516073564784185065478),(1683,927825095786635288),(1684,121510666248348),(1685,123709689503900),(1686,15100256345),(1687,8965991419317903925386),(1688,1040455770549117063),(1689,96768768532615),(1690,1062978720112394410),(1691,9150292205975515480184),(1692,13577348635934797389871),(1693,1121528814205984944),(1694,1896078671618916402),(1695,136905372336297),(1696,132506721837225),(1697,508965588342390826),(1698,599232500292500697545736077446),(1699,12765628834750780792858),(1700,1117024664621359272),(1701,13208620921142909927527),(1702,1630362445917470767),(1703,436900844592824345),(1704,74959009283906837427200087),(1705,7158165463545855164550),(1706,1008923974476701785),(1707,1117015863091470423),(1708,84122774093878),(1709,14698029195),(1710,986394982230483078),(1711,1117015867252736089),(1712,1103483076057931942),(1714,8929233021562488823895),(1715,1026944424797028505),(1716,128104850071694),(1717,64986920929199874894807174),(1718,8597218683924583137414),(1719,4746653365566915461932287771361414),(1720,15101288605),(1721,8412728729036769173657),(1722,68917073748282960992985282),(1724,10268844167),(1725,1085496714558021774),(1727,1058466322848276625),(1728,13208386729564038815782),(1729,128106460790951),(1730,927827294809759772),(1732,1121521666641985730),(1733,13208337187767973437478),(1734,101167352160403),(1736,1085496164869333158),(1738,8523269561548874596490),(1739,133602945056915),(1740,12282110087),(1741,1117005966950203505),(1743,7600716163088030679153),(1744,1008885488952139792),(1745,1026944424662884552),(1746,8412544060559849750675),(1747,11745280145),(1748,1121530463808970936),(1751,7158165463547801387146),(1752,7158160955548516860042),(1753,113811198763143),(1754,1121523862846480534),(1755,118209782104209),(1756,120408268578961),(1757,4624869764775942602002249773301894),(1758,5030631862443092946351992798380088),(1759,932346290217803914),(1760,100615649910926),(1761,4464639043075850993704),(1762,10537320587),(1764,9150512881256066572303),(1765,12282126478),(1766,1058442681200779430),(1768,13651113095330339184727),(1769,68917073748281861346967709),(1771,1089984369185931377),(1772,124806650757288),(1774,1090003059340124272),(1775,1117012564825276509),(1776,1089990967061004381),(1777,1116992770998689846),(1778,108203325485551235583762502),(1779,132502896590993),(1780,74962293200719308108980422),(1781,123314603015258981706301506),(1782,103367622207080622914215958),(1783,409871001766641678),(1784,968375087236792467),(1785,1040432681274720431),(1788,511804786775567017320404041085301027045410),(1789,1040449723772100783),(1790,1396179110161997846),(1791,1121521114201645228),(1792,1053928081825947675),(1793,1974501),(1794,136905641173177),(1795,75264524642109965081100456),(1796,96768767647783),(1797,1053942371987087403),(1798,1008905284121591904),(1799,14429913271),(1801,1035926881885814886),(1802,136905372786737),(1803,9150620988537844391975),(1804,2028471242602572963435951522136070),(1805,14429904953),(1806,10335936647),(1807,175929444130848),(1808,1396146123604934675),(1809,175929444204591),(1810,11585897409256026914860),(1811,8855491076861515391019),(1813,1040438178900009098),(1814,8264848490437457002592),(1815,7158165463547868733606),(1816,1117016417008943256),(1817,544988887333396512),(1818,8117553796209653702795),(1819,14942313113000029519938),(1822,74962330049164858022953054),(1824,6937153602757642903437406078885910),(1825,2434178864865948503441732438204450),(1826,1085468127255666827),(1827,1540348726613663766),(1829,828762948831068275),(1830,1035947771532460059),(1831,74962256293718160435437736),(1832,15053052125886978695234),(1833,8855121769051915493463),(1834,8486466127797655748697),(1835,10537279627),(1836,1040432681274704047),(1837,1121530462734844057),(1838,21476286520),(1839,136905372786797),(1840,129206509232267),(1842,113811198754843),(1843,1035907086716551247),(1844,8486434619096563007630),(1845,63228227280922),(1846,1053921485226065999),(1847,1053955572166959210),(1848,21476286496),(1849,62128715587616),(1851,118209849516210),(1854,59822521210098784730589738204687302694),(1856,1094492919300546707),(1857,39881505204134218898388170430679998496),(1858,5608467799828595679289),(1859,788210208736026657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119a3c2cd1b1149 0xe429944678072 0x135e01c84d68a67 0x134a26ac03909a9) (w 0xe423644d38072 0x11be01c846e88db 0x136a235c03908d5 0xe423444db8072)) (q (w 0xf9e01c83e688d3 0x27823c5c0391255 0xe4599478f8072 0x201601c8b768f2f) (w 0x2662406c03916f1 0xe449448258072 0x208601c88209063 0x2d8a333c0390ccd))) (q (q (w 0xe44a5483f8072 0x1e3601c878c9087 0x2fa188c0390621 0xe460d40bf8072) (w 0x21be01c8bde909b 0xd9200cc0390031 0xe452f43658072 0x22de01c8ada915b)) (q (w 0x24c2424c0391091 0xe465449138072 0x248e01c8d4e9237 0x316a494c039126d) (w 0xe45ba492b8072 0x24ce01c8d429263 0xf922d7c0390b5d 0xe473943e58072)))) (q (q (q (w 0x24fe01c8b92926f 0x271a3ffc0390ffd 0xe42ce49418072 0x8ae01c822a8b3b) (w 0x39aa41dc0391075 0xe45e4494b8072 0x211e01c884692c7 0x38f24b4c03916d1)) (q (w 0xe472049858072 0x266601c8dbc931f 0xfb24d4c03914f9 0xe41cf43ed8072) (w 0x26ae01c8b64873f 0x1c824d9c0391c8d 0xe407a47218072 0xf8601c83e081eb))) (q (q (w 0x18a4dcc0391891 0xe43c440638072 0xf0601c83c08f13 0x136a01cc0390451) (w 0x1dc5a14229826a 0xe841f383f900e6 0x2b5c1e7407386b6 0xf3e12a801880ef)) (q (w 0x185a1fcc70d08d9 0xd6c23747818f02 0x79601781e4938f 0x952424c67b1091) (w 0x204248ac253122a 0xb5c72d4811805a 0x126424e86ee9393 0x96c54c80188933))))) (q (q (q (q (w 0xc7c70f831d05ae 0x332c01a8378893b 0x32c417d81d50972 0xde60298e2a83ab) (w 0x37c24ebc9f90a75 0x42450542938526 0x193c2d08c0a93c3 0x35846d449e38ca2)) (q (w 0x30c52549e585ee 0x7a41214a0b8876 0x2eec11c8b4083d3 0x144d78cac8473) (w 0x7460f481d0935f 0x7a637186b90ce1 0x35e40b781450e09 0xb6418d46718fce))) (q (q (w 0x81c105866f034a 0x91c12281bd038a 0x1eca0dec6e30d72 0x6043fa81890ce2) (w 0x1c1250bc1870fae 0x286607c80fd1cae 0x1f5c3fa87b3142e 0x285e0c381810312)) (q (w 0x288607e80f90e09 0x11b2512c3eb1145 0x14e44694a2f86a2 0x2f8a521ca171467) (w 0x3940974a4b8126 0x2d4433240e58a6e 0x20c414387770c46 0x297e4028303073e)))) (q (q (q (w 0x298e33283030eed 0xc0c371877718f5 0x35cc3fa4a658cce 0x234c44688e502fa) (w 0x19c2535c7b3142e 0x124452f46719432 0xc6a50cca6505c6 0x396c3b282d715aa)) (q (w 0x186450c88fd0c4e 0x1b8c3bb84110cc6 0xa1c33383030efe 0x39c07f88651262) (w 0x5cc09a88c5116a 0x2045808d5b12f2 0x234c415888b11c6 0x25e653584ed142e))) (q (q (w 0xc6c12382cd10c9 0x199c37186b9037a 0x344038884b04ca 0x5cc0b78da7016e) (w 0x238c4bc8a210e0a 0x29ac6bc882b1116 0x14c7158ac6859b 0x219467680ff02e6)) (q (w 0xf5c4ba82d705c6 0x14ec25e88fd096a 0x285c46982cd11f2 0x1b624bcc8e5111a) (w 0x288618d8a198606 0xf5c4bc85f304b6 0xb3447c853b096a 0x285c469888d11ca)))))) (q (q (q (q (q (w 0x25e60058c26859b 0x1672166c2cd1485 0x1c140198251040a 0x369c50d80cb026a) (w 0x1f5c0c187b3011a 0x14e2521c25b059a 0x99447c8a5f93ae 0x223412d8a431096)) (q (w 0x2882521ca1711a6 0x239436788fd05e6 0x1fd450b88d3111a 0x290c16687d702f2) (w 0x14ec287839516b6 0x60c3d981790fea 0x285c46982cd0fae 0x58a166c8e5111a))) (q (q (w 0x14e21cac065028e 0xb3650b88d3059a 0x134a50bc20d0621 0x8ec05a4a4389e6) (w 0x29ae1a88c548477 0x1dfa53bc1db0b01 0x329c3284a7d882e 0x2a1e20b84da950b)) (q (w 0xee211ac2350475 0x91c00c423b87a2 0x340038dba87a3 0x2e8a54ccd7b1513) (w 0x2a76527834f1776 0xc344608a231c01 0x165c3404aa79446 0x2ac613187b49553)))) (q (q (q (w 0x5255ac6811735 0x31ca55bc00f0026 0x105c26a4ab98606 0x2b164a18b6c9583) (w 0x322a56dc41708dd 0xf82571c0050216 0x8542224ae78306 0x2bbe386846e888b)) (q (w 0x20fa57ac2651571 0x303433347758eea 0x2bae575878c95f7 0x58a581c4f30a65) (w 0x1d043c6416381be 0x2c2e2e58820960b 0x79612a81e504a5 0x135a587c2651281))) (q (q (w 0x7bc6154b1189ea 0x2c4e174883083df 0x2baa58ac3030ed1 0x389c1244aeb8742) (w 0x81469a4b17848e 0x121424586ee9633 0x1b643b48b449637 0x2cae1fe8dea963b)) (q (w 0x1672588c13d1621 0x5f42bd4b2f827a 0x2c661cc8b189667 0x210a412c61b1049) (w 0x2cd61ad83f987f2 0x32725a2c2710af5 0x2d0c2334b4d8132 0xfc41c68baa96ab))))) (q (q (q (q (w 0x7242b7438d87de 0x12a403b41c98a8e 0x30ec26a4077970e 0xe361c6853a96b7) (w 0x17525aecb050b71 0xa3418843cd879a 0x2d8613282428623 0x26f66fe89bd0639)) (q (w 0xc4a1895b1ad9 0x2d8e04f82f71b7e 0x27c1f785c50435 0x360c62a4b659216) (w 0x165c5b18b6504b2 0x220a5b1c1b3013e 0x2d96194832d0b66 0x189a54ec5d71539))) (q (q (w 0x1ddc53186610886 0x9d44144b678606 0x22742ec88929053 0x224e44a88a3113e) (w 0x1e4a405c80b1199 0xd6c56d4b69891e 0x23144cd88c095b7 0x1eb459a87a29337)) (q (w 0x2cd4501846a8f47 0x234428a8a8e96d7 0x2dd667288d096e3 0x181630284171335) (w 0x1faa4cdc98f1129 0x22e4467889702d2 0x28ac4354169942a 0x267617b899c96ef)))) (q (q (q (w 0xa54315878106bd 0x12f4328435f85ee 0x2aa4444462b85fa 0x2de6077846c8f03) (w 0x2c344c04b7b891e 0x360c2fa4b0d813e 0x2bc47308db09723 0x19546454b93813e)) (q (w 0x11d623a899e972b 0x1cee66a81d30e75 0x2e6e197833107e5 0xdc421781090901) (w 0x2ea62d18d409743 0x14ca490c48d1241 0x26c0ba4baf891a 0x12ce2af84b28137))) (q (q (w 0x10925dbc26514a5 0xbd459844258942 0x22a6454898c9663 0x25e228dc0050a35) (w 0x84c5254979801e 0x177670185dc9497 0x2e0a563ce03158d 0x28ac1be4b83915e)) (q (w 0x1156646845486fb 0x80257bc00515ed 0xd0c6324201819e 0x6e60dc8a88977f) (w 0x11f2356c1910d59 0xccc4f140d581aa 0x7be2aa81ee93c7 0x282a544c09f1add))))))) (q (q (q (q (q (q (w 0x6041e04a0b8656 0xd601a84748783 0x2efa07ac63501e9 0x33406a44758696) (w 0x3565548414819b 0x258a084c109135d 0x5240b744158c6a 0x26be4ee801892c7)) (q (w 0x7ba5dfc0e708d5 0x4f43f54bc184ba 0x26a64d4871c978b 0x1e2a5e4c2630f4d) (w 0x1814501437386e6 0x592302c77514a2 0x8540f2497f92fe 0x23544868906842b))) (q (q (w 0xb8c47d490791a2 0xb8c18e4a0390c6 0x2f5e279889497a7 0x14ea414c2791051) (w 0x2f666958b991b46 0x22825eecc7f158d 0x113c4034a6f94de 0x1fac0be87a6900f)) (q (w 0x175c25b4bdf8dee 0x2f8e01e812e896f 0x14ca5f4caab0af5 0x88435646df8dbe) (w 0x2fbe186830b0096 0x89a5f8c2d71ced 0x2f2c2b64227870e 0x3a043238616870f)))) (q (q (q (w 0x1d9c30f8bf3052e 0x2fcc14b842f1742 0x191e17e8e5a8c3f 0x4ba5d0c35b1bc9) (w 0x227a158c1330562 0x98c5994bcb841a 0x2ff624a8b1c97e7 0x1f22604c20d0b39)) (q (w 0x16b43e44c0b85c2 0x280a2d6c8a7118e 0x1e32453c31d1c3e 0x17644764c0d8dfa) (w 0x22cc47c88c311e6 0x30466a4853a981f 0xdd2609c4831605 0x1db449d83f100ae))) (q (q (w 0x2e41508bec8edb 0x55c18e831f0446 0x2e634a86e302b2 0x56646a81890f69) (w 0x1e2c6c284f51a25 0xa8617987b68447 0x19b25f6c5f91949 0xb6416f8bad13ea)) (q (w 0x82c03d82fe93eb 0x3c60788e20982f 0x11f254ec3491539 0x3142213c427094a) (w 0xc6a60dc7d914c2 0xf943ff86d90576 0x282260ec20d0606 0x6043e540eb81d6))))) (q (q (q (q (w 0x5e43f54c1f8f6e 0x2182613cc1f030e 0x27c7344c2b9a42 0x251e1068946985f) (w 0x2b4a619c50f0a71 0x286c6f38b2901f2 0x1ccc1654ad39b4e 0xf9c17f87490b62)) (q (w 0xb0a165c35b181a 0x1cb416e839f08c6 0x1e3439a856b0a8e 0x163216ec6670d92) (w 0x13a2231c8d91102 0xad40b344e98c36 0x2e005806501c6 0x19640b784230401))) (q (q (w 0x387452a40e38292 0x1d043a341678292 0xad617988468403 0x22aa03ac07507dd) (w 0x154c45d88e31ba2 0x181441f458d8ab2 0x1eb42ec87ae8b63 0xb60168a408bb3)) (q (w 0x234211ac2350625 0x146424313926e 0x1d1e1388b328c0b 0x2f0a04ec0030139) (w 0x25844f148ab9aaa 0x12d223cca0d08f2 0xf6629d853907b2 0x298a4b0cb891bf1)))) (q (q (q (w 0x22a24f1c57b0bce 0x1c5c26b48a9830e 0x1e2c31d841c9483 0x1794330463b95f6) (w 0x42c38e4bc38636 0x178c3304c3b820a 0x187614f861c8bc7 0x1da430d85e30c7d)) (q (w 0x1fdc29583030eee 0x24ac3fb452b8fd6 0x178c5d3852b0bc7 0x312604789f28a57) (w 0x31460a381450e49 0x1eba4c4c9890639 0x61400a4c5384e2 0x616083810d0f22))) (q (q (w 0x315e6648dd919b1 0x1db4291891d1755 0x148e027837107d6 0x2db22d1c5a31509) (w 0x27c4f9491d828e 0x1b5c173872893e7 0x5ca542c71b0dda 0x2db60468e571ad6)) (q (w 0x31660ed8c9119dd 0x1c2c0ab811708dd 0x135438c87150d2a 0x2d9a08bc4170a42) (w 0x2b542fe81578eca 0x172c66d85b5116e 0x199c33e878d0e82 0x2b540ab44d59616)))))) (q (q (q (q (q (w 0x17f437985ea82af 0x336c2da88b709aa 0x19f43c687411422 0xf1c58584430cce) (w 0x2fe2290c5cb14c6 0xb7c1e385210712 0x1e34508831b0bd6 0x2c2c22186670dc6)) (q (w 0x2292290c5cb14c6 0x641028b2b13ba 0x96c13284d515aa 0x239c447882f0a42) (w 0x172c5318b0b0886 0x30e449844d591ee 0xb6414382c10d2b 0x135633386c909aa))) (q (q (w 0x94c0dd8c370589 0x1b24433825b026a 0x286c3da46f38cce 0x1f6238ac6b1026a) (w 0x15ec0b7818301f2 0x5c404c80930e4a 0x325a4eec25b0ecb 0x954379802f0126)) (q (w 0x1c544ee876504a6 0xc2409a86b1040a 0x23146f085248d63 0x395c60387048a4b) (w 0x10f421046f38dd2 0x14944af89690272 0x116437987f51bc2 0x257a09cc4cd11c6)))) (q (q (q (w 0x351a210c4f70822 0x39c09a8b6b1a5a 0xf9c038817302e2 0x1cac2a2856306b6) (w 0x4e445a84210dd6 0x19fc1fb83fd1bae 0x238c44583dd0742 0x1c5c38686ff099a)) (q (w 0x4e63c687411086 0x23f2210c08d1bad 0x1c1221ec7d712ee 0x5244bd452596be) (w 0x1b8c0c3831e8cff 0x15cc18e46f38cce 0x834379825d04c2 0x1b8c47a818711c6))) (q (q (w 0x1f5c42586670cfa 0xb8457d45738cb2 0x1f5c38ac1870de7 0x25a6179831c8ecb) (w 0x212a2e6c5cd1189 0xa6a4eec187126e 0x19e45c5864f019a 0xa6e16b8afa819b)) (q (w 0x277447c85a3019a 0x359424f88b511fa 0x61c29485cd0906 0x1d9443285730fae) (w 0x9841778ab8819b 0x168e4468a5e8ae7 0x15ec12d80cd11a6 0xb34425893711f2))))) (q (q (q (q (w 0x17cc1eb8518819b 0x20b46b38539176a 0x239412d826511f2 0xc7c066884b111a) (w 0x173616683030db2 0x1492338c6710199 0x3360668d791ab6 0x15ea292c2cd0af5)) (q (w 0x27763d9876584c6 0x19c6166884b0ce2 0xb3442580cd13b9 0x2bec3498226819b) (w 0x4f428088431356 0x1fd406688c50a4a 0x238c445882b0ce2 0x3362e682cd11a6))) (q (q (w 0x7c41c5863d1851 0x17360498a268717 0x10e231eccbb0e09 0x10e606680030066) (w 0x286c0a780590e09 0x182c12a4671819a 0x3346eb80830ce2 0x4e44624083859a)) (q (w 0x23d41ff808311a6 0x375a041c4391146 0x20c38280cb1436 0x3412041c0cd0872) (w 0x96c2f586310b22 0x1c44102820904aa 0x20ac1f783990b6e 0x1e343a08a1111c6)))) (q (q (q (w 0xc0c3bb85cb12d6 0x27c0664139819a 0x23d404181390873 0xba4161408391fa) (w 0xfbc1db863c8273 0x33404184391b66 0x39c17182c28873 0x3ec4b487d68b23)) (q (w 0x6ec382859110ca 0x34cc12a8257042e 0x1b64166852504b6 0x33433386c90606) (w 0x33404184390842 0x3964432408391fa 0x2bec12d82d705c6 0xfc207dc0cd0af6))) (q (q (w 0x2de2210c2571722 0xbf41684439892a 0xaa615489cc8b23 0x2bea2f5c0ff1995) (w 0xa9e56a8b0b054e 0x7ba318c2cd0639 0xf7c512463d8712 0x1eca1efc39906a2)) (q (w 0xffc20688a3037e 0x38dc33241bf819a 0x1ecc134840b034a 0x95c2598091053a) (w 0x20ac0dd81e704a6 0xc0c3bb88e31116 0x3342f985c91752 0x15b20f3c52504b6)))))))) (q (q (q (q (q (q (q (w 0x1d2439981e714d6 0x17d42c18b4111de 0x79e292825b019a 0x23d2129c08d0199) (w 0x9541028c4f0b6e 0x1e343a083df04a6 0x96c06685f30b92 0x9560f383a70a4a)) (q (w 0x15b40dd808d04ad 0x160c0f383a704aa 0x1ccc5a085f511de 0x334292825b0e92) (w 0x1bac24b878a83cf 0x102c20381a51c6e 0x1b645c2826d04d2 0x76c07a42558606))) (q (q (w 0x2f4c432426d83b2 0x96c129825704da 0x1ecc18186d9019a 0x14940f388fd04aa) (w 0x20ac44588e3059a 0xb6407d815683cf 0x23bc0ed863110ca 0x24412b81bb0ada)) (q (w 0x6fc45187b306a2 0xffc20685e70bd2 0x149412d81e711f2 0xb3406688e31056) (w 0xc0c36c87490e66 0x79e6d38dd6837f 0x14ec25480fb11f9 0x22d40df88d3059a)))) (q (q (q (w 0x95667c80cc84a7 0x33412a808303cd 0x135c6198de08107 0x106459d8b430282) (w 0x11ac1ae83530822 0x238c41580ef07f2 0x6fc469888d11ca 0x1c4c3a4870b118a)) (q (w 0x127443241e7907e 0x223418186d903ce 0x228a0f3c253059a 0x12f43eb81e719f2) (w 0xd0c06684830106 0x6fc4698659077e 0x6fc29d88d28107 0x23946c440838106))) (q (q (w 0x20c0df88d3111a 0xb3407d408391f2 0x234c2d1808311fa 0x20e166860b037e) (w 0x234c17182e10879 0xb3457d40fb837e 0x255462c41e781f6 0x3340f3886503b6)) (q (w 0x20c2a7825308b2 0x38ac4a1898084ab 0xb5c07d886518b2 0x94c22c80cd111a) (w 0xb3455c80830a9e 0x2aba041c25504b6 0x1f5a066c3030eee 0x2b2c25a88fd056a))))) (q (q (q (q (w 0x6fc469888d11ca 0x20e241808311de 0x4f459780b90619 0x199c33e82cd11c6) (w 0x2e646287f503ce 0x149207dc1bf1465 0x223407d89f904b6 0x144428380b883cf)) (q (w 0x13b40f388f90106 0x14ec0df88d301f6 0x20a2041c1bf11a6 0x2e66f98e59052a) (w 0x24a207dcaad12b1 0x195404141bf8c36 0x1f3c3e18ad083cf 0x129c5c68ac684a7))) (q (q (w 0x12a43e787c31592 0x6ec169846484ab 0x1f641a88035140e 0xfac16b87d10952) (w 0x94c12a87d5108e 0x1f14241878d0e6a 0xd625487d90fa2 0x1f1401a89091275)) (q (w 0xd63e787c31592 0xf74129c04f0a71 0x1f2212ac659006a 0x6fc041426d8cb2) (w 0x1f4424182550fb2 0x175c5ee41bf8952 0x12a40df87d508ea 0x6fe3e787c31592)))) (q (q (q (w 0x20c30d8b150c7d 0x12a43ec84830caa 0x1f0c5648c990b06 0x1bac30e42558f9e) (w 0x198427b85d316a2 0x1f343e087b90cc6 0x1d7418187770c36 0x9b42c781f10e92)) (q (w 0x1e5c18187690c7e 0xefc24180830c36 0x16ac3e787c31592 0x12a43ec81bf0ac6) (w 0x6fe32a82550faa 0x19842c187590fa9 0x20a0f8c63f1616 0x7c430d82558cae))) (q (q (w 0x1da425487d90906 0x6fc3e983030eee 0x1c6430985f283e3 0x21bc09e84d70b92) (w 0x24ac041426d89f6 0x1f3c29c84ed0a46 0x7c425487d90f86 0xa5630d8b0a83e3)) (q (w 0x94e1ee865704a5 0xa244ff843b0cc5 0x1d7431f8cc10c06 0x1d2448d87690eee) (w 0x20c2a0861b0606 0x1f441df87c10f72 0xd40f882530fb2 0x1f0c56481bf0fa6)))))) (q (q (q (q (q (w 0xd624184a90f9e 0x98c3c941bf8a76 0x94e1b8876c83e3 0xc7215ac2710f25) (w 0x382418542cd9882 0xa34364867d107a 0xf7e6788082874f 0x101e0a381450331)) (q (w 0x2cd220cc1450f75 0x13c44ef443d8a62 0x724692449789de 0x1a841f183e70742) (w 0xfec1fa852f13be 0x210c3c687170e6a 0x7261ad8411082e 0x2340b980e70879))) (q (q (w 0x7221f1c1030f96 0xf8c3de88430dfe 0x1f2c3e687c10f72 0x395c60387ba8393) (w 0x7243e383e38dd2 0x36da0e4c103183e 0x2c1ca443d95ee 0x40c1f18c1e8017)) (q (w 0x12ce65f87e6872b 0x13be10581410b39 0x1eec0198cf11895 0x286c046814502e6) (w 0xfd45a184ef0f7a 0x1ee41a8835306ba 0x13be20b80830f9a 0xf9c297804909ad)))) (q (q (q (w 0x31ac5aa43a38746 0x135e1fd83f50a62 0x135c1d086550fa5 0x1c5c25984ef0746) (w 0x1ee442186ff0e1a 0x40c3e58c1f0f9a 0x105c04181c90fa2 0x1cfa0e4c3950f8e)) (q (w 0x11aa1cacd99147e 0x39c421870d0a62 0xe8e1f1816f0f8e 0xf8c0b98bbf0f8d) (w 0x210c3bf870d0a5a 0x51c0a287bb010e 0xe540e483a3026a 0x72608187cb183e))) (q (q (w 0xe8e12e82610ba9 0x5cc0a2802d0f75 0x1f140478e570846 0x7260818c1f0392) (w 0x307c0e48b570f91 0x8fc18544b38206 0x272a26bc28d107a 0x195c1fc87d10a9e)) (q (w 0x1efc3de87d30596 0x14c432c80e70f8a 0x1c42598a1b0f8e 0x40c1ca816714aa) (w 0x307c3e5814902de 0x22da165c1c90f92 0xf8c1654395851a 0x218a165c103183e))))) (q (q (q (q (w 0x231a1fcc7d501de 0x11bc20b87c9092a 0xec18544b388da 0x13c62548b8289df) (w 0x6a283c333067a 0x1462291c4170dc2 0x2f6429c834b069a 0x1dfc3bb8c208a4b)) (q (w 0x18e2296c3031262 0xc6c17682f10ba2 0xb2a298c6ef15aa 0x9ec5a0458f81de) (w 0xa3416c8bee8b47 0x9d46e645d183da 0xed4285814c8ba7 0x142e30b8082829b))) (q (q (w 0x20a2a7c5f90a9d 0x17e421946098c12 0x10de2fc84368867 0x196a217c42f0105) (w 0x18a404146138bf2 0xa5e14b80828c2f 0x328a30ecbff0105 0x17e464846298bf2)) (q (w 0x7d62fc81f48c63 0x2cb231cc5f91915 0x17e422a46558bf2 0x13762fc84dc88ab) (w 0x2bca32bc5f91bb9 0x17e420a465b8bf2 0x16962fc85a4882b 0x78a0d7c5f9035d)))) (q (q (q (w 0x17e44c241e38bf2 0x1c1669780828ce3 0x1822fdc5f90bf5 0x17e44dc40618bf2) (w 0x1cfe2fc88108e33 0x35123acc5f91161 0x17e40fc476d8bf2 0x18b6316808283f3)) (q (w 0x20a027c04f0105 0x17e43c240ab8156 0x1ece2fc8ae28f0b 0x20da3dec99d0105) (w 0x17e444947c78bf2 0xaf62fc82bc8faf 0x303a1afc35f0105 0x187c04147f58bf2))) (q (q (w 0x16c62fc85b08c3f 0x18122c6c5f90b19 0x17e462c46058bf2 0x109e21380828bf3) (w 0x20a408cd970105 0x152404140b98172 0xf4647f83d08107 0x230c460820d16c1)) (q (w 0x92410687288a93 0x5bc0b9807100a6 0x15b461e88ce9057 0xd6c39a88d11226) (w 0x33f400e878d0806 0x23340dd824d1b4a 0x18741698061043e 0x27c3d388cb1996))))))) (q (q (q (q (q (q (w 0x205c082823d135a 0xa6a126c0990126 0x23412682fd0206 0x5145ef424d9b96) (w 0x5cc0b7808f106f 0x21964c587489097 0xb12437cd0d1389 0x16bc187488b90ca)) (q (w 0x322d7c13d09f6 0x206a13bc27704e6 0x85c61148499092 0x279a446c0030126) (w 0x6fc60f4893828e 0x34ac3aa8afc9147 0x356c50d805100b2 0x61c38e87eb011a))) (q (q (w 0x41c45181790a4e 0x1092451c10d0202 0xcfc4578483124a 0x5440b8b6d065e) (w 0x6741708183030e 0x43445185cd0f22 0x1eea212c0e7020e 0x1d2c0c18817105a)) (q (w 0x24c6038d091d0e 0xddc684474b8132 0x6fc255847d01a6 0x2643a58bdf0a4e) (w 0x5bc0b9808d0126 0x1c9a1bbc42513d2 0x1e3c299825b187e 0x27a44f38196884b)))) (q (q (q (w 0x2194161452799ea 0x1d2e14688048e4f 0x1e3e3c685411089 0x231a422ca8d0435) (w 0x199a432c8b9091a 0x170442248a38d72 0x1d9c1af42338466 0x244c3f7435f8f7a)) (q (w 0x27ac3fb45c18fe2 0x16146c047bd91aa 0x76c2a48018908b 0x1c3442145498376) (w 0x1a9620486a4915f 0x3834458c1870391 0x23163748e2c916b 0x1f5443182e10e95))) (q (q (w 0x234e1468a168e97 0x219c471c4650f2d 0x23be09e8a7c91cb 0x21620bdc17b1355) (w 0x1e5c4d584650956 0x23d643387df0906 0x120c47cc1811355 0x5e447a48fd8fbe)) (q (w 0x216425484ab037e 0x2c8a47ac7df11fa 0x140449548fd8686 0x2d7c6ad89c491ff) (w 0x5fc3df879b1af2 0x21744288caa82ff 0x210c386879910ae 0x242647a801b0906))))) (q (q (q (q (w 0x21640bd817f1355 0x120c3cc88571212 0x6c421870d0fbe 0x23e442c417b91ea) (w 0x29f20bfc7df0906 0x2f3c42b84fb177a 0x5ec073817f1596 0x6c3ef885110ba)) (q (w 0x1ddc4b3417b91ea 0x5ec433817f8606 0x17242fb886291eb 0x219c47f87de91f3) (w 0x23d442c417b82f6 0x2174670417b82f6 0x24260bd88f590a2 0x23923ccc8af0f31))) (q (q (w 0x214442e89090d9e 0x3562472c17b0906 0x24260b680af00ca 0xd9a492c1891849) (w 0x1b6472e436783ce 0x4ac1ec8303016a 0x14ec16b885110ba 0x5f43cd81790f7e)) (q (w 0x2d63ef818110b2 0x19f4419813506cd 0x4943338da702de 0x60442c853b11ca) (w 0x5e43df817d0f36 0x339c09641258fbe 0x2040438d59138a 0x5f43cd81790f7e)))) (q (q (q (w 0x2d609280b50fbe 0x49405a83d9015d 0x5f442c87bf0f36 0x21743ef818102f2) (w 0x356409640b590a2 0x4940ad8908824b 0xd9e05a80af00ca 0xf6604080871389)) (q (w 0x4961b380810249 0xd9c09280df07b1 0xabc11a4125816a 0x2d4094814502c2) (w 0xf640574161824a 0x35e44e2416182c2 0x59415580d6846b 0x111c11a814512fe))) (q (q (w 0x2d40938129089e 0x35c507834e81af 0xc6c711825b10c6 0x369c41983030db2) (w 0x21740b0806d00ca 0x49c16b80b510a2 0x5ac4e240d7824a 0x356409780df02b6)) (q (w 0x49605a806501ae 0x49405780811ab1 0xf6409280ae824f 0x35c093812f01be) (w 0xa9449640d7816a 0x35c01e80b507b2 0x2d4152817081bf 0x35e06f80d7007a)))))) (q (q (q (q (q (w 0x37e06b89250f35 0x254c15289db1389 0x21644b780b5154a 0x214405a80df1ae6) (w 0x35e06b879b10ba 0x96c63d88f90cc9 0x1ff442d84650636 0x1ddc43380d7109e)) (q (w 0xe4c25c83030db2 0x14e4276850f06fe 0x14ec05a885110ba 0x2d40c38858816b) (w 0x14ea05ac0d70f7e 0x119418e40d791ca 0x23d418186d9016a 0x214442e86cf0a76))) (q (q (w 0x496358830a81bf 0x49e3f181790f85 0x1dd2094cb290031 0x1ef4463415b882e) (w 0x5965e288b882c3 0x8d63fb813d118d 0x73e16081cf057d 0xaae3e781790fd9)) (q (w 0xabe348817d0f0d 0xb063da817d0fed 0x216c32c82e710c1 0x216441980b5109e) (w 0x24ec1d642e791ca 0x52c4e2436783e6 0x2f44238814d09d6 0x29e432c854f06ce)))) (q (q (q (w 0xd0c28683a907d6 0x23940bd885d10a2 0x378c229863e8297 0x217442884a310ce) (w 0xd9e3a489170906 0x28ec1cc8e0b127d 0x1964430885f06ce 0x1a7a0a5c23d0296)) (q (w 0x1d241e384fd122e 0x7cc4338de30f16 0x2d4427885b0ac6 0x218c47288590906) (w 0x19640a583678a9e 0x27120a5c23d10c6 0x10343cd808b01c6 0x21741a78447029a))) (q (q (w 0x1e2c276817b10a2 0x2d424188e510b2 0x16cc10783a48117 0x38e42f8c2b0f1e) (w 0x21842e584cd0116 0x1bd441f8a950cb2 0xf1c27e840913be 0xf7424180b50f16)) (q (w 0x213c42d88e510b2 0x172c07188608117 0x10d44ef88630dea 0x216c1a2837f0d52) (w 0x21844298851109e 0x27c28e40e38a9e 0x2f6c2cb83971856 0x22c431814b1066))))) (q (q (q (q (w 0xf1c429865901c6 0x20fc54a87490e66 0x2f1c42b878b09fa 0x2d424188e510b2) (w 0x2ec432c8c2a8117 0x2d02071c85f06b6 0xc0c36c80b51ce2 0x218c375873901c6)) (q (w 0x215c04583ff07f6 0x213c42d8bc709fa 0x120c05a878b078e 0x1d2439988e510b2) (w 0x2174251801b0c6a 0x110c48d408b90a2 0x33044ff40e38826 0x1e5c301863f053e))) (q (q (w 0x217c61580e31bc6 0x1e2c1e3884f0ffa 0x239442c8483016a 0x27443a4875d122e) (w 0x5364308867107e 0x1bac39c82950b25 0x13f46f1863f0712 0x2164241884f10b6)) (q (w 0x83e43383c711ca 0x218214fc41706c9 0x2f1c42b8659041e 0x120c05a878b0ac6) (w 0x1d2448b88e510b2 0x2f1c42c43658116 0x215c05a848311ca 0xd9432c814c872f)))) (q (q (q (w 0x12bc00d808b072e 0x21ba0a6c85d10a2 0x5bc0b384731c6a 0x5342628c0714aa) (w 0x1e2c04584ed0292 0x21640bd80b50906 0x83a045c39711ca 0xcec381841f0a82)) (q (w 0x219c48b863f0712 0x1d7442783bf10b6 0x378c3c584fd0e92 0x2d42418859178e) (w 0x239404583ad08b2 0x53432c8860829b 0x2d42418bc710ae 0x215a0a6c8e510b2))) (q (q (w 0x120c05a8bc705ce 0x30aa107c8e510b2 0x2f1c42b865906ce 0x2d424188e510b2) (w 0x321c42f42e7841e 0x53431a886106ce 0x2a543a4875d0e66 0x38dc39c82e7107e)) (q (w 0x214c1fd833b0e06 0x215c419820f0296 0x1e2c27e885b178e 0x239442c80b50906) (w 0x536427808b077e 0x5341d785d707b5 0x214c200879b00da 0x13b410788630296))))))))) (q (q (q (q (q (q (q (q (w 0x120c5e3878b10ae 0x239442c817b016a 0x2d340a5c8330116 0x1734603886e829b) (w 0x5360a5817b029a 0x3564107c2a502e9 0x130c2e68b29130e 0x239442c817b029a)) (q (w 0x8f404583490686 0x35a40dc408b8296 0x5360c4851e8297 0x24c04c8e87102d) (w 0xd1c2ae8ab482f7 0x21640778dfc85cf 0xd963ae87488677 0xd9e00a8189102d))) (q (q (w 0x1e9a173c55b05cd 0xbcc1f0438996d2 0xe963838304872f 0x19e45cf82b318ad) (w 0x2352159c27904ea 0x37fc5a343ad82be 0xb9e17382fb05ee 0x8921d7caef1085)) (q (w 0x100c3cf43bf961a 0x215c60582c287b3 0x102627d8ac087b7 0x1e3a206c7991179) (w 0x395c4da44138b96 0x10d66ad89b4883f 0x1102227ce1b1c45 0x5cc51f8691010e)))) (q (q (q (w 0x2bec07382ab0306 0xd341a58347081a 0x6d40db81b110fa 0x107c348440d8f9e) (w 0x6dc1558183147e 0xd2c0da81b1068e 0xaae3e7887d069a 0x6dc0da840d101d)) (q (w 0x120c2b086470362 0x103650682d7191a 0x13b470180cd11c1 0x107e0f388dd0a72) (w 0x2584330440d881a 0x274436c84f70512 0xc0c4958775122e 0x21e440c8749107e))) (q (q (w 0x157432d8a4d082e 0x1034474841f0abe 0x6c40db81b5101e 0x2864227440d917a) (w 0x28fc4498dae8883 0x2ccc51087ed05ae 0x646d387ab04e2 0x1106087887d0882)) (q (w 0x23842f88e1b1441 0x103620684418882 0x113e13285f111c1 0x6dc16b8a0d0991) (w 0x3232229c1b50362 0x37f2116c22d097a 0x114c238c94b1872 0x103442e86670d92))))) (q (q (q (q (w 0x12ac623440d883e 0x130e1718afa883f 0x2172262c73111d2 0x2bea262c4c50882) (w 0x226a286c2b908a6 0x281c46e835b1afe 0x9c434886c5108a 0x17c472588e10376)) (q (w 0x1d242bd82d70e66 0x156c4b98e1315f6 0x143442e840d0aba 0x6dc0da84c5101e) (w 0x113c2bd44c58362 0x103412a84c50032 0x27fc241863e898b 0x317c07182890a6e))) (q (q (w 0x1b54660860309da 0xaac31588e90cb6 0x95424d88dd0a82 0x21e440c855d0cb2) (w 0x1d7448b84c5081a 0x20fc4e88a950e92 0x6c40db81b5101e 0x9545d287968937)) (q (w 0x126c229822d11d2 0x6ec41e422d881a 0x2174229857904aa 0x156c11688d912e6) (w 0x1d244c5840d0aba 0x13141bb88d8845b 0x2bb4526437790ba 0x157c2ae845306ee)))) (q (q (q (w 0x95432d8749122e 0x6c420681b5036e 0x1104116873111d2 0x114c510422d845a) (w 0x8b61168019089e 0xabc30a8d990869 0x6d40d88347036e 0x103443e834d0696)) (q (w 0x10341168d71098a 0xd1e09a895a845b 0x1f3a1a5c2d70d89 0x4d40c3885d19da) (w 0xf94604857b051a 0xd3600c822d1196 0x6243f68db90d21 0x6d40db81b10302))) (q (q (w 0x18121bbc22d1196 0x25cc03181118222 0x8b4465855d0ab6 0x25ec45a440d9c06) (w 0x13cc29689e3026a 0x6c40da822d1196 0x10d670188e1036e 0x6416b85a50819)) (q (w 0xc0c36c8937063a 0x10360db8e0311c2 0x6241bb843d0d21 0x6d40db81b1081a) (w 0x10d445e822d1196 0x640388b0e881b 0xddc3e7810102da 0x238411688cb030e)))))) (q (q (q (q (q (w 0x2f4c1a543779c06 0x252c09a8377063a 0x10d445e840d10ba 0x6d470983030db2) (w 0x39421a5c1b70362 0x21e440c8551054e 0x380c470822d1196 0xa9c32c88dc854f)) (q (w 0x278c18f84f3117a 0x380c470822d1196 0x13cc28b852c854f 0x1fb40468a55117a) (w 0xa9c0c486910302 0x8b446583030db2 0xa9e0db81b50362 0x2834362865b1241))) (q (q (w 0xa9c00c8e2305ae 0x1b643b4834b101e 0x8b44658e130606 0x6dc0d88e0311c2) (w 0x13cc296434b836a 0xaac67688bd026a 0x6460a89370cb2 0x380c470822d1196)) (q (w 0x15dc2bc80370362 0xaae1a5855b0aba 0xafc16b864d0991 0x6c42b086670d92) (w 0x15e40dd81b7036a 0xa3442e855b0aba 0x156c155897310ba 0xd320d8c34b0aba)))) (q (q (q (w 0x2374153801904ca 0x6c670188e10362 0x33427982551179 0x380c470822d1196) (w 0x79c46e41b58362 0xc7a0d8c1b1036a 0xa3469e41b59556 0x1ca437885410e92)) (q (w 0x14e456b8c18836f 0xccc08989750a76 0xb408f81b1019e 0x111c2198254823f) (w 0x43c067853b1832 0x43c00e411f823e 0xd142258512845b 0xa9e0678be70862))) (q (q (w 0xb3a155c0950981 0x2cc00a434585ae 0x1b8c190830504b6 0x2cfc1f484690e1e) (w 0x3fc20780e706a2 0x123c11280190242 0x32e41a28187045a 0x42c49a898d0666)) (q (w 0x2b9c00a434b819e 0x89400c834b03d6 0x26341998cb9068a 0xd2e067810b126a) (w 0xd4400a83a508d1 0xd2c1f783eb011e 0x89400c840f01ce 0xd140c3822d091e))))) (q (q (q (q (w 0x24d44c683331972 0xd2e15580cf0216 0xd3620780e7075d 0x26941f88351045a) (w 0x33c1ee810b0696 0xb4089422d823e 0x8b406784590227 0x11dc4d283f08697)) (q (w 0xf741a5801b021a 0xd2e116811f019e 0xdde11680cf0225 0x6402b83e10029) (w 0x11dc62a83f103d6 0x33c08980cf021a 0xb843dd4057845a 0x11cc23b8479138a))) (q (q (w 0xb5c2328377021a 0x15e11680cf00ae 0x1bc400c81c70e9d 0xdd43c88225138a) (w 0x33c19980e70e36 0xdd6239810d045a 0x103c0738b3907b5 0x11244d387d086ef)) (q (w 0x215a1bbc377038e 0x262c20783771672 0xdde18186d90e92 0xddc1d2cc230031) (w 0xdd404a810d045a 0x174239833304a6 0xd2c1cc8375076a 0xea4218405780ae)))) (q (q (q (w 0x15c089434b8692 0xef202bc22d019e 0x10dc0f341139362 0x15c08080cf0766) (w 0x4041a5811286eb 0x44e1ba80cf00ae 0x23c4ac82630029 0x89400c817100e2)) (q (w 0x1ca433386b909ca 0x3f408983b506ea 0x296202bc057019e 0xd441d74113851a) (w 0x11dc237801a8697 0xdd620780e706a2 0x11dc00d83510699 0x15e02b83eb045a))) (q (q (w 0x7b41d783610075 0x250400d82210416 0x7ac038818505fe 0xdd416182c507e2) (w 0x210c3a4870d1316 0x2d420780e7038e 0x47c40b822d00ae 0x89400c86ed0dae)) (q (w 0xd2c0f04057819e 0x2a0c00d840f01ce 0x67411280570de2 0xaac016822d019e) (w 0x79c3b3850a80af 0x47e0d88d06819f 0xd3a0c2c0dd10b1 0x6c4257422d8362))))))) (q (q (q (q (q (q (w 0xd360d889fa8697 0x24f21a7c1b11591 0x6c456543618362 0xdde0d884b486eb) (w 0x421d4c1b11801 0x6c400640118362 0x1e0d88006801b 0x128a1d9c1b10c51)) (q (w 0x6c465043b58362 0xf6e0d88c4c877b 0x2eaa1f4c1b10fb5 0x6c466a43eb8362) (w 0x10c60d88abe881b 0x20b2219c1b10d9d 0x6c407b44358362 0xeee0d883ba81ef))) (q (q (w 0x374a21bc1b115ad 0x6c454c443d8362 0x6e60d881b88883 0x2752223c1b115c1) (w 0x6c403b444f8362 0x114e0d8873a80ef 0x201a234c1b11991 0x6c441444738362)) (q (w 0x11e60d88a9c88ef 0x315a1c6c1b10719 0x6c4619449b8362 0x12be0d88d668947) (w 0x362225ac1b10d65 0x6c405c44c18362 0x9de0d882768173 0x52a262c1b11ae9)))) (q (q (q (w 0x6c4159414b8362 0x4e607781388363 0x390a159c1351811 0x33457d857b0886) (w 0x3cc23644c99616 0x1436582871089cb 0xcac196861b1235 0x641068b5c8a1f)) (q (w 0x31b2289c32d0652 0xf9a02bcbb900ae 0x2d7437f820518ba 0xcb419483271086) (w 0x1d445dd888e8a2f 0xf9c5b280a50b92 0x210c41f86ff152a 0x1e742d58329064e))) (q (q (w 0x145e28b825b04f6 0x2eec44782e31869 0x2d9403882410b92 0x1bfc3648a9507ce) (w 0x210c333883f16ba 0x16ac1968329064e 0x90643485170032 0x145e60283b500ad)) (q (w 0x90428980e71999 0x7746ae88708a3b 0xca409a8cbd09b6 0x144a0eec32b064a) (w 0x1c4c0ee82411302 0x27c28e822b0e12 0x77612085130b56 0x144c0ee89f310d9))))) (q (q (q (q (w 0x174418f41dd8482 0xcb4545422b863a 0x79c44142418656 0x9020eec1dd0a27) (w 0x7760ee824186ca 0x147619583291485 0x15461958327075d 0x30341f3455b90da)) (q (w 0x157e73284da8abb 0x157a120c24103cd 0x8022afc32b0652 0xc9c3a4878d0e66) (w 0x21fc100c32d0652 0x776120888303ba 0x15a08dc11b0f81 0x39c2af45618952))) (q (q (w 0xc9c42183af0e2e 0xd94303455f8656 0x220a2bbc28506cb 0xcb419482410a1a) (w 0x119a0eec1dd110e 0x9061958327115e 0x220c196832916b9 0x220c41a820d03ce)) (q (w 0x128c3f0457983ce 0x274428e85af10ea 0x1b6436d86cb1322 0x364416b825b0636) (w 0x32042bc81db0172 0x21c40ee884f064a 0xc960f3888304aa 0xc9443f82010a25)))) (q (q (q (w 0xc9624182cc8403 0x15e2289cc130599 0x21b412a88710abe 0x254434451d90d2) (w 0x1c5c1a384da8af3 0x1b5c2dc85790e86 0x79c441861f041a 0x21c4195832d0652)) (q (w 0x213c516851d04aa 0x14721a3c86903ba 0x15e60ee884f19f6 0x15e22c9c1e70c3d) (w 0x20d42c986d7012e 0x7744278a2d068e 0x213a04bc51d10d2 0x5d21a3c1dd19f6))) (q (q (w 0x20fc07387130452 0xc9c1a3886d075e 0x954438832b0652 0x2c04201879c8453) (w 0x5bc51f810b0dae 0x136c09e87e1026a 0xf9c37d87130656 0x221c04b822900e2)) (q (w 0x21c419483270402 0x25e0ee884f04aa 0x2af401b82bd08fd 0x51c0a286390dae) (w 0x213c08780970292 0x213c087816f03ba 0x904436420183ba 0x15dc2c842298402)))))) (q (q (q (q (q (w 0x123c44787c101fe 0xcac1968229091a 0x80443681dd109e 0xd92100c875012e) (w 0x8a604b832b065a 0x3fc2c88347850a 0x1234247888f0f82 0x9060ee884f0482)) (q (w 0xd1c1b2c29b05a1 0x604120886d021e 0x77442782010fc2 0xc9c2ae420190ea) (w 0x43c2ad42418652 0x904038817301ce 0x802120c1dd109e 0x1c3423384830a76))) (q (q (w 0xd1e193832b1086 0x2bd41cf82a31781 0xbcc114891b1572 0x12a4255888f0f82) (w 0xd1c43680570906 0x2004196824110d2 0x80404b83370656 0x2be444742418ac6)) (q (w 0xa8e10080970a1e 0x25a19bcaf90401 0x191c08d43478a1e 0x1544386861908ce) (w 0xd1c44788431236 0x804195832d064e 0x21b412081dd109e 0x46e04b88350546)))) (q (q (q (w 0x2542120c3bb1275 0xa14399856f021e 0xcb419382290e92 0x774427811b10fe) (w 0x160c325888e8547 0x119c48184830c6e 0x1d2438686190e66 0xcb419388431236)) (q (w 0x46c43f80970656 0x223a08dc2a310da 0x143444342a3868e 0xca4441854f19b2) (w 0x46c0ed8097065a 0x17e21a3c1dd109e 0x774427886d0abe 0xcde19b811b012e))) (q (q (w 0x21a21ddc09f0235 0x27f403883bb0aba 0xca419383370b86 0x21c408d81dd109e) (w 0x46e15183470cb2 0x192c07384a91365 0x240c0dd858305aa 0xa1430c87330ade)) (q (w 0x8a448d87490e1a 0xc9c08d887f1086 0x80404b832b065a 0x25e0ee884f0546) (w 0x20143cc86191925 0xbec3e3411b8eea 0x6b410a41dd8b3e 0x21dc0c4879e835b))))) (q (q (q (q (w 0x85604b86a48403 0x23ea114c1830609 0x229a151c86317a6 0x19a2182c3030db2) (w 0x1ee04b807d00f6 0x14f203ec5890705 0x12470c432788aa 0x2cec6f784d309b6)) (q (w 0x25c20b8491090e 0x654397881e8653 0x10041c4432b831e 0x1404390432d86e6) (w 0xd1e04b8be0866f 0x16a1c1cb251c95 0x8f43b7405b86e2 0xc740f68a568777))) (q (q (w 0x1156371867d063e 0x135a233c8a312b1 0x39c3a544878632 0x18545af814f02de) (w 0x1a3c113449184aa 0x1c8c1ab44d39076 0x25240c088390a66 0xd92286c8fb0fe6)) (q (w 0x79c529436581a2 0x642ce88ef0a1f 0xd940be87b11b4e 0x1fcc461841f1166) (w 0x3442c8850d11a2 0x24b409a80d3028a 0x23445d380f90922 0x4d407c85910a1a)))) (q (q (q (w 0x51424880d301a2 0x14e44684365925a 0x51424884ed1292 0x79c479450d925a) (w 0x23bc42187171a8e 0x230c450841f1166 0x1fcc24880d3026a 0x1476286892d028a)) (q (w 0x4d44a5850f0b39 0x1474287cb0d0032 0x14761b28863125a 0xd94431850f1259) (w 0xc0c2698afa86cb 0x23441b287790da2 0x5143f9850d0a3a 0x237c413892d026a))) (q (q (w 0x76c4084365812e 0x25245b7853289a7 0x8a617082288a1b 0x218c3d881770d99) (w 0x301c40d87f282ef 0x218c333867d051a 0x2b9a287c4911186 0x312410f87b105ae)) (q (w 0x2c3400c8af71692 0x143e1b287d50a1e 0x15bc103820b01d5 0xb9416d82ff058a) (w 0x6445680710892 0xa1406889d902ea 0x23b41b287d5016e 0x1b24431848106a2)))))))) (q (q (q (q (q (q (q (w 0x164c3c687350cce 0x3ae287842f1692 0x2cf44688c070a19 0x33c30c8b1311f6) (w 0x120c1b287d501d6 0xc0c38f88630156 0x143c2178b490b26 0x24e449840eb8922)) (q (w 0x1fcc09e8beb05b7 0x28fc172c3030db2 0x124446183650faa 0x14362d788f2885f) (w 0x1432287c2e117d5 0xfe45a7817703ce 0x1c5c333867d0eee 0x22cc18187f31086))) (q (q (w 0x10bc24888c301d6 0x3ae51b83650faa 0xc8400c825b12a9 0x108c3d883230452) (w 0x1f5417082c30376 0x1b6406580e706ca 0x218c33386c90606 0x2d2a075c0eb020a)) (q (w 0xd741a38b3b0282 0x2dec1fa841106a6 0x237c41388d10dce 0x1c5c38688a10faa) (w 0x29ba0a0c8b31086 0x191409c835117ea 0x23ec24a82e90872 0x2dc00981410866)))) (q (q (q (w 0xc0c3b480eb0faa 0x210c38686670d92 0x301c45984911186 0x28fc43140eb86ca) (w 0x41417240eb81d6 0x230c07583650faa 0x1b6428741398922 0x1fcc1b287d50606)) (q (w 0x3ae09c886301d6 0x19ba09cc38d0a71 0x25c3754141812e 0x8a604b89de82ef) (w 0x19a2172c0970ddd 0x25c00042e9812e 0xc8604b87628003 0x70219cc0970671))) (q (q (w 0x25c4ff41c1812e 0x68604b81a086a7 0xea1b2c0971c6d 0x25c0e6403b812e) (w 0x4fe04b813e839b 0xf021c6c0970c41 0x25c24c43c1812e 0x104604b8a6487f3)) (q (w 0x2c6a0dec0970379 0x25c113442f812e 0x10e604b86de844f 0xe2a24cc0970a41) (w 0x25c277438b812e 0x125e04b849689df 0x1c9a04bc0970a61 0x143643180190892))))) (q (q (q (q (w 0x22c228ec17d0fe5 0x15541c545218a52 0x1de28380768717 0x141e02b82bd1691) (w 0x133a298c1df0c71 0x133e2bd831d04e2 0x17a2a8c6670dc6 0x23da02fc213046e)) (q (w 0x199211bc86117a6 0x160c6a5455b8a2a 0x281a2afc6510706 0x622bbc84716fe) (w 0x1e412245799896 0x76c4f2458984c6 0x16960d88b408b3f 0x42c0ec80051729))) (q (q (w 0xc2c025830c8b67 0x23404f87a08b87 0x17c655982248ba3 0xefe68c8953077d) (w 0x18cc3c085cb15d5 0x2e6c14c815d0a16 0x1ca4409824f0366 0x9540f085810436)) (q (w 0xccc0ce820503ce 0x86e0cc8341065e 0x4d44c58a750589 0xa3410283110e92) (w 0xcbc2c0824f0376 0xae40f0819d0332 0x93e0cc832f033a 0x13b4279853910ed)))) (q (q (q (w 0xc3c33d8ac08533 0x115e67684568623 0x5bc22b813d1875 0x194c14c8311026a) (w 0x8c411786591026 0x29dc10e82190366 0x674102824f10a2 0x8720d9c199065e)) (q (w 0x86c53b821983ce 0x664197819d0366 0x7d40738ada8367 0xe544e2421b8ca6) (w 0x222210dc6f10436 0x96c132822f8be6 0x8c65cd8071048a 0x87432c821b1025))) (q (q (w 0x1c344d0823102ba 0x81411988430f1a 0x8640d980190332 0x86e5bb81988433) (w 0x167210ec413045d 0x1c41028171026a 0x1ca452e821c845f 0x81412a82330cb2)) (q (w 0x8760cc81b30de2 0x1e7a118c35b0ab9 0x167409a8a1b0802 0x66410c821b040a) (w 0x22440c18bd2849f 0xcf4278886f0f22 0x13441d742998666 0xa644c1835b0462)))))) (q (q (q (q (q (w 0x286c0b7879f01ce 0xc0c36c859d026a 0x93c43b86f107ba 0x86c117821d1026) (w 0x8140cc81b30432 0x86614688628333 0x180a10dc0130331 0xaa4665421d8aca)) (q (w 0x2a444b88bd2845f 0xa6656a82e4849f 0x204a154c4450031 0x147c72b86e909e6) (w 0x301c46242e5980e 0xba42ac866c8623 0xa34103820b0c06 0x13c29c44138322))) (q (q (w 0x128421e80c6888b 0x81c105803a818f 0x199c33e830d0b3a 0x24ac27d852a88af) (w 0x296c44544a18c6a 0x13c629587f289a3 0x233a285c3650349 0x79c394446788ce)) (q (w 0x147e42187171a8e 0x1dfa072c4ab01c9 0x53620784e1029a 0x98c09181e7119d) (w 0x1cfc593814d0f4e 0x640b7813500e2 0x2f7c08689631652 0x9c0728123810e)))) (q (q (q (w 0x48a072c10d02de 0x43407282b10956 0x28741cf4027804e 0x11fc15e848081cb) (w 0x43401381728247 0x5362628538804f 0x1ba453f84450205 0x5ba158c027021a)) (q (w 0x43423d853709ba 0x2421b8538857b 0x40c01882bd094e 0x5cc39f8027010e) (w 0x9541588027821a 0x7ec2274027804e 0x14ea086c25704b2 0x4046b88127029a))) (q (q (w 0x252c12a414d82de 0x53409a84ff016a 0x1e444b1414d804e 0x27b40138817030e) (w 0x356c08141fb829a 0x7ee0a681fb0cfe 0x5b40408363102d 0x7ec6138bdf0202)) (q (w 0x7ee0a689ed004e 0x5440a48363137d 0x9c4f6814d03f6 0x7ee09a894a829b) (w 0x199c35c869b048d 0x75c095846900de 0x2b741018af70376 0x640fd80b51662))))) (q (q (q (q (w 0xd2c03881011b4e 0x54c0698c470026 0x1be6138bdf029a 0x1bfc1f383a10ed5) (w 0x79c24083511086 0x1c4047877100de 0x34c613810117be 0x5cc0a686b702a6)) (q (w 0x233a037cc270202 0x19c409a81e71812 0x34c0378c470962 0x369c00c814d02a6) (w 0x5bc613810117be 0x5ca037cc270202 0x2f7c080806f0102 0x120c02b406f984e))) (q (q (w 0xac6188806e8257 0x72400c88d3084d 0x61c0bd88130e52 0x5bc0b98c07026a) (w 0x162c05a814d004e 0x323a0e4c2b100de 0x2a3a15ec1010a42 0xc0c2c1871b0e9a)) (q (w 0x17243b6864b1c0e 0x6640d585c70602 0xfc214844b033a 0x4bc0988019188e) (w 0x369c21384a501c2 0xee41a0858b004e 0x32d201fc2bd0692 0x72401f80e18a42)))) (q (q (q (w 0xac4037814d057a 0xaf201fc06f1cae 0x1bc0a6812f9cae 0xfc04781730562) (w 0x5340978b4e807f 0x2c40fe8042825f 0x51c0054043815e 0x2c0d180428017)) (q (w 0x40415e808100ca 0x534070400b804e 0x2be0a2816280cb 0x204c05182e50a3d) (w 0x1f9c03680af02ba 0x2d40a6894b004e 0x1b65de812f0b16 0x171c14683e50e51))) (q (q (w 0xf5c603819d0332 0x64036823b009e 0x2d401380651b4e 0x4bc00587e70b16) (w 0x196037814d007e 0x1b64f48ac30459 0x257c71183c50745 0x13cc5318b390636)) (q (w 0x1b6436482bf050e 0xb5c0e383030cce 0xe4420781330de2 0x1b4116834b06da) (w 0x369c00c89e907d2 0x204c0c6815d0a42 0x2d40a68027180e 0x2c3f3812f0b16))))))) (q (q (q (q (q (w 0x194037814d007e 0xd9a005c06f0622 0x4046e28027180e 0x2e037800b0206) (w 0x27a420f818314d9 0x1164199800f0f3e 0x1a4063403f804e 0xd42ba84ab028e)) (q (w 0x1444603853d0956 0x12ac1334035804e 0xd422340658a76 0xd6005803f00ca) (w 0x178a01fcde70031 0x14e4276843d02f2 0x1c92032c4a90026 0x11140328db711c6))) (q (q (w 0x9c29d84830952 0x10a032c6e1037e 0x9c253834f07aa 0x23c5cc853b0662) (w 0x2c0a686e100ca 0x99460e4065806a 0xd3c033804280d3 0x9c370853b094e)) (q (w 0xd40328081001e 0x3ac38d400b8016 0xd61288018804f 0x171a032c61b0cc1) (w 0x9ec00c40678ae2 0x1be5e1864080db 0x1e440e382e10e4d 0x640b986f101ce)))) (q (q (q (w 0x2714112808f1506 0x1e42051c6e9033a 0x79a057c1730e2a 0x1bcc32c87910eda) (w 0x2c17f820d0e52 0x1c405740c78de2 0x1c92057cc07018e 0x4840d4849b17a6)) (q (w 0x1c6c0f0832f0356 0x2bc18186d907fe 0x6744e2800b0032 0x301c72b80a302ba) (w 0xada051c58b0dd2 0x39c36482c304b6 0x5cc33382e11246 0x28c0d3808d07c6))) (q (q (w 0xc4472b89c50332 0x28e2c586e9180e 0x2be16e86770e91 0x31e0b780f909cd) (w 0x31c0a381450e51 0xaec18540c79af2 0x1ec33689f5040e 0xc6416f82d9037a)) (q (w 0x31c3f840e18d72 0x14a430781ff0302 0x48611985f2818f 0x41e216810708f9) (w 0x12e025804d16b9 0x2eb2026c2750031 0x3b4466412f80f6 0x215c076885e8263))))) (q (w 0x2624581413390a6 0x58e1798afa829b 0x23320c6c9c11639 0x6ec16141998ace) (w 0xa7c37284968347 0x1e2c38687f90702 0x1bd9086 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769933346462318598),(3,98967590600839),(5,1761313),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,1425454),(13,14362787926),(14,1753174),(19,131950657454192),(20,126455515504777),(22,13892771975),(26,792727004046802990),(28,9150620989089882620001),(29,30225174861921610354475014),(31,132502560841774),(33,7379382256351304581254),(35,13355929156955451023407),(37,58830448975883),(38,132503030833198),(39,995415378846400626),(42,96768768655499),(43,127008090284239),(45,74962256293718162717466831),(47,61057284826165919385501835),(48,828762948495548531),(49,9150666050926625734753),(50,208915330392172),(51,71335294376443485124878506),(52,62129588068399),(53,1121523865060343840),(54,132503030603822),(55,114861826256151610177495096),(57,454635022720153215127120197213664087130129),(58,74962293200719307370725518),(59,9187514500331140137160),(61,14351922699557398528015),(62,113652235457531251960594505),(65,71032915262005098922950770),(66,129206508986507),(68,1040428282691068039),(69,119309226369078),(75,517290348698303259408368707382877645864994),(77,113809789468807),(78,1053956124540526727),(81,123159732002961),(85,118761685409906),(87,164715609238867092016240209018022726516770),(90,12214255649),(92,8892371076209278574706),(95,846853145309220565352855535686),(99,128649974784033),(102,7584178268),(103,1099004767009914994),(106,75264524642109967430238414),(107,123707272880182),(108,871584748658485019619367772192),(109,614090803558139176332473483398),(110,8043600124601765904416),(111,123707273224246),(112,71950834196086004490621668703802236946),(113,517967839459205205),(114,1085464275340427320),(116,15975709130772443422762),(117,16107331696),(118,4243215057748501389391),(120,1396163716931960851),(122,1035928528602734689),(123,8892371098751817441474),(125,11142914363603156328462),(129,123155504037921),(131,120411020517523),(132,8486470661088258408595),(134,833264898855452814),(136,968374536943755379),(137,1666398390298755127),(139,2332704912893443053695722571644953),(141,616528899539132577154924429334),(143,123709488119965),(144,16174678187),(145,8043748798918967836787),(146,11585672299648100220955),(147,107212853936161),(148,10268762158),(149,127008023109721),(151,247611886060695529794364915727),(152,569520122160356878238490484815),(153,569518312129322200471960215606),(156,15101190286),(159,1824007879146037254),(160,1823976541990764550),(165,1049437680969285774),(166,436899197540040736),(171,297140067983800887304455069730),(172,1117015862554853409),(173,522480784801194034),(174,927821796849270862),(175,1117012562409168989),(176,104581233990652157318070354),(177,8120434713),(178,1008926173768187931),(179,14698127495),(180,70730425570698807533633583),(181,84672664182919),(187,1824012830304206920),(189,1008902533597487137),(191,15100485747),(194,8265123229802110042144),(198,12655551868601308020761),(203,873790146729820294),(204,8486511137953728225319),(205,873796743799586950),(206,124804368777350),(208,282282671486129416313340551202),(209,1396207697464320022),(210,14905419600110310195234),(211,118209245290641),(212,873793445264703622),(213,873797843311214726),(214,8671005642625155195053),(215,74962256293718162583183475),(216,9187564043225642967215),(217,1040425531965784198),(218,1441283833832013856),(219,579425457007256649777099194423),(220,810744151738220686),(222,2332729674414680884921992781348896),(223,123709487775768),(224,255045873156951779398740230154),(225,108211921663782136115421222),(230,63140358268550226457282989915346690082),(231,767611684168065468537604784168),(232,411078048925822023393198867443441444667426),(234,616563963332200838486138675369),(238,9187518980838674210931),(241,69520023853918002194219123),(242,8486322025807343861928),(243,1925234),(244,130872972157180921396854798),(245,13893157009),(247,277330306866150144393750085666),(248,684626311486234648),(249,9187564043226314096814),(250,69519986919880963575038067),(251,1053962166686457949),(252,1040455771018829939),(253,10402816055),(256,123158389719073),(257,12349530259),(263,6715321990444676595766),(264,10994736874783114616842),(266,34155844189823362929139746),(268,1080963973845483571),(269,107213860454534),(270,111829918476949987696984103),(271,116010826260627),(273,65894057930196371574030368),(274,932341339932147846),(275,47189622319132746586273460924132335642),(276,1747451636638908488),(277,792376530062711697818624835616),(278,116561924391106),(279,1040432131384664214),(280,463918595677175822),(282,1117012564825276443),(283,11807033228536776048672),(284,136905372786861),(288,8671010169867034353871),(293,71335294362919492103053487),(294,9187487455640946892896),(295,544998780521676826),(297,1040450275608486082),(298,1794162),(307,85772108693537),(310,1085417542941671453),(315,810745251450986635),(318,8264798946442770391065),(319,136905372278929),(328,1040445325188653191),(329,968375087236817043),(330,66528171925611),(331,100617327632498),(332,279804675123381625397363220514),(333,1515552),(336,702645112874147868),(337,11807033231835310981152),(338,819741454247182390),(339,75264487744113822135902359),(340,1058441029919817774),(341,1695883),(343,6641602578040793202721),(345,10402750511),(346,684626315781218328),(352,1116978479159509025),(357,123155503128600),(358,14020966784803711713312),(365,100615380738074),(371,75264155630656302309892268),(372,1751918947952836614),(383,463901001343385614),(385,413),(386,1117024661197414432),(387,9150458859502760444038),(393,1080987062314065952),(394,1548444),(395,4746653366473757432138642799214726),(400,36272091640008665385730100),(401,1080947483117223969),(402,14020966784795390189600),(403,1121523865665339507),(404,3858193635121068443402515334027711944998404102),(405,1612415116274950179),(406,4543769829667875175378066738896928),(411,4464630033127078887453),(412,156547503123621811077211596800599508926496),(413,767590530917966999241062023193),(418,100617260679225),(419,2028456387322359838346022978994186),(422,1013426478284079302),(425,299613227610234533879222730786),(427,1927641255895105562),(431,75264524655616365983866994),(432,9150666051479267770566),(433,5756041752418271895585),(434,1824012831176761416),(435,8264798949741574537249),(437,13893181575),(439,14698537099),(441,7600761199081552543776),(442,1121520016837673154),(443,1013429226861772953),(444,8523269561548874670223),(445,414381198463549469),(446,1035945575932575944),(449,828762947891388531),(451,108205650081569638412247110),(452,8264825971336050040848),(453,4132543599405718667321),(454,517289347619380263718461506357498663469090),(455,1121528812863414441),(458,7717969962),(459,544961395582771217),(463,66527433523256),(466,8486322022506594091054),(467,15975673097581874315319),(468,1121528814071767261),(470,1117015867520909405),(471,47834259308566),(472,9150670556728431050952),(473,9187564043225978830963),(474,1121515618656944322),(477,8486326530504804843567),(478,1121515617918664857),(479,113811198812313),(480,4169414573953516847133),(485,7600743172038122463310),(486,277331515939638287204440408098),(487,96768432914478),(488,11142617126028152455182),(492,107212048310351),(493,75264524660127665011499202),(495,1058472919313989746),(496,30789479956497),(498,7181058095),(501,121510599155912),(502,871584749101432061770966245408),(508,15052993577442018426905),(514,113809789468817),(515,873792346491412614),(516,12765664862997775097882),(518,810744701695393960),(520,4464621027577360351266),(521,61479127524809651412527141993708666886),(522,8855473049823051710520),(524,5792975780659187466264),(526,7785422939),(528,8892262988718240293006),(529,13892796561),(530,52895743920356707201712154),(533,8486430074260350001227),(535,15052993577442018517068),(536,995413729243398294),(537,136904298741917),(538,123708078530713),(539,1013431426891710658),(540,123323420558933362301591584),(544,72846451475293346767110286),(546,1013429777355882610),(548,8855473083357954695207),(550,7859263338288086687922),(551,98967926169768),(553,8633900484195738050732),(554,130870426281322066443845664),(555,3689596538562623520774),(557,14020606488587319083098),(558,13624287371),(559,8080642278821190549639),(560,14698274955),(561,9187514500331542896742),(562,136351656902713),(563,8634085085592380891150),(565,1540279456911474710),(566,1540279456911376406),(567,1540278906820018198),(568,170432020283447),(569,8892375600152152965314),(570,1117025214175879373),(571,1085466478256726191),(572,75264524660117768198791362),(579,94912114339018287142527009),(584,131956093378672),(588,297139765530949001226616176674),(589,9187564043223227007144),(590,11806956645352945360928),(592,702628070041722971),(593,123708481487005),(599,123709756555417),(601,846825948315481241548315213846),(602,136904298946754),(603,1121528814138663081),(605,16174096433),(607,1121523865061097589),(608,136904298823874),(609,8120623136),(612,36271980955053269495070752),(613,1080987070502649946),(615,11807033199946923647008),(616,569520124632220564321810636822),(617,1040432130981781618),(618,1117021358502322231),(619,94912114339018837301010479),(620,11807033199946923106336),(621,1558295504352788506),(624,981863890114265121),(625,15772278923),(626,12617969311017995788295),(628,13651135613328006242359),(631,777456569846049207950101266438),(632,1117024659453141020),(639,986406528176316550),(643,69823509831548701609443443),(645,247617327739620395210714185762),(646,72544035498902454085812246),(647,175925551669273),(649,940940827136052753104525549600),(650,1080992568462647392),(651,9187564043225576104130),(653,8486488680436113793171),(654,1080949679992348689),(657,8301854572421837447251),(658,1013429776818602129),(659,7932888173449453944978),(662,63228093358106),(664,8523220003258792730739),(665,1585320401323098144),(673,194620672491619),(674,194621209362531),(675,194621209395299),(676,747788327911663241658595860570),(677,132506856521931),(678,981897978934050843),(679,15705333875),(680,1116992772810612768),(685,14020606488587721769052),(687,7261719197535645616398669905223783),(688,1121523315909517519),(697,25841274978329),(699,886430053425704782943010357286),(700,1053933581800390702),(701,393248),(702,70726329902555008782991400),(708,1360130521329647633),(709,118209782194321),(710,1666451723256750181),(711,8264825939997686505495),(712,1121496924475826326),(713,968387731620257906),(714,891425031574052344718489354278),(716,1085494517279613073),(718,344090),(719,9187564043223428407471),(721,1121528813869981841),(722,1121528813870317743),(723,74962293200719305290121384),(724,9150666051479267508390),(726,113648177610738079072419930),(727,14021083914120836374557),(728,70730646931578211273465906),(729,129204898619527),(736,70730646652354481600380956),(737,21072592907),(742,11745337483),(744,96216864636944),(745,1085496714558021798),(746,277331515939561726010775109666),(748,7505070978808051422927532427984912),(749,9187564032778806100141),(750,132506856521949),(751,131957301805228),(757,1040432681274695833),(758,981870490875019297),(760,7637740268269564182666),(764,69823804974949733793914995),(765,1040432681274646643),(772,16443531378),(773,1450016),(774,101167351930931),(776,15705333939),(777,15705260147),(778,14698340499),(779,136905641074802),(782,101167351881842),(787,13724918087124272185396),(790,8338887703498350567538),(791,1121515068766748853),(792,127005875036275),(796,824250001341431923),(797,544988887400538144),(798,33853797224860848480419874),(809,13087727702),(810,69519986919880963575111795),(811,1080930438875078768),(814,11807033179054591565856),(815,13355951674953587875887),(819,432),(821,206716307021912),(822,14315123789751604543522),(824,9150593986733705945184),(825,15089887040847405711394),(826,1360145914492403726),(828,1121528813870317752),(830,3547451),(832,15571148995),(834,1053928084913078305),(835,5792975779010389852296),(836,91282533141757310112301070),(837,1085463728604979342),(838,3186971),(841,3514653),(842,409623),(843,3318049),(844,14499591230488700059682),(846,14794739135668052885538),(848,3187043),(849,11745312907),(853,3186987),(854,262473513392659557448776220682),(856,1117021358501748763),(858,981863889644036125),(859,981870487184031777),(860,3547439),(861,282280554095039643588122443794),(862,127006680727726),(863,1711504759947231321),(864,3383607),(868,3547447),(869,3383611),(874,208915330392156),(878,136351656902688),(881,3547457),(888,1035908187906162790),(889,3691249689),(891,85771571437601),(892,13872496536165609562167),(894,3481935),(896,3187027),(898,7158165463546593362034),(901,3449175),(902,3514711),(905,3416411),(907,3514715),(908,846820507706404471567714803734),(909,1080944184179867760),(910,702641815480746012),(912,4464630033127347781664),(913,3514721),(914,1116972981198831736),(916,1053922586415644778),(919,13208332681419566997542),(921,3449191),(922,3481959),(926,2974017),(928,3481963),(931,7583539217),(932,420),(937,1049465171377447046),(938,96218677321870),(939,1080992567254687822),(940,950360137830416499),(941,216198623455870990),(942,3449203),(946,3154378769),(947,15705358563),(950,569518312461471699435135221875),(953,136355079839911),(954,63779392602162),(956,1080987066341130273),(957,7896138818633998917771),(960,136904701403248),(962,1117005965138223182),(964,544997683224838176),(965,53332488683552),(966,424),(967,517973337956999210),(971,66528171720760),(972,517963990832963606),(977,69521130482871455388450832),(985,100616455118963),(989,684627416971264024),(990,104581233990618070041452626),(1003,7505070978810781986970028349177906),(1006,86321931640974),(1011,86321730297995),(1018,7505085835300621971024521898885170),(1020,12618090910408166268998),(1021,544998782736465952),(1023,26391433527334),(1026,30790016974870),(1029,8634112177563386011744),(1030,544983387359035417),(1032,100616455217266),(1033,981864992377716826),(1035,1008886590141939808),(1037,172629432877085),(1038,21542895724),(1040,950380),(1042,544998782938005533),(1045,91282533132751216207847462),(1048,66528238829624),(1051,1008891538548326433),(1052,945838393240854617),(1053,6509953053),(1054,1396179110161997862),(1055,416),(1056,12282175630),(1057,428),(1060,414381199000485917),(1061,1008920126051999777),(1062,14021083914121373245469),(1066,13355924648408021327919),(1074,9150593986729276547159),(1094,1058472368484507787),(1097,96217804750987),(1105,303),(1108,6752206471939576045596),(1109,67707741789496453070323737),(1115,409642),(1150,1117015867454496920),(1151,66528171794461),(1152,1117005965339533409),(1154,196819561537571),(1155,931005871798895180185370263648),(1157,13892935819),(1158,9150621011627119288416),(1159,9150621011629736509529),(1160,833263249520951440),(1161,517972787932479526),(1162,8597218666330316988586),(1163,3449209),(1164,3088705),(1166,113809990795403),(1167,3383599),(1171,13893189647),(1173,8121114716),(1175,15975709130776402853935),(1176,409626),(1177,62129588420650),(1179,7583686688),(1180,100615380738099),(1181,127008023109834),(1183,517972787932512298),(1184,463901001410535438),(1185,13892804747),(1186,118211392708743),(1187,11142315362309238030383),(1189,7717969946),(1190,113813010628679),(1191,13892698183),(1193,13892788359),(1195,8265118744350733107257),(1196,1360145914559586318),(1197,118209782169742),(1198,1396182408629731366),(1201,14698127510),(1202,13651108582384393183287),(1204,175929980878873),(1206,109962371203209),(1209,1044962122311065775),(1210,15101141145),(1211,16711950489),(1212,96768768565387),(1214,436899197539975200),(1216,13892968602),(1222,100615448510488),(1223,846820508149126327687409426454),(1224,3383643),(1225,3579078226249758539805),(1226,3416379),(1227,792718756300308619),(1228,614090803520885369427733446712),(1229,6937153602761000305435512970862614),(1231,1035947225669755014),(1232,3481903),(1233,252227970566242318),(1234,8264798949191549976654),(1236,871556941150943524012352536608),(1237,53332219789341),(1239,113811266027566),(1243,1080977172481187894),(1245,544999332492279840),(1246,517944747164434454),(1247,1008926723457204320),(1248,3383639),(1249,1008919578443644982),(1250,819735405792378934),(1251,12618036865013211848726),(1252,1121530462734590009),(1254,1040432131183337622),(1255,9150593984536427307062),(1256,3416445),(1257,1121530462063755417),(1259,1085491220087062704),(1260,113811198787734),(1264,972895731307700371),(1265,7584055328),(1267,96217603424395),(1271,9150283194377475915866),(1272,113263389532298),(1273,127008023109807),(1274,960732748074441547984805347362),(1275,123708951339183),(1278,1040432130981970062),(1280,8486484121853924925523),(1281,1117024661197946937),(1282,15503745190),(1283,13208413754460270542886),(1284,29922832695026112912244742),(1285,2028471242300489109506482273075206),(1288,3481969),(1289,819734303528837174),(1290,123159933321309),(1291,58827227914266),(1292,321),(1293,11745312913),(1295,172630506594330),(1296,458800),(1297,172630506618927),(1299,10537255051),(1300,1630427866859126826),(1301,1695939),(1302,13893034119),(1303,1540340479873966102),(1304,8486484158686758821927),(1306,1053955572166901857),(1308,113811735650449),(1309,1035947225669820618),(1310,1117021358501781547),(1311,12282208403),(1312,1932094823784333338),(1314,94909827478771120194125871),(1315,136352528539703),(1316,15503843463),(1317,132502896615563),(1319,136905372827849),(1320,3416435),(1321,1080992560945946667),(1322,14698127502),(1323,777460802746683379178566664232),(1324,1666398390298755122),(1325,8486511180284925698087),(1327,132506252230832),(1328,136349642858551),(1329,884828),(1331,981883686357368922),(1332,9150404798711757217846),(1335,8855473096552094556231),(1336,1040455773166624934),(1337,14430101639),(1339,1040455772025577647),(1340,13893189767),(1341,13208332681418425950255),(1342,517964540790104090),(1344,129207314800782),(1346,594281946404500827703855144992),(1347,12765664862997775466522),(1348,579425459663930110099156189318),(1351,1657386792527921199),(1352,172631043530778),(1353,8855144300796162654320),(1354,3416427),(1355,14698004619),(1357,16175136817),(1359,1121530461929537689),(1360,1058442681200550027),(1361,13208918158718316372038),(1362,10537345171),(1363,11585609240459639930927),(1364,136905372786883),(1366,131951059410991),(1367,208914793455708),(1368,1116971880478548015),(1370,8560329705974331457736),(1371,107212048482320),(1372,3758489632),(1373,1116978477548707933),(1378,13892763787),(1379,1117025214578606280),(1382,16174129201),(1383,136351858401432),(1385,1085474174569488529),(1386,15089945614031377539106),(1388,14161199251),(1389,103367400792108542871592982),(1390,12282282131),(1391,13872496542762007986201),(1394,136903694032953),(1396,129204361674891),(1400,13893132463),(1402,62126165450784),(1403,126456119541907),(1404,16711950551),(1405,458784),(1407,927827291655610446),(1408,10335953035),(1409,1585320401255989280),(1411,1080983767000760399),(1412,1117016417008984216),(1413,7785554027),(1414,13892968595),(1416,1558298803491651613),(1419,91282754871981364071415822),(1420,1062978720111353899),(1422,15201202550773226143769),(1423,1080949679992873053),(1424,11745280135),(1428,11745304711),(1431,6107250717),(1432,100617461899411),(1433,3221463057),(1434,463919145969901590),(1435,8486331036855090684078),(1436,53332421525578),(1440,136905372786864),(1442,7583563793),(1444,1040449725517127830),(1446,14429839495),(1447,13892763793),(1449,84672462856331),(1452,1085494518957400233),(1453,104580053358461655569883162),(1454,58830449360938),(1455,14698094739),(1456,1360149213027319846),(1457,9187564044324550647983),(1464,111230030895666729744859183),(1465,1950141109204549679),(1466,8855446079355061403737),(1467,1597518),(1470,1121530462130856089),(1472,15101296729),(1474,175929981050912),(1475,136904298954967),(1476,175929981542441),(1477,8486331036855090659496),(1479,8523413693231168536719),(1481,1058459724167897239),(1483,1121523315976364201),(1484,13893189777),(1485,13893132430),(1486,1040455772629491847),(1487,1121530463808970968),(1488,886401642377635721902182555727),(1489,1058472370632253645),(1490,1843289),(1492,136905372328105),(1494,14315123789751940145186),(1495,12987052816778924843040),(1497,175925417476121),(1498,1843413),(1499,1080992556718088235),(1501,136905372827879),(1507,53332421574688),(1508,1008885487811043375),(1509,1053955567737233451),(1510,14905419600110645796898),(1513,175929981067296),(1514,221199),(1515,981897974974750798),(1519,123155772473377),(1521,7969682573058819367047),(1522,59379802308640),(1524,131953073455136),(1525,175925618778137),(1526,1121528812863561843),(1527,777458384895021629723392720936),(1528,118209782366265),(1529,3154354193),(1531,119857237680263),(1533,120406792102030),(1534,15201202550773159034905),(1537,1121528813869301792),(1540,7181033498),(1544,1117024664621424808),(1547,463914196019830795),(1549,11807033183452638486583),(1550,58827563466799),(1555,123155772538913),(1557,8634112154473641828406),(1558,282280555164959807612756787240),(1559,1035941725963935914),(1560,12282085511),(1563,1261591),(1564,221207),(1569,175925014822929),(1570,9187564044322335940742),(1573,1053938531213361290),(1576,1116979029653635192),(1577,1053921485226065969),(1578,13893157039),(1583,1630361895557636173),(1587,1414189112973713437),(1591,127008761258150),(1594,101167351947411),(1600,132506856513737),(1604,1261583),(1613,1085468127255675049),(1622,8486470663288824971398),(1625,797232803033186448),(1626,981868288160776225),(1630,1053938531213467790),(1631,963870386017198219),(1632,208914994782253),(1637,1040432681274695830),(1639,7158124910807975280774),(1640,873799495061913738),(1641,544999333834850360),(1643,1085496166949920910),(1644,1121528813870399654),(1645,172627016982570),(1646,981868841540862042),(1653,8892204438074592379026),(1654,12282183833),(1655,8523413693231168536710),(1657,1080977167783567377),(1659,9150666047630171045977),(1663,1080983771161567322),(1664,9150593952648576835612),(1665,9150566928848098377817),(1668,96217066496016),(1669,131956429406352),(1670,968374534997622918),(1671,968374534997680271),(1674,1117005966950203489),(1676,13892821131),(1681,118759470399542),(1683,927825095786635288),(1684,121510666248348),(1685,123709689503900),(1686,15100256345),(1688,1040455770549117063),(1689,96768768532615),(1690,1062978720112394410),(1691,9150292205975515480184),(1692,13577348635934797389871),(1693,1121528814205984944),(1695,136905372336297),(1702,1630362445917470767),(1704,74959009283906837427200087),(1705,7158165463545855164550),(1706,1008923974476701785),(1707,1117015863091470423),(1708,84122774093878),(1709,14698029195),(1710,986394982230483078),(1711,1117015867252736089),(1718,8597218683924583137414),(1720,15101288605),(1724,10268844167),(1728,13208386729564038815782),(1733,13208337187767973437478),(1734,101167352160403),(1738,8523269561548874596490),(1740,12282110087),(1741,1117005966950203505),(1743,7600716163088030679153),(1744,1008885488952139792),(1747,11745280145),(1748,1121530463808970936),(1751,7158165463547801387146),(1752,7158160955548516860042),(1754,1121523862846480534),(1760,100615649910926),(1761,4464639043075850993704),(1764,9150512881256066572303),(1765,12282126478),(1772,124806650757288),(1775,1117012564825276509),(1780,74962293200719308108980422),(1782,103367622207080622914215958),(1785,1040432681274720431),(1789,1040449723772100783),(1790,1396179110161997846),(1794,136905641173177),(1797,1053942371987087403),(1798,1008905284121591904),(1799,14429913271),(1802,136905372786737),(1803,9150620988537844391975),(1809,175929444204591),(1810,11585897409256026914860),(1813,1040438178900009098),(1815,7158165463547868733606),(1816,1117016417008943256),(1817,544988887333396512),(1826,1085468127255666827),(1830,1035947771532460059),(1831,74962256293718160435437736),(1833,8855121769051915493463),(1834,8486466127797655748697),(1835,10537279627),(1837,1121530462734844057),(1838,21476286520),(1839,136905372786797),(1843,1035907086716551247),(1846,1053921485226065999),(1847,1053955572166959210),(1854,59822521210098784730589738204687302694),(1857,39881505204134218898388170430679998496),(1858,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec05f87010451 0x1e2c38583c709fa 0x1e644cd40bf8e92 0x7865d480188393) (w 0x393a0fec25b1571 0x124438d41ff83f2 0x4c609888b88453 0x20fc52882190fe9)) (q (w 0xc0c36c822a8433 0x24dc115c83f132a 0x6440c782488467 0x62e34b818a8477) (w 0x33ba128c4171049 0x28542ad4007800e 0x4360868cca84eb 0x232446884c9119d))) (q (q (w 0xbf42f5427b902a 0xac60ab8498853f 0x199c15bc25d08a9 0x91a15ec57b041a) (w 0x43216ec249176e 0x2faa086c1db045e 0xa6c05c42e585e6 0xc0654888668173)) (q (w 0x72120c24104a5 0x2f4c429412b8256 0x1c433a4253914a 0xc462c083f10376) (w 0x160c18f89190c7d 0x186c2f985ef04b6 0xc7c25d863e8683 0x1e0c3be86e3122e)))) (q (q (q (w 0x186c1a085c90cc2 0xade15b857a8683 0x15c00e43498cce 0x15a1a5c483091a) (w 0x273c3c4405b80b6 0x19cc1fc8438869f 0x62175c3f505d6 0x29dc00c41ff83fe)) (q (w 0x27f402e8c4a86db 0x76c1c18d5280bb 0x198c1e483208703 0xe0e181877714c6) (w 0xc861908cc10ce5 0xe4612e820d08a9 0xe8e0c78b61104d 0x199c46f8a53056d))) (q (q (w 0x280c17184d4856f 0xe4069876c8773 0x13d41bd43c5995a 0x6ec16b857686f7) (w 0x32b43b68759043e 0x173c2da43c78222 0x10d43e843c98412 0xc721eac8810fde)) (q (w 0xd021f1c5c9103a 0x58c3ea43e79702 0x27604e801887d3 0x198203accd700e9) (w 0x231a1fcc5590aae 0x8c220fc8f115b6 0x1ba213c0710742 0x19e2037c2ed0c4a))))) (q (q (q (q (w 0x3545a085a51222 0xbdc14940d58472 0x10a62568bec8527 0x15ea030c2fb00c1) (w 0xf8c69d42fb9c2a 0x2e7c0d882d70c32 0x15a20d8c08b0cf2 0x236c11543e395ca)) (q (w 0x10f630c89d28873 0x6440ca89331045 0x227c2d787e4888f 0x11a65818cfe8897) (w 0x229223dc617153d 0x186c46343cb8796 0xcbc1b044818c06 0x112a1b0c335067a))) (q (q (w 0x112e4e88713132a 0x119a248caa90a2d 0x212224bc959018e 0xf0c50544a589f6) (w 0x31e06388ce8787 0x21844318e0b1265 0x24421044a79856 0x108614483e48123)) (q (w 0x1772256c4fb0a59 0x112c44a43938726 0x1fc00086828897 0x1e2c5d7812a8003) (w 0x32f203fc8430e46 0x260404f8b0d0be2 0x13162dd8bba8257 0x13764c089430255)))) (q (q (q (w 0x260461780590255 0x2c3444682248257 0x1c94719881289cf 0x5bc0698cac8a23) (w 0x147e59487248a2f 0x1202290c13516b5 0x147a240c28d12ca 0x356c38d451f911a)) (q (w 0x14ae68583ff1af2 0x2fa296c5af0fe5 0x15c48740bf978e 0x140433245578906) (w 0x15762a186068ab7 0x1ddc28086bf1355 0x196450a45018606 0x159642187230a66))) (q (q (w 0x159e3db884d0f91 0x15c63ca85af0f49 0x126a2abc5571abd 0x874320449b8472) (w 0x876146861b107a 0x231a039c0730f69 0x28040894575909a 0xacc0b8411391e2)) (q (w 0xf661ec886a8567 0x13022bbc25b14bd 0x67406d447988f2 0x74e0e9801881b7) (w 0x6210bc2170031 0x26400c41d983b2 0x28611e80a08133 0x6212bc2570031)))))) (q (q (q (q (q (w 0x8f4140427984f2 0x96612c80188503 0x620edc1db0031 0x23400c40938126) (w 0x27e04f8018811b 0x62139c2730031 0x1dec00c42138426 0x16ee11e89108b4b)) (q (w 0x7d22f1cae90031 0x315400c41f5847a 0x17be66780188bd7 0x622f8c23d0ca9) (w 0x33ac00c460595e2 0x103620680188c1f 0x6230bcd090031 0x276400c405580aa))) (q (q (w 0x18866d780188c3f 0x3112314cdb10031 0x34cc00c462b847a 0x18de4fe80188c67) (w 0x6231fcda70031 0x25cc00c46479512 0x19566fd80188c97 0x2e2a32dce2f0031)) (q (w 0x1d5400c4665847a 0x78e11e81e28cd3 0x2cda125c24b0031 0x8f457b466f847a) (w 0x19e664d80188cef 0x6233dc6a30031 0x391400c467f93ce 0x1a3e55080188d07)))) (q (q (q (w 0x7ca014c23d0051 0x22400c41f3847a 0x16662cc80188113 0x62348c23d1965) (w 0x110400c41d583aa 0x1a5e48a80188883 0x42234dca1b0031 0x6e400c4109847a)) (q (w 0x1a7e4bc80188373 0x62351ca4b0031 0x273400c46a59302 0x7960f280188d53) (w 0x620d3c1a70031 0x2d8c00c42918522 0x114e22980188d67 0x6235fcdf30031))) (q (q (w 0x8f45f446c59726 0x11de23b80188d9b 0x62367cd310031 0x2b4c00c45f98bf2) (w 0x1a2e34580188da3 0x622e6c5cd0031 0x174c00c43a7874e 0xf4611e83d08ba7)) (q (w 0x62293c5270031 0x109400c414b8296 0x6d611e81b4884b 0x6236bc9f30031) (w 0x9dc00c46df973a 0x168e2d1801884ef 0x62370c88d0031 0x89400c424d849a))))) (q (q (q (q (w 0x1b964498018844b 0x620bdc17b0031 0x6b400c46e7997a 0x134e2698018835b) (w 0x62286c23d0a19 0x17c00c459f8b3e 0xa7e14f801880bf 0x62374cb210031)) (q (w 0x27dc00c422f845e 0x16ce2d980188dd7 0x621dfc3bf0031 0x2d3400c45d18ba2) (w 0x8f611e86bc8ddb 0x62048c0910031 0x18400c40b98172 0xf1e1e3801880c3))) (q (q (w 0x6226ec4dd0031 0x17400c451f8a3e 0x436086801880bb 0x621c0c3810031) (w 0x4ac00c44e789ce 0x44608880188257 0x620d8c1b10031 0x3c10d401988c2)) (q (w 0x2c00e421b8012 0x16862d0822c88c3 0xae059802b0ea5 0x1a059c4170235) (w 0x15c00d40079bb2 0x19a08dc483091e 0x11cc1f5834d0bae 0x14e429d897506ee)))) (q (q (q (w 0x4fc0d24067976a 0x1bbe0468d0a8d7b 0x1ae4103825f0485 0x71c2c28667015e) (w 0x3e431f8d0a815f 0x17ba121c1291332 0x254c081425f82f6 0x2a9412f46f589ce)) (q (w 0xb2c36881290dee 0xae418246f7830e 0x61c0cc839e8df7 0xb2c6aa82c308da) (w 0x139c0b9812901ce 0x118400582b9013e 0x1c3433386c905c6 0x10540f341999086))) (q (q (w 0x10561718461091a 0x234452d883d015d 0x105440a88c9119a 0xae433386c90332) (w 0x130c17184610b56 0x6663708242815f 0x3c460b80f30281 0x1124450850d034a)) (q (w 0x974130882711da 0x66418d86251c46 0x123416588310cd6 0xb8c23082b9030e) (w 0xc0c3b486d90986 0x66605786670d92 0xfdc3118625012d 0x234444b890707fa))))))) (q (q (q (q (q (q (w 0x1ddc0cc88151192 0xc0c36c874d0ed2 0x79a057c0af0572 0x23ec47385ab0466) (w 0x82c00b82e88333 0x3c45b089f50e4a 0x23c0e38e230fba 0x239c41784e3077e)) (q (w 0x6043fb890111e2 0x306c0cc846102b2 0x199c36c86b90d92 0x2bc46a88fb0606) (w 0x5b403882fe815f 0x8020b6c1350612 0x66637b821b007e 0x5b422b42018dc2))) (q (q (w 0xb0c07380f302db 0x199c36481c712ba 0x90e1718a2104c2 0x974121881f0c79) (w 0x20c451085550c4a 0xbfe171848d073e 0x130c10084610bc2 0x2f7a184c2b9015e)) (q (w 0x1b4440b83f7954a 0x7aa20ac8770252 0x225c12b8407006e 0xfc036808d0d36) (w 0x40c6138d55166a 0xae437084150b1e 0x233443b84610016 0xc2446488cd0486)))) (q (q (q (w 0xc2605784c308c2 0x8ac00d80ab0a3d 0x298447385ab0906 0x2354057820115f6) (w 0x142a22bc3090572 0x15ec3c582690816 0x69c3da84570817 0x2bec53082df05b2)) (q (w 0x804473882f0036 0xae4057830911aa 0xe0c12a83ac88af 0x122c47385ab0456) (w 0x29521c1c8d5090a 0x1fdc46387b5011a 0x20bc4d58bc70816 0xb641c1840b91ce))) (q (q (w 0x80422b8afb05be 0xc2446a80af0572 0x8c73e88a48403 0x2ec0738a09080a) (w 0x252c16285c3026a 0x1cdc2ca8547051a 0x27d412e86a10d32 0x15ec26c82df05b2)) (q (w 0x239c41782b915f6 0x1b2435c83030db2 0x1d2439986670cfa 0x3cc130816c8047) (w 0xb0c51082bf01ce 0x1c920b6c6670d92 0x138c3ee8001002e 0x1ffc45280710416))))) (q (q (q (q (w 0x5b418c80e11282 0x6040c480f10fee 0x19f460d802308c2 0xc0c33386d90d92) (w 0x239c47882011c2e 0x178418488d5105e 0x62d582b9015e 0x4e200bc5771441)) (q (w 0x196428c4023813e 0x2be29c8bb508ea 0x1a920c4c1290e35 0x1da410e420183f6) (w 0x1d7433386c90606 0x1d243ae81130e92 0xb8c26184610cb2 0xb8c00b411383ce))) (q (q (w 0x14e403689d6843b 0xf540be87ac857f 0x15da184c1150da2 0x3e428f43839102) (w 0xae426786dd0c7e 0xf5618186d911f6 0x1a6c06586330e49 0x96c13887b50c7e)) (q (w 0x5bc0a282c088af 0x298428f80f90c7e 0x1b841ea84570636 0xc0c36c88fb0572) (w 0x29ec146854687ab 0xba4079801f058a 0x11844fa80f10d42 0x24dc71182470416)))) (q (q (q (w 0xf5470b826516c2 0x1b6435c86c90e66 0xae418186670e92 0x23c4473882f0b56) (w 0x79a00fc11311f6 0x82e47385ab0456 0xb021eac8910aed 0x29843688457886a)) (q (w 0xc0c36c83d50636 0x44c44880010416 0x15dc2bd420b803e 0x229429282c087ab) (w 0x29840708435095e 0xf54230816d01e2 0x385c33386c90cfa 0x239c41782b90416))) (q (q (w 0x7c08988f11122 0x154c30140018002 0x3cc174401f8ab2 0x160c25f40e181e2) (w 0xd44207856d0eea 0xb14073847f08fa 0x1d2439986670d92 0x7c2d5822a8227)) (q (w 0x82e14687490eba 0x1d243ae801f0455 0x11d625881128457 0x39c202c1350809) (w 0x112416286cd1296 0x1b2414682b9126e 0x13cc0a1447d8cce 0x175405d8a630ab6)))))) (q (q (q (q (q (w 0x97413082d90d1a 0xb141fa8c171296 0x22842bd831d13ea 0x24dc41388ed0892) (w 0x1b243ae801f08fa 0xa3436c87770d72 0xc4c18186670e92 0x11262d582b90416)) (q (w 0x5c408180f902f5 0x252c09a869b02de 0x157223fc44908fb 0x19b4174872d0836) (w 0x71c0e284b18ce6 0x201416282df05b2 0x6441038135186e 0x7c45b894b0b86))) (q (q (w 0x1b2433e875d051a 0x118423f86670e92 0x8aa224c5ab0892 0x1bac260422b851a) (w 0x2b6c66e447f8c0a 0x1a6c61b816f04ce 0x252c09a854d1c9a 0x12fe421870d08c2)) (q (w 0x21cc4a58c3915b5 0x12fc219888110d6 0x11fc421870d0cb2 0xae410584610dc2) (w 0x1306224800108ff 0x3cc267c5c305d1 0x27d416284e781e2 0x14dc2318a308a17)))) (q (q (q (w 0x6943e8813f097a 0xb7c16c81c7038a 0x30dc40282c505c2 0x252c0c88207026a) (w 0x1d74146801f116e 0x130433387490d92 0x79c00082b90892 0x118e2f381568893)) (q (w 0x2c62260c4350fe5 0x14040a1450d8b92 0xc945e3451f9172 0xc0c3bb86d909e6) (w 0x23344ab8112864b 0x3cc00d851f064a 0xb1434680bb05d2 0x170c0c8823f0cda))) (q (q (w 0x98416b82d91296 0x15ec18e88b704ba 0xa3400f822b0cb2 0xc0c36c85ab0572) (w 0x1d74333867d0d92 0x79c089c0010e92 0xeac12585f28457 0x1340d6424b8bae)) (q (w 0x1b643bb8512835b 0xba636986cb0e46 0xef423d85a10ca1 0x1bd40368090877b) (w 0x3374202894a8123 0x298a23dccb509c2 0xa3445b8b390a1a 0x11ec2798461082e))))) (q (q (q (q (w 0x11ee115865909c6 0x11ec4a58c3909a1 0x11241158091051a 0x26a048c1e70572) (w 0x11e2016c02d17ee 0x26e1ee8b770016 0x19f438b86f30acd 0xc0c33388430eee)) (q (w 0x2ddc32c843312ee 0x1124048809b07ba 0x26f2048c1e70002 0xcea115c2e101de) (w 0x66420a82cb05c2 0x118415c86670d92 0x112415c86e10416 0x384162433b83ce))) (q (q (w 0x3cc00d40e193ea 0x71435e8a3088f3 0x37f416282df05b2 0x81c4a58135186e) (w 0x163414688b70322 0x199c36482b90cb2 0x44c00587490eba 0x1da089c1e70676)) (q (w 0x8fc07040778852 0x22dc18e85c30322 0x7c03b801b0af6 0x1b2433e875d051a) (w 0x199c3a486d90d72 0x415c820b0606 0x79c08980910892 0x252c61c80b280ef)))) (q (q (q (w 0x38621988730123 0xcee000847f0225 0x393461b81c70589 0x4d414686670d92) (w 0x30dc05944499296 0x4d4224843310e6 0x118419d828d1296 0x408980770cb2)) (q (w 0x9c455c400183ce 0x20dc12f40778f4e 0x30dc09485e30c7e 0x201416581bb01ce) (w 0x1184171880d12ba 0x2ce14686670d92 0x2cc0ac81fb0d35 0x51406d40b38416))) (q (q (w 0x20140738c370dd2 0x44e2e6828d05c6 0x39c61b86e918a1 0xebc012813e828b) (w 0x1cac0a2894b058a 0x231c20b89650a86 0x16ac6b88113105e 0x199c36484610ac6)) (q (w 0x44e14687490eba 0x20120a2c1351261 0xa34171833b8d2a 0xc0409a869a8893) (w 0x19f408984490582 0x82c00082b90cce 0x32c0a941138166 0x99c31f869b197e)))))))) (q (q (q (q (q (q (q (w 0xd84089447b8016 0x67c71241138002 0x50435386af039e 0x170c0c780210176) (w 0x1b04365883d1bfa 0x63e5e9824f0db2 0x67e5ef86d1184d 0x73e1278c391379)) (q (w 0x6c0e7822b0fb1 0xae421a811f08ca 0x16ac171818e839f 0x63e14680010ac6) (w 0x26444e886590ae9 0xc7436c86db0d96 0x2cc0c781cf0fee 0x231c29184a48457))) (q (q (w 0x1fdc1158a61095e 0xae414681cf031e 0x1ba420c418f8166 0x173407380ef02de) (w 0x186c27485ac81df 0x1cac1ae813e839f 0x6542a188a5118e 0x12cc24081cf0602)) (q (w 0x1c344ca8a510ed2 0x37f436386c30d82 0x10d42328d7101de 0x1fa2077c5ab0572) (w 0x39741d3413f8d6a 0x141411641958dc6 0x11ec58485390b32 0x1d7a0e7c00b04ce)))) (q (q (q (w 0x4fc17184e9032a 0x73c25786d10582 0x2c230802301de 0x158c15c80b3031e) (w 0x334a011c1130002 0x1724340861b0b06 0x86c52388910b8e 0x401183350662)) (q (w 0x2ce49b88fa8047 0xcea077c6fb0045 0x135c18d4113851a 0x63e37186c90cfa) (w 0x150c0a0841b0c0d 0x19b416286a1038a 0x4d41038c37034a 0x1d74498830b0b86))) (q (q (w 0xb7c16c86c90cfa 0xa3408986670e92 0x1184224882f11ce 0x42b185ab01de) (w 0x196411a40ef8046 0x11e420941cf8146 0x1cb405d81cf0a86 0xb6411f8673058a)) (q (w 0x22dc3da825d04c2 0xc04621831f063a 0x1d7400f84c3105e 0x1d2436c86c90cfa) (w 0xae414683030cce 0x8c00085630b56 0xb1205dc0ef07aa 0x12c2077c0f3038a))))) (q (q (q (q (w 0xb642e181cf840e 0x20bc08988b705be 0x1d74077801f0892 0x199c3a486c90cfa) (w 0x158c14684610b56 0x8f405d80230002 0x79c00082b90046 0x122c24281cc8047)) (q (w 0x2f1c2bd8afb0eee 0x24dc45040bb8606 0x81e0a7861e839b 0xcd4198821b0b8d) (w 0x13840a2869a8457 0xa3423080911172 0x24632c80230416 0x1d7400f82331185))) (q (q (w 0xc9411fc28d0e92 0x93e01183130b56 0xc2c2e18191039d 0x7c08982d905be) (w 0x1b2433e875d01de 0xa3423086670e92 0x158c2d5824f039f 0x93e32c80910002)) (q (w 0x2180c4f31805 0x93e127802305f6 0x93c2b185ab039d 0x1e02048c0010122) (w 0x42d5887b0466 0x13043ea424f8046 0x19f449b86f31036 0xa341058667047e)))) (q (q (q (w 0x2442d5824f0cb2 0x2aa41ed83268417 0x82c01180010b2e 0x25dc23d420b8122) (w 0x118415c80e1047f 0x24432c820b051a 0x158c2d581cf0046 0x60f3820b0002)) (q (w 0x1bbc011c1fb02e1 0x24600082b90256 0x3863e9850f0fe1 0x2bea0e7cb450f59) (w 0x82e00082b90772 0x14f4127c4ed0599 0xc9e3bb86d9097a 0xc9c37982b50af5))) (q (q (w 0x7ec34d83030416 0xc9c3ea42b58122 0xae415a82a30de6 0x24604883030db2) (w 0xa8e00082b90255 0x1b645e981251295 0x4333867d0606 0x100c2ec4125851a)) (q (w 0x1f5c011808d160e 0xc9e0fd8c36856b 0x1b2415c83b908e1 0x39ba19dc0010cce) (w 0x111c18c82d90932 0x26407380271bfa 0x7ec011869b02de 0x1b2419d86350032)))))) (q (q (q (q (q (w 0xa8c146801f0cce 0x404887490eba 0xcec15a82188677 0x2c230828d0546) (w 0x1d243ae82b90122 0xa341f240918002 0xad649b88f28433 0x118219dc0910002)) (q (w 0xcec0c781c70a16 0x7c10c882311d6 0x19f43ae8091051a 0x199c3a486b90d92) (w 0x18fc3d340918002 0x5ec1fb81028677 0x36842e8417b811a 0x9c410283cf011a))) (q (q (w 0xa342bd88b704b6 0xf3c049871a86bb 0x22dc12d82050d9e 0x153c1ae80eb0af6) (w 0xd7614680010122 0x9c430c8e5b0f25 0x24c01343a79616 0x81436783cf074e)) (q (w 0x1a6c2bd88b704b6 0x49416b82e103f6 0xa341ae8afb0872 0x9e04880010a9e) (w 0x2e3c0dd83270589 0x1b2414682010046 0x244000854f0cce 0xe8a013c0270016)))) (q (q (q (w 0x8cc47940918322 0x1d243ae828d003e 0x4013828d07ca 0x8041f280c68403) (w 0x8ce14680270002 0xb84193c9770fa5 0x1b6415c831b0772 0x86411980010606)) (q (w 0x19f41008487004e 0x9e01386670d92 0x1b9a100c43f0c4d 0x2340d1c0e70346) (w 0x622119c63f0d36 0x5c20c4c0eb0b9a 0xd760bd81730346 0x199c36482b90772))) (q (q (w 0xd721d1c0010416 0xbfc47d435d8002 0x24345b842ff80d2 0x31c23082ff11a2) (w 0xe8c181874d0416 0x1a41d142ff8002 0xe9e1058001018e 0x12c0a0838509c9)) (q (w 0x2f341458dc303de 0x190c12e82611812 0x307466d88b70df2 0xe9c46f88fb19ee) (w 0x1c3410684610016 0xee433e87691086 0xbfc2b180910572 0x1ae410580c70606))))) (q (q (q (q (w 0x5061d180010cce 0x504034c06911a1 0x410580c70746 0x72c1ac856c8283) (w 0x13bc2be85e511d6 0x55c26484fd0d5a 0x19f422389e304d6 0x15ec3a487330cce)) (q (w 0xb7c16c877707f2 0x72e18186d9063a 0x1cb447582bb0385 0x2b5426485c30bca) (w 0x19f422381cb02ae 0x15ec3a487330cce 0xc7416c877707f2 0x342a0abc3030db2))) (q (q (w 0x121419041c3834e 0x2fc0e5c42f0916 0xfd40e1801b06b6 0x23cc3ea82a31142) (w 0xb7c0ab882711da 0x1bcc18e83f905b2 0xae418186d90eee 0x50431a8001004e)) (q (w 0x18d4223846282af 0xc0c3bb83f90af6 0xdbc2d7845a83df 0xa440d987f3163e) (w 0x1ddc07589af077e 0x1c5c333867d0606 0x23cc2bd825b1086 0x2bec16c81ef0faa)))) (q (q (q (w 0x1bcc013814102ae 0x14ac23441578002 0x3ac0e1801b0396 0x1f540ab88a107ea) (w 0xfe40f7882711e6 0x1c7c3bb82d905be 0xae418186f315f6 0x50431a8001004e)) (q (w 0x18d4000802704f6 0x6ce49b81578282 0xaec09a8c890491 0x22dc6048afb0d72) (w 0x6cc4798a530cce 0x3320abc00102ae 0x6243bc41b38a5e 0x31c0c382cb0366))) (q (q (w 0x9c4073833a8387 0xb64143831b100a 0x232446885150562 0xc0c36c81c3102a) (w 0x71416141c3818e 0x1f9c27780e7038b 0x3ac0b5871b008a 0x9741308779026a)) (q (w 0x30241fc8319155a 0x61c1658c1d0366 0xc0c3bb80c7041a 0x70c333867d0d92) (w 0x401381410c6a 0x31c0e1806902ae 0x40a0863502ae 0x68c3524069804e))))))) (q (q (q (q (q (q (w 0x50604f800102e6 0x1f4c3ea87b90991 0xc0c3bb86f307f2 0x18d4000806912ee) (w 0x1fc20abc0270416 0x8420d1c7af02fa 0x4d4394859d008a 0x18fc34d86ab01f2)) (q (w 0x9ac629806f0cda 0x111c46d831b1712 0xc0c3bb87690db2 0x199c364823281f3) (w 0x62c0d241b38002 0x2e24037826b04e2 0x1b640aa83f90636 0x45608a87770ed2))) (q (q (w 0x1e541fe8503012d 0xfe422182710f42 0x334585806f1442 0x3e40d98141022a) (w 0xee403485290252 0x1b6426a84470572 0xc0c3bb87690e9a 0x40ab86670d92)) (q (w 0xdfc276841080df 0x1bc1fc8e310a72 0x1354223800b00d2 0x40ab83030eee) (w 0x1ec40c4851c80df 0x1bc0d980978646 0x55c00082b90772 0x3843e6849880df)))) (q (q (q (w 0xc6416c82e112ee 0x18d403484330366 0x111c18186d900de 0xc6a07cc1570002) (w 0x18644e4411598a6 0x13b40668663022a 0x1ddc36c84bd0a6e 0x3342198266819b)) (q (w 0xc0c037806901f2 0x6e2066c00102ae 0xf3c334829d04e6 0x100c1588ab70c2e) (w 0x1814442886b0b96 0x24009887b0436 0x1bc31a8447019a 0x1f52066c001004e))) (q (q (w 0x25c0d982e112ee 0x1bc0ab8069019a 0x1f540bc87f280df 0xc0c36c8e22819b) (w 0x71208ac06f01f3 0x12c01d80f381e6 0x9845d686a10a8a 0x22dc1218c0904ba)) (q (w 0x294c47d8c1d19b6 0xee408a88df11e6 0x19f436480270572 0x118433386b90122) (w 0x9e037800102ae 0x10cc4bb8c1d01c1 0x221201dc3030db2 0xb6401d887b0932))))) (q (q (q (q (w 0x2440348265022a 0x1bc00086670d72 0x230a01dc0270c6a 0x5e463387d5095e) (w 0x222447984330fe6 0x199c33e80270076 0x4034815700de 0x17d401581ea804f)) (q (w 0x2fec36f82248057 0xaa01dc09f06de 0x1ec33a402b811e 0x1be12a88c680d3) (w 0x2eb414582bb00d1 0x199c35c857b07ca 0x385455c406985b2 0x30e061814280f7))) (q (q (w 0x6a078c0f1099d 0x1f4c4fa847509ce 0x71c10c82c51046 0x19f436486b90572) (w 0x1d74146801f0cce 0x45617082d70e92 0x96c1028d3f03c9 0xae4146857b116e)) (q (w 0x63a0a0c125004e 0x50410c88eb022a 0x4560008667024a 0x454063821908fa) (w 0xb8c35841578002 0x39c4a58dfd072a 0x199c36481fb02de 0x10cc0d141898002)))) (q (q (q (w 0x10cc25f418b910a 0x24c0ab82a3096a 0x6960c481410046 0x6dc56d817d0185) (w 0x4c5bb8881156e 0x824336868d034a 0xb6416f8c370316 0x170c0ca8191026a)) (q (w 0x2340c488b71296 0x7c01180990126 0x55c0a08461051a 0x210c38686670cfa) (w 0x8e00087490eba 0x63c0e380f113e9 0x3bc10c882311d6 0x454230828d003e))) (q (q (w 0x1b2433e875d0046 0x433387490d72 0x30e02685da8047 0x3be0f0812103c9) (w 0xf4c330843d06f9 0xef41a185f30b92 0x80420e806e81e3 0x1ed4134869d0ec2)) (q (w 0xb6416f86d10816 0x224441788d51836 0xfe45e9857b063a 0x1b64011802700df) (w 0x9c07783030eee 0x45615c857b04b6 0x12bc3fb85af118d 0x8dc44887d9086a)))))) (q (q (q (q (q (w 0x3bc0a0c0010572 0x2f4c379857b04b6 0x1b6401382b9022a 0x199c33e83030eee) (w 0x952077c8430e2e 0x2ec00d41158046 0x29141d688c70146 0x2f4c26c88d5105e)) (q (w 0x1b6415c811507f2 0x199c33e83030eee 0x1f4a05dc0ef0002 0x1f2a0abc88501e2) (w 0x2e6c28f80f1064a 0x19d434680710092 0x64c14582bb175a 0x1ae40ab8c0907ca))) (q (q (w 0x1bcc3bb83f90cce 0xb6416b857b04b6 0x12618186d9063a 0x3c646783251181) (w 0x1a444b83251129 0x12407883e50326 0x2ec1fc831d022a 0x1ddc36c8023004e)) (q (w 0x12607780010606 0x1b645e986f30281 0x199c33e83030eee 0x12405dc8430e2e) (w 0x15c4292854c822b 0x64c0348b770866 0x9541938c0907ca 0xfe4379831d1886)))) (q (q (q (w 0x8c0778049022a 0x19f418187770db2 0x442187170cce 0x291c36881588093) (w 0x3be1ae82e314c2 0x45623081c702d9 0xcc18782050749 0x5c40b981350dce)) (q (w 0x199c33e82b902f6 0x50a019c0490002 0xac0258b5d0856 0x23343d685450302) (w 0x2eb408a86a10d1a 0xc6413181930516 0x22dc66d8c0904b6 0xcc10683f9183a))) (q (q (w 0x1ddc0118027018e 0x4333867d0606 0x2982019c0490016 0x96c18d82e308ae) (w 0xc0c36c82bf14be 0xcf419f83b08283 0x12401980010282 0x10cc11f4141804e)) (q (w 0x50412a80490572 0xe920a0c0330046 0x22144408873084e 0x504004821b16ee) (w 0x8c00082b904aa 0x23da011c04908c2 0x5b20a0c8db0486 0x5044a3831907f2))))) (q (q (q (q (w 0x30720a0c461038e 0x1ddc0a088eb0706 0x9c33386b90606 0x8c01980490002) (w 0x10cc4bb80e08283 0x45618c811481c3 0x302460e83f91c9a 0x1b6421984b501c2)) (q (w 0x50400083030eee 0xce02480330046 0x221444081151839 0x124011803310f6) (w 0xd442f540238002 0x1ddc36c806e8067 0x2ec09280270606 0xfbc1cc8b5c8093))) (q (q (w 0x94c350808f0a8a 0x336c26c8069175a 0x239c417857b063a 0x158c10681250986) (w 0x8dc333867d0046 0xae400083030db2 0x3bc01340498092 0x124364821d00d3)) (q (w 0x2ada037c0270cce 0x2410d803f0152 0x1b64171831b00de 0x1be01380490606) (w 0xb040c184350fb1 0x1bc44882bf0f6a 0x9c33386c900d2 0x3cc27740698092)))) (q (q (q (w 0x1cb4025c5450096 0x30241fc81930ce6 0x22dc66d825d04c2 0xb8c1068113183a) (w 0xc0c3bb80230ac6 0x1184333867d0d92 0x12400080c700d2 0x3024350804a80df)) (q (w 0x2eb418c825d04c2 0x28f460e8cdb0432 0x31c03788e7105e 0x19f436480230ac6) (w 0x12423080010cce 0x8f400b804980d2 0x9c011806905c6 0x15dc60e40178572))) (q (q (w 0x12400b889111ee 0x5e013800100d2 0x9a024ce5f1a99 0x12e00b802300f6) (w 0x5c01182fb004d 0x17340cc841480d3 0x1a42d1810317be 0x1a600b80270046)) (q (w 0x12c16b86091b51 0x9c03481f30a9e 0x400b82b90046 0x20fc54a80488097) (w 0x7cc29f804b018e 0x401382b900d2 0x14e2024c0170046 0x400b80490752))))))))) (q (q (q (q (q (q (q (q (w 0x1f4a000c0270046 0x336200bc7af0306 0x278a011c19d032e 0x218c42c885709e6) (w 0x27c0b940278002 0x9c025c6c50093 0xcc2b440698cb2 0x219c42f8c2b0b0a)) (q (w 0x1d24399800110c6 0x253c2b4403380d2 0x2344466880b121a 0x27c019809d00c6) (w 0xce03487490e66 0x954013406f83ce 0xbcc6aa839e80f7 0xefc02487cb021e))) (q (q (w 0x12412a82748093 0x235448683030eee 0x1ec04e806311a2 0x215a019c03300de) (w 0x15c32c801b1c66 0x442c88670116 0x124362810c8093 0x215a037c033013e)) (q (w 0xd3c0de84650076 0x2164433801b139e 0x7fc0d7885b10c6 0xf74000806f0a9e) (w 0x612037c0330ac6 0x2164433834b04aa 0x1ee000803300de 0x18dc04ec90b0af1)))) (q (q (q (w 0x79c04f807b03b6 0x9a019c03300de 0x1b140b940278cb2 0x1ee034812a80df) (w 0x17ba054cc530af5 0x27c1b78629040e 0x28b430980bb8c0a 0x892034c06900f6)) (q (w 0x27c2c9895b1286 0x250c33d40e1945a 0x2ec0f380e10c8e 0x1a403d80e1945a) (w 0x113c17b838080d3 0x18431b8257042e 0x1efa03dc1db140a 0x3be3ef811b077e))) (q (q (w 0x1964079c32510ad 0xf0407781bc8227 0x216c3fe856307ba 0x2ecc27e821481df) (w 0xec3df89e30af6 0xc0c36c80ef10ae 0x218c42c81130a9e 0x7400087fd10b6)) (q (w 0x3be03480330dae 0x76c31b807b0139 0x1a404f80ef145a 0x81422a40338066) (w 0x1e0c12d826b135e 0x172c2798aaf17ca 0x79c430825510ae 0x442d886310b2))))) (q (q (q (q (w 0x27412c407b8066 0x2760ed81e7013e 0xce034803300f6 0xcc05a817b00dd) (w 0x12b2019c4dd0002 0x19640f38857027a 0xcc00080df0fbe 0x187a019c4dd0096)) (q (w 0x1ddc53489910a42 0x38cc36a87210036 0x13cc000808b10ce 0x1ac359814a80d3) (w 0x27c01984f300d2 0xe92034c0010116 0x37c1f7802d0b8a 0x215c0d6806910b2))) (q (q (w 0x404f865903ce 0x6c40f3402d8066 0x1a601680010066 0x79c045853b0091) (w 0xb6000802d00d2 0x63423740498256 0x17ac30f835101ce 0x1f7c1df82a50f7e)) (q (w 0x1a642b84171326 0x1a401d84650ff5 0x15c00e8859139e 0x6c436f88670116) (w 0x153c02480010066 0x137c309403b805a 0x27c01d83ef0a6a 0xb6000802d0116)))) (q (q (q (w 0x219c42c834b178d 0xe64136403b8002 0x15e06f83ef0fbe 0x15c42c83010075) (w 0xb404f825510ae 0xb601980010092 0x10a41da862f0459 0xed44f0822c8077)) (q (w 0x114411640498852 0x35b4527864d0ca2 0xbdc01d83ef0b7e 0x92c5168b9b0882) (w 0x22e412887ea8077 0x12c016405791aa 0x27c019807500d3 0x2ec01d861280d7))) (q (q (w 0x27c0358a2d00c2 0xb4070802d0066 0x169404f85788067 0x1a42a78a7118de) (w 0x274016803303b6 0x1372016c02d0066 0x401680b50096 0xce49b8862805b)) (q (w 0xee0168001016a 0x256c1dd80d103e9 0x24dc38d404b821e 0x138c6e5802d00d3) (w 0x1ae01d8c310076 0xb4035808f0d99 0x204c6f6872480d7 0x39c0858105131a)))))) (q (q (q (q (q (w 0x5cc33b85f080df 0x1c34230865900de 0x138c01d802d1086 0xc1201dc1e700d6) (w 0x1be0168001016a 0x1f5203dcd511d05 0xdbc49b88c31bda 0x39c08280ff00f6)) (q (w 0x74421870d02e6 0x2cc016806f0096 0x256415a407b805a 0x1ec038808f155a) (w 0xb433386b90076 0x2760dd87b280f7 0x1ee03d8a2d00dd 0xeec09a8285142d))) (q (q (w 0x23c07d409f82ea 0x24dc15b40b380e2 0x1ec01d80bb8002 0x11745cc407b805a) (w 0x210408280170e52 0x28fc39440e182e6 0x38404780950346 0x205c72b87ea81c3)) (q (w 0xacc07040ef8206 0xec037807b005a 0x199c35c80e10166 0xb401d806f00f6) (w 0x2b1a01dc06f145a 0x29e41cc85b70b92 0x1ee000820e80df 0x13d409e82270a65)))) (q (q (q (w 0x1c8c349883b063a 0x3ee18186d91086 0x1f7c03d8a69178d 0x215c42d87fd01f6) (w 0x216203dc0011502 0xec03d811587aa 0x136203dc00110a2 0xc0c36c8c09080a)) (q (w 0x40400d411b805a 0x2c741a887bf08da 0xc0c4338a6907e2 0x6e07388430e1a) (w 0x46c00d813910b1 0x401d807b10c2 0x6c04784d88037 0x6e01683030db2))) (q (q (w 0x28c2bd825b0055 0x28e621879a80f7 0x14a403d89cf0ac9 0x21440518945022a) (w 0x218203dc3030db2 0xdac03d8e0b00de 0x441f801b152a 0x1fda00dc03b005a)) (q (w 0x231c628806f81f6 0x3d401c88e7105e 0xbc412e83cc8073 0xc7c5c280651256) (w 0x23542d585e1063a 0xb40f3807b902a 0xe418187770db2 0x4e400d803b1502))))) (q (q (q (q (w 0x6c32c80388147 0x98c08281e88203 0x1eea08ac7a7102e 0x47c51f801d17fa) (w 0x2ddc057811b886a 0x254080811507ba 0xc0c0518071011e 0xb400d803b0cce)) (q (w 0x1b64051808f0cba 0x2562051c02d0606 0x3704038808f1562 0x13341b789ef0e4a) (w 0x1ae407a803911ee 0x173c22a41018cce 0xfbc1cc85b7127e 0x233c46688c9041a))) (q (q (w 0x45641f8a950cce 0x1d605180750075 0x1e5208fcbc908cd 0x1b6417982e507c2) (w 0x98c12241258606 0x267a095ca3d0f6a 0x12bc29d8de90956 0x4ac08d81250d12)) (q (w 0x23c04a811f16ee 0x1ae4080807500e2 0xec1ee83030cce 0x28b401680a30036) (w 0x28fc3fb401b8036 0x1d607a81810e4a 0x28b440b81051095 0x288474287248147)))) (q (q (q (w 0xddc12d80af147e 0x2ddc29d8a5f1746 0x138c51680750146 0x2d4005803b07ba) (w 0xfaa057c0010036 0x14ec29c8a3b0726 0x28b415580750146 0x6c00580b5015e)) (q (w 0x28a200dc0010076 0xdc449d83110732 0x138c38d403b841a 0xd2c32c80dc80eb) (w 0x216400088670036 0x2b6428340af8002 0x196400d810f1692 0x46e51f83068203))) (q (q (w 0xb5c3f48d191c55 0x7419b87fb1c66 0x6c1a586590202 0x4c2884125815e) (w 0x6c3188125001e 0x2bc080801d0cb2 0x210451f89a4824b 0x50445587ca8283)) (q (w 0x18c409280570c36 0x196400d8101003a 0x33b2092c3dd015e 0x1c5c1ab414398a2) (w 0x50c3de82350297 0x105c19c855701fe 0x231c41788d502be 0x1964080801d024a))))))) (q (q (q (q (q (q (w 0x16ac2b183dd0c62 0x2be0f3801b015e 0xd2c49b834110c5 0xb400088670036) (w 0xd2c12a80dc8203 0x6c080800110ce 0x2c5a06ec00110b2 0x370435c8071011e)) (q (w 0x36c33381bb1aba 0x18c401683610b52 0xdbc00d854f03f2 0x2bc1a583410203) (w 0x4aa092c0dd0036 0x199c038808f0d72 0x4944f787251b82 0x2bc01684cd06de))) (q (q (w 0x49606e801b0c62 0x49609280af0c25 0x3704621808f0f4d 0x50e1b789bf102e) (w 0xbcc55c84bb073d 0x1fac0a085570f96 0x23440a188b9165e 0x199c10686e3126e)) (q (w 0xf7409288d5119e 0x18c40578563005a 0x954092c0dd0036 0x50e0fb807e8283) (w 0x2b141f880e7145d 0xec00e811b012a 0x2a5450a8a2b1492 0x20fc03f870d0d72)))) (q (q (q (w 0xd2c0a188430cce 0x37400d80af005a 0xaf4467403b8282 0xd2203fc0011192) (w 0x1fc01d88e7147a 0x494057802d0002 0x24dc1ea88628077 0xec016800110a2)) (q (w 0x1f5404a884080ff 0x26ea057c0eb0e36 0x195c05782f3092a 0xd84120801d126e) (w 0x6c318803b005a 0x24e43cb40dd80fe 0x113a08dc61b02b6 0x38ac52f806705f2))) (q (q (w 0x138c1ee8b771662 0x1f2412887b680cf 0x49424a8340824b 0x741838067147e) (w 0x19645bb824109c6 0xec1ee863101ba 0x3760f3801b00fe 0x1fe424a8937015d)) (q (w 0xb7403883f106a2 0x6ec38686b90a92 0x16a44218667003a 0x18c4016810100b6) (w 0x6c06e854f03f2 0x3dc1f3405b80fe 0x16c00d83dd16ee 0x16e06e86130076))))) (q (q (q (q (w 0x37403fc0bb0059 0x2ddc1ea405b80b6 0x16e01d83dd00b6 0x1fdc11a814b0811) (w 0x138c3928105147e 0x79c32c8631118e 0x224401d8241003a 0x402d88670036)) (q (w 0xdbc3b98cd08177 0x96c46382d70bea 0x1fdc2bd8b2f063a 0x1b6444883690946) (w 0x1c409540dd8606 0x23ec06e83f103d6 0x28f433389370d72 0x402d88670176))) (q (q (w 0xee01d801b005a 0x36a02dc841184d 0x2ee5168a3f1a32 0x36e5ef8a39184d) (w 0x28fc68c8b77060d 0x37651683dd01b6 0x14c0a982d718e9 0x99467688411442)) (q (w 0xb40bc80af024a 0x79c2788a2d08c2 0x2d41b080bb0cb2 0x3de00d80010076) (w 0x231c11a8ddf14f9 0x11841b080bb01ee 0x405a865903ce 0x16ea05dc01b0076)))) (q (q (q (w 0xc1c7158067159e 0x4e452f84e3011e 0xb41ee80bb16ee 0x405a80dd145a) (w 0xaca033c01b0076 0x199c35c80e10166 0x19c01680bb945a 0x38601d8001016a)) (q (w 0xc1c3b986131021 0x2541a68473086e 0x4e46408539176a 0x19c0708b770a76) (w 0xec05a8a2d01ba 0x6e1ee80010036 0x205a01dc36f0451 0x2b343c74067950a))) (q (q (w 0x37610686f10af6 0x96c2a589270eb5 0xe42070c5971682 0x3ac03a40f79176) (w 0x9c516802d126e 0xb400084a6804f 0xce000803280eb 0xb5c0388c751b81)) (q (w 0xb2080caf503d2 0x24dc01641398066 0x1fcc72b8aac8283 0x294c59781438af6) (w 0x19c1b781411186 0xb40138139145a 0x4140808666804f 0x3ac09c802d04ca)))))) (q (q (q (q (q (w 0xac3cd4027804e 0xae2bd825b04c6 0x19e00081130035 0x3ca080c36f01e5) (w 0x295a079c08b020e 0x13cc0f6825d05d2 0x120c42b814d12fa 0x271407980ab04aa)) (q (w 0x2ae42d8a730202 0x382c05580e10055 0xb4000885900ce 0x34d2015c01b004e) (w 0x175c25b85f30d22 0x7d404780490756 0x124408786530096 0x79c516802d08b2))) (q (q (w 0x9fc0f140498036 0x98c16b87a51b1a 0xc942bd8afb1026 0x19640f384e3145a) (w 0xb400d80270056 0x19e27188128097 0x36d40ee823914cd 0x165c1808067020a)) (q (w 0x79c32c8a2d0096 0x12e00d80270056 0x98c06884230f4d 0x205c082857b0776) (w 0x1faa033ca2d09c6 0x11bc42680e7123a 0x1b2c4e0899113a2 0xd4462186d90db6)))) (q (q (q (w 0xedc04283f30f4e 0x105c1ee89a5102e 0x77411c8e0c810b 0x165c04281051b6a) (w 0x7402588b900ce 0xb432c81e70092 0x6c0158a2d004e 0x28b406e87288093)) (q (w 0x124309802d06de 0x1eba025c0270056 0x23c0f482631446 0xeec6e0828500e2) (w 0x19f40258105029e 0x184c516802d0cce 0xa02025c0490056 0x37040478b410472))) (q (q (w 0x33645cb8d5d032e 0x184c1b7804b1552 0xac516802d0a9e 0xae024801b004e) (w 0x3c419280f70af5 0x12401680010cce 0xae00d802b04aa 0x47a011caa90045)) (q (w 0x408a8071011e 0x384024802d0056 0x12401588cf041a 0x9e00d802d004e) (w 0x6d2015c06b00e9 0x3c1b784330a4a 0x2cc04f810500d2 0xc0c33386d90d72))))) (q (q (q (q (w 0x9c035802d056a 0xae00d802b145a 0xae015807f03ce 0x15da024c00101ad) (w 0x9c2bd83dd16ee 0x45a015c02b0097 0x13ec04a83b7129a 0x230c3f9871b027a)) (q (w 0xb449b80eb015e 0x7409c8659145a 0x6c013802b0ac2 0x10cc49b88888057) (w 0x6c013802d0056 0x184c49b803a804f 0xb409c8a2d004e 0x9c0f3807e804f))) (q (q (w 0x22a421140278096 0x34641b380a3169e 0x28b406d8155147e 0x14944bb82668057) (w 0xf7432c8b770866 0x405a80bb0056 0xb6016801b004e 0x14e425c83a9062d)) (q (w 0x26c5bb84b50a76 0x2d4516802b005a 0xf7400d80270016 0x42c31c401b8002) (w 0x26da013c00503b2 0x2bfa015c01b0002 0x278c0468bd714aa 0xb600d83ff1a16)))) (q (q (q (w 0x43c28d84ff0a4d 0x12e07f863e8077 0x18e40ed803b0ed9 0xee00d8111021e) (w 0x18840498217079d 0x15ec18e825b05ae 0x2cd2033c0eb1112 0x1a607380ff16ea)) (q (w 0x23cc48981bb0c72 0x29bc18186d900ce 0x7400d88a111da 0xac01680eb0076) (w 0x1c6c2f1854e80d7 0x1ac0ed86310bf2 0xac01680eb0076 0x146c1e3406b8036))) (q (q (w 0x442c801b119a 0xb5c046807680eb 0x1ccc03a8655021a 0xec12688d50e92) (w 0x1d60008859021e 0x355c3e582f30c89 0x100c48687a70096 0x216424e807791aa)) (q (w 0x1b6444b88770002 0x1d400e83030ed2 0x1fe035801b11a2 0xb5c3d3868f0c41) (w 0x15ec18e825b04e2 0x15ea042c24d10ee 0xd6c40585690bd2 0x1ccc00d8897119a)))))))) (q (q (q (q (q (q (w 0x153c2fc408f8e92 0x1b6403f8085011e 0x234403a801d0606 0x6c000806b10b2) (w 0x2f2a03ac93700d7 0x17c40b9407f8036 0x1d4075806b011f 0x7a204ac02b021e)) (q (w 0x43c0388d0f155a 0x132c07d87f28137 0x26c4ad84ff028e 0xac04a86310e36) (w 0x199c07588df104e 0x25600d806b00ea 0x1ec40348d9903e9 0x228407588ed19e6))) (q (q (w 0x1ec204dc01b003a 0x196452985891ab6 0x6c33386b91142 0x25404d86310e36) (w 0x1d4075802b00d6 0x230c07d8142813f 0x26c318871b013e 0x209c46f80eb012a)) (q (w 0xc4c035802b00ea 0x24c0cd402b80d6 0x1ae08686a90132 0xb41ff801b0399) (w 0x342c02583e8805b 0xb4431801b11f6 0xac0f340758002 0x4d40a58b10812b)))) (q (q (q (w 0x2342c5895b0fe6 0x95446183a11a16 0xe1a04dc8a1021e 0xc741fa82fd0716) (w 0x1cd43718b75090a 0x1a43c68667017e 0x23b404d801d14de 0x443188a111be)) (q (w 0x23cc00d80750056 0x1afa034c02d012a 0x18dc10982e70c22 0x43c38d8cef0126) (w 0x1a40ed806b0216 0x222400d8075012a 0x4016886301d6 0x1d600d8d0a80d3))) (q (q (w 0x1c6a04ac15116a5 0x218c07580951b32 0x26e03a8001005a 0xdec3f98d991525) (w 0x79c4798a530742 0xac03a809b1186 0x218c00d88a101d6 0x26e0348001005a)) (q (w 0xdea04fc02b04a9 0x1fcc04f88c30742 0x23cc5298d0b1cae 0x26c085871b03ce) (w 0x218c07588a100d2 0xac00d8001005a 0x1fac17287ca805b 0x1e9c00e858b034e))))) (q (q (q (q (w 0x1b8c3b4840300ee 0x216446a86670606 0x1a600d88970002 0x13243718085119d) (w 0x18d440a88c90cce 0x442c802b00d2 0xc4a03bc02d11a2 0x1de03b8085805a)) (q (w 0x145418f873d0b69 0x14fc31b825b040a 0x33bc0498055119e 0x42c08788170106) (w 0x21dc26981db00d6 0x401688590036 0xae04280770056 0x146c01d402d8092))) (q (q (w 0x1d5c41040778036 0x1e3439a8ba10f0a 0x2145a287b4810b 0x6c32c81cf0152) (w 0x2160168077003a 0x1bc40ae8d511669 0x39c085810502a2 0x21431f869b0096)) (q (w 0xb400d8077003a 0x2fac1388794810b 0xb5c67681bf1572 0x1db410f80d3147e) (w 0x4440878cad0c7e 0x199c371802d0056 0x5204dc01b010a 0x6ec19485e3016e)))) (q (q (q (w 0x2b6c0768a070042 0x9c43d087a506b6 0x1c5c38685b30af6 0x1cd42c289051086) (w 0x2d143d040158f1a 0x2e8473640218036 0x1cd400d80150042 0x18fc00d8d9b0f1a)) (q (w 0x1c6200ac63f039e 0x263a04fc8950796 0x27c1ad841f1caa 0x5407380ff0966) (w 0x1d7404d801d0b1a 0x21442187490e1a 0x1c6a00ac02d0036 0x3ac02a82570132))) (q (q (w 0x216075863880ab 0x39c07f8e531669 0x23cc48981bb010a 0x1dc00e8a6f0cb2) (w 0x23b400d88a1005a 0x5ca04cc01511f6 0x2140ec81970126 0xec00e8adb01ce)) (q (w 0x210c38680991186 0x222407588a111da 0x5600d802d002a 0x2e1c36c8777049d) (w 0xac00a84a90606 0xc7461583e2805b 0x22c429835b0cb2 0x1e3439a801b0002)))))) (q (q (w 0xeba04cc6670dc6 0xd6c4988b0b0bfe 0x4d40a8815d0e52 0x1a6c073810b020a) (w 0xe3204dc01b0c7e 0x15a43d485870bca 0x1504137826b04e2 0xcac1ad80a90af6)) (q (w 0x26432c809b0042 0x1e343a08735003a 0x5401683030eee 0x4140a886f0805b) (w 0x73c31f869b0216 0xb6000802d10be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,55),(3,69823362217048873356296358),(5,1761313),(6,98967590600843),(8,98967590600851),(10,9150666050922061611040),(11,1053925885352951841),(12,14697979950),(13,207),(14,1753174),(15,203417369485362),(16,79172421140512),(17,9187564043220945027206),(19,100614374580270),(20,126455045496879),(21,16107962400),(22,72544035665503204772528160),(25,131953609531424),(26,792727004046802990),(28,74961887300266248299618336),(29,968374534997434414),(31,132502560841774),(33,7379382256351304581254),(35,13355929156955451023407),(36,15100985459),(37,100615582785582),(38,132503030833198),(39,995415378846400626),(42,1080960678733152302),(43,74961665939322519102947415),(45,1008906932315078689),(46,70730683757549201344544814),(47,61057284817148273964965934),(48,1121496923871535150),(49,9150666050926625734753),(50,208915330392172),(51,96722921064772239823847456),(52,9150621011627119214638),(53,8523269560996904189998),(54,132503030603822),(55,614065412020182577873229725728),(57,30511612167709800151641673470340260763679257591842),(58,16107962512),(59,8486488680434569732142),(61,63144820784947778434625480429851238432),(62,113652235457531251960594505),(63,128648095326251),(65,71032915262005098922950770),(66,8855261405381925953648),(68,1040428280677720110),(69,119309226369078),(70,9731956782),(71,8486326515111373463599),(72,166042362306595),(73,9597706286),(74,120406590759051),(75,1080943082922688545),(78,100614374580263),(79,56829527426905171310089983228375580694),(80,7600707155339020124207),(84,1053921485226065952),(90,12214255649),(92,8892371075654891192352),(97,9187564032778806075438),(99,128657893703713),(102,1080949682677350433),(103,1099004767009914994),(106,75264524642109967228846224),(108,871584748658485019619367772192),(111,123707273224246),(113,517967839459205205),(114,1085464275340427320),(116,15975709130772443422762),(117,16107331696),(118,4243215057748501389391),(119,67705454366216860805111836),(120,9187532514180094312480),(122,1035928528602734689),(124,7583760431),(125,3689785713935826288669),(129,123155504037921),(131,120411020517523),(132,8486470661088258187311),(136,968374534259236910),(141,55313890815590180546347095),(143,8634085111983881183246),(144,16174678187),(145,8043748798918967836787),(146,65892213237761958933618712),(147,107212853936161),(148,10268762158),(149,91283050019886548323262478),(151,247611886060695529794364915727),(152,569520125960471728564357226575),(153,569518312129322200471960215606),(159,981870490338148385),(162,1269810),(173,522480784801194034),(174,927821796849270862),(176,104581233990652157318070354),(177,8120434713),(178,1008926173768187931),(179,14698127495),(180,70730425570698807533633583),(181,84672664182919),(187,1824012830304206920),(191,15100485747),(203,873790146729820294),(205,873796743799586950),(207,8892339556507632123937),(208,282282671486129416313340551202),(209,1053928084376207393),(212,873793445264703622),(213,873797843311214726),(216,616566985867966638719077040160),(224,255045873156951779398740230154),(228,846820508149536170096974290966),(232,411078048925822023393198867443441444667426),(233,100616656707630),(234,616563963332200838486138626094),(237,127005875298350),(241,69520023853918001791131695),(243,1925234),(244,130872972157180921396854798),(248,684626311486234648),(250,69519986811792372689428527),(254,11878727712),(257,12349530259),(267,129204093018158),(269,1597611),(273,65894057930196371574030368),(277,15839617219),(278,116561924391106),(279,1040432131384459310),(280,463918595677175822),(285,166029410197518),(294,9187487455639067426862),(298,1794162),(303,67707003892721253980946465),(307,85772108693537),(310,1085417542941671453),(315,810745249437671470),(316,132503030800430),(318,8264798946442770391065),(329,1121514516997644435),(330,66528171925611),(331,100617327632498),(332,279804675123381625397363220514),(333,1515552),(335,1121523313090437166),(336,702645112874147868),(338,819741454247182390),(339,75264487744113822135902359),(340,1058441029919817774),(343,6641602578040793202721),(351,1085491218274721838),(352,1116978479159509025),(357,123155503128600),(358,14020966784803711713312),(365,100615380738074),(370,175929980854297),(373,58488060295680909584238072413102014489),(381,136905372786720),(385,413),(387,9150458859502760444038),(388,596756620472089749295416590369),(394,1548444),(401,1080947483117223969),(402,136895707963424),(405,1612415116274950179),(406,4543769829667875175378066738896928),(416,1085434038368010272),(418,100617260679225),(419,2028456387322359838346022978994186),(420,4206308038458483228704),(425,299613227610234533879222730786),(431,75264524655616365983866994),(433,5756041752418271895585),(434,1824012831176761416),(435,8264798949741574537249),(438,1040455772025577518),(441,7600761199081552543776),(442,1121520016837673154),(444,8523269561548874670223),(452,8264825971336050040848),(455,1121528812863414441),(459,544961395582771217),(463,66527433523256),(473,9187564043225978830963),(477,8486326530504804843567),(481,2028471242300452216018334853971974),(482,41210733363348076436328412483154763873),(484,199018786078765),(487,96768432914478),(488,11142482000992471924750),(490,132506252230688),(492,113262785069169),(495,1058472919313989746),(498,7181058095),(500,1080947481573720096),(502,871584749101432061770966245408),(508,3113061),(515,873792346491412614),(518,810744701494034478),(528,63229099679791),(530,42920445679049182672060442),(531,5276250746872016855119),(536,995413729243398294),(537,136904298741917),(538,123708078530713),(546,1013429777355882610),(549,15385638519647163875406),(550,7859263338288086687922),(553,8633900484195738026030),(558,13624287371),(559,8080642278821190549639),(560,704545),(562,136351656902713),(565,1540279456911474710),(566,1540279456911376406),(569,8892375600152152965314),(571,1085466478256726062),(587,91282533465963706724917262),(589,1121528813870022824),(590,11806956645352945360928),(592,702628070041722971),(599,123709756555417),(601,846825948315481241548315213846),(602,136904298946754),(610,1121528814138876131),(612,36271980955053269495070752),(621,1558295504352788506),(632,1117024659453141020),(639,986406528176316550),(640,1121497468794830877),(651,8486470661086043594886),(662,940939013525921902316537864283),(664,8523220003258792730739),(678,981897978934050843),(679,15705333875),(680,1116992772810612768),(687,7261719197535645616398669905223783),(696,940939013525822823126883196944),(697,25841274978329),(698,940939013525957965198954225693),(701,393248),(708,1360130521329647633),(710,1666451723256750181),(712,1121496924475826326),(718,344090),(719,9187564043223428407342),(723,74962293200719305290121384),(726,113648177610738079072419930),(728,70730646931578211273465906),(736,70730646652354481600380956),(742,10537230382),(745,1085496714423746606),(746,277331515939561726010775109666),(750,132506856521949),(751,131957301805228),(753,129203757473838),(758,981870490875019297),(759,7157994304219489812526),(760,69519986811792373293408303),(764,69823804974949733793423406),(765,1040432681274646643),(773,1450016),(774,101167351930931),(775,8892204436974610825262),(778,14698340499),(779,80273945772048),(782,101167351881842),(784,7158165463545855164462),(788,7158160942353773314094),(789,9187564044321865908271),(790,8338887703498350567538),(792,127005875036275),(796,824250001341431923),(797,544988887400538144),(799,10067517486),(805,1044962122311065646),(813,7158165463547868659758),(815,13355951674953587875887),(818,8486331036855090610223),(819,432),(821,206716307021912),(823,8486331036855090683951),(824,9150593986733705945184),(826,1360145914492403726),(827,126456119320623),(828,1085468126920122414),(830,3547451),(831,84672462807086),(832,15571148995),(833,1085468126852767790),(834,1053928084913078305),(835,5792975779010389852296),(837,1085458779393343534),(843,8597218666330316947502),(845,10335952942),(847,96767426256942),(849,132502762119214),(852,1040432131183132718),(859,981870487184031777),(860,3547439),(861,282280554095039643588122443794),(870,131951059394592),(872,1085474173093027886),(874,208915330392156),(878,136351656902688),(881,3547457),(882,86321730248750),(883,1053933582672838702),(884,10067435566),(886,14429511726),(888,1035908187906162790),(894,3481935),(898,7158165463546593362034),(902,3514711),(907,3514715),(909,1080944184179867760),(910,702641815480746012),(913,3514721),(914,1116972981198831736),(919,13208332681419566997542),(922,3481959),(928,3481963),(931,7583539217),(932,420),(942,3449203),(946,3154378769),(947,15705358563),(950,569518312461471699435135221875),(965,53332488683552),(966,424),(972,517963990832963606),(977,69521130482871455388450832),(989,684627416971264024),(1023,26391433527334),(1029,8634112177563386011744),(1033,981864992377716826),(1035,1008886590141939808),(1045,91282533132751216207847462),(1052,945838393240854617),(1055,416),(1056,12282175630),(1057,428),(1062,14021083914121373245469),(1066,13355924648408021327919),(1074,9150593986729276547159),(1105,303),(1109,67707741789496453070323737),(1115,409642),(1150,1117015867454496920),(1151,66528171794461),(1161,517972787932479526),(1167,3383599),(1173,8121114716),(1175,15975709130776402853935),(1176,409626),(1179,7583686688),(1180,100615380738099),(1196,1360145914559586318),(1201,14698127510),(1204,175929980878873),(1206,109962371203209),(1210,15101141145),(1211,16711950489),(1222,100615448510488),(1223,846820508149126327687409426454),(1226,3416379),(1227,792718756300308619),(1228,614090803520885369427733446712),(1232,3481903),(1233,252227970566242318),(1236,871556941150943524012352536608),(1237,53332219789341),(1249,1008919578443644982),(1251,12618036865013211848726),(1256,3416445),(1264,972895731307700371),(1272,113263389532298),(1280,8486484121853924925523),(1288,3481969),(1289,819734303528837174),(1290,123159933321309),(1291,58827227914266),(1292,321),(1295,172630506594330),(1296,458800),(1297,172630506618927),(1299,10537255051),(1306,1053955572166901857),(1311,12282208403),(1312,1932094823784333338),(1314,94909827478771120194125871),(1323,777460802746683379178566664232),(1324,1666398390298755122),(1327,132506252230832),(1329,884828),(1335,8855473096552094556231),(1342,517964540790104090),(1347,12765664862997775466522),(1351,1657386792527921199),(1355,14698004619),(1357,16175136817),(1361,13208918158718316372038),(1363,11585609240459639930927),(1364,136905372786883),(1366,131951059410991),(1370,8560329705974331457736),(1371,107212048482320),(1373,1116978477548707933),(1382,16174129201),(1389,103367400792108542871592982),(1390,12282282131),(1391,13872496542762007986201),(1404,16711950551),(1405,458784),(1408,10335953035),(1412,1117016417008984216),(1413,7785554027),(1422,15201202550773226143769),(1431,6107250717),(1433,3221463057),(1434,463919145969901590),(1442,7583563793),(1452,1085494518957400233),(1455,14698094739),(1465,1950141109204549679),(1470,1121530462130856089),(1474,175929981050912),(1490,1843289),(1497,175925417476121),(1498,1843413),(1510,14905419600110645796898),(1514,221199),(1519,123155772473377),(1521,7969682573058819367047),(1527,777458384895021629723392720936),(1528,118209782366265),(1529,3154354193),(1531,119857237680263),(1540,7181033498),(1544,1117024664621424808),(1555,123155772538913),(1557,8634112154473641828406),(1558,282280555164959807612756787240),(1569,175925014822929),(1576,1116979029653635192),(1583,1630361895557636173),(1632,208914994782253),(1654,12282183833),(1664,9150593952648576835612),(1665,9150566928848098377817),(1670,968374534997622918),(1674,1117005966950203489),(1681,118759470399542),(1683,927825095786635288),(1684,121510666248348),(1685,123709689503900),(1686,15100256345),(1690,1062978720112394410),(1691,9150292205975515480184),(1692,13577348635934797389871),(1704,74959009283906837427200087),(1705,7158165463545855164550),(1708,84122774093878),(1709,14698029195),(1710,986394982230483078),(1711,1117015867252736089),(1720,15101288605),(1724,10268844167),(1728,13208386729564038815782),(1733,13208337187767973437478),(1738,8523269561548874596490),(1740,12282110087),(1741,1117005966950203505),(1743,7600716163088030679153),(1754,1121523862846480534),(1764,9150512881256066572303),(1772,124806650757288),(1782,103367622207080622914215958),(1794,136905641173177),(1799,14429913271),(1809,175929444204591),(1813,1040438178900009098),(1816,1117016417008943256),(1830,1035947771532460059),(1834,8486466127797655748697),(1835,10537279627),(1843,1035907086716551247),(1847,1053955572166959210),(1858,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2664098adb02b9 0x264028860b0161 0x42c082810f003a 0x18fc34d808d01ce) (w 0x26600d88430e1a 0x26e51f85cd1b3d 0x1e5409e82db0639 0x1b6420180a38f4a)) (q (w 0x1e92055c0210606 0x39c56d87e90e8e 0x9c04d80210156 0x12404c8af9003a) (w 0x5400d88430e1a 0x28a00ac02d0056 0x43c51f863f168a 0x1b8c000885f0076))) (q (q (w 0xe6c14c40218cce 0x2ecc24484930af6 0x4d43e8846b09b6 0x18fc34d804b01ce) (w 0x235c40f800110be 0x199c371801b113a 0x399c42187170e1a 0x2274010801d1402)) (q (w 0xb400a88bf0036 0x2b6c54b88c2802b 0x244c0dd808501ce 0x19c537809311e6) (w 0x1b6400e870d0e36 0xc0c01d8843004e 0x218c07588a111da 0x5600d8001002a)))) (q (q (q (w 0x13b4520402184aa 0x14e442183a1027a 0x79c42b88610fbe 0xac00080df10a6) (w 0xb601080150036 0xc1c024c10b0dd1 0xf3a033ca3f0b9a 0x54c02c831f04b6)) (q (w 0x18fc34d808d020a 0x21603386670dc6 0x2a418f82710ae1 0x1ddc333867d0dc6) (w 0x26642187170606 0x540f38067010a 0x30b2042c02d0042 0xbb426d89310412))) (q (q (w 0x7b41d0813d165e 0x230c47d88f3063e 0x1fcc57d88df1142 0x1b8c0008067010a) (w 0x79c42187170cce 0x54010802d0036 0x1e7c0258e30810b 0x22244358d0d0806)) (q (w 0x2419e800f0026 0xb400d802b010a 0x26e219802a810b 0x34ac056896d0069) (w 0x1a6c025805100b2 0x14b447940358126 0x188401a80991186 0x2bec12d82d70c3a))))) (q (q (q (q (w 0xac0f3809b0af6 0x19f40168021002a 0x1c5c18187770cce 0x2212010c0851086) (w 0x200c43d88890992 0x540f386350042 0x9dc01a4015810a 0xb601980148043)) (q (w 0x18546ad8d99060d 0x1db401b8638806b 0x6c08781090246 0x39c5d28b34806f) (w 0x20412d899680b3 0x21638d857b1602 0x546cc8677126e 0x5600a86cd005a))) (q (q (w 0x18fc34d869f1ab1 0x2bec2a8825b08ca 0xb600088630af6 0x26618186d90939) (w 0xfa204dc02d002a 0x3ac47d806b01fe 0xb600a802d0136 0x224065869f0bdd)) (q (w 0x1e6c31f869b011a 0x218c2bd825b04e2 0x26404dc0150002 0x1a6c1414099802a) (w 0x178c373805d00be 0x43c38d81d50126 0x3ac02a806b0216 0xb404d81db0132)))) (q (q (q (w 0xae00a802b0036 0xde4420402d8066 0x24dc015403399da 0x210417287d480ab) (w 0x17672b80810fe6 0x3ac3668d990109 0xae015802d00aa 0x2144444893706d9)) (q (w 0x540158335065e 0x395c02d40158002 0x1a433b83070102 0x5405a8d9900c6) (w 0x10a015c0750002 0x14469a85df0686 0xaa4314845d042e 0x12c34d863f1b32))) (q (q (w 0x21342f6402d811a 0x1c5c4ca89d109e2 0x19c0258843107e 0x400a80b5006a) (w 0xb24226862c80ab 0x8469586e7045a 0xc5418682851612 0xd402a883f132a)) (q (w 0xb43b38067060e 0x12c0468105026a 0xac005863f0d36 0x400a80b51b32) (w 0xb3c01480ac8043 0x24c416b82850cde 0x4d418186d91c46 0xc1c0408b0100a2)))))) (q (q (q (q (q (w 0x5405a8d990cee 0xc6a010c0210002 0xa647b87d305e6 0x19c09f84a10581) (w 0x5405a80210cb2 0xb02015c1e70002 0x33b4737829518a2 0x28fc2e68724805b)) (q (w 0xb400b8267052a 0x5405a80490036 0x1864067402d8002 0xc1c585829701a6) (w 0x68c67688410126 0xac016806704ce 0x5400080b50092 0x274050402b8042))) (q (q (w 0x2104038805307a2 0x5405a801b19da 0xbcc693402d8002 0x1b646cd802d0636) (w 0x6c3c683031342 0x79c0158021155a 0x3fc5b98e6e805b 0x3a4106801680ab)) (q (w 0x288433382d700aa 0x840158aad005a 0x400a80b50036 0x28fc72b83068043) (w 0x18a42f186e68057 0x18fc34d81db011a 0x49416b8032805b 0x13c40bc85751c46)))) (q (q (q (w 0x1c5c4ca89d10db2 0x79c421883f0606 0xd46cc802b08c2 0x5405a8021005a) (w 0xb5c51040558002 0x6ec56e405b8066 0xb5c18382651346 0x2104019807100a6)) (q (w 0x840168d9919da 0xce0008015016a 0x1b6416b892f0051 0x17e18186671442) (w 0xb402a803304ca 0x400a80b50042 0xf7c4d084968067 0x77c0188aad0f1a))) (q (q (w 0xd9c03580710c62 0x33b40a380ff1082 0x2d45ef8103147e 0xcc0108001002a) (w 0x99c07f806a8063 0x1560ed806715ba 0x8402a8aad00b5 0xcc00a8001016a)) (q (w 0xb5c2fd8c1080c7 0x12cc1a8857f1442 0x1184421870d0cb2 0x1a60008015016a) (w 0x6ec034820d0051 0x1c407383d1048a 0xc1c0a38a2702de 0x268436c8267147e))))) (q (q (q (q (w 0x2ab4318878d0606 0x2d4010803100aa 0x18c01980150002 0xa40f3805e8053) (w 0xcc02a8aad00c6 0x400a80b50042 0x1c6c50c805c8043 0x2d407588fb1b32)) (q (w 0xc6a014c001002a 0xc0c16986d905ae 0x2104029871b005e 0xc8c55680ff19da) (w 0x2d40758029012e 0x860108001002a 0x210410180531aa5 0x3ba014c2fd19da))) (q (q (w 0x55451f8031830e 0x366401482cb184e 0x1c1471585f08067 0xbf407f88410c42) (w 0x40c51f8ced028e 0x405a803317be 0x1e646968a7c8067 0x4d407385ed00bb)) (q (w 0x354c0408b0102e6 0x10cc25a84610406 0x846cc80290066 0x18e00a8001016a) (w 0x54c02882770161 0x18fc34d808d020a 0x18c16b82f701f2 0x840198433096a)))) (q (q (q (w 0x18e00a8001016a 0x2c040288d2b0085 0x12d41018d530102 0x10e6cc80290866) (w 0x14615382c7019d 0x5cc029867702a5 0x3814028863f02de 0x12d400580630086)) (q (w 0x2d46cc8029019a 0x8401984330002 0x39c02e4051802a 0x2045808173026a) (w 0x17b416b8e2b00bb 0x118418186d91c46 0xb46cc8029096a 0xcc2198001016a))) (q (q (w 0x2440d0868480c7 0x99471186d9123e 0x18c0f3804305ae 0x3340288563005a) (w 0x2d46cc84330052 0x5401080330002 0x842198032805b 0xb44bb8267002a)) (q (w 0x8600a80210066 0x20c2e48d391101 0x22140dd822b0c72 0x28444d08b73048e) (w 0x994038878d0cce 0x2c07f804b1082 0x24009801b1112 0x5400080b50042))))))) (q (q (q (q (q (q (w 0x1b64711836c805b 0x354474283031332 0x22241978335005a 0x22440048013001e) (w 0x405a802108c2 0x228c123402d802a 0x99416980710376 0xbf407f804b1082)) (q (w 0x21ac02c863e8097 0x52428484ea80a3 0x47408c846c80b3 0x1b6402882650636) (w 0xd6c42183030e1a 0xf6443584611102 0x2a3a028c18710ee 0x8ac2e486810b06))) (q (q (w 0x25645ea8a8680c7 0x1c5c03188850742 0x1e34421874d1342 0x1d12031c2650606) (w 0x68432f82d701d2 0x18c0f38885041a 0x1442b1836d04ca 0xccc19a805910e6)) (q (w 0x21ac4018331065e 0x12c3e1818710ee 0x222400d83d9005a 0x542308001016a) (w 0xb402581270042 0x2d4010888907b2 0x5600d8001002a 0x2e1436a83651799)))) (q (q (q (w 0x1b409040218af6 0xc7412e82ea805b 0x174c6ec404b8af6 0x167c0ed80610a9e) (w 0x40d840518c96 0x542cb8051002a 0x18e203869a80a3 0xfa034c6a30b4d)) (q (w 0x1ae00a802d805a 0x1d600d80011385 0xbc413485d50cc1 0x24ac281861b170a) (w 0x1fac18e87a7063e 0x1ddc06c881511aa 0x6c18186d90e3e 0x74041c0150bc2))) (q (q (w 0x1d407f807712c6 0x314407a8816810b 0x1b946768129147e 0x4441e2409181fe) (w 0x20c338801d012f 0x3fc04280910036 0x186c455408380ea 0x1f2a042c8d50f96)) (q (w 0x1c7c1f688d512d2 0xc0c04cc01b0db2 0x16ac04186590137 0x6c04b408380d6) (w 0x23c40398160812f 0x122c432882f114a 0x742c68a35091a 0x1e3437e8223012e))))) (q (q (q (q (w 0x1d243ae88430e2e 0x3d439240738036 0x357c1a08d14812f 0x1c7c00a80d90122) (w 0x1dc00e801b0606 0xd4c2b4409d80ea 0x1b541e48c5f01c6 0x202c4678b8506b6)) (q (w 0x205444b88d5119a 0x1d403b801d013a 0x1cd418187770db2 0x1de00d878d0e82) (w 0x3fc04880730ce1 0x20c18180770132 0x82035c06b00ea 0xc0c36c877707f6))) (q (q (w 0x216442988670043 0x6c00087fd10b6 0x2545af809680e7 0x3d203bc0ff1af2) (w 0x15cc02540839b32 0x20bc45287d9012f 0x5d2041c08311ce 0x1dc041409d8be2)) (q (w 0xc0c36c88430e46 0x10ec0bb40778036 0x198c300807d179a 0xe74210861b0af6) (w 0x202c467820d0b72 0x205444b88d5119a 0xc0c3bb87691192 0x1d743c687410e6a)))) (q (q (q (w 0x1fc203ec01b0e92 0x1f92041c7af17e6 0xc2a054c7a117e6 0x20c106831d1272) (w 0x199c33e83030db2 0x6c6e4812a8157 0x2ac0a4809c815b 0x2b407a80050216)) (q (w 0x199c35c807d00ee 0x1603580730cb2 0x1cc03bcd990071 0x202c42a88ce80fb) (w 0x5444b88b900f6 0x1d0418187770db2 0x210203dc01b0f1a 0x27607f8a3f0be2))) (q (q (w 0xdc00e809901b2 0x210c391830300e6 0x1ce03d807d0036 0x1ee3e283970f41) (w 0x16035800500e5 0x1b4434581db0db9 0xea035c015011a 0x1ce2a785f915ba)) (q (w 0x1ac03a81db0cb2 0x1092035c0050036 0x1f7c24f84f5027a 0x216443388570f7e) (w 0x224031868b03b6 0xfc04686d100da 0x17da031c0150002 0x19e42cd8b590b7a)))))) (q (q (q (q (q (w 0x8bc354801108ee 0x174c2f18307020a 0x1cc0ed8631002a 0x1ac031807503b6) (w 0x214a031c0050036 0x2164031801b0042 0x443387fd10b6 0x25430a83068043)) (q (w 0xa8457d406b81fe 0x27c4275406d91fe 0x41c21688fd0862 0x43c27f8095060e) (w 0x2aea039c06b0036 0x357c042878b00da 0x18c4015806b00e6 0x2962036c0050042))) (q (q (w 0x2bec5f8840f050a 0x3641b9801d1072 0x1c7c00d80ff12c6 0x1ce3a4875d0606) (w 0x1ec20081630f25 0x1ce03a801b00e6 0x1b403987650f69 0x1d943d3407380c6)) (q (w 0x18c036807300eb 0x1fc2a6859c80db 0x20e407240738036 0x38ac12d80d305ae) (w 0x1c404081e902a6 0x5407f817302de 0x1f3407d407b8cce 0x127c6818d010f72)))) (q (q (q (w 0x1f2407d87b680fb 0x1f43358b1d0f72 0xc0c3b4801500f6 0x14318802b00c6) (w 0x231a03dc06d0042 0x1be473882f00de 0x84318802b00f6 0xac338800500da)) (q (w 0x14010863100da 0x51c676809880f7 0x843188a3f060e 0x1b4181807b000a) (w 0x3fc20080a2800b 0x2a418186d900fa 0x1bc03fc01b0446 0x840368063000a))) (q (q (w 0x18c03d807500f6 0x866cc802a800b 0x2bec2bd82f303e1 0x541ea80048057) (w 0x1e945978794800b 0x18e33386b90b12 0x185c21a81830f75 0x28fc2e685ef04be)) (q (w 0x1b600080b50092 0x1c742f7817d0c2d 0x6602480190c2a 0x1be036819f0029) (w 0x10406482f50259 0x13413c8153055e 0x25d44208a5f0126 0xafc13380ff19da))))) (q (q (q (q (w 0x124036801900de 0x400280b5002a 0x33b401882ca8033 0xc60aa81670292) (w 0x106000809d0169 0xb2c6cc8e5704f9 0x14c418340498206 0x1040008005016a)) (q (w 0x12407f8ced028e 0x1405a8019147e 0xd6c72a40418002 0x12604f84b3131e) (w 0x1c3402480e7011d 0x28fc00584611086 0x1046b884350036 0x640008005016a))) (q (q (w 0x13dc1a387c48093 0x198c6f6828f09f2 0x6c30d85ad02b6 0x1ae41fc823b0966) (w 0x199c38687690eee 0x1c407388430606 0x1140a38a2702de 0x2c0248631060e)) (q (w 0x35c421a8a3f08c2 0x400280b50082 0x366469b40198032 0x643ec81830f6a) (w 0x2d451f8041086a 0x1ada00cc001000a 0x1ac50a805714fa 0x4d45ef8d9908c2)))) (q (q (q (w 0x405a8c2719da 0x5fc020c019000a 0x1262578266808b 0x42c6cc816f17ee) (w 0x15d2026c001016a 0x1c5c33e87d9095e 0x210c33381790eee 0x10402287f70606)) (q (w 0x284a002c0050032 0x6c42982a50d36 0x123c09940198002 0x6c3768167003a) (w 0x6400081290f7e 0x66028800110b2 0x6ac206834503f9 0x17340d481970336))) (q (q (w 0x640138061147e 0x6600284330066 0x1f42008c0c30021 0x1063e287c915b6) (w 0x116421870d0391 0x1e6c0b78e571ab1 0xa9421988590802 0x400d8853000a)) (q (w 0x15c04b87be80af 0xcc18186d90e3e 0x10cc42c885b0ffa 0x400d8853000a) (w 0x1a1c0b540578032 0x3f4043803d17c6 0x1421988591426 0x400d88530116)))))))) (q (q (q (q (q (q (q (w 0x1c7c025403d80ae 0x1efc18185730db2 0x216c42c8853007a 0xcc00d80010ffa) (w 0xf600c80050866 0x165c0eb8db50935 0x5408781f50c72 0x123c59a404b947e)) (q (w 0x15e0ae87bb0de2 0xc0c36c8c430f41 0xe243d1406d8036 0x15c72b806d0802) (w 0x47a036c01d0036 0xe2445c80790cb2 0x205c59a8adb1cae 0x1c340368897119a))) (q (q (w 0x28fc0fa884301ce 0x1b6025801d0036 0x395c06a84c50a9d 0xa4025806d0046) (w 0x1400a84330066 0x6400d803d147e 0x18c4085808e8047 0x6401e8a3f0046)) (q (w 0x941aa83c28033 0x18042b485b9059a 0x196461588610ad6 0x2cbc2ce88570276) (w 0x18642c18697040a 0x1d043ae864f0ca2 0xb5c36c87770e6a 0xc0c3c6874904b6)))) (q (q (q (w 0x14442f857b15f6 0x2d4429808b0fbe 0x6c00087fd10b6 0x1fbc2af87f08047) (w 0x19fc28084830336 0x6c32c8d5d06e6 0x164416986d1004e 0xbf44bb803301fe)) (q (w 0xa7c00a878d0e6a 0x9600280190046 0x2df430c8a150cc5 0x1ddc01282230906) (w 0xcc368801b0606 0x64011801512ee 0x51433f4025800a 0xa14012824d102e))) (q (q (w 0x9c07f89770b22 0x9600280190046 0x6c08785170075 0xb5c2804029804e) (w 0x6c3f2803d95f6 0x6c016832c8097 0x12c00e8529002a 0x8c29480330052)) (q (w 0xb601280050032 0x6ec10b880b0add 0x96c16b865b079e 0x24c2bd8afb0e6a) (w 0x7440b835b0f1a 0xa41268897119a 0x8c013801b0066 0x9e01680050032))))) (q (q (q (q (w 0x12a414989e10021 0x8c03080150076 0x198a008c0050032 0x19642fe889509f6) (w 0x36042b5889f17de 0x196c2fa81bb0b06 0x15ec16b82ef04b6 0x1f943e28afb1766)) (q (w 0x8c00d8899113a 0x1b6401280150032 0x199c33e83030eee 0xa6002878d0e6a) (w 0x9c016c4b50009 0x24c46c58e4c8077 0xb440dd8583050a 0x96c16b865b0bea))) (q (q (w 0x64011857b15f6 0x1e3439a801d002a 0xa40138011000a 0x2e944c7404b8076) (w 0xa401d804b01ce 0x4400e88430e1a 0xafc1334011804e 0x5401380110053)) (q (w 0x183a008c0250032 0x167c005800715ba 0x184008805103b6 0x1400a801b0046) (w 0xf43ef40078032 0x405a80050032 0x46000808b1a46 0x20243f280fb1129)))) (q (q (q (w 0x78a011c01b112e 0xe3c3278665055a 0x1e2c0984025802a 0xb5c01180250906) (w 0xdc2c6801d15f6 0x1d243ae8659142a 0x7d422f86388047 0x4408781090be2)) (q (w 0x1cba013c01b000e 0x1f9201dc8cd1016 0x233201ec8971356 0x2cd43e8801f05d6) (w 0xb3c07380ff050a 0x170200fc2d705a6 0xea025c7ef06b6 0x7c0dd804b1356))) (q (q (w 0x94241803d0656 0x2bec130825d05ae 0x1c7c013801d0af6 0x1d743c687350606) (w 0x44011801b0e92 0x7e0028019000e 0xb4c24180e70089 0x2a9a013c01b004a)) (q (w 0x11407382d1050a 0x199c33e80250906 0xdc00e829b0036 0x1c00c8023003e) (w 0xb400fc011000a 0xb62eb85f28047 0x19343158d990155 0xa1401685b10c32)))))) (q (q (q (q (q (w 0xdd402280e705a2 0xb5c01280270906 0x742bd8afb04b6 0x6400a8023006e) (w 0x44002801b000e 0x17438e401f803e 0x10413385ed02f2 0x210c0fa870d01ce)) (q (w 0x25dc25a8677009a 0x4400f84610066 0x1c00c80050036 0x1c17d8014800f) (w 0x34a42394011800a 0xcc29c84b50766 0x6400385970022 0x18ea002c015000a))) (q (q (w 0x1412a885709e6 0x443388590002 0x1c25786dc800f 0x3144e3801c8023) (w 0xbb435d8445017a 0x24c4386822103da 0x4f4421857b15f6 0x1f7c0088857165e)) (q (w 0x219c42f800701be 0x6c000885b10a6 0x1412a4011800a 0x7e6bc806a8033) (w 0x8e008829b1c1d 0x199c35c807f0159 0x2bec16b8704804b 0x4400c80390006)))) (q (q (q (w 0x1dc06c4003800a 0xc0c38f80190006 0x8c00e801b0022 0x8404880988007) (w 0x1e9c62180110032 0x4418186d90042 0x18343e540238006 0x59417282d71262)) (q (w 0x235401187eb063a 0x4418186d90006 0xac05640038032 0x1ae421a80670042) (w 0x1400181e70cce 0x74c03440238022 0xb5c32d861d0c42 0x79c2bd8afb04b6))) (q (q (w 0x9e0028011002a 0x1cc041820d00c5 0x20442084c68057 0x14ec5da83071a52) (w 0x366429c804f0cee 0x6401180270056 0x4400181e70036 0xa6c7154003800a)) (q (w 0x8404d8ced028e 0x4600380030032 0x5400180050171 0x140f34023800e) (w 0x204420807c804f 0x5a40128a450f16 0xb5c30e8d95004e 0x6c3338afb0cfa))))) (q (q (q (q (w 0xc0028011142a 0xf540118019000e 0x18540184003802a 0x1e0018001016a) (w 0x1c5ef801f184d 0x1e0008003016a 0x1c6b880350091 0x1e0008003016a)) (q (w 0xa140f38a17018d 0x51c183802f05aa 0x3fc6768841026a 0x140108a3f0206) (w 0xc0378001016a 0x79c60480c68023 0x446138ced026a 0xc05a800500de))) (q (q (w 0x189456f40118002 0x97413186bb0f26 0x17c060831904c2 0x2b445b83f91812) (w 0x199c3b487770d72 0x405a84610606 0x19c0108017041a 0x2d400881e7086a)) (q (w 0x5e00280010006 0x3fc184842702e5 0x99c09f81a30896 0x6c15f8055107e) (w 0x440f3800708c2 0x140008003016a 0x19da00fc017002a 0x17cc183825b00b6)))) (q (q (q (w 0x33b40b983d700a6 0x2ed4718851901fe 0x7c026800b0a72 0x5c6958001016a) (w 0x5400880070006 0x5cc02980a08007 0x1e13380ff19da 0x216405a83250005)) (q (w 0x2e000801910ae 0x9b2008c003096a 0xe8421987df016a 0x4442b802710c2) (w 0x2c000801b10a6 0x1882005c0150006 0xb5c229861d0d46 0xcc2bd831d04b6))) (q (q (w 0x140f3801906be 0xc0c36c80150016 0xfe41a440118006 0x3c410683030eee) (w 0x6401981e70002 0x4600880050006 0x3635186830019 0xa6c00bc61d0c41)) (q (w 0x9540f3835f001a 0x5400180050016 0xbf400884330052 0x9541af800d002e) (w 0x2c002801503ce 0x1ea452b400d8006 0x974131867d041a 0x15ec333808303da))))))) (q (q (q (q (q (w 0xb5c021401795f6 0x177200bcafb002e 0x1c021853b0c92 0x400b804d0a72) (w 0x3400581e70036 0xc0088433000a 0x100455b4003802a 0x86c0048015007e)) (q (w 0xc43b801b10d6 0x39c07f8056800b 0x4c686801d0036 0x44288009001e) (w 0x7d412a40078006 0x21dc0098009000e 0x40018851000a 0x258c1b189a88017))) (q (q (w 0xc0c179871f131a 0x22442c1848d073e 0x740058aa9156a 0x2419a80151a1a) (w 0x2144009800f067a 0xc43b801b0002 0xa141f288848017 0x140fa83bb03ce)) (q (w 0x4c0048877000e 0x16000800310a2 0x2634439811b03cd 0x160c005839f05e6) (w 0x6c19e8335156a 0x2aa44488877091a 0x343400e8015000a 0x214400780130012)))) (q (q (q (w 0x263441580010006 0xe7c33382f30d72 0x22440dd8583091a 0x2aa41b68581156a) (w 0x21dc686801d000a 0xcf40048335002a 0x2144009800f065e 0x1600d80030002)) (q (w 0x1643f18a9b1665 0x1400a83310666 0x2a8c44240078006 0xd6c32c8255000e) (w 0x44288d0d003a 0x3c009878d0e6a 0x2adc00d886b1102 0x2400a821b007e))) (q (q (w 0x34b453140078006 0x8ac0f385c901da 0x4c0028d0d003a 0x21ac440800f0012) (w 0x21cc00088510036 0x15ea005c003000e 0xe8411880a7014a 0x1c439800b110a)) (q (w 0x86c00a803f156e 0x44288d0d003a 0x220400780090026 0x1e00d800310d6) (w 0x150448983c90381 0x4ec09b82550512 0x22143f18a1f1446 0xcc4199865900b2))))) (q (q (q (q (w 0x343400e835b10f6 0x199c33e800110a2 0x4c002878d0e82 0x21ac440800f0012) (w 0x2e003801b0006 0x7456d80e703e9 0x1c3400088511a1a 0x3c00480131086)) (q (w 0x1c00d886b1102 0x36001800b10e6 0xe842ce8bd50461 0x340f38885041a) (w 0x74003800b10e6 0x3c00488811a1a 0x21ac00088510026 0x4ba003c01b0006))) (q (q (w 0x330432081d1026e 0x108450f820d0cea 0x9543f188850c36 0xcc419980590cb2) (w 0x6ec2b1887b1006 0x1da434085830b02 0x19f435c83030eee 0xcd41b680050cce)) (q (w 0x214400d886b065e 0x1c55488910002 0x192002c003002a 0x1ddc11581e70b92) (w 0x1c55488910606 0x1ffa004c003002a 0x22141068047159a 0x1d0400288730012)))) (q (w 0xdb42c081bb0f1a 0xcbc428886b000e 0x6c00a8003066a 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h29 h32 h40 h55 h59 h61 h62 h79 h80 h95 h96 h111 h119 h123 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3989,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u40 Z2020 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z328 79),Z4092,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3380⟩,⟨(R u79 Z545 79),(R Z1442 u96 96),(R u62 Z2345 62),Z3697⟩,⟨(R u32 Z793 32),(R u40 (R u34 Z1800 34) 40),(R (R Z2646 u119 119) u123 123),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2088,(R u62 Z2972 62)⟩,⟨⟨Z349,Z4110,Z349,Z349⟩,(R u18 Z1296 18),Z2250,Z3495⟩,⟨Z590,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2394 63),Z3759⟩,⟨(R u18 Z891 18),Z1866,Z2690,Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4026,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1141,(R u34 Z2132 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3572⟩,⟨(R u29 Z638 29),(R u98 Z1732 98),Z2499,Z3806⟩,⟨Z924,(R u40 (R u34 Z1906 34) 40),(R u125 Z2735 125),Z3926⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4045,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1187 32),Z2177,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,(R u32 Z1400 32),Z2311,Z3618⟩,⟨(R Z718 u80 80),Z1766,(R u98 (R u82 Z2587 82) 98),Z3847⟩,⟨Z964,(R u40 Z1960 40),Z2859,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1032 29),(R u40 Z2028 40),(R u125 Z2943 125)⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,(R u29 Z1242 29),Z2227,Z3422⟩,⟨Z554,(R u29 Z1464 29),Z2359,Z3718⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1811 34) 40),Z2655,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2094,Z2994⟩,⟨⟨(R u40 Z373 40),Z4115,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u82 Z1316 82),Z2255,Z3506⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),Z2435,Z3765⟩,⟨(R u82 Z902 82),Z1880,Z2699,Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3117⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1375,Z2274,Z3579⟩,⟨(R u79 Z648 79),(R u98 Z1739 98),Z2525,Z3816⟩,⟨Z936,(R u40 (R u34 Z1917 34) 40),Z2753,Z3930⟩⟩,⟨⟨⟨Z282,Z4079,Z282,Z282⟩,(R u32 Z1196 32),Z2192,Z3317⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,Z1404,(R u125 Z2322 125),Z3633⟩,⟨(R u79 Z761 79),Z1778,(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨(R u18 Z972 18),Z1997,(R u40 Z2878 40),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z2065,(R u125 Z2956 125)⟩,⟨⟨Z336,Z4100,Z336,Z336⟩,Z1259,Z2231,Z3452⟩,⟨Z558,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2370,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2665,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2112,(R Z3016 u126 126)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4119,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u82 Z1328 82),Z2259,Z3536⟩,⟨(R Z614 u80 80),(R u98 (R u65 Z1692 65) 98),(R u40 Z2453 40),Z3786⟩,⟨(R u82 Z909 82),Z1887,Z2719,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4037,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1390 u95 95) u123 123),Z2294,Z3594⟩,⟨(R u79 Z659 79),Z1746,Z2541,Z3828⟩,⟨Z941,(R u98 Z1936 98),(R u62 Z2767 62),Z3934⟩⟩,⟨⟨⟨Z300,Z4083,Z300,Z300⟩,(R u32 Z1202 32),Z2198,Z3327⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,(R u32 Z1412 32),Z2331,Z3642⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1789,Z2623,Z3864⟩,⟨(R u18 Z985 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1070 u93 93),Z2077,Z2965⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1282 u93 93),Z2236,Z3488⟩,⟨Z571,(R u32 Z1623 32),(R Z2380 u126 126),Z3741⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2679,Z3900⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,(R u82 Z1115 82),(R u34 Z2119 34),Z3086⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1341,Z2266,Z3543⟩,⟨Z625,(R u34 Z1719 34),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),Z1900,(R (R Z2726 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4041,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1181 u95 95) u119 119),Z2170,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,(R u32 Z1395 32),(R Z2301 u61 61),Z3614⟩,⟨(R Z695 u30 30),Z1756,(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨Z960,(R u98 Z1949 98),Z2783,Z3938⟩⟩,⟨⟨⟨Z310,Z4088,Z310,Z310⟩,Z1215,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨(R u79 Z539 79),Z4162,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1428,(R u62 Z2337 62),Z3670⟩,⟨(R u32 Z789 32),Z1794,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u82 Z1000 82),(R u40 Z2015 40),Z2912,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u40 Z2021 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z329,Z4093,Z329,Z329⟩,(R Z1234 u96 96),Z2223,Z3384⟩,⟨Z548,(R Z1443 u96 96),(R u62 Z2349 62),Z3703⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),Z2647,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),Z2089,(R u62 Z2977 62)⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,(R u18 Z1297 18),Z2252,Z3496⟩,⟨Z595,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u63 Z2396 63),Z3762⟩,⟨(R u18 Z894 18),Z1867,Z2691,Z3907⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4027,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3574⟩,⟨(R Z640 u15 15),(R u98 Z1735 98),Z2511,Z3808⟩,⟨Z926,(R u34 Z1910 34),(R u125 Z2744 125),Z3927⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4046,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1190 32),Z2179,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4147,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1401 32),(R u125 Z2312 125),Z3619⟩,⟨(R Z719 u80 80),Z1768,Z2594,Z3848⟩,⟨Z966,(R u40 Z1962 40),(R u40 Z2871 40),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1037 29),(R u40 Z2029 40),(R u125 Z2944 125)⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,(R u29 Z1247 29),Z2228,Z3437⟩,⟨(R u79 Z555 79),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z2362,Z3719⟩,⟨(R Z799 u15 15),(R u34 Z1813 34),Z2656,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),Z2102,Z2995⟩,⟨⟨Z374,Z4116,Z374,Z374⟩,(R u82 Z1319 82),Z2256,Z3517⟩,⟨Z611,(R u34 (R u1 Z1668 1) 34),(R u40 Z2446 40),Z3773⟩,⟨(R u82 Z903 82),Z1881,Z2700,Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4031,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1381,Z2275,Z3589⟩,⟨Z651,(R u98 Z1740 98),Z2537,Z3823⟩,⟨Z937,(R u40 (R u34 Z1918 34) 40),(R u62 Z2755 62),Z3931⟩⟩,⟨⟨⟨Z287,Z4080,Z287,Z287⟩,(R u32 Z1197 32),(R Z2193 u59 59),Z3318⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R u32 Z1406 32),(R Z2324 u111 111),Z3637⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1779,(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨(R u18 Z974 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1052,Z2067,(R u125 Z2957 125)⟩,⟨⟨(R u79 Z340 79),Z4103,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1264,Z2232,Z3456⟩,⟨Z562,(R (R (R Z1548 u93 93) u96 96) u126 126),(R Z2376 u126 126),Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2670,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2114,(R Z3017 u126 126)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4120,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u82 Z1329 82),Z2261,Z3538⟩,⟨(R Z616 u80 80),(R u98 (R u65 Z1694 65) 98),(R Z2458 u64 64),Z3787⟩,⟨(R u82 Z910 82),Z1892,(R (R Z2721 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3595⟩,⟨(R Z669 u93 93),Z1751,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z948,(R u98 Z1937 98),(R u62 Z2768 62),Z3935⟩⟩,⟨⟨⟨Z304,Z4084,Z304,Z304⟩,Z1211,Z2200,Z3328⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,(R u32 Z1413 32),(R u62 Z2332 62),Z3651⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1790,Z2630,Z3866⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1074 u93 93),Z2080,(R u62 Z2966 62)⟩,⟨⟨(R u79 Z344 79),Z4107,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1286 u93 93),Z2240,Z3489⟩,⟨Z572,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u63 Z2385 63),Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z2680,Z3901⟩⟩,⟨⟨⟨Z159,Z4023,Z159,Z159⟩,(R u82 Z1119 82),(R u34 Z2122 34),Z3087⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,Z2267,Z3553⟩,⟨(R u29 Z626 29),(R u34 (R Z1729 u2 2) 34),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3800⟩,⟨Z917,Z1901,(R u125 Z2731 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2171,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨⟨Z472,Z4143,Z472,Z472⟩,Z1397,(R Z2302 u61 61),Z3615⟩,⟨Z702,Z1763,(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨Z961,(R Z1955 u104 104),Z2795,Z3942⟩⟩,⟨⟨⟨Z316,Z4089,Z316,Z316⟩,Z1218,(R Z2218 u111 111),Z3337⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1429,(R u62 Z2339 62),Z3682⟩,⟨Z790,Z1795,(R Z2643 u119 119),Z3875⟩,⟨(R u82 Z1007 82),(R u40 Z2016 40),Z2920,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u40 Z2025 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z330,Z4094,Z330,Z330⟩,Z1235,Z2224,Z3392⟩,⟨(R u79 Z550 79),(R Z1445 u96 96),Z2356,Z3704⟩,⟨Z795,(R u34 Z1802 34),Z2652,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z2091,(R u62 Z2978 62)⟩,⟨⟨(R u40 Z362 40),Z4112,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1302 18),Z2253,Z3498⟩,⟨Z600,Z1659,(R u63 Z2399 63),Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,Z2696,Z3908⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),Z2272,Z3575⟩,⟨(R u79 Z645 79),(R u98 Z1736 98),Z2512,Z3809⟩,⟨Z934,(R u34 Z1911 34),(R u125 Z2746 125),Z3928⟩⟩,⟨⟨⟨Z275,Z4047,Z275,Z275⟩,(R u32 Z1191 32),Z2183,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4148,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1402,Z2320,Z3620⟩,⟨(R Z720 u80 80),Z1769,Z2598,Z3849⟩,⟨Z967,Z1976,Z2872,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1038 29),(R u40 Z2031 40),Z2946⟩,⟨⟨(R u79 Z334 79),Z4098,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u29 Z1248 29),Z2229,Z3441⟩,⟨(R u79 Z556 79),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2364,Z3722⟩,⟨Z830,(R u98 Z1827 98),Z2657,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),Z2103,Z3001⟩,⟨⟨(R Z400 u80 80),Z4117,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1323 82),Z2257,Z3521⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1669 1) 34),Z2448,Z3774⟩,⟨(R u82 Z906 82),Z1882,Z2706,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4032,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u95 95),Z2276,Z3591⟩,⟨Z653,(R u98 Z1742 98),Z2538,Z3826⟩,⟨Z938,(R u34 Z1922 34),(R u62 Z2761 62),Z3932⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,(R u32 Z1199 32),(R Z2195 u59 59),Z3319⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,(R u32 Z1407 32),Z2329,Z3639⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1780,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u18 Z981 18),(R (R Z2006 u104 104) u111 111),Z2898,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3999,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1053,Z2070,Z2958⟩,⟨⟨(R u79 Z341 79),Z4104,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1265,Z2233,Z3458⟩,⟨Z565,(R (R (R Z1549 u93 93) u96 96) u126 126),(R Z2378 u126 126),Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2673,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2115,Z3071⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4121,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u82 Z1331 82),Z2262,Z3539⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3789⟩,⟨(R u82 Z912 82),Z1893,(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3596⟩,⟨Z671,Z1752,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z950,(R u98 Z1938 98),Z2776,Z3936⟩⟩,⟨⟨⟨Z306,Z4085,Z306,Z306⟩,Z1212,Z2205,Z3331⟩,⟨⟨(R Z533 u15 15),Z4159,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1423,Z2333,Z3661⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1791,Z2636,Z3868⟩,⟨(R u82 Z998 82),(R u40 Z2013 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1075 u93 93),Z2083,Z2969⟩,⟨⟨Z345,Z4108,Z345,Z345⟩,Z1288,Z2241,Z3491⟩,⟨Z584,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R u63 Z2388 63),Z3757⟩,⟨(R u82 (R u65 Z866 65) 82),Z1855,Z2681,Z3904⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,Z1129,(R u34 Z2125 34),Z3091⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1349,Z2268,Z3560⟩,⟨(R u29 Z628 29),(R u98 Z1730 98),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3801⟩,⟨Z922,Z1903,Z2733,Z3922⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4043,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1184 32),Z2172,(R u62 Z3194 62)⟩,⟨⟨(R Z483 u2 2),Z4144,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1398,Z2309,Z3616⟩,⟨Z704,Z1764,(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨Z962,Z1958,(R Z2804 u126 126),Z3943⟩⟩,⟨⟨⟨Z319,Z4090,Z319,Z319⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨(R u79 Z543 79),Z4165,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1430,(R u62 Z2341 62),Z3684⟩,⟨(R u32 Z791 32),Z1796,(R Z2644 u123 123),Z3876⟩,⟨(R u82 Z1008 82),(R u40 Z2017 40),Z2921,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1025 29),(R u40 Z2026 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z331 79),Z4095,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u29 Z1236 29),Z2226,Z3415⟩,⟨(R u79 Z551 79),(R Z1446 u96 96),Z2357,Z3716⟩,⟨(R u32 Z796 32),(R u40 (R u34 Z1810 34) 40),Z2653,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),Z2093,Z2989⟩,⟨⟨(R u40 Z363 40),Z4114,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1303 18),Z2254,Z3505⟩,⟨Z601,(R u34 (R u1 Z1663 1) 34),(R Z2404 u15 15),Z3764⟩,⟨(R u82 Z901 82),Z1875,Z2697,Z3909⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4029,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3113⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1370,Z2273,Z3578⟩,⟨(R u79 Z646 79),(R u98 Z1737 98),Z2513,Z3813⟩,⟨Z935,(R u40 (R u34 Z1916 34) 40),(R Z2749 u119 119),Z3929⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1192,(R Z2191 u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1403,(R u125 Z2321 125),Z3632⟩,⟨(R Z721 u80 80),Z1777,Z2604,Z3854⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),(R u40 Z2875 40),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3996,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1043 29),Z2064,(R u125 Z2955 125)⟩,⟨⟨(R u79 Z335 79),Z4099,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u29 Z1254 29),Z2230,Z3451⟩,⟨(R u79 Z557 79),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2368,Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2664,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2106,Z3007⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4118,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u82 Z1325 82),Z2258,Z3524⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1689 65) 98),(R u40 Z2450 40),Z3784⟩,⟨(R u82 Z907 82),Z1886,Z2710,Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1389 u95 95) u123 123),Z2277,Z3593⟩,⟨(R u79 Z657 79),(R u98 (R Z1745 u66 66) 98),Z2539,Z3827⟩,⟨Z940,(R u34 Z1924 34),(R u62 Z2762 62),Z3933⟩⟩,⟨⟨⟨Z289,Z4082,Z289,Z289⟩,(R u32 Z1200 32),(R Z2196 u59 59),Z3325⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,(R u32 Z1411 32),Z2330,Z3641⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1781,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u18 Z983 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z1065,Z2076,(R Z2962 u123 123)⟩,⟨⟨Z342,Z4105,Z342,Z342⟩,Z1277,Z2235,Z3473⟩,⟨Z569,(R (R (R Z1550 u93 93) u96 96) u126 126),(R Z2379 u126 126),Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2678,Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),Z2116,Z3085⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,Z1337,Z2265,Z3540⟩,⟨(R u29 Z624 29),(R u34 Z1714 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3794⟩,⟨(R u82 Z914 82),Z1894,(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1394,(R Z2300 u61 61),Z3613⟩,⟨(R Z694 u30 30),Z1754,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨Z952,(R u98 Z1948 98),Z2782,Z3937⟩⟩,⟨⟨⟨Z307,Z4086,Z307,Z307⟩,Z1214,Z2211,Z3333⟩,⟨⟨(R Z534 u15 15),Z4160,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1424,(R u62 Z2335 62),Z3665⟩,⟨Z788,Z1792,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u82 Z999 82),(R u40 Z2014 40),(R (R Z2911 u104 104) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2086,(R u62 Z2971 62)⟩,⟨⟨(R u79 Z346 79),Z4109,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1290 18),Z2242,Z3493⟩,⟨Z588,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u63 Z2390 63),Z3758⟩,⟨(R u18 Z890 18),Z1860,Z2682,Z3905⟩⟩,⟨⟨⟨Z184,Z4025,Z184,Z184⟩,Z1130,(R u34 Z2131 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3561⟩,⟨(R u29 Z637 29),(R u98 Z1731 98),Z2488,Z3803⟩,⟨Z923,Z1905,(R u125 Z2734 125),Z3923⟩⟩,⟨⟨⟨Z244,Z4044,Z244,Z244⟩,Z1186,Z2175,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,(R u32 Z1399 32),(R u125 Z2310 125),Z3617⟩,⟨Z706,Z1765,(R u98 (R u82 Z2586 82) 98),Z3841⟩,⟨Z963,(R u40 Z1959 40),(R Z2805 u126 126),Z3944⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4091,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨(R u79 Z544 79),(R Z1441 u96 96),(R u62 Z2343 62),Z3686⟩,⟨Z792,Z1799,(R (R Z2645 u119 119) u123 123),Z3877⟩,⟨(R u82 Z1009 82),(R u40 Z2019 40),Z2922,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
