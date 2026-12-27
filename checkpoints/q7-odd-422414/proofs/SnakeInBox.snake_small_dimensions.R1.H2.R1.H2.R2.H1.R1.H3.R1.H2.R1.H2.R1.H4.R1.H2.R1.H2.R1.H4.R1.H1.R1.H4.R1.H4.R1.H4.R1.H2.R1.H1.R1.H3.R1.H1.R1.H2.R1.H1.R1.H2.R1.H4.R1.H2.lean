import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288702993) (lf 52232909905995) (lf 3490127)) (node (lf 14295441557) (lf 103916399599773) (lf 133606435250403) (lf 3424633)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 130307900154029) (lf 128653330300956)) (node (lf 126456052383911) (lf 16309215443) (lf 3375389) (lf 131953878499386))) (node (node (lf 5033385995) (lf 168232929878050) (lf 6510321755) (lf 3391835)) (node (lf 118209782210711) (lf 696397) (lf 56631493189671) (lf 3506559)) (node (lf 87971601793174) (lf 13758980237) (lf 1666395641519816754) (lf 131951999451166)) (node (lf 90067113590792198824411146) (lf 16443449557) (lf 3309861) (lf 126457662455886))) (node (node (lf 96217938927759) (lf 100617327796375) (lf 123709890928797) (lf 3228003)) (node (lf 50031738740763) (lf 56630687883271) (lf 132506789404873) (lf 131951059927056)) (node (lf 123705863954589) (lf 13893157006) (lf 7852597337) (lf 11677491246)) (node (lf 7315267629) (lf 119311441748119) (lf 3162419) (lf 128657491050586))) (node (node (lf 792721505079378056) (lf 103916399583387) (lf 6375989279) (lf 3391851)) (node (lf 33537319477275) (lf 14564270279) (lf 129207851638955) (lf 15704719466)) (node (lf 1482921) (lf 1728595) (lf 3195139) (lf 15033876576)) (node (lf 25841409253391) (lf 6510288969) (lf 3547567) (lf 16242221170)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 12765570287955624935450) (lf 3260753)) (node (lf 47830836371463) (lf 103915929829532) (lf 1876069) (lf 3375485)) (node (lf 52229017165851) (lf 128656686547147) (lf 1080994217999302828) (lf 95668115193886)) (node (lf 15637749927) (lf 5973385299) (lf 3408159) (lf 14630469699))) (node (node (lf 112711552868493) (lf 12550840499) (lf 6241869853) (lf 3539291)) (node (lf 7969714099905612644488) (lf 1745097) (lf 1612345298024710182) (lf 86871082516496)) (node (lf 1318945) (lf 1062970472097464460) (lf 134156727894226) (lf 12482723875)) (node (lf 129204361732267) (lf 1761367) (lf 3309863) (lf 119861129461846))) (node (node (lf 95668115996815) (lf 100617260679318) (lf 1008927827197264028) (lf 3359079)) (node (lf 10671595675) (lf 127007486189767) (lf 1080992018976014504) (lf 1245219)) (node (lf 88521223381137) (lf 7583948873) (lf 206715971502168) (lf 123156980039726)) (node (lf 11611234445) (lf 972895731106496662) (lf 3359035) (lf 15369764960))) (node (node (lf 1466517) (lf 103366643761306) (lf 6510321697) (lf 3309933)) (node (lf 85837127663781805736230924) (lf 14564270217) (lf 129758144315562) (lf 10469269532)) (node (lf 1876149) (lf 63228026216531) (lf 3326211) (lf 15704965226)) (node (lf 1360112928808026126) (lf 123709622509721) (lf 3260741) (lf 131957099724906)))) (node (node (node (lf 92919001391241) (lf 132503030849681) (lf 120960977617098) (lf 3277139)) (node (lf 12282175639) (lf 401441) (lf 958565) (lf 3473789)) (node (lf 10551960966121102983190) (lf 630859) (lf 7584161841) (lf 113260301500446)) (node (lf 1400875) (lf 7852466261) (lf 3522847) (lf 15704342595))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 6241820701) (lf 3318163)) (node (lf 972865490711117960) (lf 125358554317000) (lf 127558852821158) (lf 113259361976336)) (node (lf 6509830175) (lf 5302214671) (lf 133605831098546) (lf 15033172003)) (node (lf 128654538801323) (lf 52232775721031) (lf 3326251) (lf 126458199326806))) (node (node (lf 2214731791) (lf 33539064487979) (lf 6510338135) (lf 3506535)) (node (lf 14698127515) (lf 126457663258823) (lf 59930564976683) (lf 1245251)) (node (lf 1008894837821505680) (lf 7584096333) (lf 208914994790460) (lf 128654538260526)) (node (lf 15906250925) (lf 118211594469526) (lf 3522875) (lf 133055940280416))) (node (node (lf 1728663) (lf 4094124061) (lf 15101304993) (lf 3457393)) (node (lf 121508719763613) (lf 58829979623499) (lf 7315742797) (lf 10469531676)) (node (lf 1324083581831888902) (lf 120410953392339) (lf 3547567) (lf 113262180548666)) (node (lf 96768768688270) (lf 1008925627905638600) (lf 3211591) (lf 96768768688270)))) (node (node (node (lf 1812062219) (lf 1080961229026328720) (lf 120410617757850) (lf 3408215)) (node (lf 118209782161559) (lf 680003) (lf 2007269) (lf 3383707)) (node (lf 88521357615255) (lf 630797) (lf 1990771) (lf 10604027934)) (node (lf 32438747488267) (lf 14832804051) (lf 3178789) (lf 119860592590926))) (node (node (lf 25840603750407) (lf 16443154611) (lf 123709890977997) (lf 3490145)) (node (lf 50029859676187) (lf 56630687899719) (lf 7584161895) (lf 9664503824)) (node (lf 6509830161) (lf 12322848423038629232654) (lf 7852679253) (lf 16107044899)) (node (lf 4094009387) (lf 12617996333166656897046) (lf 3506479) (lf 123159932829786))) (node (node (lf 97316511015049) (lf 1414163272303001626) (lf 6376087631) (lf 3260777)) (node (lf 120409073901723) (lf 5973286983) (lf 1630362445917274154) (lf 15033630816)) (node (lf 417827) (lf 7584096273) (lf 1974497) (lf 1491011)) (node (lf 8707709976289488486540) (lf 53332287348809) (lf 3440961) (lf 15705350250))) (node (node (lf 945853788618670228) (lf 4094009373) (lf 63229100089443) (lf 3391859)) (node (lf 8117288054694580748428) (lf 99739700883462732043010058) (lf 7315497005) (lf 123155772080156)) (node (lf 127005875314855) (lf 14698586323) (lf 3277079) (lf 12483076154)) (node (lf 3288719405) (lf 1008925627771322520) (lf 3293515) (lf 3288719405))))) (node (node (node (node (lf 1161964990027087878) (lf 7583703085) (lf 50033349713947) (lf 3178833)) (node (lf 12147990677) (lf 103916332548268) (lf 128658297356515) (lf 3449251)) (node (lf 1302559) (lf 129207314784459) (lf 132507057627309) (lf 131951865233436)) (node (lf 126456052433063) (lf 16309248211) (lf 3490077) (lf 133053390143546))) (node (node (lf 5033517067) (lf 102816619602099) (lf 53332555816989) (lf 3440987)) (node (lf 119307280507017) (lf 827477) (lf 1612345848116297798) (lf 3539327)) (node (lf 87971601793166) (lf 15906611405) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 3326245) (lf 128656685744206))) (node (node (lf 113810124972175) (lf 100617260679318) (lf 123709890863261) (lf 3260771)) (node (lf 50031738707979) (lf 98530627489893313900199942) (lf 132506789404841) (lf 133050571571216)) (node (lf 88521357598865) (lf 6510207053) (lf 958569) (lf 113261375242286)) (node (lf 7315365933) (lf 119311441649815) (lf 3277107) (lf 131956025983066))) (node (node (lf 792721505079361672) (lf 102816351084699) (lf 1843297) (lf 3457387)) (node (lf 51129505521691) (lf 15638012103) (lf 129758144512202) (lf 16107372656)) (node (lf 1876137) (lf 50033618231379) (lf 3227907) (lf 1491045)) (node (lf 1360113478899417126) (lf 123709622509781) (lf 3178821) (lf 128658296356966)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 12765570287405265141786) (lf 3293521)) (node (lf 152834129715206) (lf 499761) (lf 827491) (lf 3391869)) (node (lf 18144022421519) (lf 128657491853515) (lf 1974385) (lf 12215107614)) (node (lf 11879653513) (lf 6241820755) (lf 3440927) (lf 15033172035))) (node (node (lf 112161730035853) (lf 133603213615283) (lf 6510321749) (lf 3244381)) (node (lf 972865490711134356) (lf 1745101) (lf 128108608413863) (lf 95667175669776)) (node (lf 2214846493) (lf 1695823) (lf 134156727894194) (lf 13825064995)) (node (lf 129205167038635) (lf 52232775721043) (lf 3162411) (lf 123159664394326))) (node (node (lf 113260302041231) (lf 12282282134) (lf 995415378645057692) (lf 3408231)) (node (lf 102815008792731) (lf 127008023060679) (lf 1925227) (lf 11678187566)) (node (lf 123705863938201) (lf 7584096335) (lf 7852630109) (lf 11677769774)) (node (lf 15906218155) (lf 118761685926038) (lf 3391803) (lf 126458870415456))) (node (node (lf 1728661) (lf 102816283967642) (lf 6510288929) (lf 3285391)) (node (lf 121506840682651) (lf 1663051) (lf 129207784521898) (lf 95667980976156)) (node (lf 125356406571176) (lf 12470404365078758056002) (lf 3350935) (lf 16107618416)) (node (lf 97318524510375) (lf 119311441666201) (lf 3293509) (lf 133056611369066)))) (node (node (node (lf 110511187435657) (lf 132503030833297) (lf 990912328639266970) (lf 3293523)) (node (lf 14429659287) (lf 175925887369248) (lf 1876195) (lf 3506557)) (node (lf 10551960966121102983182) (lf 6241755211) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 32438747504683) (lf 5973385237) (lf 3178785) (lf 16107044931))) (node (node (lf 25840603750411) (lf 16308953267) (lf 6241755165) (lf 3375457)) (node (lf 1269787) (lf 1630279) (lf 127558852591782) (lf 117657408552976)) (node (lf 2214830097) (lf 6375989319) (lf 2007157) (lf 1876003)) (node (lf 128655344107691) (lf 52232641470535) (lf 3359023) (lf 128657222615126))) (node (node (lf 79724190736521) (lf 33539064487963) (lf 6510338127) (lf 3539303)) (node (lf 120409073885339) (lf 126458200129735) (lf 58830516477995) (lf 13825671246)) (node (lf 1008894837687255184) (lf 6510190609) (lf 208914994659388) (lf 131953073193006)) (node (lf 12684992653) (lf 1777753) (lf 3350935) (lf 15435874405))) (node (node (lf 1466523) (lf 499771) (lf 15101272225) (lf 3482023)) (node (lf 121506572181645) (lf 58829979639883) (lf 7315742765) (lf 113260167282716)) (node (lf 1324114368157466630) (lf 133605092925651) (lf 3383707) (lf 117660227125306)) (node (lf 96768768655502) (lf 1008925627905638552) (lf 3342663) (lf 96768768655502)))) (node (node (node (lf 2885804043) (lf 1080961229026295952) (lf 1810525) (lf 3424599)) (node (lf 12282224791) (lf 811075) (lf 1892455) (lf 3408255)) (node (lf 88521357615247) (lf 7315628109) (lf 64329148555315) (lf 15369224222)) (node (lf 58827831894059) (lf 16443416787) (lf 3195173) (lf 123159127523406))) (node (node (lf 43432789794823) (lf 12685058197) (lf 123709890977949) (lf 3514795)) (node (lf 50031738724379) (lf 56630687948871) (lf 7047274569) (lf 15369109520)) (node (lf 10625756950164884652048) (lf 113813078204559) (lf 958549) (lf 16241279011)) (node (lf 7315234859) (lf 12617996333166656798742) (lf 3522863) (lf 14630559834))) (node (node (lf 720655664502898824) (lf 1414163272302936090) (lf 6376087583) (lf 3309929)) (node (lf 14698373275) (lf 7047028807) (lf 1630361895557480490) (lf 1245285)) (node (lf 811043) (lf 12396644405983100600336) (lf 1966304) (lf 13825917006)) (node (lf 1433647) (lf 6510288983) (lf 3473729) (lf 16107044965))) (node (node (lf 18522734613) (lf 499757) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 8117414157133615939732) (lf 99740291179273090748661770) (lf 110016382146554406048989228) (lf 10469810204)) (node (lf 127005875364007) (lf 16309199059) (lf 3293463) (lf 15369453626)) (node (lf 3288719377) (lf 1794139) (lf 3342667) (lf 3288719377))))) (node (node (node (node (lf 1543626759) (lf 7583703057) (lf 12765570287955625001034) (lf 3211601)) (node (lf 99516339658901) (lf 103916332548252) (lf 133056343867619) (lf 3187075)) (node (lf 18144022454295) (lf 129207314800843) (lf 1080994218402152620) (lf 133051376877596)) (node (lf 11879653543) (lf 1089990970954121427) (lf 3522845) (lf 13825065027))) (node (node (lf 95118293082253) (lf 12282405043) (lf 6241869909) (lf 3473755)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 10201726992)) (node (lf 87971601760398) (lf 14832738445) (lf 1666395090623021106) (lf 11677319203)) (node (lf 90068884532266470469812234) (lf 14832803989) (lf 3162407) (lf 131955220676686))) (node (node (lf 113811198713999) (lf 12282380454) (lf 1008927827197329612) (lf 3309923)) (node (lf 10404368998033204142090) (lf 98531217785703672605851654) (lf 132506789159081) (lf 10470227996)) (node (lf 123705863954585) (lf 7583948877) (lf 958553) (lf 117659421818926)) (node (lf 11879686315) (lf 118211661586583) (lf 3309875) (lf 133055537627226))) (node (node (lf 1237141) (lf 103366643826858) (lf 6510321753) (lf 3539307)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 129758144512170) (lf 16241590386)) (node (lf 1482925) (lf 63227757764691) (lf 3260675) (lf 1876150)) (node (lf 1360113478899417102) (lf 119311441764505) (lf 3195205) (lf 131956831289446)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 121510733439179) (lf 3342673)) (node (lf 152837887811590) (lf 499745) (lf 860261) (lf 3416479)) (node (lf 52229017165839) (lf 128657491869899) (lf 62129722695729) (lf 102265185058846)) (node (lf 15637815465) (lf 5704933397) (lf 3473695) (lf 1876035))) (node (node (lf 1171471) (lf 16308936883) (lf 6510321741) (lf 3293533)) (node (lf 972861642219094152) (lf 1876173) (lf 127008828350631) (lf 12214992912)) (node (lf 53328528793629) (lf 5302214727) (lf 134156727763122) (lf 14362001443)) (node (lf 129205167055019) (lf 48934106587207) (lf 3244331) (lf 14362124374))) (node (node (lf 113261375783055) (lf 100617260679318) (lf 1008927826794610844) (lf 3424615)) (node (lf 120407194837147) (lf 127008023109831) (lf 59930565173323) (lf 1491096)) (node (lf 123705863938193) (lf 6510206993) (lf 7852499005) (lf 15369355310)) (node (lf 12685025453) (lf 972895731106496662) (lf 3473723) (lf 128657893703776))) (node (node (lf 1269911) (lf 1548349) (lf 12986944728738600517664) (lf 3375473)) (node (lf 121506572230797) (lf 50033081294923) (lf 1941613) (lf 12215091228)) (node (lf 1368103) (lf 12470512451469814947906) (lf 3482023) (lf 16241836146)) (node (lf 96218744414351) (lf 123709622493337) (lf 3342661) (lf 133057014022256)))) (node (node (node (lf 109962438246537) (lf 132503030800529) (lf 120960977617050) (lf 3342675)) (node (lf 100615985504407) (lf 581699) (lf 1908965) (lf 3539325)) (node (lf 10551960966121102950414) (lf 761933) (lf 16175177905) (lf 119857371365406)) (node (lf 58827026571307) (lf 7852499029) (lf 3293473) (lf 16241279043))) (node (node (lf 43432789794827) (lf 16308986035) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 17044376608779) (lf 47834058006599) (lf 127008761233574) (lf 119856431841296)) (node (lf 53328528777233) (lf 5302181903) (lf 958579) (lf 15435874339)) (node (lf 1417261) (lf 47834326425623) (lf 3408175) (lf 131955757547606))) (node (node (lf 97316511015053) (lf 33539064422427) (lf 6510338079) (lf 3178857)) (node (lf 12550660251) (lf 1646665) (lf 1630362445917470794) (lf 14362542166)) (node (lf 319523) (lf 7584096329) (lf 208914457788476) (lf 133052584837166)) (node (lf 15906349229) (lf 53332287348821) (lf 3375425) (lf 15436914790))) (node (node (lf 1728667) (lf 4094124077) (lf 123709823844512) (lf 3539313)) (node (lf 121508719730829) (lf 50033081278475) (lf 7584194637) (lf 117658213859356)) (node (lf 100617059377319) (lf 14430150867) (lf 3277077) (lf 119859250413626)) (node (lf 96218677297294) (lf 977398781112287384) (lf 3162443) (lf 96218677297294)))) (node (node (node (lf 5033287691) (lf 1466419) (lf 53332555817045) (lf 3490135)) (node (lf 14429708439) (lf 630857) (lf 57731273482311) (lf 3441023)) (node (lf 88521357582479) (lf 14832738507) (lf 64329148424243) (lf 126454441230366)) (node (lf 58827026554891) (lf 14295916693) (lf 3227941) (lf 13825253454))) (node (node (lf 43433863536647) (lf 16443220149) (lf 121510733455517) (lf 3539297)) (node (lf 32437673615371) (lf 47834057990151) (lf 7584161865) (lf 126453501706256)) (node (lf 88521357631641) (lf 13893189830) (lf 134706483601589) (lf 12215238702)) (node (lf 4094042157) (lf 12617996332616565440534) (lf 3211569) (lf 15369715802))) (node (node (lf 792713258540826760) (lf 1414162721943142426) (lf 6376054863) (lf 3342697)) (node (lf 981886983952629915) (lf 729161) (lf 130307900334283) (lf 1876120)) (node (lf 160535408902178) (lf 12396716463577138528272) (lf 3162371) (lf 14362787926)) (node (lf 26941189349391) (lf 5973401673) (lf 3506497) (lf 16108003440))) (node (node (lf 10537345173) (lf 499741) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 8117414157133615939724) (lf 99740291233316286277107722) (lf 132507057873101) (lf 15369207836)) (node (lf 100067236446375) (lf 133605361377491) (lf 3244315) (lf 126456320278586)) (node (lf 7583703087) (lf 52233044189267) (lf 3408207) (lf 7583703087))))) (node (node (node (node (lf 2617368583) (lf 11216124826914795126800) (lf 12765570287955625000986) (lf 3244369)) (node (lf 1237015) (lf 103916332482716) (lf 133056612303075) (lf 3219847)) (node (lf 18144022454287) (lf 119860593524939) (lf 1067481769849749676) (lf 10603487262)) (node (lf 11342766217) (lf 1744981) (lf 3359007) (lf 14362001475))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 6241869901) (lf 3490139)) (node (lf 720660063086346376) (lf 1679561) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 87421510402190) (lf 15906480269) (lf 133605898215603) (lf 1490979)) (node (lf 102816082665643) (lf 16443416725) (lf 3211559) (lf 133054732320846))) (node (node (lf 113811198828687) (lf 12282380438) (lf 1008927827197329564) (lf 3342691)) (node (lf 10404369013426366930954) (lf 118211393167559) (lf 1049465172316979368) (lf 10604445726)) (node (lf 123705863954577) (lf 6510207049) (lf 860249) (lf 119858445107246)) (node (lf 12684992683) (lf 118761685926086) (lf 3326259) (lf 15033213024))) (node (node (lf 1269909) (lf 103366643826842) (lf 53332555800609) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 1876141) (lf 63228026200147) (lf 3293443) (lf 15436529766)) (node (lf 1360113478899384334) (lf 123709622509769) (lf 3227973) (lf 133056342933606)))) (node (node (node (lf 4765048839) (lf 132503030849705) (lf 121510733373595) (lf 3162451)) (node (lf 10671562903) (lf 4094042145) (lf 893029) (lf 3441021)) (node (lf 17044242358287) (lf 1679437) (lf 7584194609) (lf 10603749406)) (node (lf 1044931881915957384) (lf 6241853525) (lf 3490079) (lf 15435874371))) (node (node (lf 17043571204107) (lf 12550856883) (lf 6510321693) (lf 3342685)) (node (lf 972865490711134344) (lf 1876181) (lf 127558852821190) (lf 102264245534736)) (node (lf 2214846481) (lf 6375989323) (lf 1099011914909499570) (lf 14630469667)) (node (lf 102266259734699) (lf 48934106587159) (lf 3309867) (lf 15369683030))) (node (node (lf 1187857) (lf 1531963) (lf 6510338139) (lf 3457383)) (node (lf 12550643867) (lf 117661570236615) (lf 59930565173291) (lf 12483493946)) (node (lf 123705863905425) (lf 7583948817) (lf 208914994790492) (lf 126455514972206)) (node (lf 11879686285) (lf 118761685827734) (lf 3506491) (lf 131956428636256))) (node (node (lf 1466519) (lf 4094124077) (lf 15101305049) (lf 3408241)) (node (lf 121508719730843) (lf 58829174317131) (lf 7584194667) (lf 102265050841116)) (node (lf 56628003266567) (lf 12470512453668838203458) (lf 3514795) (lf 12482797626)) (node (lf 96768768688294) (lf 123709622395033) (lf 3162439) (lf 96768768688294)))) (node (node (node (lf 109962438312073) (lf 1080961229026328744) (lf 120960977551514) (lf 3359063)) (node (lf 118208171548823) (lf 614467) (lf 1941733) (lf 3359103)) (node (lf 10551960965571011592206) (lf 893005) (lf 132506990739632) (lf 123155906297886)) (node (lf 58827831877675) (lf 14564368595) (lf 3326241) (lf 117661569302606))) (node (node (lf 43433863536651) (lf 12685058227) (lf 123709890978005) (lf 3440993)) (node (lf 32437673631771) (lf 56630151028807) (lf 1908841) (lf 123154966773776)) (node (lf 6509830173) (lf 52232104534031) (lf 7852679253) (lf 15704342563)) (node (lf 3288703019) (lf 12617996333166656897094) (lf 3457327) (lf 133055269191766))) (node (node (lf 88520417992841) (lf 1414163272303001642) (lf 6376087639) (lf 3211625)) (node (lf 14698143899) (lf 598087) (lf 1630362445917470762) (lf 14630977626)) (node (lf 352291) (lf 6510157841) (lf 3129438) (lf 12483739706)) (node (lf 15906218125) (lf 5973401685) (lf 3408193) (lf 15704342629))) (node (node (lf 1728691) (lf 4094124061) (lf 1859683) (lf 3359091)) (node (lf 6936696433977169445004) (lf 58829979607051) (lf 7584194605) (lf 119857237147676)) (node (lf 127005338443943) (lf 133605361361107) (lf 3211543) (lf 123157785346106)) (node (lf 1450033) (lf 1008925627905540248) (lf 3244363) (lf 1450033)))) (node (node (node (lf 2885902347) (lf 168229171781666) (lf 53332555817037) (lf 3359067)) (node (lf 14429905047) (lf 696393) (lf 57731273482279) (lf 3473791)) (node (lf 720663361889681550) (lf 15906480331) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 58827831861259) (lf 14832836821) (lf 3260709) (lf 15369617486))) (node (node (lf 43433863667727) (lf 1098981675319574676) (lf 121510733389981) (lf 3162467)) (node (lf 50029859659787) (lf 56630151012359) (lf 13282160193960349040712) (lf 128652524994576)) (node (lf 88521357631633) (lf 13893189774) (lf 134705476960436) (lf 102266258800686)) (node (lf 3288702989) (lf 119311441748167) (lf 3244337) (lf 126458467762266))) (node (node (lf 792721505079378060) (lf 103916399648939) (lf 6376054815) (lf 3359083)) (node (lf 1286173) (lf 860233) (lf 130307900137643) (lf 15436284006)) (node (lf 1417385) (lf 12396716473472743178256) (lf 3187075) (lf 14631223386)) (node (lf 26941189316623) (lf 6510288981) (lf 3522881) (lf 16241279077))) (node (node (lf 12147957909) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 132507057873069) (lf 126454307012636)) (node (lf 126455515512999) (lf 14698602707) (lf 3293467) (lf 128655343566906)) (node (lf 62125695688721) (lf 51133398278219) (lf 3457359) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aaa3f7c37d078d 0x128a3f8c20503fa 0x12923f9c2950536 0x7923fac15502b6) (w 0x1a6432447f78062 0x161e34c85868ff3 0x4423fdc6990ba9 0x1b413347fd8182)) (q (w 0x2006022833e8fff 0x99a2efc5710bbd 0x1a0c34048038166 0x201606087768d03) (w 0xac2403c481095d 0x1a642d9480987d6 0x203625c85489017 0x203e3df80c10ef9))) (q (q (w 0x15bc408c6a10aad 0x205608a88138b1e 0x205e2b986970aad 0x1a6434b48198cfe) (w 0x19fa40dc5570c66 0x12e440684a30ff2 0x172634c85c8903b 0x5742f586310b41)) (q (w 0x15b4327481f854a 0x5f2411c4a91043 0x206440648258466 0x16ce3fd85b29033) (w 0xcf2413c3050821 0xb3419e48298566 0x20b60c484c89057 0x91a417c37d0821)))) (q (q (q (w 0x20ce04888318466 0x14c441ac4ad0499 0x15c42c848378466 0x20ee0c884e49073) (w 0x91a41ec1ad03e9 0x202c336483f8462 0x210e11882649083 0xd02422c2710e05)) (q (w 0xacc1db48478566 0x49403681229093 0x213604382469097 0x1ea2427c16d0499) (w 0x1052428c44f08a2 0x115c3dc485381ae 0x44a428c8510f56 0x215e09888558182))) (q (q (w 0x1c5242cc1790489 0x1c5a42dc44f08aa 0x216e42d87b908b6 0x1c3442ec19b03c9) (w 0x4c409786b690bf 0x218e0a3812490c3 0x16642e0c6850b81 0x49a432c15d0442)) (q (w 0xe8429448678142 0x131a434c3730796 0x200a435c2e30956 0x17242ea480384da) (w 0x21be33e85e690db 0x18ae21a82a50c56 0x18d2438c17b0961 0x482439c68b0d1a))))) (q (q (q (q (w 0x21d63848745012e 0x48404a80970eb9 0x21e6023812290ef 0x21ee39e80470eb5) (w 0x177443ec63b0c71 0x17fe33985fe90ff 0x175a300c63b0c01 0xa4c440c68b0d1a)) (q (w 0x221622b87149107 0x173a443c6990c3d 0x1a342e545cf8ade 0x173e2e786269113) (w 0x222e06780d10ee9 0x155a446c8870d11 0xf94404488f8d3a 0x1d1c02387989013))) (q (q (w 0x116422e87a89123 0x22562b685b69127 0x1eaa44bc5db03ce 0x1d2244cc45308ba) (w 0x1d1244dc79b008e 0x226c2288797008e 0x1d1422887489137 0x1c4422f8796913b)) (q (w 0x118422e8712913f 0x115c3af489f913e 0x35c3d448a18eba 0x1ef2451c45908ba) (w 0x962452c7c9089e 0x1a0c30d48a7843a 0x185a2c5c58b1153 0x19cc34f48ab8d32)))) (q (q (q (w 0x16de2ab85b7115b 0x9322ddc5710b75 0xf6c3ae48af82f6 0x1a3434548b18ec2) (w 0x15be2b7858e9167 0xa922c7c7af02d5 0x15ac2d148b58bc6 0x1cc132456b82ba)) (q (w 0x23c09045a384d2 0x1c5a45cc0d5116f 0x14aa45dc45f08a2 0xa4a45ec4930932) (w 0x11443b9487f90fe 0xdfc1e548bf8eee 0x230e0d684e89183 0x1392462c047024d))) (q (q (w 0x225c14948c78902 0x232606b8120912f 0x1864465c68d0c41 0x233e2408530919b) (w 0x1632468c2cd0681 0x130c25948d38bfe 0x117c3a248d582ee 0x1241a048d78e12)) (q (w 0x1c6c22f87ae8093 0x1d0c230870891b3 0x2216442871291b7 0x221422f845b0f51) (w 0x23760bd81f4910b 0x1a5a46fc3690f7d 0x1fee2ab82930ff6 0x9c437f48e184fa)))))) (q (q (q (q (q (w 0x9c43c148e38efa 0x9f437548e58e0a 0x23a625c84a691cf 0x22ec3d584550e25) (w 0x23ae23c871e9177 0x11e43e648ed8e46 0x1c6c22a87c891df 0x124c24c852891e3)) (q (w 0x140e281851691e7 0x23d61f283750795 0x1df438e80b70dfd 0x1a8631d86a091ef) (w 0x24447cc22f048d 0x15b62b6867091f7 0x1ee2338c3db0e89 0x197a47ec6f90852))) (q (q (w 0x23fe33f865f8d32 0x240613b819b04b5 0x19ea420c8410a25 0x1a6433b467b8d06) (w 0x240e09e81208cef 0x1354482c65f0d11 0x24260648120920f 0x1ee2283c4970a0d)) (q (w 0x1572485c79b08b2 0xc2cc890d8d0a 0x6540ce890f82ba 0x24463468678833b) (w 0x192a489c19b03d1 0x52325c6790d1a 0x16cc149401585d2 0x7ec13985b383ca)))) (q (q (q (w 0x5b410e82428cf3 0x157c2ae80028487 0x157e459866e8abb 0x6ca48ac5350a45) (w 0x1a342da4917838a 0xe6422649198b96 0x21b6436825a889b 0x246e3b084530eb5)) (q (w 0x242c22784530f31 0xf2615983c89217 0x12122b8c5710ba1 0x172434444858926) (w 0x247e182833e923b 0x24863cd84510f2d 0x248e44c8851060a 0x1c42492c3590f49))) (q (q (w 0x1c5a493c45308aa 0x249e493879b08c2 0x1e5a494c1ad03e1 0x115436c492b867e) (w 0x1154385492d8d8e 0x35c20c492f8ec2 0x248644c89209263 0x1062420c84103c9)) (q (w 0x482499c0db06fe 0x1a142cc493580e2 0x1c2249bc15d0c1e 0x105249cc74908aa) (w 0x19cc331493b81b6 0x7c22e6c5cd0cc7 0x7c249ec1c7039a 0x173412d493f830a))))) (q (q (q (q (w 0x1a34330494189b2 0x96c2e684d68cc3 0x250e2b882568b9b 0x25163ba844f0eed) (w 0x1efa4a3c0d701aa 0x1f024a4c7cb089e 0x183a4a5c7cd089e 0x25362f1860f8d0a)) (q (w 0x178c2fac6850be9 0x10624a7c2a505f2 0x7ec3604951860a 0x76c0fe89538ea6) (w 0x254e3f8895292ab 0x12ba4abc4ef0aa9 0xf8c15849598592 0x256e1e883cb058e))) (q (q (w 0x25761f382c7079d 0x4824afc6830c99 0x10e420b496188e6 0x259621c82b092c7) (w 0xac24b3c4390821 0xc744294969873e 0x25b606b812692d7 0xac24b7c06d0829)) (q (w 0xac24b8c3e307ce 0x10c3f849738732 0x25de21b896492eb 0x8624bcc68d0c31) (w 0x155210cc21b02be 0x198c26c421b920e 0x25ee0be84b0920f 0x4844bec073048d)))) (q (q (q (w 0x15524c0c09b12ff 0x178a2b9c5730d12 0x24361528003121a 0x1e5a4c1c23d0a7d) (w 0x2616449879908ae 0x1d124c3c23104d5 0x1dd24c4c74308ba 0x1d1a4c5c77308ae)) (q (w 0x1b5a4c6c74508ae 0x48a4c7c6d508ae 0x124c2414991828e 0x1d0c22987488907) (w 0x21fe43f846c9327 0x111e22382ab0891 0x14a2224c37d0795 0xddc20a89958746))) (q (q (w 0x26660a288b8932f 0x1d0c4cdc3050679 0xacc240874f0576 0xf2c1d0853e933b) (w 0xc7420a499f8a5a 0x8c429849a18832 0x269625684849347 0x16224d3c225048d)) (q (w 0x206c23649a98d1a 0x26ae465869a9037 0x10844d6c557080a 0xbd448649af889e) (w 0xc2420849b185da 0x10142b9861e9367 0x187e27784d48ae7 0x18824dac2e5002d))))))) (q (q (q (q (q (q (w 0x21bc30349a99352 0x2432437c35b054a 0xfb415849b786c6 0x2e420449b987de) (w 0xa3423649bb85e6 0x8e411e8264937b 0x270605b8110937f 0x18a4e1c13f1095)) (q (w 0xb341e849c5802e 0x27262108408938f 0x145a49fc93f03e9 0x272e27f84e5038a) (w 0xbec2b485d30bf5 0x50c09249cd8006 0x274617f833e939f 0x49a4e9c2310a55))) (q (q (w 0x275e06b89d5813a 0x13224ecc0cd0245 0x276e29e816b09fe 0x9a24eec34b0e91) (w 0xd2c3a949df84da 0x5e426184b093c3 0x2796210881a93c7 0x1a862ab86a10c39)) (q (w 0x11b2409c8130ff9 0x1a6c2ab49e78c6a 0x27ae217881a93d3 0x27b6345868d0d35) (w 0x27c62a789ef8aae 0x1b2a2f6c5ed0549 0x18d423681290156 0x10842a7868b0d1a)))) (q (q (q (w 0xe9e29983a1074e 0xeea31ac42108d9 0x153c043868b12f2 0xe9e2998421074e) (w 0xf2a345c6890aa1 0x27ce1d08979813e 0x22b62ab88ad0c9d 0x1d4c25c89f58946)) (q (w 0x27cc119852c93ef 0x27e609889e493e7 0x14b44fdc06f0795 0x27fe34f855693fb) (w 0x1cf24fbc9f70e9d 0x21cc2a749f393e6 0x280e139873e9403 0x27cc502c2d30679))) (q (q (w 0xf1c1f286ca93e7 0x282631d861c940f 0x282e2ab89ed0aa9 0x1cf4118873f04e6) (w 0xaec1d3852d0842 0x1d1433884ed08b2 0x11dc2ac89f6941b 0x27d2508c529141f)) (q (w 0x12e40e584eb08ee 0xaac3a687530a12 0xaec3a184590ab2 0x281c3a28a0d0e92) (w 0x1d1c4f9874305a2 0x15c435149f38e9e 0x14b2503c55704ba 0x106420883a300e6))))) (q (q (q (q (w 0x8cc39e49f393e6 0x1374509c531141b 0x285640c875289bb 0x1d0a26ec4dd13e5) (w 0x48438449f38696 0x28660a78474942f 0x27a24eec9dd0e85 0x27b42a84a1b8d1a)) (q (w 0x1a4c2aa49ed8aae 0x962349c6390c76 0x99439f4a1d84ee 0x12c40bc873c943f) (w 0x1d4c27f816b0986 0x5f2510c74d0696 0x12044ed84b10482 0x57c2ac85088483))) (q (q (w 0x1d0c51087490482 0xaac1e383cb059a 0x14c41d0853d0e9a 0x90626e84810a52) (w 0x57c4ed88250961 0x19c41d348258902 0x12bc15985590e92 0x2094284816b0986)) (q (w 0x1d1c1208745131a 0x14f43a682ab09da 0x137424085290a62 0xe9e03989968483) (w 0x137424085310482 0x137616883c68483 0x209635580430e11 0x27ca4edc3d3078d)))) (q (q (q (w 0x27c1234a21940a 0x289611a81ae9447 0x155c22d89750e11 0x19cc336869f0a26) (w 0x128c324864f0d32 0x289427584770972 0x1cf2324c74f0ea6 0x14fc0b0817f048a)) (q (w 0xacc32489758a5a 0x19263a6833d067e 0x3f2513c2390a7d 0x3043758709027e) (w 0x9643f884290166 0x1a242e885130aaa 0x1a8c34c85e10cda 0xa0c13985570d2e))) (q (q (w 0x1cf411382310e7e 0x1d4c193821d0972 0x19243a184590e9e 0xc7c27e83230a02) (w 0x13b4120874d0562 0x1a5e0bf82448c93 0x1d34120864912e9 0x9140b0817e8c93)) (q (w 0x28a6208874692eb 0xac4191831f0c92 0x13aa324c74d0482 0x19242408531144a) (w 0x904158831f0a02 0xe0450242418e9a 0x9b41398a1e8c93 0x27cc3248240943f)))))) (q (q (q (q (q (w 0x1baa324c7530e92 0x9b405980e101f6 0x18d42aa84070252 0x1a0c31986890c46) (w 0xedc30b861b0d32 0x19c450287430576 0xdcc1ce83990e8a 0x192427e82b10842)) (q (w 0x9041b084ed0e9a 0x3863a4844f0e9e 0xc7c1cec37b0561 0x38607082410e9a) (w 0x13f43a9837d1441 0x1d1c1bb82b1063e 0x1d243a6824101c2 0x53c1a786aa81c3))) (q (q (w 0x19260a786ca8c6b 0x19b42898a218fe2 0x18fc34285e2944b 0x14ec23f85e3854a) (w 0x194440684a30692 0x187434c863b0cfe 0xaec25c83b70c2e 0x11d431a86ca8c3b)) (q (w 0x262430e83d30c6b 0xe043a28a050e86 0x1d04187831f0646 0x132c28c874b0e4a) (w 0x1d4c070824106c2 0xe74120461d8e9e 0x3842ac874d0c3a 0x187625c84a281c3)))) (q (q (q (w 0x91a515c14f0d55 0x6bc2754a2d80e2 0x1406158831f0a02 0xa92517c0770a55) (w 0xb3c25745e78bce 0x12d2519c4b71463 0x172a416c4af105a 0x286e12d85cb9436)) (q (w 0x14fc51ac23d04cd 0x140403a80770a56 0x3843a684810482 0x2812070c24106f6) (w 0x140615882418602 0x26c409080b30811 0x28e61818966946f 0x10224eeca0513b9))) (q (q (w 0x20a42514a3b8182 0x155c34e86830c9a 0xac418084e308ee 0xfe251ec0e10e9a) (w 0x28fe1e383d10132 0x1d2425c844f1479 0x14b40b2853e947b 0x268406d8073035e)) (q (w 0xc042748a3d0e8e 0x28f63a682b101c2 0x27ca2f5c5eb0549 0x1d4c3a78749147a) (w 0x28f61f486ca93e7 0x2906384809d0796 0x1d1a521c45b0aad 0x1a7c5208a4312ce))))) (q (q (q (q (w 0xacc251864f0ce6 0xc04271833d08ee 0x193e3a787530972 0x14c2339c4770a51) (w 0x137234fc529144e 0x3844f9864f147a 0x27d2327c74d0562 0x115c28087430576)) (q (w 0x11dc3a787530972 0x193c3a2874d0d3e 0x104421c89dc92cf 0x193c4b387470606) (w 0x193e3a9874d0562 0x2092096c12d08d9 0x1b2a412c1310272 0x27761e589678126))) (q (q (w 0x20c4cf49f387a6 0x21c11a80790dd6 0x45439f80b30172 0x113c3a688570226) (w 0x215e41f873c8107 0x57c0e284c70a2d 0x1c2404e8857035e 0x18f42f085910106)) (q (w 0xb441289f308da 0xc042748a05067e 0x193c3a682b101c2 0x20e3a48421089e) (w 0x21d438480c90dd5 0xea40948131026e 0xf4c1fc881b0b23 0x28da42bc74909ba)))) (q (q (q (w 0xd1c1b180870016 0x19341db83bb0952 0x1a0c38486210c36 0x1a7409481310d1a) (w 0x1d042ab881b0d36 0xaec227874b0e4a 0x1d0c42b87450ce2 0x1d2422784210106)) (q (w 0x1d3434f84770e9e 0x267a041c64f0ab2 0x1cc03681af02ca 0x38427489a101b6) (w 0x1d1c3a682b10606 0x253415246218106 0xe34346c36f0c9f 0x128c07283b70976))) (q (q (w 0x1a6432885850c2e 0x18f4319863b0bc2 0x1d0c23682bb0c72 0x1d1450289890ce2) (w 0x1d2413e81370c42 0x106c21f84390dd6 0x1d044d084110166 0x11dc18785190e96)) (q (w 0x20c3a3830309c6 0x1d3c070874d0562 0xe3631d86268107 0x16161318a070e7d) (w 0x137230bca150e9d 0x264c4c4862187c6 0x18e604d81208c4f 0x30437587090282)))))))) (q (q (q (q (q (q (q (w 0x9cc12c80b30176 0x174439e82310e7e 0x8742ab86a30bc2 0x178618384e28ba3) (w 0x91234cc0d50241 0x1934252873d02da 0x11dc2ab869d0d06 0x1d4c25c85d10a62)) (q (w 0x1c222e8c74f0ab2 0x91c365809513f2 0x1d243388a0d0e7a 0x172c12c45d18ba2) (w 0x1a6e40486ca8b97 0x20c155874d13fa 0xe844ee48578ba2 0x17462e8808310ae))) (q (q (w 0x209c3a182bb1421 0x281242bc74f086e 0x1a3243ac743060a 0xedc25184bb0686) (w 0x1a74341861b0c9a 0x1d2c3a085570576 0x21d430dc3870a32 0x11dc42b87490ce2)) (q (w 0x1d1c3a780830a52 0x11d2326c7450ba2 0x1d4a341c34f1456 0x20a31ac5590c6a) (w 0x1a362e8874f0c36 0x139410e81910b09 0x19c434684770a62 0x2cc3a186350e92)))) (q (q (q (w 0x19341d18415104e 0x17443a3808301c2 0x186c3a145858e8a 0x215c41384770e92) (w 0xf4c1d0839f0a52 0x20c3a787450b0a 0x13722c2c5d10e8e 0x1a6c26e461b904e)) (q (w 0x27f231ac2ab0e9a 0x161431a8827073e 0x18d604185d10e8e 0x18d41d083a30c35) (w 0x20c2e887470b0a 0x209c21b87488b0b 0x17463a2898d08a2 0x113c3a383051261))) (q (q (w 0x256a30dc7491272 0x189c2e8861b12ce 0x20c155874d0b0a 0x161605984068107) (w 0x17462ab89ab080d 0x28c433884b70a91 0xe9e1d385308c37 0x284a31ac2cd078d)) (q (w 0x20e041864d8902 0x1a36041874d0739 0x21aa00bc187002d 0x126429f469d892a) (w 0x132624a84c88a7f 0x1412284c4970a11 0x12542634505892e 0x215e1d18982898f))))) (q (q (q (q (w 0x12fa0d1c1570345 0xa5c17e44bf891a 0xbee14b82fa85fb 0x69217cc29705f1) (w 0x56411041a582ae 0x87e0ac821e8443 0x13ea0b8c15502e1 0xa641b744fb891e)) (q (w 0xdae14c836a86df 0x6821b6c29906d9 0x5540b941a182ae 0xb1614a82c482e7) (w 0x11f2161c2950585 0x56c23d447d82b6 0x11fe0ad847e88f7 0x23d2435c89b1175))) (q (q (w 0x116c3fe48758126 0x226e22789c88ffb 0x2732432c15910c9 0x55c0ce48f5852e) (w 0x24e614b89b0833b 0x26da4a6c44f13c9 0x159c00149838532 0x15a62b480028acf)) (q (w 0xa2b0c5610005 0x159400145638ac6 0x15962cc815c8007 0x5722ccc59b02b9) (w 0x167c0ae459b8b3a 0x5762d0815c8b3b 0xa922cfc5e50549 0x1a8c2ab42a58bd2)))) (q (q (q (w 0x160e31d85828aaf 0x17ba2d0c6850c7d 0x1a142d245e58d0a 0x16ae34285aa8b4b) (w 0x16622b0c6870ac1 0x1a1c2cf45998d0e 0x17a633e86408b3f 0x166a2b1c67d0ac5)) (q (w 0x19f42f3459b8cfa 0x17be33586428bcf 0x1962304c66b0c11 0x19ac001463b8cd6) (w 0x1676335859c8007 0x15ea152c66b0549 0x18c42bf457b8c62 0x165631885948aff))) (q (q (w 0x182a2fcc6310bf1 0x18c4309460b8c62 0x18b6318862c8c27 0x17aa2b3c6310acd) (w 0x174c2cb45eb8c62 0x16c62e985b08b2f 0x15a22e3c5d30b8d 0xa6c23e45698ba6)) (q (w 0x11ee14d847a88fb 0x11f223fc29b08fd 0x122c23d447d8916 0x11fe245847e88f7) (w 0x1a72243c493090d 0x126442b45d38312 0x18fe44c886a8c63 0x19061ee83d70bd5)))))) (q (q (q (q (q (w 0x11fc4548645076e 0x1d2c2ac89f7111e 0xd8426585190e82 0xaec041868d061e) (w 0x26343a285010e86 0x1a34155874f0e9a 0x190c1c080828c87 0xef408783388c87)) (q (w 0x232c45485ff0816 0x19664f4888f13fe 0x26241818a0f09c5 0x1d1428084e3133a) (w 0x1d34321837d0606 0x1a34155808301c2 0x6bc03a82668a03 0x14ac29f8165047a))) (q (q (w 0x1d341ce82ab00ee 0x38424088c70106 0x2ec50e439d8a02 0x144c14585508a03) (w 0x27fc4f4856d1166 0x26344b388688c87 0x14cc25c84ef0c86 0x120c2ac85290ea6)) (q (w 0x1d443a682b10e9e 0x289423a466b873a 0x1d4c27784b9102e 0xdcc1cb898d0ab2) (w 0x1d443a7866b0732 0x19ae3a682b1073a 0x19ac1d3c377074d 0xe74241874d0562)))) (q (q (q (w 0x19f616e881e8cd7 0x6c2342c4bb103d 0x1a1e1358267038e 0x205c2ea468d80ea) (w 0x154c40184068d3b 0x205c4f486891196 0x215e12a84d88d47 0x12e43218533145d)) (q (w 0x21a41c0898c90d3 0x15643a9869f09de 0x1d443a784830e9a 0x21a633582ab073a) (w 0x2812435c8171449 0xf4c1db489985fe 0x20444358a0908ea 0x22643a189890576))) (q (q (w 0xd841be84b90e8a 0x156434f875309de 0x19ac15588690872 0x1d443a784830e9a) (w 0xe644ca466b873a 0x14ac1cd853090d3 0xce446981129327 0x2656059812291a7)) (q (w 0xcf24cfc1130e11 0x18d43a149ab8616 0x187c33189fe9363 0x1d1a4dbc7510ea6) (w 0x262422c83731366 0xdcc4c649c98e86 0x241430f49cd86ee 0x239c23b82f30aaa))))) (q (q (q (q (w 0x10dc22088690e8e 0x190a4f2c4ef0836 0x14a45188533096e 0x1d4427789b708ee) (w 0xbcc4ee89f58ea6 0x1d0c4f289b30e8e 0x1d3415885590ea6 0x27761ce87510cd6)) (q (w 0x20b24fcc477136d 0x1d1c17989f9059e 0x1d0c3a6837706e6 0xe743a8866b0ab2) (w 0xf8c17989f493fb 0x27f44d989dd0e8e 0xe743a8874313ca 0x1d4c3a682b10cd6))) (q (q (w 0x239c50549dd8ab2 0x27f620d844113eb 0x454506c0890ad1 0x47441b873c941f) (w 0x12f42f68a0f0e12 0xcf419f886b005a 0x1d2c17582f105ee 0x15bc1c387250e82)) (q (w 0x15643a984ef1022 0x9ec2b542f18252 0x191c299855110d7 0x1d2c23b847d0a52) (w 0x205c34485190e4a 0xbac1788a289423 0x1d1423a8a11136e 0x13bc4fe849b0c6a)))) (q (q (q (w 0xbc62ac87510ea6 0xbc44fec3ed0d95 0x2846175833e85e3 0xa4a178c37b05e1) (w 0x27721bdc7f111ce 0x1d34158866b05e2 0x27944e442f1873a 0x26324e4c7510e86)) (q (w 0x27761cf84370c6a 0x214e4c6885311ad 0x277442983e30c69 0x1d4c17889cd1392) (w 0xac4335839d0ab2 0xad448642f18e9a 0x10a44dd49c9857a 0x19ce1b086729377))) (q (q (w 0x273620d844313e9 0x1bac47384291415 0x27960a586ca93bb 0x13bc4e6847513ba) (w 0x1d4417885590ea6 0x11dc51949cd873a 0x157e2af855093bb 0x14cc39f82350a59)) (q (w 0xffc2aa854f04e6 0xcf415983b706c2 0x27d617582f30e86 0x1a7c41683611091) (w 0x27d430f8a1388ee 0x204433088b31412 0x13bc3a6874513d2 0x20ac3a149f58ea6))))))) (q (q (q (q (q (q (w 0x27d250ac2eb05e6 0xbc4155866b147a 0xe743a889cd07a6 0x27d62b48614939b) (w 0x273250ec3610a59 0x21c08f49cd8ab2 0xbc13c890e823f 0x44c0888293000a)) (q (w 0x204440b856f0baa 0x13bc505402f92a6 0x282e3a8875312a7 0x91a512c91d04b5) (w 0x91a513c2330136 0x8c17c4a29843a 0x11f41a484d509ae 0x15ac32385fb0bda))) (q (q (w 0x155414984310406 0x1d043a586eb11ce 0x135217cc4ef0e4a 0x20b43a18477065a) (w 0xd841db82b3067a 0x1d4c277874d0822 0xbac50989b69457 0x19843a2874d1456)) (q (w 0x1d444088a0913d2 0x4a40a582f89427 0x284c1e984750d96 0x205c33088b30baa) (w 0x19ac24d851913d2 0x1d1c21c830f0556 0x15643a982f1139a 0x1c2217cc39d0ea2)))) (q (q (q (w 0xbac4fc4a13819a 0xbe41be84110d3e 0xaac1ce874d0ab2 0xbc44e687470872) (w 0xe761b0841485f3 0x2744e6c38107a1 0x116c3a18709059a 0x27e63a3898d08b2)) (q (w 0x262417f83830821 0xbfc06b88da9313 0x26241be89a10822 0xbc417c89f90872) (w 0x15bc08842f18cd6 0x27bc2a942f99022 0x106c46dc8e70cd7 0xac43aa85350882))) (q (q (w 0x1c224c4c2f10e9a 0x263422d895b013a 0x1d1c1cc89890c4e 0x189e3a682b1086e) (w 0x26c24fcc88d080d 0x26243a3898d08b2 0x10dc1cc839f0c4e 0x15ca313c74d0562)) (q (w 0x19424c4c4ef05e6 0x27e42a94651871a 0x153a4d8c2770176 0x22cc202851f099a) (w 0x140428e8406899b 0x87429145018aa6 0x14764f486a31222 0x11d2351c4ed09c5))))) (q (q (q (q (w 0x220c2a949f98c4e 0x220e29a842904fa 0x14240e58a1f0aa1 0x87423b85e109da) (w 0x287e1fd85230a3e 0x1422515c1331105 0x28de2758a338396 0x28844414a4189c6)) (q (w 0x27943754a218252 0xbc43aa89f91442 0x28c43a74a218ea6 0x290e10e884c9463) (w 0x1d3415889fd1441 0x291615a89389443 0x277628f89dd0a91 0x19a627d85eb0cd1))) (q (q (w 0x195c25f4a478386 0x15645104a498b32 0x292e1bc84149443 0x11e440688ff0c3d) (w 0xbe438448ff8a6a 0x1c2401786ea949b 0x1d043a581450296 0xbe35581290e4a)) (q (w 0x91c04380951499 0xf2a526c0b30e7a 0x293e1b8896f92de 0x2cc365814f005d) (w 0x13bc4f6402f882a 0xde401749ed8ea2 0x189c3a682b113f2 0x27f42ac8a210e8e)))) (q (q (q (w 0xf2a017c74d0562 0x116c384898d013a 0x26364c683750e8e 0x235c365814508e9) (w 0x214a4c6c98d149e 0xbc4c683e3072e 0xbe313874d0562 0x207a313c4291361)) (q (w 0xb12429c4f709ea 0x29022f9c5690be6 0xd841e5498d860a 0x10a405d85009363) (w 0x2e421484068a03 0x27f603b8a2c93f3 0x2cc510c21d04cd 0x188e33d8622945b))) (q (q (w 0x2906080806701f9 0x223c33d868113b9 0x1d340b549dd8c2e 0x294609b887e949f) (w 0x26b2529c64f06d9 0xcb420249ad85e6 0x27a445488cb076e 0x5b42584a55911e)) (q (w 0x296625f854894af 0x101252dc0970795 0xbac2024a5d86c2 0x20c240836109c6) (w 0x298629a89f094bf 0x1b2a531c4ef0a9d 0x1c41e345918b22 0x199c27d4a65879e)))))) (q (q (q (q (q (w 0x154c1a18a4694cf 0x1d043a585350a9e 0xf7c1f089e91166 0xb2c26084ae94d3) (w 0xce401d856894d7 0xf1c38482b3017e 0x17b4392874114b6 0x26b420483610686)) (q (w 0xf7c3658a6905e6 0x1d2c1e9867107c2 0xe34300834b0e82 0x26f42a94a699022) (w 0x22cc53489bd8a6a 0x29a640889e910fa 0x29a2536c09902f9 0xd0c5294a698842))) (q (q (w 0x29be3a0874b135a 0x26ba538c48114d5 0x11fc251832d06da 0xa942f586110c8a) (w 0x22cc2a785410686 0x29ce44789e912be 0x38253ac27b02b9 0x184c3224a7794e2)) (q (w 0x101253cc47d06da 0x29cc3a7436d86da 0x1d043a584ed14ee 0xf7c53787510eaa) (w 0x128a539c3e107b6 0x1d3c53bc32d0a8e 0x26bc4af88cb14be 0x20c1b0888f13d2)))) (q (q (q (w 0xc3c2f5864508fe 0x1d3404183730562 0x1d443aa87410e96 0xf841ed83df14de) (w 0x29dc1b64a5f94e6 0x232c1a182a50c22 0x11dc44789e912be 0xa9c53885e10e9e)) (q (w 0x29bc3a88a7314be 0xfec19587410e96 0xf7c1ed83e10eaa 0xdb6534867113c2) (w 0xdb452fc5911035 0x29ce240869e94df 0x157420480190671 0xeec254800b1272))) (q (q (w 0x17ac45a864508fe 0x257c46586010686 0x223c4f488111152 0x29de15d8a5506c6) (w 0xaa416a8a730e9e 0x1d2c3a684cb01c2 0x29a43aa87250e82 0x29bc3a28a5506c2)) (q (w 0x1419c4a7b86da 0x260c53ec2bd0776 0x136400f83470686 0x232c33086010812) (w 0x223c4f488111152 0x13b453d875105e6 0x1d1452a87250e96 0x1d3a53dc36d14de))))) (q (q (q (q (w 0xb542f08a770902 0x1d2c2658083054e 0xfec19587250e82 0x29de52a83610eaa) (w 0xce426d82bb08f9 0x29f42ae8019003e 0xd0c2f588b50c8a 0x19843008409068e)) (q (w 0x27a440888a91196 0x29dc3a882f3111e 0x1d1452a836314f6 0x1c943a0874b14de) (w 0x138a1b1c36d14d2 0x10841b1436d8902 0x295604c83ce86c7 0x1d043a583470549))) (q (q (w 0x29be2f58a7494d3 0x14d42a485510976 0x10b4534861106de 0x1c943a0874b09da) (w 0xe2c4f488b30d02 0xaec44788a9076e 0x7dc53a829294ef 0x12ec2f584690a2e)) (q (w 0xdbc29a8549096e 0x29dc18a8a690c22 0x22a434083b70716 0xaec2ab888f0bbe) (w 0xd8c39287410e96 0xeda534c6710e8a 0x13044034a7586de 0x13543a84a7781c2)))) (q (q (q (w 0x29d4159832d14ee 0x22d4322860f08fa 0x1d043a583470bd6 0x29ee3aa84ed0e9e) (w 0x9ec0ae83470bd5 0x10ac53d85350aa2 0x1d043a584ed085a 0x19c43a283630e4a)) (q (w 0x198444788a914d2 0x284a53dc9e91166 0xd841da8415102a 0x223c3408a589427) (w 0x6d41138a4e94fb 0x145c0ae82470986 0x153414981f70e7a 0x284c1dc808714fa))) (q (q (w 0x1c943a58469066a 0x155c2ef850b0836 0x1bac3a7888f1152 0x195c3078a75085e) (w 0x1d2c2cf85eb116a 0x22a41a387470eaa 0x153618a8741111e 0x284e2cf865714f9)) (q (w 0x15342168535068e 0x1d141b187410e96 0x29ec534850b0ce2 0x193c53a454d8856) (w 0x20c16a82a4949f 0xedc53a83610c22 0x29a63aa87410e96 0x1d3415883770105))))))))) (q (q (q (q (q (q (q (q (w 0x167c32b8a588107 0x15362a689e094f7 0x138a4f0c36b0a3d 0xa4a53fc4fd0606) (w 0x57413d85510382 0x17ac392874b08d2 0x1d2c29a85490976 0x1a042ab85df0e82)) (q (w 0x10b44f488b3111e 0x34420a4a818856 0x1bac20d837d1507 0x2a045094a85885e) (w 0x1d043a583470696 0x1d5429a842b085a 0x15341b18747150a 0xc6c18984d48a9b))) (q (q (w 0x1536232854c9427 0x2044459887d1379 0x2a162a68a8193d2 0x186c0e182d51491) (w 0x1d2c2a785530a92 0x20a30dc74f0e4a 0x29dc260836d0606 0x14ec5344083900e)) (q (w 0x1204041861b0566 0x1d3c3aa87450e8e 0x13cc2b540838ea6 0x22cc53e854f0cba) (w 0x13cc0ae461b93d2 0x11f453a832d09aa 0x17ac45a86450c1e 0x20c3a8861b0a76)))) (q (q (q (w 0xcac39287410e96 0x2a141a5874506c6 0x198444786811152 0xd0c1a389e91166) (w 0xa342a940838a9a 0x293a30dc9e91166 0x20c15d861b0a76 0x1d141b187410e96)) (q (w 0x223c454881b150a 0x20e2a68343068e 0x297a32ec2cb078d 0x11b2041c0830a9a) (w 0x293e2a98a4990e6 0x87452682671405 0x1b2c4f983610a46 0x9b4447867b0a6a))) (q (q (w 0x27a4459855308d6 0x2782235c7550a6a 0xdf44f94a038c9e 0x1d1c338854d08d6) (w 0x298a041c08306c6 0x440c743638a6a 0x72c1538508831f 0x12041b684eb01c2)) (q (w 0x12d417184b081c3 0x15361388a5088d7 0x4b24f9c23d0a7d 0x3643758709085e) (w 0xc742f0412d81a6 0x9aa526c48106da 0x1f403c4a51846a 0x298e03a841694bf))))) (q (q (q (q (w 0x29a621c83031472 0x1d3436589b90d05 0x20c3a485590ea6 0x1bac13b866a94ef) (w 0x1d2429a841b0876 0x15643a44a7d8106 0x29f453b4a858106 0x1d54041874914d2)) (q (w 0x27741e9847494ef 0x1d241958a8513ca 0x1d1c1b485350106 0x22cc50f49dd8e8a) (w 0x156444789e90cf6 0x14d419589dd054e 0x1d243a2874706d2 0x189c4eec6eb0106))) (q (q (w 0x1d143a383690a6a 0x101c1298552943f 0x19ec46588b30a46 0x106c53ec88f13d2) (w 0x29dc3a38369143e 0x287e3aa85350e8a 0x13bc53bc2730aa1 0x1d5429a8a850ea6)) (q (w 0x287c3a889e91166 0xacc2574a1f8e7e 0x15241db8481096e 0x18ac1eb838b0c2e) (w 0x1d2c2a8855309ea 0x1d2417882d50e82 0xd143154a878ea6 0xbc416a87410e96)))) (q (q (q (w 0x207a544c3fb0e92 0x2a1c27b84f50862 0x1d043a585510aa6 0x1d2417882d50e4a) (w 0x150c2894a878ea6 0x17b42b582031517 0x214c2aa8a890866 0x15b41398a870a76)) (q (w 0x27fc45486811166 0x2a143a9888f13d2 0x1d1439287410e96 0x1d241fd82f105aa) (w 0x38c1494a878106 0x15ac0cb820304b6 0xe541a2862b0bda 0x13bc1398a0b0aa2))) (q (q (w 0x15c44598a850ea6 0x1d442ab89e90bbe 0x1c943a0874b150e 0x1d241fd82f105aa) (w 0x38e39f8a1f0106 0x2a1e3a782bb13ed 0x1a7a544c2730ff5 0xbac52e4a8d86c2)) (q (w 0x15aa326c0e10c9a 0x191c2f08509036a 0x1934543847708fe 0xcac392874b0996) (w 0xbc415385190e8a 0x1d1c0418749143e 0x2a144f488cb01c6 0x13bc42b8408951f)))))) (q (q (q (q (q (w 0x2a3c3a88a0b05e6 0x232c07187470e7e 0x2a143a989e90cc2 0x2a1c18380e090af) (w 0x1d1419584cb08fe 0x191454282a70a32 0x1d043a584250bd6 0x38c3a38857084e)) (q (w 0x1d2450f82f105aa 0x65c0ae4a8f8106 0x1d4417984ef09b2 0x198439f8725151e) (w 0x17ac542875313d2 0x109c3a0874b084a 0xb54071874710ae 0x20c3a48a1f05e2))) (q (q (w 0x215e23b8a8c81c7 0xeda50fc0891271 0xd841db4a8d8576 0x2a462a28552951f) (w 0x28c2346c0770d19 0x13bc32184b70972 0x1d5429a8751090e 0x106c21489dc9463)) (q (w 0x29a43a383690a3a 0x1d14195802f1462 0x14d4542875301c6 0x277604187490eaa) (w 0x2382518c3ef0d95 0x52c0a786eb0fe2 0x28c423a47f18252 0x1d2436587f11527)))) (q (q (q (w 0x239c2a947f18106 0x22cc3f8841b0876 0x14d4542875313d2 0x277404187490eaa) (w 0x147420d86828fe3 0x1b2c3f8874706d2 0x1d5429a89dd1462 0x38c3a280830e92)) (q (w 0xdea341ca850ea6 0x192435586eb0266 0x192651882f086f7 0x20c3a48a9305e1) (w 0x277629d88528fe3 0x187a549c5550aa6 0x198417989ad10ae 0x6ac284485793d2))) (q (q (w 0xc1c23b84eb0bc2 0x215c3a8864d150e 0x2a4c473843b0e8e 0x1d043a5874d0836) (w 0x232c3a2832b0e4a 0x2a143a989e91166 0xb5415482a701c6 0x20c3a4868305e2)) (q (w 0xdee4f2837a81c7 0x1d2434180e30fe2 0x1d4c2ab85df0106 0xda428e40e3950a) (w 0x1034539451d8a6a 0x2a3a070c74d01c2 0xdec23a464d9156 0x28f42ac87530d07))))) (q (q (q (q (w 0x1d2407185570bbe 0x10ec46d47f18106 0x20c3a487f10836 0x1a0a42bc7550a6a) (w 0xb2c53246838bbe 0x236c24285e091b7 0x239c2768443005e 0xd8c2a9854f0ea2)) (q (w 0x1d4c4f48a3d1166 0x215c3f8841b150a 0x38c19587550a6a 0xdea3f8c0830e92) (w 0xf2a1bdc4750d3a 0x259e4b388578702 0x38c3f882f107ce 0x147a041c0830e92))) (q (q (w 0xc2420b40e388f6 0x9123f8c9b300ea 0x19405849b38462 0x10b42f64065815e) (w 0x10fc21e82b0950b 0x13ac1918a32950f 0x16b40d14a3389c6 0x152c26a4a8f8b36)) (q (w 0x105c1b082eb0a3e 0x10bc37580cd082a 0x2a5e27e84e2952b 0xa4a54cca630821) (w 0x16ac0d04a9b84e6 0x19ec28f4a9d8aca 0xbac3514a9f911e 0x2a86117824c8d47)))) (q (q (q (w 0xba551c011015d 0x2a32552c2a90556 0x2cc0904a8d86d2 0x2a363508a8c954f) (w 0x91a554c3830a61 0x178c23e4aab8782 0x2abe1188266955b 0x2ac623b88210945)) (q (w 0x1a5a517ca2f0a51 0x16842b246978462 0xc0419e4ab388fe 0x2ade1758828956b) (w 0x1012280c2770a01 0x22ac44383b7156e 0x2aee5198a989573 0x21c08280b3142d))) (q (q (w 0x28241c683b9080e 0xb342574a178252 0x2afe0218122957b 0x28124a7c023129d) (w 0x209a560c33d05c2 0x285c40d4ac3872e 0xbfc54c4a179022 0x285e1b48a16958b)) (q (w 0x106405980d7133d 0xacc01683b706c2 0x6ba4cfc33d067e 0x21d41584ac78396) (w 0x81c2cc85bc9593 0x22d42fa82fa8b7b 0x2b2e1668a648beb 0x17d2566c06f04cd))))))) (q (q (q (q (q (q (w 0x270c3554acf8042 0x4c409c86eb0e12 0x283a4e1c825026e 0x2aea568c113016a) (w 0x2a1c20b4abb860a 0x20ac180869a95a7 0x1a6e04187430e9a 0xee41db800d0589)) (q (w 0x1d0c34d8aca95ab 0xb1c532469b8106 0x2b0e1cf8ac295af 0x20aa56cc2c90679) (w 0xf7c4294adb860a 0x14d430b854f07c2 0x1d4c39287410e96 0x1a6c3aa88170d12))) (q (q (w 0xc0454b4add8e92 0x2b5c3658ac9152f 0x1a6c242881b07a6 0x1d0c3a68add0b22) (w 0x209a2c8c7490106 0x154a34dc30514c6 0x239c527487390e6 0x1a6c5438535104a)) (q (w 0xc1419e833f0592 0x1d543a68a170e8e 0x20963a280830e86 0x26f631986891379) (w 0xacc06d84190c9a 0x1d143aa833d035e 0xc1427184eb0396 0x20942428a170e8e)))) (q (q (q (w 0x1d0c2c887450ce2 0x16463aa87490106 0xf4c1e78a6d0d95 0xdc404f89c68c9b) (w 0xb9c17f82b102fa 0x6243a68acb1056 0x206040807886e3 0x2972412c5350aa5)) (q (w 0x26f41558a3f110e 0x2854173830b02fa 0x19343a88acb1056 0xb3425a8abd0312) (w 0x12d41b887470e92 0x206a50ac2cd157a 0x19c404187431386 0x20c3a18a15142f))) (q (q (w 0x1d542c884870e92 0x17c62cf85f0942b 0xd8452ec0930795 0xf4c36585350a3e) (w 0x298e447867b1502 0x205c53186711379 0x1d4450a874f08f2 0x16463aa87490b22)) (q (w 0x2ae24dec2030ad5 0xb41a04a1586d2 0x29b600482c494c7 0x1022540c31d12d1) (w 0x25e255cc811071a 0x36c20c49798702 0xefc19e4add8706 0x906153824095bf))))) (q (q (q (q (w 0xfc2570c30b1055 0x145a571c2a70556 0x206c3a44ae589da 0x270c3a44ae787a6) (w 0x270e041874315ce 0x2562573c095048d 0x259c50b49598982 0x16462c887491386)) (q (w 0x1cfa4b3c31d12e5 0x87a28ec51d14fa 0x64426d49738b86 0xdc425a49c388ee) (w 0x253a1b8c2cd157a 0x26dc33084d706aa 0x1d043a5847913d2 0x1d443a984ef0106))) (q (q (w 0xeec5368814929f 0x44a4dbc88f1152 0x67c05e84d9003a 0x179450689b6942f) (w 0x11941aa85ed116a 0x19324dbc42d0856 0xb3455e84b50986 0x283620d869a8c9b)) (q (w 0x1d242c884210e8e 0x1d3a536c0830e86 0x29b4243894f06e2 0x10b421580830e86) (w 0x1d242c884210e8e 0x4b41ce4a7d8eaa 0x1794162873f076e 0x26dc45a8001142e)))) (q (q (q (w 0x1c943a0874b06aa 0x1d1c216842b0836 0x20c3a485910842 0x15bc40b863309de) (w 0x27a433088111412 0x1a6c3a8894f08ca 0x1d0c3a98a7d0e8a 0x10b4215841b0106)) (q (w 0x1d242c884210e8e 0xb7c327412d8eaa 0x244429a854913c2 0x11e440b89e90cfe) (w 0x1d043a583710e9e 0x10843a3842d0856 0x1d143a887490b22 0x280a1b8c0830e86))) (q (q (w 0x27a4488853507c2 0xdc4326874f08f2 0x10ac3a0874b0e8a 0x1d242c88421085a) (w 0xdc63a880830e86 0x19362a482df14f5 0x2cc525464f8cfe 0x130401682b10226)) (q (w 0x253e3a684af0682 0xacc1db83611505 0x106c4cf82ff129e 0x10843a3842f0dd6) (w 0x22ac2c380830e86 0x142c24d85350c9e 0x1d242c8842b085a 0x121c1b8874b0e82)))))) (q (q (q (q (q (w 0x253e3aa812d14da 0x128c2ae82df1169 0x44c04483b50036 0xd8420a80b305f2) (w 0x136c26a854b0a3e 0x24444af899f05d6 0x223c2b78a090cc2 0x1d3c23c881113d2)) (q (w 0x1c943a0874b129e 0x1d1c216842b0836 0x1d0c3a485910842 0x121c1b887510106) (w 0x19c43aa812d14da 0x29b424383710752 0x4b63aa8749025a 0x10521b8c3590ea5))) (q (q (w 0x1c24066867186fe 0x106c21786eb025a 0x1d242c884210e8e 0x4fc08f83b8929f) (w 0x20443558a090086 0x334041874306e2 0x4f4365411f8e8e 0x22ac1dc80870242)) (q (w 0x1d2c24d85350c9e 0x1d1408f850b0e82 0x33420a8361129e 0x4b438487470836) (w 0x10b421786eb0eaa 0x1d242c884210856 0x19844888a94823f 0xc143a8847913d2)))) (q (q (q (w 0x10bc37580cd082e 0x164421087470836 0xdc604187430e92 0xdc43a78465023d) (w 0x16443aa812d0e12 0xe0c541411f8e92 0x10bc375811f025b 0x106c3a484210e8e)) (q (w 0x1c431a411f8b22 0x1d403689c686e3 0x12bc173882c8c6b 0x1644234811e8c9f) (w 0xda41dc411f8e92 0x1aae1b483b68b23 0x2c24a7c6490ea9 0x99a4cfc07d0026))) (q (q (w 0x280e06789b7846a 0x1cfe13682730e7e 0x205c50bc6891525 0xef239fc73f1497) (w 0x47a536c405119a 0xc042434a3d947a 0x29ee153882d067a 0x29ec15986a10d55)) (q (w 0x26e436546a18a32 0x185c51e87450d42 0x1d34041874307a6 0x185e08f85350ab2) (w 0x1d141b485350a39 0x106c221802f15ae 0x20c3a1861708ea 0x47a28ec747023e))))) (q (q (q (q (w 0x1d2c39f46178c92 0xb543a987250e82 0x156430b84750836 0x47c28e875505e2) (w 0x1d1228ec11f13ca 0x12bc1e9838b1092 0x11d418a862b147a 0x12f44f283630e9e)) (q (w 0x1a2450484b70972 0x121c40b88110c86 0x1d043a585190a6a 0x1d4427780df08c6) (w 0x185e08f85590ea6 0x11d2324ca31023d 0x1d54178864913ca 0xfec21d869b0c2e))) (q (q (w 0x20c3a1811f0a3a 0x173e2e7825a8a3b 0x1bac3a384290cd5 0x185e29a851d11ce) (w 0x1212324c9ed0ea5 0xcf4519802f0592 0x192434d83050872 0x156447385350c2e)) (q (w 0x20c3a1811f0a32 0x26744fb402f8a3a 0x386070898d08ee 0x185e08f802f129d) (w 0xa9c552844b06f5 0x1d4c017875505e2 0x185c28e811f0ab2 0x192616387ee86f7)))) (q (q (q (w 0xa9c55280e10d35 0xdec32487450ab2 0x1d5408f82f10c2e 0xbe0418743005e) (w 0x282c2ab841b0d05 0x15643a98617005e 0xbe28e811f11ce 0x912041c2c7078d)) (q (w 0x171c2f640e1843a 0x634264411f843e 0xd442f6437b85ce 0x185e240882c8a3b) (w 0x1a0e29f81650a11 0x1b32350c34d0eb5 0x4c438586cb811e 0x1cfe20d881a8e4b))) (q (q (w 0x1d0e13682690ead 0x1d742e183690441 0xd841c48a5b054a 0x96420484070622) (w 0x1d8c3ac85c9110e 0x207a3a5c2dd07a6 0x3940df83190726 0x160414980e581ce)) (q (w 0x1d6405d874b0baa 0x39e16e87630e4e 0x1bb438587251211 0xc6609481370262) (w 0x13b427784e90ed1 0xa4c54d87428727 0x15641a7876a8b03 0x1d0e1a687610e4b)))))))) (q (q (q (q (q (q (q (w 0x1ab23a5c19103c9 0x1ab23a6c75b069e 0x1d2c2c047258e4a 0x1d822c0c5df0b76) (w 0x1b2c090474f869a 0x175454d47518252 0x228440b87570266 0x32406b80d50dda)) (q (w 0x1fbe1c184188ea7 0x105c20c84711269 0x12e425787669093 0x13542898477096e) (w 0xc1419d876909de 0x155c450884905d6 0x1d442c086650cea 0xb42ac876b0ea6))) (q (q (w 0x1d0c3ad81fb0752 0x16062c085568ccb 0xc6422881fb005a 0x1fea3a8c6650ec2) (w 0x1bb43ab875384e2 0xc643a880c901aa 0x7ec332876108a2 0x64c28088648ccb)) (q (w 0x1a241c681e504b2 0x205c40885bb0ae2 0x2cc22e87630aae 0xc644a6450184e2) (w 0x15643b088b10ea3 0x1d5c28081fd0ed6 0x35c06a86ed0ebe 0x1b32280c3a90192)))) (q (q (q (w 0x1b2c09088498286 0x239e1a5876a9143 0x10c3ad85011141 0x140633286ad005a) (w 0x199613e842f10fd 0x21ea450c27d0dd9 0x1cf402086ad0e86 0x1da2280c5010e87)) (q (w 0x35c2c0487b835a 0x7ec016894d0ebe 0x48406486ec929f 0x106209ac129026a) (w 0x26761bf83d10676 0x253c227875f01ae 0x76c027804d026a 0x4d6280875d013a))) (q (q (w 0x48406489eb0dd9 0x10c48d83191092 0x1d7404e81350d5a 0x160209ac4630a02) (w 0x4a401686ad03f6 0x4841bf875f089e 0x2741e983cb00ea 0x212409a85010eba)) (q (w 0xf4c1e580750242 0x14043ae809d026a 0x1db4515875e826b 0x1ab4376838106fe) (w 0x25840a381410796 0x1b322c0c09d0242 0x160403a83cb07d2 0x1d842ac876b03fa))))) (q (q (q (q (w 0x14043ae809d026a 0x140635086ac826b 0x1d0a2c0c1ad04d5 0x12042754135826a) (w 0x96c0c881f08d43 0x212409247438e7a 0x2126356813500da 0x1cf4277887b0725)) (q (w 0x113c06b875e8727 0x7ec2b8874290f7 0x11b42a6863d03ee 0x10a413880e704e2) (w 0x1bb40a9875f0eae 0x4d406480d701aa 0x118c424804f0166 0x39e09a884b10f6))) (q (q (w 0x1b322a6c4bd10a5 0x1d0e09a884b028a 0x1bb2073c0e70ec2 0x212407380c90266) (w 0x39c365812681cf 0x141c28b40e7826a 0x212605e85688d97 0x2a6a43dc1f90ac9)) (q (w 0x253e139886d90da 0xac24f2c0bf0acd 0x5724f6c4430882 0xc0440049f783f2) (w 0x9a411b826a9417 0x28c63b2816a9457 0x147a51ec4431141 0x15643b54a5b8a6a)))) (q (q (q (w 0xe841cb852894f7 0x2a5655a82b094fb 0x2092552c5590ec1 0x6b41344ad784e6) (w 0x2bae2408a7c95d3 0x2bb649f818103e9 0x2592577c5191349 0x245c0fa4965873e)) (q (w 0x14d4439491783e6 0x2bc60bb84b090e7 0xd02579c1410245 0x1d3c3564af5808e) (w 0x102c46683b68e9f 0x139418f8306919b 0xfda57cc4eb15ef 0x26d21f9c3f30552))) (q (q (w 0xfde02d805f0316 0x28da4dac1890301 0x187a51bc36d0902 0x5dc0f746738ce6) (w 0x2e422d811295f7 0x2bfe16482b095fb 0x28962a981911449 0x255a580c06d0831)) (q (w 0x247613b8901123a 0x2c0e0fb84b70a2d 0x2c160398247125d 0xbfc15888751259) (w 0xe7c20a492d858e 0x58429f4b078562 0xf4404f892e9613 0x2c2e0b681e6925f)))))) (q (q (q (q (q (w 0x1062497c92f1175 0x24bc42d83c3160a 0x2c041e543c39176 0xf0e45d885b0786) (w 0x216c1e188f11259 0xf0e49388bb125e 0xf0a325c64b0a3d 0xf0e42d88bb06fe)) (q (w 0x14b242dc59b0bed 0x27ec4c948bb80de 0xdfc49848f194fa 0x76c31f80471216) (w 0x25ac58349278786 0x2741e583d105c2 0x76c31f837f01ae 0x1f241e180471216))) (q (q (w 0x9c4436463f924e 0x7cc0fa81f70322 0x275c490486d8252 0x249e1e1863f1216) (w 0x364093809b01cd 0x24b61e187770c7e 0x49a497c09d0785 0x24b4428892f128e)) (q (w 0x49a496c3c30c7e 0x57c0d9492f959a 0x245c57681811263 0xf0c04d876092d7) (w 0x25b631f83c312da 0x25aa53ec2ab07f1 0x249c1a082cd12fa 0x25b4428892d049e)))) (q (q (q (w 0x25ae31f83c3024e 0x18d4039824715d9 0x49c4b68851124e 0x54a580c63f0786) (w 0x2024015801700ba 0xf2c163833f0602 0x1d40f581a907a2 0x4940938b010192)) (q (w 0x249c4b6885112d6 0x5e1e187c90c7e 0x5c064886d0df1 0xf0c09381250166) (w 0x154200bc92d0c7e 0x27400b405d89e6 0x5e1e1896d10a2 0xb420a9c09d1191))) (q (q (w 0x7ae1e883cb05c2 0xd3c35b463f86fe 0x249e1be853090db 0x2c1a496c1b9121d) (w 0xf441e589a105c2 0xf0a4b6c37f12d7 0x2c1a580c90b01ae 0x2c044b64b059342)) (q (w 0x246c050890b0f3e 0x114422987970786 0x5ec125491b802e 0x2c0604d812692db) (w 0xf0c48d8b07808e 0x9cc1338772961b 0x11443ae4b0f84da 0x11c4eb8b0d002e))))) (q (q (q (q (w 0xf0c06b83c31236 0x1cc123875e93af 0xf0c48d8047024e 0x27400b844f13ae) (w 0x275c1e184510f52 0x5f200bc017089e 0x246e25784b50312 0x25fa4ebc07507a1)) (q (w 0x25fe42883c30142 0x1d7a586c19b03c5 0x9343b0497f92fe 0x175440581e702da) (w 0x7ec09982710526 0x32403986b70df2 0x4840168043128e 0x242c1e1809d024a))) (q (q (w 0x25fc227874910a2 0x18e41e14947802e 0x1d844a383c301ae 0x2c4623b84da92ff) (w 0x138a589c09d0241 0x11dc563c4eb158e 0x2c5e04e86d4962b 0x2c5a58cc2cd0969)) (q (w 0xf0c4bf8451011e 0xf0c464894692ff 0x5bc48748c992fe 0x4641238760928f) (w 0x1d7a4bfc8c90786 0x91c4bf8b17889e 0xf0c08c80d700e6 0x11e428f41199192)))) (q (q (q (w 0xbac27684e892ff 0xa542f882c29637 0xf0c08c89d48587 0x275648885228be3) (w 0x1ad258ec5bb03c5 0x1d1a58fc6b7089e 0x1f523a4c749089e 0x2c862498495157a)) (q (w 0x1d2258bcb170ec1 0x113c3e24749802e 0x122c4874b238fa2 0x114c3e44b258536) (w 0xb8c1e744538f3e 0x50c36c42e385ce 0x246a593c1fb0d6e 0x47431f4b298596))) (q (q (w 0x242c2f888c90786 0x2cb616b84a69657 0x2452597c1d50a11 0xb2c5824b31843a) (w 0xdfc582c3d10796 0x242c2298b2b1667 0xf0c2f8811d0236 0x46c4ce44539192)) (q (w 0x17c422988c9023a 0x7ec3a4490b8786 0xf4419d8ac69657 0x8bc1198077090a) (w 0x47400b8135048e 0x17c41e184531192 0xe5c1718a94966b 0xb344e38acb0966))))))) (q (q (q (q (q (q (w 0x23241e1811d166a 0x242c2f888a508a6 0x25140cd867885c7 0x252c09a8247045e) (w 0x242c3a48b1f05c6 0x232408e802d0252 0xf0c2f884530086 0xb8e0fd8a9a826b)) (q (w 0x271c03b8247162d 0x17c422988c9023a 0x2b1c4a544b38786 0x25240b684a908f2) (w 0x8cc5918485045e 0x1dc1e8833b0566 0x5c2598183048e 0x23241e1811d026a))) (q (q (w 0x79a0c1c5f108a6 0x60c32985bb1656 0x10c0168749163e 0x17c4229813502da) (w 0x474229899d0786 0x23241e185f10236 0x47400b889c823b 0x2484491833e802f)) (q (w 0x6442d94135823a 0x4d609a87cc8307 0x95c229c16d01c1 0x12ce2dd857103c6) (w 0x92c2f8c06f0489 0x60e0c1826a8ca7 0x49c04d84510ec1 0x114436c47498786)))) (q (q (q (w 0x9ac1178760913b 0x1be413e85b30322 0x7ec016889d027a 0xf0c3a480430d6e) (w 0x5c08e892108a2 0x1132452c8c90252 0x13a420b84190646 0x22fc0cd87cd1246)) (q (w 0x9f42d98191114a 0x7ec44e813d0df2 0x1d2401680430d6e 0x5c46481290786) (w 0x474490885108a2 0x66c593894e889b 0x2cc00b88c90252 0x47442880d9117e))) (q (q (w 0x113408d81350786 0x46e46483c308a2 0x1b5209ac0710a59 0x2c043ae444d8286) (w 0x1acc33c802d0b67 0x19e6094819b089a 0x1d741178b0f0305 0x7ec09485b3005a)) (q (w 0x1bd409e86d48307 0xf0c464827d0b67 0x5a3a4c11d0236 0x46422686b30306) (w 0x47408d83c31192 0x1ecc49187ee8307 0xf0c0c188bf0cf2 0x46c00b88511192))))) (q (q (q (q (w 0x16ca08cc119023a 0x4643db8825085e 0x1d2414985d71166 0x1eac22686b303f6) (w 0x232409483c30236 0x49200bc11d002e 0x7ec44b4119811e 0x50435a86f704e2)) (q (w 0x48401680430252 0x8bc039898b024e 0x261400b809b048e 0x1d7c329816d110a) (w 0x14d43e2411b88ae 0x60e17082d2823b 0x224c22b88911095 0x49a08dc11b110a))) (q (q (w 0x5144c743c381aa 0x46e44280170236 0x13aa226c4790a41 0x1aba2d9c4e5063e) (w 0x210233cc771069e 0xfc40a474983fa 0x1d3e3a7875a9083 0x482428c30312c5)) (q (w 0x2dc38148918196 0x11b2449c7810e42 0x13fc2724897885e 0x1c841a58710913b) (w 0x13945978268914b 0x250c2ab48bf8b66 0x22da485c2731193 0xd34357492181ae)))) (q (q (q (w 0x1c6c0b549238ee2 0x25161a786a89287 0x10621e1c08f0785 0x11ac167494980ee) (w 0x253e24084b49297 0x1dc24b1c0750a59 0x26163578777069a 0x24f60d3893d04d1)) (q (w 0x1dda492c34d1249 0x514092498b81aa 0x26760bd804c931f 0x2a563cc834b0f85) (w 0x2c5e3bb84230ddd 0x15ac58fc64708f9 0x2c9e1c081ea9647 0x1b02589c0d51625))) (q (q (w 0x7b41354b2b8696 0xc22597c22f049a 0xac2184c4191342 0x1340934b3586ea) (w 0x108421786f6966f 0x2cee1a687989673 0x1faa59ec5350f4d 0xaec3ad4b3f8a6a)) (q (w 0x2d0e23c87669683 0x2d1617a82ed1305 0x13aa57cc1ad15f1 0x14cc50e4b47835a) (w 0x1e6c43687ce943b 0x1ad459d87b890db 0x249459586b09677 0xaa4225486d90da)))))) (q (q (q (w 0x2ce447e4925854e 0x258e4b189b691fb 0x2272595c4ef0e3d 0xc5433e4b398352) (w 0x144c2a8854f037a 0x19f625c8512837b 0x4c0544b4983fa 0x27a433084d69697)) (q (w 0x2d3e1798408969b 0x128a5a8c0d30829 0xb44532464b8c96 0x2d560cd84d696a7) (w 0x201a5abc4210e29 0x2b1a5acc2e705c2 0xf745674b5b82ee 0xedc202840707ae))) (q (q (w 0x153c34488ab110e 0x221407f86e70852 0x1c3c1c180750e2a 0x8f41b087130e32) (w 0x1ac51785330a7e 0x13b419183270d3e 0xaac187830106da 0xcac24084cb0e36)) (w 0x1ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(10,119308287082633),(11,1835103),(23,11677712430),(36,932353986195079312),(46,1711431637256339501),(50,118757994471560),(64,7859258829188887683222),(65,972895731106570441),(112,12282282035),(113,111838699131638170830815314),(114,3166841946426044125748030028568937427311501338),(115,1491103),(127,4929207435329182263314600589574174),(140,87971601784974),(141,119861129502807),(142,133055537651802),(143,30226244885683271100743731),(150,133605428519069),(154,134156727500951),(169,120410952958111),(174,222108060057634),(184,161631296610310),(185,161635054706694),(193,126458401571015),(199,8560081976655523029137),(206,3948053628023619280902),(208,10994520702001000833034),(209,10994736874783114616842),(210,10994736881380184383498),(222,517290344560671891711789746312284874489890),(245,1035946125889749142),(268,131953275027600),(269,3984978658963636174908),(271,20535787571),(272,20536246323),(288,1058472370632253645),(289,100615380688935),(338,14794739153262386675778),(353,247614002861602096447494873094),(354,12027736546106405347334),(369,1441184319505956881),(376,1094498417932353582),(380,423355959239458838),(381,12175328513094859710474),(382,12175328519691929477130),(388,1053962723422486682),(396,12214607905),(433,1711431087903563868),(437,1522266157846528083),(438,1094504467595583690),(439,1522279352254496851),(440,1040450275608486039),(445,131957033476273),(454,3514715),(457,7453326878972119457838),(462,120960977158227),(467,133605831172309),(481,102815008759950),(484,972895731106103367),(505,123159866687640),(507,7342524800849396482188),(547,123160135155868),(548,1094495120471548054),(550,13651113095330943262770),(553,12281339943),(565,127008761258150),(573,194620672491619),(574,194621209362531),(575,194621209395299),(577,15705358563),(578,16242229475),(579,16242262243),(601,130872971751863002314694698),(607,1621357445551800392),(611,128108541313192),(612,131957033337000),(614,69293514628531661270652851772896010322),(622,8486475169637500305608),(637,13429734148749316948012),(640,113261912653921),(641,1085495067303870637),(642,131957302050988),(643,130307833036972),(644,131957301805228),(654,123314603015266128867426370),(671,16443408564),(678,34156176267254284960677922),(683,3539038),(686,1751936541212622854),(687,202867680837692),(688,1769950939722104838),(689,1787965338231586822),(690,213311967035426),(691,1823994135250550790),(692,1842008533760032774),(693,224856839127074),(694,3481969),(695,3514655),(696,3547451),(697,32644465531862044113453116),(701,3318039),(703,3318043),(704,1058448728716075162),(705,3514653),(706,12765845008632473411666),(707,3383583),(709,2810143),(711,963869287847886934),(712,103367400751576146292432918),(714,3318049),(715,3350817),(716,216060746104866),(717,218259769360418),(718,220458792615970),(719,14499591248083033849922),(720,3187043),(721,12617998506),(722,3186983),(725,3186987),(728,3350827),(729,129207784546474),(731,2482270),(733,3547439),(734,33853612518726032263757840),(736,3186995),(739,3350835),(740,3383611),(741,423371354281492506),(742,32644945174212514352021530),(743,1562782060006162458),(744,423388948615282714),(745,15637995687),(751,3547457),(752,8707921672962785788108),(753,13097638698481107927106),(754,3187015),(755,14647165200672710262850),(756,3252579),(757,14942313105852063088706),(758,15052993570294320398402),(759,3285347),(760,12282282135),(761,252563344724350999822212349958),(762,2150183031385254387290908018622474),(764,3318091),(767,3481935),(768,3514703),(772,3285329),(773,3318097),(775,3187027),(777,3318099),(779,73451099037217024275710150),(781,63777983397921),(782,1612350795918622790),(783,1630365194696540234),(784,69521536631065378811396296),(785,3039579),(787,4280068013498871275549),(789,2028478672963555933725056765018140),(790,3318109),(792,16443482301),(794,127008023109787),(796,100616052662426),(797,3285353),(799,1035948325248549014),(800,14942313108601580388418),(801,522479686430556254),(804,8966104026902922125513),(805,35063091988392191936053318),(806,7626473246915828823036943607103554),(807,8855477612254001307846),(808,2941275),(809,1499302),(812,232760233658150531925342208031),(814,1040450275608510665),(815,3383659),(816,3416427),(817,3481963),(818,3579091737046358949917),(820,2271899778577775247328590166507564),(821,63777983397948),(824,120960977658010),(825,109416789780668749611425866),(827,3383667),(828,927843787484307514),(829,3449203),(830,1657386792527913008),(832,3449209),(833,1103513866007642316),(834,259998541779512093326545616930),(835,1053945129088696474),(837,226507180834876),(838,128657021952174),(841,194071050813500),(843,8966153550553756844200),(844,102815075917974),(845,129207382008015),(846,2629726),(847,1094500068944937170),(848,1094503917571096746),(849,129207783759947),(853,103367400751576146292432966),(869,8892384613397849047212),(914,123707273117775),(927,995348850271780896),(929,15100985503),(932,4169450606595873783822),(933,1360181098931675150),(934,113261912653937),(935,123159128227984),(936,100062068432984),(937,423370803787333661),(1015,133605361270938),(1016,1053963273782280396),(1017,196819561537603),(1018,196819561537571),(1019,11142049619144025038865),(1020,3383655),(1021,51681073430560),(1022,10551947470165694996502),(1023,103366643826839),(1024,113813010899089),(1025,102816283074587),(1026,8264979067335235330075),(1027,1094503917638443206),(1028,1026940026482163865),(1029,3383599),(1030,1693417239149863000),(1031,8486484160886587252763),(1032,3506270),(1033,3468397745861227175958),(1034,423355959239426062),(1035,3383390),(1036,522479686094930008),(1037,436900847076180000),(1038,4280153588489935061062),(1039,30226244885683271100629026),(1040,3481959),(1041,1914086473058533414),(1042,208914927550524),(1043,1058466873409683663),(1044,13893189703),(1045,127008023109834),(1046,8855477612254001168582),(1047,1094495670428688586),(1048,16308953238),(1049,16308953241),(1050,8523418188582915293334),(1051,8966158066798841749654),(1052,3547423),(1053,129758144512043),(1054,1058448728514674830),(1055,133603213631638),(1056,3468343696068628963350),(1057,1094478076094898346),(1058,1080949679992578107),(1059,13892698183),(1060,123615100291544634567647238),(1061,10738720910),(1062,12282380311),(1063,100617260548135),(1064,1058469622188712090),(1065,34156176244727489925496866),(1066,86441664500191847218667534),(1067,133605160050838),(1068,127005875388585),(1069,181975885643810),(1070,11142315338119512449038),(1071,747772004608634805139475251214),(1072,123154966257695),(1073,1013397337400287374),(1074,62678874087468),(1075,968374535870169230),(1076,133605831188693),(1077,224856839266338),(1078,131956429406352),(1079,247617025176151133020431597584),(1080,1044962122311065775),(1081,194071520575548),(1082,14430150809),(1083,720663361889706070),(1084,932341340871843994),(1085,1747451634289860642),(1086,3514721),(1087,29319919527920163138961440),(1088,3121473),(1089,517963988148158493),(1090,119861130018911),(1091,3383643),(1092,3416379),(1093,86322065391674),(1094,3121499),(1095,3440734),(1096,842261101920100502),(1097,8855274911783164182555),(1098,3481903),(1099,12986944728738331623453),(1100,8486488679886425268424),(1101,1558298803491651610),(1102,1085496717980573866),(1103,117661569892447),(1104,12215091261),(1105,963857741834346575),(1106,1080977170870575134),(1107,1414228693312036890),(1108,3449175),(1109,3383639),(1110,2941022),(1111,1040432131183337622),(1112,123159665098841),(1113,3416445),(1114,14315123807345938333762),(1115,87971601793177),(1116,102815075917977),(1117,134156727763095),(1118,16309330098),(1119,8855495625550381531290),(1120,120411020517526),(1121,1062978718233223343),(1122,932341340804694166),(1123,1094504467595583658),(1124,423371354281492522),(1125,3416411),(1126,232760233695066539720165605402),(1127,1094503917571162290),(1128,127008023109774),(1129,232756606401022273084432007182),(1130,1085494517078286505),(1131,963865988372881454),(1132,125908443971679),(1133,127008090284233),(1134,1040432130981970062),(1135,8486484121853924925523),(1136,51680267993117),(1137,1035930179346415677),(1138,1089973374874959933),(1139,131953609941071),(1140,1612350795918393382),(1141,8633787858466026315806),(1142,8929278060856559296542),(1143,8634085096041432768608),(1144,1094498968695120082),(1145,16309330130),(1146,32039412254177977467748358),(1147,8486340030308973068315),(1148,12550856854),(1149,12550856857),(1150,123159933321309),(1151,4243260102541874757706),(1152,11585037195888474431514),(1153,716158662750707862),(1154,3121515),(1155,1914089222441615402),(1156,87971601817750),(1157,51681006338090),(1158,247613398103517356855681695750),(1159,3689646076508854370310),(1160,3416435),(1161,11142315338119445266446),(1162,203417369329714),(1163,1053944579131490446),(1164,2580783),(1165,1040455772025569454),(1166,34156102421708652494954522),(1167,129207314800782),(1168,120407261962393),(1169,927843787484176442),(1170,121510666248348),(1171,1094498968963571890),(1172,1058448728581857422),(1173,963881380461854798),(1174,30225580735326678079848454),(1175,846779544954421390),(1176,128655344099497),(1177,120410953302203),(1178,116009215451290),(1179,186373932154914),(1180,247615514018881117783834509318),(1181,120960977617083),(1182,842269349196808334),(1183,96218677321870),(1184,32644945066126123295129626),(1185,810742502202261534),(1186,711647913545687070),(1187,255045873673460613462607806474),(1188,120410080698522),(1189,8523413693231168807078),(1190,53332421574688),(1191,1094503917571063974),(1192,1058466323049865370),(1193,508965588073939004),(1194,131951059410991),(1195,1711429987989159996),(1196,1085494518957596873),(1197,68917073721256414755258518),(1198,1013428127551529110),(1199,3449191),(1200,1013429223841546390),(1201,1099011912359174322),(1202,8412728729038447386824),(1203,1026942225236975816),(1204,1026942225639637192),(1205,8412701704141543784598),(1206,127005875363990),(1207,990912329042026706),(1208,1026944424662982860),(1209,26844020787),(1210,1035928531757318318),(1211,1026944424931451080),(1212,133605160050871),(1213,8560329705972183711912),(1214,12282192022),(1215,13651113095330943262802),(1216,12282232991),(1217,2028466291749516060052333485178886),(1218,1008919578712080442),(1219,1094477526070542490),(1220,279806791112572900514021892156),(1221,1008893738108059706),(1222,8855495625552529318092),(1223,1013397337601654926),(1224,1013397337668722830),(1225,133605831123122),(1226,87971601694747),(1227,1094498968963555482),(1228,123707608785049),(1229,129207314800838),(1230,8523323604193573470351),(1231,7969898751339095335057),(1232,120410617782426),(1233,1094498968359362743),(1234,133056142303399),(1235,12282405014),(1236,2842911),(1237,1053962173465329862),(1238,3948026620722459328591),(1239,53332421525578),(1240,118761685434451),(1241,133603213631654),(1242,128108541165735),(1243,133603280773274),(1244,1026944424662892697),(1245,104576031423285595509874717),(1246,1842034376712790050),(1247,134702725243050),(1248,86441664356061815668711446),(1249,1630427871154364490),(1250,60452784991338113027678348),(1251,1040449725517127830),(1252,2028456387322359838346025126608906),(1253,1085496718383661229),(1254,133605092802710),(1255,716156463458951310),(1256,120410416455822),(1257,1099011914909311159),(1258,1878064824006098994),(1259,118210788810902),(1260,986376289995956366),(1261,118211594469465),(1262,35365249678835901515972642),(1263,102815746965565),(1264,916177787583101432530488442964),(1265,1085494518957400233),(1266,122407096840658888262115334),(1267,15348127970173423124512),(1268,3407966),(1269,436900846807285789),(1270,1026944424931295389),(1271,3121246),(1272,63778922938460),(1273,16443408573),(1274,1526756559844098054),(1275,1819509228327788578),(1276,12765570287405264789533),(1277,118761685926067),(1278,1728695),(1279,3473502),(1280,194071587815516),(1281,133603280773277),(1282,1035945575932575944),(1283,423370803921633306),(1284,3514711),(1285,1058459725644292241),(1286,129207314800733),(1287,67962582286409492337299852447543574538),(1288,13892698187),(1289,1630361895557636173),(1290,1022601038604063690028279857239),(1291,1020096748215320645285540495394),(1292,1013430876934185105),(1293,423371354281426970),(1294,133602609111123),(1295,16617195862012337906097615701350277143),(1296,103366643630131),(1297,14429905074),(1298,6309308941347003523098),(1299,16308953247),(1300,12282150963),(1301,102816485294234),(1302,103366642786331),(1303,16376553698),(1304,100067639132328),(1305,1080993118353596618),(1306,1103484725191131290),(1307,8966198612941531087050),(1308,1058469622188753101),(1309,104575551798932479471476767),(1310,1013431425952038973),(1311,67707778953249512037597367),(1312,990895282853224588),(1313,12281339927),(1314,2028466291749552967052931537059846),(1315,2271899778577775247328590166507581),(1316,14056855885013754511392),(1317,279804675492388564466531794978),(1318,73450951463264434129682638),(1319,35062427860563494133268512),(1320,133603213525146),(1321,282280555275775397087943393346),(1322,972895730301067417),(1323,127558852821031),(1324,113652309221987349571502152),(1325,203417369460818),(1326,118761685926041),(1327,7748434238013682426006),(1328,63229167124572),(1329,13893156879),(1330,14497276102),(1331,14610325769466728251436),(1332,129207717552333),(1333,1085494518957662409),(1334,232760536037201907819716591638),(1335,30226244885683271100768290),(1336,8966203116541158547657),(1337,8966176092744169717970),(1338,6937420966373282454330931436748870),(1339,208914994790459),(1340,4206317070399367184467),(1341,15100985456),(1342,1008925627301560472),(1343,1085496717980950733),(1344,1026942225639629000),(1345,120960977617053),(1346,123314123386407214513717314),(1347,1026942225773822109),(1348,51681006321696),(1349,1657388991886753840),(1350,34760417766588171598618703),(1351,32040223775792190040850442),(1352,208913384022076),(1353,940868585701056307691996545058),(1354,1080983771161567322),(1355,1085496717980852429),(1356,14765744330),(1357,175925820260384),(1358,30225285519868054676455434),(1359,522480785271013458),(1360,102816619479190),(1361,7969754636150751019153),(1362,16174727264),(1363,87971601760283),(1364,133605831172274),(1365,977399330800853170),(1366,282281160255261593010564563010),(1367,1094478076094898330),(1368,1914154643182379078),(1369,4206335085348504567842),(1370,129206509478086),(1371,13892149319),(1372,423388948615217178),(1373,1080993118353580239),(1374,1044962122311327951),(1375,932333094467485841),(1376,1035947225669820618),(1377,1058466323519676623),(1378,120960977592525),(1379,1058470170803519662),(1380,1026938926232305817),(1381,127008090284239),(1382,103366643630231),(1384,67962582286409492337299852447543697422),(1385,8412701696994047139994),(1386,6937391252185562137352696987500616),(1387,208914927550523),(1388,127007486197961),(1389,1058472920723677391),(1390,133605361270971),(1391,977399330801049802),(1392,8634116677871190270156),(1393,123159866687693),(1394,132506721845357),(1395,100617260621977),(1396,1058449279075868826),(1397,1094503917571219669),(1398,1035927981598785678),(1399,124807925784691),(1400,1044962122311000233),(1401,1013397337870123150),(1402,113812742463647),(1403,8670987648019868508330),(1404,8670987648019868377263),(1405,1040428282691272873),(1406,10551947455322220896270),(1407,8523422699330979070151),(1408,100615985512590),(1409,132506989699121),(1410,69823878784448976383066262),(1411,932345739924988058),(1412,16443408553),(1413,1360178899908419598),(1414,11142315338119512449062),(1415,963868187127627837),(1416,1630427866859126826),(1417,118210050654367),(1418,1058456975590146147),(1419,8264979100320718872634),(1420,1040455773166624934),(1421,129204025663563),(1422,1950085030084952102),(1423,224308023312483),(1424,125908511481958),(1425,4206317070949995085858),(1426,445880554647273478),(1427,1094501167718318230),(1428,8523413693780588937390),(1429,1053929181807484958),(1430,1612345848116092966),(1431,6899906538516784529551),(1432,203421664567378),(1433,8523422703179806228630),(1434,1026938926702100680),(1435,7600842272125008134288),(1436,1085496717980590253),(1437,1008926177124024410),(1438,133054732345422),(1439,133056611393642),(1440,927841585709375559),(1441,1035927977571737699),(1442,2028466291749516073564784185065478),(1443,1058470170803527855),(1444,1657386792527913007),(1445,65289410570967669760229521),(1446,486447590205538346),(1447,104576031423286146071388186),(1448,990912328639144093),(1449,1035946675981107400),(1450,13355929156955920621615),(1451,981871586695684126),(1452,1094503917571219657),(1453,71032915316046096770605223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c2618b5b0961 0x13ac51b81cb046a 0x25ea0e5c48106da 0x57c0d48acf8992) (w 0x2d76119870a96b7 0xb2407f82b11326 0xacc240871b059a 0xa9c1c185e081ff)) (q (w 0x2d742988381059e 0x2d7607f848109be 0xaa434f8383060d 0x2d742d980ff0e36) (w 0x2c141674b5f8902 0x3fc1bb807300de 0x16cc5af82b11326 0xc1c240871b16ba))) (q (q (w 0x3fc2408b5d0b66 0x14a429e81ca96bb 0x1204155899306e6 0x120438d83810d3e) (w 0x3fe07f82cf16ba 0x1b1a0e5c5590e2d 0x1a7c038806b015a 0x3fc15482e105ca)) (q (w 0xac207fc4810e36 0x15925aec4fd0982 0x91c3854b5f8b82 0x14f411c869f00e2) (w 0x14f6240871b145e 0x14ac29e839b0a7d 0x246a1cdc48100ee 0xe6c2984b618466)))) (q (q (q (w 0x14f44a181a916c2 0x201c24084b50312 0x8b44c9439b81fe 0x1c6c44e8b5d1286) (w 0x3fc40384b50312 0x14f6240839b09ca 0x1dc34f82a90c2d 0x14f424080ff0e36)) (q (w 0x14ac4c9868281ff 0x13942d9853d01fe 0xa1a07fc4810736 0x27fa142c28502ca) (w 0x29b2143c4791046 0x2ec55c439b86d2 0x1b541ed86d88a7b 0x227624185309047))) (q (q (w 0x1c8a17dc85b05f5 0x6240f9485b81fe 0xc2c19f418d831a 0x23f255cc2a714db) (w 0x1c5a5b0c41b082a 0x218643086a90272 0x186e210861b1299 0x1d6a5b1c0850161)) (q (w 0xf9c4b24b65807e 0x46e1d4811a92cb 0x164251dc45b1475 0x116c4fc459188ae) (w 0x26ee22c89ba93f3 0x204242ac45b10a9 0x56c592445588aa 0x2d7624b8b5c964b))))) (q (q (q (q (w 0x294a34fc8f30d3d 0xa5c2fa4a538532 0x2a3622c8a8c8beb 0x2262332c1370cc9) (w 0x123c4294899854e 0x233622b88cc90a7 0x27722a6c48d0a99 0x5544a349dd891e)) (q (w 0x1a162468684928f 0x1962507c45f141d 0x115c355465988c2 0x258e11a89628d57) (w 0xe6a4d6c4591359 0x115c50a439b88ae 0x2856207830a88af 0x2d9e4c9853f0a55))) (q (q (w 0x10525b4c3051001 0xb3c4034b6b8836 0x2dbe25c876a96db 0x26d25b8c4790949) (w 0x3c0b844ab8956 0x1a9c1a686f296e7 0x2dde323847e96eb 0x91a5bcc4970bc1)) (q (w 0xb441e74b7b846e 0x2df6064863885a3 0x132255ccab905a5 0x4825bfc4b108d6) (w 0x6bc2724b81812a 0x5c62d381709707 0x218a2d3c487095d 0x16cc28448638082)))) (q (q (q (w 0x252c25a4b8589ca 0x2e1e04d897c9297 0x1eda5c4c09b118a 0xbcc26d4b8b8a6a) (w 0x2e3e0d481ee971b 0x154a5c8c31f0a0d 0xd02446c9f9111a 0x91a5c9c1f30ba6)) (q (w 0x5e42414b958132 0x2e5e11889b316ce 0x25c25ccc3690a3d 0x14d43f04b9b8886) (w 0x5aa5cfc16b173b 0x88c0b54ba18926 0x2e9629a87ec9747 0x99a5d3c1b91539))) (q (q (w 0x168a4a4c0db1292 0xdf42944ba9835a 0x2eb606984169757 0x9aa5d7c21103e1) (w 0x15ac5424bb180da 0xf441708968950b 0xd142f64bb38796 0x2ede04c86c6976b)) (q (w 0x2ee65c281d109c9 0x9125ddc22f04cd 0xd845b54bbd82f6 0x92c0bc8ba296d7) (w 0x27bc4124ba3848e 0x101c50e8552977f 0x205c1c68689143b 0x21cc2364bc19022)))))) (q (q (q (q (q (w 0x2f0e15d871090e7 0x3fe39180ff0e3d 0x214c2a683dd0a91 0x1fe4199861c978b) (w 0x2f1e29a85510d12 0x5a51aca3513a5 0x180419c4bc98ab2 0x9f42aa4bcb9022)) (q (w 0x15643714bcd89de 0xf1c206833c979f 0x2f463cf816a878f 0x25025e9c0b70ded) (w 0x3045e949418336 0x2ec06086e697a7 0x116422d871097ab 0x2f663e4816a97af))) (q (q (w 0x13625edc7d502d5 0x2c742ab4bdd85d6 0x25ae1be896a963b 0x234a5efc3151219) (w 0xfc19c48d388c2 0x6c4964be18576 0x1b625f1c1e703c6 0x13844d14be591f6)) (q (w 0x36c56e838304d6 0x9a40c881e297cf 0x2fae0fb851697d3 0x13a25f6c1fd0525) (w 0x14545dc4bef8606 0x7c0d1451589ca 0x91a5f8c25704b2 0x4d25f9c233026a)))) (q (q (q (w 0xc9c284413580de 0x2fd601f879a864f 0x1da25fbc4f70a25 0x13bc5aa4bf990ba) (w 0x16c0c5821697f7 0x10a44464bfd80be 0x8c4296488d84fa 0x27ee03b89fa97ff)) (q (w 0x78c0af816d16fd 0x1aca600c191035e 0x300e094805100be 0x30162ac8b490f69) (w 0xb440b83371255 0x15643da84b90e92 0x5c40b433785d6 0x2d9a19bc3371257))) (q (q (w 0x242c3b9497592ea 0x1d744ba821d0462 0xcdc3368c05002e 0x126c0ed84d308ee) (w 0x263219bc4790f6e 0x8c44ba4c078482 0xc5c53049758ee6 0x5742d085eb08fe)) (q (w 0x29861f083df0aca 0x4a409889810e25 0x302e2ac87ab1813 0xf84530ca8514c1) (w 0x1cb43d6878707be 0x30365e485590f56 0x1eac5e48c0b1035 0x14d423f4c0f8ab2))))) (q (q (q (q (w 0x159434285a10a92 0x303c216842b1823 0x1d744478681181a 0x1cb43d6878703f2) (w 0x30362ac87ab1792 0xcfc5c984df0a2d 0x4925c9c04503e2 0x2aca607c095008e)) (q (w 0x2ea43b94ab38a6a 0x2aca609c26d04e6 0x30562a985550382 0x151460bc1c10aa1) (w 0x305421685eb02ba 0xf841ef89e91166 0x2f2439687ad0f0e 0x30343a28c130f56))) (q (q (w 0x30663da85590f66 0x178a60dc42b0bd5 0x14d43cb847f068e 0x70435985511726) (w 0x10b42158c110402 0x223c4598681182a 0x1cb43d6878713d2 0x304c2ac87ab1792)) (q (w 0x1ecc0fb8c0d0e8a 0x15522f1c7b51832 0x19142f5842d09f2 0xf7c29a8ab308fe) (w 0x119c2a944f987c2 0x1d72233c29309f2 0x177c14984f99812 0x1eac5e48c130aae)))) (q (q (q (w 0x178c3da87b30ab2 0x119c13d8a609727 0x155c4f485df1166 0x2f2439687ad0f0e) (w 0x1eac1f083df0bc6 0x1d72233c7b50ab2 0x2fa2530c2931816 0x15243d4849f01a6)) (q (w 0x9ec3b98ab30c36 0x1bd4530826d04e6 0x177c34084670cca 0x27fc2ab888f112a) (w 0x1cb43d68b930e8a 0x1ed42ac87ab1792 0x106c52544678bc6 0xa4c16e812908ea))) (q (q (w 0x178e1e985570bbe 0x15441c782dd10a5 0x186e2eb88b30aa6 0x292e4428c07113d) (w 0x303c43b88a30f2d 0xa4c09488a39496 0x1d742a286d50c36 0x1cb43d687870bc6)) (q (w 0x142c2ad87b308ee 0x144c27b8ab29727 0x176c340856d101a 0x2fda5f4c4b90bb2) (w 0x20644ff8ab30ada 0x4a44518bf78972 0x1d7436a8be90526 0x11dc39687ad1726))))))) (q (q (q (q (q (q (w 0x119c28587b30936 0x212a451c7b31826 0x4e438986b30082 0x186a5c9c1290262) (w 0x2d2427b8be91566 0x1eb43c385db0ada 0x228c3a284670e5a 0x228e4c08a4a8c37)) (q (w 0x1eb43c3855b0bc6 0x178e094850b0e5a 0x1cb43d688a317ed 0x1d742f181290a16) (w 0x1ecc233861b0526 0x1b5230dc4770936 0x292e3ae88a391f6 0x1dca566cacd0241))) (q (q (w 0x186c1398be99496 0x221455d889e8c37 0x2fdc287864297ef 0x2acc2ad814f1302) (w 0x1b543ae87b308ee 0x12e410182050d66 0x119c3d6872d0a16 0x7542d144678c36)) (q (w 0x186e0d684e5170a 0x2ace29989d31715 0x2cc08488770e25 0x14ac10e825910ef) (w 0x2a6c2a881290a66 0x1c44d14c0784e6 0x1dcc605c83f1813 0x1d7436a8c07181b)))) (q (q (q (w 0x177c2b888171166 0x144c33a866d0cde 0x30462998bf2981f 0x7240d94c158c86) (w 0x227c02281f100be 0x23ec0a78981182a 0x814359875d0daa 0x12e42658c0f03ee)) (q (w 0x6ce285855b09de 0x13643ae819b12e9 0x2d2419b866d0cbe 0x126c23b81b30e8a) (w 0x119c27784790f6e 0xcfc0c88bdc8393 0x298219bc04503e2 0x23ec3b9497584e6))) (q (q (w 0x1d7436a897514c3 0x2f7645c871292eb 0x133c0e088651215 0x66c1ab8206982b) (w 0x166c0ae85bf0bd6 0x14ac10e890b036e 0x1554299853b085a 0x22cc23b8c150aa2)) (q (w 0x1d74606828b13d2 0x1eac2ab85df12ea 0x7243da85591792 0x11dc39687ad0f0e) (w 0x72623384790f6e 0x17b2103c0170d39 0xcda233c42d0856 0x16fe3cb86890cbe))))) (q (q (q (q (w 0x17c60bd85f112d9 0x7243d889758eba 0x156460084e4981b 0x12f418a85ea9803) (w 0x15442aa85130a76 0x22cc2b68c0109da 0x17542eb85db1016 0x6d40d78b849803)) (q (w 0x1cb43d68c0d0ad6 0x11ec32387b308ee 0x303652585590392 0x15aa60ac42d1835) (w 0x306628d890b0326 0x154c21089210f51 0x306451787b69837 0x205c3448c1b0a66))) (q (q (w 0x191c23b872d0f5a 0x1eac00b81c908f6 0x1b543a2871304e6 0x2a6c0948b930262) (w 0x81e60687ab040e 0x1dca5c9cb7d0eb9 0x30344954207840e 0x2f7436a492b8baa)) (q (w 0xa4a5eec1290262 0x2f7439687ad10d6 0x30343d582071256 0x81e0e4847b0c8e) (w 0x1d1234ecbc90d39 0x7243d8892b92ea 0x168439687ad10f6 0x81e10381c908f6)))) (q (q (q (w 0x9124bac17b0eb9 0x7243d8817b0466 0xe5429a8aac981b 0x154428982df062a) (w 0x2c7a556c4ef12ae 0x2c7e2a889bd0a6a 0x2f243da84ef155a 0x1eb43c38273102e)) (q (w 0x175c45981c90e5a 0x81c2ea85db0ada 0x1ed45e488169833 0x1eb43c38aad1837) (w 0x15b42eb88b30392 0x307610385d50bb6 0x2c7a591c5351645 0x1eb460e8c1b09de))) (q (q (w 0x175c45981c90e5a 0x148a58fc2070baa 0x10941c5888b1442 0xd8c29a83150bda) (w 0x12f42b5864708fa 0x1ed414584ef0a26 0x9f413d86f50d3a 0x30643b98b1f04da)) (q (w 0x176c33b88b30ada 0x1eb43c385d50bae 0x148e10381c90e5a 0x19b42b88c07102d) (w 0x15445568b8b0cea 0x72423b87ad0f0e 0x81c36a84ef04e6 0x2c343a246758a46)))))) (q (q (q (q (q (w 0x12dc258887102da 0x1a442dd856d0a26 0x11dc3ae86750d2a 0x81c27781c90f62) (w 0x2dfc49881ee8ceb 0x7dc0fe874512ea 0x1ec423b87b50cea 0x1dcc10384cb0392)) (q (w 0x1a7627c8a9a8ceb 0x21ec3a28c0d0eb9 0x2e2c29a847d0b42 0x24c60e4872d0f5a) (w 0x1522510cbbd0eb9 0x30541f08aad85be 0x1cb43d6878713ee 0x19fc10e8a210e8a))) (q (q (w 0x154c26788171216 0x81c0e487b10aa2 0x1eac34e89311792 0x1dcc13986750ab2) (w 0x19d45e489ef0a46 0x1c0b941c99496 0x2bc2103c1e303ca 0x8a413345238986)) (q (w 0x6345bf4675819e 0x8c54e469d8962 0x93404d8bf69263 0x95c252821d02da) (w 0x7242e487f9102e 0x2e2a510c4e50322 0x178c406853317e6 0x28842ea867f1536)))) (q (q (q (w 0x304c2f887b10972 0x178e285861b0ee6 0x303c2898b8b0abd 0x12e460985e309da) (w 0x1ea22afc5f10f62 0x1004175841b0822 0x25fc30f836306c2 0x190c32f86771166)) (q (w 0x1edc5c5866d0cde 0x1ecc27781b30a26 0x1ec425c81c90abe 0x34c44244018be2) (w 0x135c0c882690196 0x135a2afc65f102e 0x178e277861f1262 0x194a200c4010eb9))) (q (q (w 0x24c60f1866f82da 0x202c27684e50322 0x93c600815c9443 0x292c2d187729497) (w 0x13945c281b503aa 0x194c0b681e30322 0x176c2b68c050f62 0x142c39687ad0f0e)) (q (w 0xb46014a4b8e8a 0x2a76329816d03ce 0x1b542a88c071715 0x2e140eb8a9c961b) (w 0x12cc0c8851509ca 0x142c40b8b0d0d2a 0xa4c51085c91016 0x8745738bf68a2b))))) (q (q (q (q (w 0x302c3db8521102e 0x1b5428a87731566 0x202c33b8a211496 0x14563a2850b0392) (w 0x13940c889310e89 0x222443b825a9263 0x12cc2ab89310b6a 0x139447d81910ee6)) (q (w 0x1542259c1290e8a 0x24c628988778a86 0xa4c36a84b309da 0x14542ea866d0d12) (w 0x9cc45187728967 0x50456644b38966 0x12cc2ad45158196 0x1ecc3ae84010a16))) (q (q (w 0x12c40288b0a8967 0x12dc25e87b106b6 0x144c6028311065e 0x177c2b6860b0526) (w 0x154434a869102ba 0x118c277872d0f5a 0x9f42af86f480a3 0x654559805104da)) (q (w 0x187c5fd84d70ee6 0x724405865f102e 0x13bc43b405189de 0x222c1178b0e832b) (w 0x153c18a85eb084a 0x5743b986f51566 0x654139827d04f6 0x19b43448513097a)))) (q (q (q (w 0x1eb43c3855b00a2 0x10043a2850b0e5a 0x1463ae84b309de 0x81a197c0c9116d) (w 0x1482200c5650b4a 0x5ec3db8b8b01c2 0x2212259c1c90902 0xccc3cb8af51336)) (q (w 0x424389455f8566 0x1b5410e809504b2 0x1872084c2450496 0x205c25987b10abe) (w 0x1ecc33b87f90392 0x34c37a44b38e8a 0x144259875c8abf 0x1e5c1a482a48967))) (q (q (w 0x1ea41b588270c22 0x13d420d83fd0716 0x175c45985510aa6 0xff61b087ad0f0e) (w 0x2540f3810d0e25 0x91412386d502da 0x148410e83fd1536 0x7243db8b8b0a3e)) (q (w 0x9cc40b86771016 0x15241c78552821b 0xb5c19989dd0586 0x1a042b68c0509ea) (w 0x175c2ec85db1166 0x12e439687ad0f0e 0x42454d4333802e 0x1294007816d0666)))))))) (q (q (q (q (q (q (q (w 0x12043d884b90c3a 0x17240e48273021a 0x87a084c8170ff2 0x24436a410d96be) (w 0x2e2c290821d048e 0x26ca199c1c90f6e 0x1ec425c84a502da 0x4243b983330902)) (q (w 0x42633b87f90392 0xcce13e855f161d 0x12cc02881090eb9 0x1ffc41f41098f66) (w 0xff6118829304da 0x17c43a28bfb14c1 0x197c0e4875d0daa 0x14408484cb0906))) (q (q (w 0x12ce1c1893a8213 0x157e0bd8045122d 0x227a2e4c02d1421 0x2a7c5c98a99060a) (w 0x10941c586f50f52 0x106c3db81c90862 0x17b416e85488c17 0x13dc2b5860b0a9a)) (q (w 0x2e2c41285510636 0x1eb43c384810f6e 0x30442a9460b8e5a 0x9044dc84750836) (w 0x2032348c4850f5e 0x2a4c4ee8853071e 0x144c34887970692 0x1b5430587b10972)))) (q (q (q (w 0x1cb43d687870eba 0x1a2433f866d00a2 0x175454d812904e6 0x13e43d5460b8212) (w 0x4242ea8a9b0c16 0x1292305c7b317d2 0xff43ae4691915a 0x6444428b4c87fb)) (q (w 0x72411888430666 0x1d74139877304da 0x9f43b986f50a2a 0x144c0ca826d04e6) (w 0x19b4285855b09de 0x132c24381090d12 0x48a028c60b00a2 0x7f449541098082))) (q (q (w 0x2dcc252419580a2 0x2632199c4b90c3a 0x27fc442889f1416 0x16944c083331042) (w 0x1eb436a8565029e 0x1d1410181c90e5a 0x14410286b303fa 0x1d743d9850b0ab6)) (q (w 0x1ea20cac1950f62 0x106c12d8a990182 0x227c2ab8bbf0ae2 0x138402280410e26) (w 0x7bc0f987b70322 0x2212305c17b0902 0x20844ff889f16d2 0x53c2d289810666))))) (q (q (q (q (w 0x182c3d886d50aca 0x7dc0e4872d0f5a 0x1acc0fe87450406 0x156c3d98051040a) (w 0x6543b982730a16 0xcce020889e832b 0x1d120cac1950eb9 0x1a42305c1fd12ea)) (q (w 0x227c30587b10972 0x7c40b680450082 0x7240ca81ad03de 0x1acc0fe874503ee) (w 0x6563d98051040a 0x190c2a88bc70b7d 0x9cc0d987b71716 0x1d140fb81c909de))) (q (q (w 0x14410286b303fa 0x17c43d881950972 0x6ce02881fd0e8a 0x1544344865f0bc5) (w 0x1eb4559828b09de 0x7f410181c90e5a 0x1440ca81b30ee6 0xcce02283328367)) (q (w 0x14720d9c1b30eb9 0x198c2f1451d937a 0xd243cb45bf93fe 0x26f41ca88010bda) (w 0x15542a882eb0626 0x27a433188b30c3e 0x1cb43d6878713fe 0x1acc0fe87450392)))) (q (q (q (w 0x6542778051040a 0x2cc4c845e384e6 0x6441a085cd113e 0xccc0f981f1095a) (w 0x13bc139855b0bc6 0x1d140fb850b0392 0x14410286b303fa 0x65426581b30906)) (q (w 0x227c0a3884a8b9b 0xccc0f984ad0682 0x1cb43d685bf0ab6 0x80c0fb850b0392) (w 0x81435981fd0e8a 0x132c0d9848300a2 0x135a028c5cd032a 0x13e454441958cc6))) (q (q (w 0x1ed42ac87ab1792 0x9ec08641b380a2 0x175448882930a42 0x1cb43d6881713d2) (w 0xd02086cbc90392 0x6cc3b94333895a 0x205c2ea83fc8367 0x1eac0d98bdd1792)) (q (w 0xff602887b50ab2 0x6cc5ee824f0219 0x2e2c3db85590f56 0x43602887b507fa) (w 0x1b52070c17b01c1 0x24da0d9c75d1066 0x10ac2a889e10382 0x2efc34489110842)))))) (q (q (q (q (q (w 0x1edc5c5881713d2 0x72439687ad0366 0x4342ac87ab1792 0x1a24548881a8367) (w 0x15ac23381c9902e 0x6cc3da43fd868e 0x146086828b00a2 0x644086c22f04d5)) (q (w 0x13e605e855c8367 0x1bd22cdc59b14cd 0x24142a845bf816e 0x13f418084e88b9b) (w 0x13f627e8bee8bc7 0x182e44f83051109 0x2872348c0130561 0x2b1a359c8b31196))) (q (q (w 0x13bc28946d5860a 0x1ebe0cd88c88e8b 0x1c4a421c5a108f5 0xcc2b348778262) (w 0x30435948a38072 0x12044a548ad8842 0x241660a89f69193 0x229e06088a71159)) (q (w 0x22b60e281d109d1 0x95a495c19b04ad 0x64446e493790ca 0x2646012805e92eb) (w 0x11e44f4866109b5 0x28860fe8a88943b 0x27da525c03f10a9 0x2544c74a619146)))) (q (q (q (w 0x2a461198aa894cf 0x194a54ec28b0cf9 0x172426c4aa982ea 0x217448c825a8b93) (w 0x14d438249198336 0x9fc1408a309567 0x2b9e1ed846c959b 0x99c13581c70511)) (q (w 0x158c2be80c695eb 0x77c0f9802e8afb 0x77e0fb802d02da 0x1bca586c4210aa5) (w 0x440564b0f84fa 0x2d362178b74963f 0xd343614ae795ce 0x10843354b5f8f4e))) (q (q (w 0x2dce10481f08cd7 0x2d943854b85834e 0x2e4e01f811496cb 0x2f1e106817503e5) (w 0x101a5eec1fd0ff5 0x204417c838d075e 0x1f840b54be99036 0xcc6198889a97df)) (q (w 0x1f0a44dc27d0e05 0x1e425fbc7030172 0x2fee14c8789135a 0x172a5f4c0c117d1) (w 0x5e43294c01843a 0x301616b8a749807 0x286c2b781dd10a9 0x30413988111512))))) (q (q (q (q (w 0x12442468548980f 0x303e0b6824a981b 0x15bc57e4c1183ce 0x154c18b8a469827) (w 0x84c4c84a478a9e 0x232c18884089323 0x44a60cc41f13d2 0x21ac2334c1b93ca)) (q (w 0x8e611c816a983b 0x3e260fc0c10ead 0x15dc0464c21804e 0x15de1a38466811b) (w 0x308e43d85a502e5 0x940d584ff03b1 0x4dc09c86a683b3 0x309e1a58780984b))) (q (q (w 0x159a254c2bb0951 0x9fc4a14c298036 0x13bc3d24c2b8502 0x309c3b84c2d8f46) (w 0x1d4e09b8752985f 0x1eec3978789103d 0x1f6c3c9881e9863 0x61c0bf481f8e72)) (q (w 0x30d621087c09867 0x74e14181d301f1 0x102a61bc3651219 0x240217bc0bf05ee) (w 0x66c3f44901816e 0xfc3864c398f02 0x16fc3b94c3b8ee2 0x30f609886c68b7f)))) (q (q (q (w 0x1f9261fc7dd02d5 0xd2c3694c418576 0x1ef40b54c438dc6 0x1b4c1a686a4988b) (w 0x312635d816a988f 0x1552625c42f0de5 0x300c2424c4d985a 0x314625683d0989f)) (q (w 0xb34590864f079d 0x2acc40686fe98a7 0x2c84327837098ab 0x314a1b8c49b059a) (w 0x12542574c538936 0x316616683ce98af 0xfc61d80c10f31 0x1dd262dc1150222))) (q (q (w 0x2444d34b17962e 0x2e5403480aa98bb 0x5fc3294c5f8132 0x318e277867c98c3) (w 0x1fb43f48ba50899 0x2cfe2778b3e889b 0x1f0a632c4ef13e1 0x35c31c4c6792ae)) (q (w 0x285618e8a1498d3 0x19d20ebc1d7064d 0x4f4197432784fe 0xbde22d82f68ceb) (w 0x2f823ffc06f0ffd 0x88c51a445d88ba 0x28d611a8be68447 0x2e9a0ecc21303b1))))))) (q (q (q (q (q (q (w 0x123c3344ba782ae 0x2c8e0ad8b228cd3 0x21022cdc48f0b35 0x5845cb484188c2) (w 0x2f2e22c8bca972f 0x2b9a568c45f15a1 0x113c453445188a2 0x2b9e2408528914f)) (q (w 0x2d3a0ecc28103b1 0x1244591445988b2 0x113e227866a9647 0x6c2226c44d0fc9) (w 0x13bc3e6466b838a 0x232c48884cc969f 0x13cc1b28684899b 0x11e45aa8a9f09e2))) (q (q (w 0x2d564ff86630a6a 0x1bba5e1cbc30e39 0x2efa5f0c7750852 0x1efa5f3c7d111fa) (w 0x31ae1dd85910576 0x1dda48ec0bb1239 0x25ca636c77307b6 0x10a455949738006)) (q (w 0x154408e85550aa2 0x129400782c2823b 0x28e44b884dc8587 0x214c0de44a586fa) (w 0xdc61b88c52837b 0x314e13b80b704b1 0x1b9c38a84291239 0x2476390870d0e3e)))) (q (q (q (w 0x26c232ec65d0561 0x24043f54c6f87a6 0x288a480c7050f06 0x69c0b54c71845e) (w 0x230604f88c098e7 0x2d9a0f1c1fd03c5 0x4fc31c42238446 0x31de55c834098eb)) (q (w 0x1fea63cc1431171 0x119c60a886b13ee 0x32c5c04c7b9036 0x273e02089ce98fb) (w 0x29262108a491619 0x156a63fc0770499 0x27f420a4c8188c6 0x1f40a480a69907))) (q (q (w 0xf6c1e58050990b 0x1ff436b4c8787a6 0x21c04c86c70d9e 0x4360d6810c9913) (w 0xcfc17588471199 0x4dc09886e6908f 0x323609887109917 0x29a647c1310e39)) (q (w 0x322a00ac0ab002a 0x4c02d4c91819e 0x5740028c289927 0x3256137856a9853) (w 0x325e0ac815b0a49 0x27c42908317023d 0x1e1c447867b1716 0x108423c87b70f5a))))) (q (q (q (q (w 0xf843d887b70f66 0x93c4a683db07be 0x1084523411f98e2 0xf843c387ad1716) (w 0x1a244a683db07be 0x142c08f84cb102e 0x88a08fcc711902 0x8c413581ad0906)) (q (w 0x14cc1ed8a488447 0x20fc638813500a2 0x47c118826704da 0x152425d8c7a823f) (w 0x326644786810a6a 0x47e08f88fb0dad 0x2172644c0a11911 0xf6c4a64c9b83f6))) (q (q (w 0x10842a28a46993b 0xf841ef88170d12 0x1b8464d86a4993f 0x32244fe8c869937) (w 0x15bc4a683db00a2 0x96a644c11f1022 0x704342419f833e 0x9cc54485490aa2)) (q (w 0x1a2433f842b0a6a 0x328640d8315102e 0xf7c1f0842d1861 0x32845df85510382) (w 0x1e2429a82731512 0x1efc40b86890e5e 0x47c64487750f8a 0x31ec3098c04823f)))) (q (q (q (w 0x206c544842b13ee 0x30164088a0907b6 0x2172618c8330dad 0x30c408f4c7b807e) (w 0x1cec1fe411f9912 0xff629a8b3d0f2a 0x15242a884b715c9 0x1fac0d984d895cb)) (q (w 0x7dc57285350a96 0x1fec33f86890cc2 0xbac40d881713d2 0x2eec1368c81082e) (w 0x320a0d9c73f023e 0x1cfe29a8a4f0836 0x105c572830507f9 0x19fc34481f703f2))) (q (q (w 0x206c40b87fb0836 0x9b4017873f0fbe 0x32040d9810d1776 0x106c33841b3823e) (w 0x154c48287fa87fb 0x1e1c3d68b8b04da 0xf841ed8bbb0e5a 0xbc63888170d12)) (q (w 0xe7454f46718366 0x1ecc5df84790836 0x23043d887b71716 0xf4c08f8bbb04da) (w 0x19c20d9c1b307b6 0x32620d9c1b3021a 0x2a6a1cec91502b2 0x19c639a877d120a)))))) (q (q (q (q (q (w 0xe743c1873b1809 0xedc14a82d70ce2 0x28242ea881b00a2 0x3034447867b1022) (w 0xd841bf88170cfe 0xfec40d841b082a 0xe7608f81b3005e 0xf4c1ed88c100a1)) (q (w 0xe7608f839d0ce3 0x21ac2b58c170ff5 0x2a7c0ad829b08ce 0x303420a82df06c2) (w 0x19fc344841b0a92 0x1cb629a88171036 0x5740b68b2d1829 0x13640c8819703de))) (q (q (w 0x105c2a5854305d6 0x257c330841b15ca 0x206c0fb867f0d12 0x2a2440b888f13d2) (w 0x1e5439d87eb04e6 0x1cb43c187e70fbe 0xde43488c848e7f 0x1b941828b5f00e2)) (q (w 0x106c3828415082e 0x1cb43f0881b13d6 0xe7439f848514fe 0x19c4640811f0366) (w 0xe0c20a41b3823e 0x206a0d9c11f0366 0x6cc20d811f0ce2 0x6ce0db8864823f)))) (q (q (q (w 0xe7603980750a61 0x1cc338c06d048d 0x21da08fc11f0d23 0x118c1ed88231702) (w 0x14d454f472d8252 0x1c8c47683690e7f 0x21dc09887150e3a 0x21de08f81290c72)) (q (w 0x5aa482c1290c71 0xe1415783971546 0x8bc5dd807904fe 0x2a8e03e809103b2) (w 0x1c3429a8273089d 0x2cb609887150e46 0x4a464088771546 0x322c2318861187a))) (q (q (w 0x2cb243bc11f120a 0x47c482887718e2 0x2cb2551cb8710ef 0x47c43b8aa31922) (w 0x2a8e47d8c3c90ef 0xc17580c30815 0x22c3888579067a 0x4c438a87070e1a)) (q (w 0xa5415982c10576 0x1441ed83b70772 0x1f403c83610702 0x22a446582330122) (w 0x323c551888f13d2 0x47c4828c3d1916 0x4a44c042c190ee 0x92461980a690ef))))) (q (q (q (q (w 0x30f4039806d00ce 0x47c09482c110ee 0x24160948c688493 0x6d45c14aa39546) (w 0x10ac21684ed0cd2 0x2d545df85510e3e 0x14d42a482730976 0x19fc383870f0a16)) (q (w 0x1c3401788170d12 0xbfc2094b2d87b6 0x2304404841b03d6 0x9cc0288bbf06fe) (w 0x1c6c391870d165a 0x12140488aa30262 0x24146478c3d1902 0x297a551c11f0492))) (q (q (w 0x2a8c1c182330122 0x9244828c8b187a 0x241464580d1023e 0x2e32124c11f0492) (w 0x21a42224aa388f2 0x1c8c476873e965b 0x8bc03c83610262 0x1f40488c8f021a)) (q (w 0x2eba39fcc8b187a 0x1a441604b55808a 0x2d7e098871a8583 0xb0448282230e7d) (w 0x2b92111c11f0492 0x19fc108853504e6 0x1c3439188170d12 0x92423188610262)))) (q (q (q (w 0xb0448282231902 0x23043964223823e 0x47c160822307a6 0xe0c11980788447) (w 0x30f4048807d0446 0x47c16089051916 0xb044828c8b01a2 0x9cc453411f823e)) (q (w 0x27c4b542239112 0x46e08d80508493 0x1eca160c1410249 0x1e62396c71f08be) (w 0x1cfe5eb871508c2 0xeae1d583b10c95 0xec638d84610f3d 0x1b4a325c12908e9))) (q (q (w 0x1c72453c6c708c2 0x1ef2572c7bf08b6 0x24aa5c5c71b08b6 0x120c548492b84e6) (w 0xc1403687ee97af 0x10523f7c83117ae 0xe0c06b863908e2 0x18e63f7889f002e)) (q (w 0x120c51c897112f1 0xdf447980171522 0x116c39046398c72 0x116c38447ef8f86) (w 0x116c36347098e8e 0x27c08d47478dae 0xacc40e4bd78c72 0xf441e9853308ee))))))))) (q (q (q (q (q (q (q (q (w 0xe044bc852d0a62 0x2f5c3f78ae50466 0x18e651386390236 0x1ec63d8845f0e39) (w 0x2f5e3da845f0e41 0x19fc1d9867712fd 0x14d41d5880d103a 0x117c25c872311da)) (q (w 0x2f5c3d8863900a2 0x18e42428abb0e5a 0x256a1d5c89f110a 0x276a1d9c95d166a) (w 0x25fc2a482b306c2 0x1fe433b86810c3a 0x12e423c86890d1e 0x1f8447f87d88d1f))) (q (q (w 0xbfc1d987d50fba 0x11bc54c47b185d6 0x23040f583d30f62 0x18e400b809f06fe) (w 0xfa43a347b18756 0x27ec1234747802e 0xeac04f87470ff3 0x26340f547478f62)) (q (w 0x5c04f837f1472 0x1d1c1d58639090a 0x1c240f6824a8f63 0xb427684b90e92) (w 0x16cc19f84e30322 0x2e2c04f83b30602 0x1ec4572873f0fde 0x18e424280170e8e)))) (q (q (q (w 0x1a3c1b143ab8756 0x1f743f087d9173a 0x2adc40e43b38faa 0x1f645ce847911fe) (w 0xc7c54c46398fc2 0x1c2606b8c828d1f 0x11c463447478756 0x5c3a383ab08e3)) (q (w 0x25843fc47478236 0x28400b897d0142 0x7aa1d5c7470756 0x1d1e05081eb93fa) (w 0xeae00b85590755 0x250231fc09f0c7d 0x16fc3b986f504ee 0x173426c45bf88be))) (q (q (w 0x1b9c0cd853504ee 0x16fe2df870d0e46 0xac424382c90c9d 0x235a2e6c3970706) (w 0x9cc126894102f6 0x1c34059806d00e6 0xbac1d5893b082a 0x221454c860b0e5a)) (q (w 0x1240a685be8e93 0x17c416488d70d1a 0xde42e682b108ea 0x1cb427787490706) (w 0x2a64175860b05fe 0x221400b805108be 0x2f5c1d5889f11b2 0x17360fe81e68b7f))))) (q (q (q (q (w 0x11ac2dd88d702da 0x155423b86950be2 0x117c373827d0436 0xbac01684ef00a2) (w 0x266c19e83410e5a 0x10dc21d82b10592 0x2f5c2df841b0872 0x227c46c8885002e)) (q (w 0x86e00b85590756 0x86a2dfcc570c9d 0x11c400b460b8e12 0x46e08d821b0c16) (w 0x121c10dc09f1399 0x11c42ac882c88e3 0x2b2c1f38971156a 0x126c00b8b21059a))) (q (q (w 0x24ea238c11b0756 0x121c416460b86fe 0x11cc460464f877e 0x229a384c0170236) (w 0x46c384847507d2 0x229a384c01708e2 0xac416583cf0132 0x1c2421c843712e2)) (q (w 0x46c1d580170762 0x258446043b188e2 0x46c06b80a1002e 0x267412643b18762) (w 0x28403a89fb10ce 0x5c0a384730796 0xec439f80a10756 0x1cfc4c0811b08e2)))) (q (q (q (w 0x48208dc4710762 0x1d6a1d5c3cb00ea 0xec608d870b08c2 0x1f721e7c2ff12e1) (w 0xf4c1e787d50c72 0x11862438371002e 0x2f242308adf0821 0xefc41344618762)) (q (w 0x11861d884611336 0x1186230837f12dd 0x46c385845f0eb9 0x1d7a230c46108bf) (w 0x116e08d870b08b6 0xf3c4b7446188c2 0x104447980170762 0x1a7a1e7c46106fa))) (q (q (w 0xf3c22f44118706 0xe9e1d38410879f 0x120c208c3810d3d 0xf3e1e7845a88c3) (w 0x1214158898d0765 0x11bc1e38acb058e 0x10dc21c841b0ab2 0xece1e783b1002e)) (q (w 0x23cc4b886490561 0x10e41d983b106fa 0x117c00b83cf086e 0x20ac18e8ae0802f) (w 0x5e00b845a8763 0xece24188690821 0x21a434f89671465 0x5c08d80e6878f)))))) (q (q (q (q (q (w 0x46e0948152802f 0x13720a9c097139d 0x27442b43cf8702 0x58c0b38a308823) (w 0x73c015443782d2 0x1dfc5e687808873 0x319c3e0445b8dde 0x11c61a786a488bf)) (q (w 0x22cc465840708bd 0x4ac3534639802e 0x26b438f4649825e 0x101a384c7150e22) (w 0xb42396c0170182 0x32343cd473f8142 0x1d7609887cc8e93 0x18e604389b10c71))) (q (q (w 0x1c7a3b9c1310e29 0x4ac37b47b18eba 0x9544ab47ef8e2a 0xe3434484d908b2) (w 0x27fc40888170cc6 0x117a3fcc01709de 0xd2c371481d84e6 0x1b3c04b8908910b)) (q (w 0xd2c3bb489f8252 0x5c6008bc0914f 0xc8c434844a91af 0x2de246cca4d0902) (w 0x5c54448ed8926 0xa9c154844491ff 0x256e1b089ac9283 0x7224b0c9a908b1)))) (q (q (q (w 0x13c452941c9802e 0x1dcc3dc497f868e 0x12041918b2c931b 0x26c44d7499d949a) (w 0x1b1c38582f30132 0x26c638b87110e3e 0x26c44e6c0c111ad 0x25fc2aa49b184e6)) (q (w 0x1c2422788b30a76 0x1c7c38c851913d2 0x106c4d8497f802e 0x3042e7872c9363) (w 0xafc2a184a28b9f 0x257c29d83471272 0x1c74447844f135e 0x1c5c38c87070e22))) (q (q (w 0x173e00b82730b9e 0x138c27484770322 0xe642228323063a 0x26c44ce84dd06c2) (w 0x156420889410836 0x1dcc13981c88e5b 0x156420d872d0f72 0x9cc626472d8822)) (q (w 0x276e13988d69363 0x1c8438f82f30ff1 0x27a445989b10822 0x1fe600b872d0836) (w 0x262232ec8f30cb9 0x3044ed4989802e 0x2a4a3fcc41b0ff2 0x20724d8c9ed05aa))))) (q (q (q (q (w 0x1cb420d87f913de 0x2a543dc47f9802e 0x9dc05d88d6903b 0x2a261a587b89467) (w 0x28cc45989b10de5 0x1e143ce841b13d2 0x5c139879f0e56 0x104439049b18f4a)) (q (w 0x106c13988d70182 0x23641e74a958e5a 0x2aee3fc8ab7924a 0x1cd44f682d510a5) (w 0x187256fc7d50f1e 0x15ac15b864708fe 0x12e43fa87f31526 0x13dc247841b15be))) (q (q (w 0x154c276853b149a 0x132c28c841b0aaa 0x223c4af89e91166 0x1fe44d88273002e) (w 0xade55d8a950e5a 0x1c84371809705a1 0xbee39582fa85a3 0x1cd43f9c34713b9)) (q (w 0xd1c3b049b18f96 0x26c425c87f513ba 0xd84202829705f6 0x123c061873f09ba) (w 0x30e00b84f509ee 0x1c5c38787070fe5 0xb4406080c30e22 0x235c2aa85530182)))) (q (q (q (w 0x257c4f488b31196 0x26741398017111e 0x1cb420d82b71282 0x2a4a061c7f90996) (w 0x106c4f488b30692 0x1e6439787bb0f12 0x1cb43e1801704e6 0x2cac39040c38186)) (q (w 0xb4609586c4856f 0x25fa17dc46f0185 0x2c3226ec71704e6 0x2cc4ed472d8d12) (w 0x1cfe09e80970242 0x1e6c39f87490391 0x30426e47f384e6 0x1fcc1d4873f13b6))) (q (q (w 0xfe44ce84470836 0x30c17d8941073e 0x19d43b981c889bb 0xfe426e87b904e6) (w 0xe7c4a084470836 0x1f3a26ec2fb0186 0x2a9c46b473f969e 0x4f404b82730836)) (q (w 0x1d2411189e68fe7 0x106c3cd87f30e22 0x1fcc1fc4223802e 0x273438b47f3873e) (w 0xd1c52985ce8ff3 0x1fe422784910a76 0x6441d482730a32 0x1fcc27184e908ee))))))) (q (q (q (q (q (q (w 0xc3c1e9841b0446 0xe7c1fc831d0646 0x19d43b9881a8447 0xfe423082230f72) (w 0x250422383d30836 0xbec061839f088a 0x187a061c01709ba 0x12544bd422385e6)) (q (w 0x1c5a17dc49302c6 0xe7e64586f90256 0x2a21fcc21103e5 0x1bda222c07d0126) (w 0x12045944461826e 0x173e30e871c89bb 0x1e7c479895b0fb1 0x1fe62ac84468fe7))) (q (q (w 0x197c34f84770445 0x262434483610cbf 0x1bbc3c0827d08b6 0x1b1a22dc7710efe) (w 0x25e436642d185a2 0x23ce223846f11af 0x256e00b89ef1899 0x5c4f4863905f1)) (q (w 0x2e44a987008c73 0x5c385863917ee 0x18e6223841b147a 0xfa431c82311729) (w 0x23cc22584471332 0x106c3fc80c308b6 0x1c844f78bcc8c73 0x254e00b812b0e3e)))) (q (q (q (w 0x26b433085330ce5 0x1c0c17989e918ca 0x5c4a986f30e02 0x116c47989990c72) (w 0x1fe422380c30836 0xe8c45d8bb288b7 0x116c15782ab0732 0x116e1cc8620855f)) (q (w 0x111c2378ab7055d 0x1b5c04b8698855f 0x117a04bc12b0e2a 0x106c3fc845f93de) (w 0x5c15786f704fa 0x5c0948bdc8c43 0x18e404b8bdc8c73 0xc8c18e88c305e2))) (q (q (w 0x156422d87c30896 0x1bdc13e862111b2 0x249406182af0eea 0x31ca04bc017088e) (w 0x26dc4c242af8456 0x5244db86ce85e3 0x3ac07880c305e2 0x16da075c0970ab2)) (q (w 0xd0c52942f1802e 0x25344d683df07c2 0x146420d83a90647 0x15643bb84478ef2) (w 0x54c357445b8efe 0x1b3c09881390e1a 0x15643b8877708b6 0x1ae419141398186))))) (q (q (q (q (w 0x1d843ad834d0d7e 0xabc13341538752 0x106c0a942af84d2 0x9320a9c5590a32) (w 0x54c118817b013e 0xf7c52941538272 0x116e38c87090647 0x2bec12f83810a59)) (q (w 0x16dc0e48bd88b6f 0x9fc136841b0c62 0x84406789b70502 0x4e42ac81530c43) (w 0x2d7c5ec4153812e 0xa0431885b702d6 0x84406789b704fe 0x4e4589815310c2))) (q (q (w 0x4e604b855901d6 0x2c4c3b986211675 0x156409c87750f72 0x3ae07580970186) (w 0x4e600b89610225 0x1ddc3b884470efd 0x1a1a0a9c0c30ab2 0x206a223c0cb046a)) (q (w 0x5c1a1834708b6 0xce41b083c888b7 0xf2600b82f3135a 0x21c1e487d7193d) (w 0x21045fd83d30bfe 0x5c01f881b13fe 0x16de01281b08793 0xea43ad83c908b5)))) (q (q (q (w 0xbc3b0850b0a32 0x3ac0a98559088e 0xf2600b841b012e 0x9aa22dc0cf155d) (w 0x116c07782810362 0x25c1e486218462 0x1a1a0a9c15301d6 0x1dd43af82311116)) (q (w 0x3ac04b80c302a6 0x4c444f870c82a7 0x3ac22343c98eee 0x4c43854447812e) (w 0xf2455284470c73 0x25c0a980c30ab2 0x15640a983c90c42 0xecc061809701d6))) (q (q (w 0x88c591854e81d7 0x189444386630d12 0xbcc4c4840504f6 0x19720a9c01709de) (w 0xece22084431736 0x1e040a98361114e 0x106c3bd87710efe 0x232c2c243c98936)) (q (w 0x256c13689e904ce 0x200c5494447802e 0x27a446588b3080e 0x1e4439b87d70fd2) (w 0x27b416a8447135a 0xd8420d84930a4e 0x236c4f64447802e 0x54c3ee452788de)))))) (q (q (q (q (q (w 0x54e3ad85270fb2 0x111e24984470765 0xd8424d841b02a5 0x54e22084470d3e) (w 0x54c4e9863108b5 0x3ac1e4855b088e 0x1e020a9c0c3012e 0xeca1e4c771114e)) (q (w 0x1f0c54487bd0702 0x3ac04b81530f32 0x1dc44d6877e82a7 0x1a7c1b08a030836) (w 0x25c0a9848310d2 0x27743f443b38186 0xb542aa85530e6e 0x2fec4f688b3135a))) (q (q (w 0x9b43f989e912b6 0x21a434f83610836 0x54c1d980170906 0x156a0a9c09701d6) (w 0x117a0a9c15301d6 0x280c00b841b04da 0x25c06181530eea 0x30c3ab40eb81d6)) (q (w 0x47e00b811e82a7 0x15644ce877702a6 0x1d5a0a9c0c301d6 0x1dec04b8b9b12f2) (w 0x54c3c088a70186 0x29420a9c0c30ee2 0x6b404b8a0301de 0xf1a077c15301d6)))) (q (q (q (w 0xbee24082fb09ba 0xa340b78c1b02b9 0x2a4c13d803f03ce 0x1c9c3b187670e16) (w 0x1d6c3b581fd0eb2 0xbc4f682d50836 0x20442b789e91166 0x156417d89ff112a)) (q (w 0x5c04b80eb01de 0x23b404b8b9b0822 0x3be04b844301d6 0x8c445e8b9b12f1) (w 0x25e0a9809701de 0xf3c1e987510ec1 0x3ac04b899d1282 0x1d7c04bc15318e2))) (q (q (w 0x25c061877518e2 0x1b9c09986a8812f 0x3ae2f486668187 0x1742077c6390ec1) (w 0x19240614153802e 0x44600b81108187 0xeda08ac0170229 0x5c23642fb802e)) (q (w 0x44e00b81128767 0x102208bc017022d 0x5c20343b7802e 0xf3e00b8404878f) (w 0xef21ddc0170775 0x5c1dc43bd802e 0x101600b840a8773 0x205219cc0170671))))) (q (q (q (q (w 0x5c4704407802e 0x102e00b85728813 0x21fa208c0171035 0x5c4e04447802e) (w 0x117e00b881688b7 0x190a236c0170c4d 0x5c2ab44dd802e 0x15ce00b888e8aaf)) (q (w 0x20422c2c01713d1 0x5c4ff45d1802e 0x188600b8a068bd3 0xbe2313c01714e9) (w 0x5c01742f9802e 0x18e600b8ad4805f 0x1992321c0171215 0x5c29e4649802e))) (q (q (w 0xa1e00b82868a7b 0x206232ec017153d 0x5c4f84665802e 0x19ce00b8bbe8ccf) (w 0x2f022e5c0170b95 0x5c3d74699802e 0x1c2600b8a208d73 0x1aca3a8c0170ff5)) (q (w 0x5c50e46b3802e 0x1ebe00b8b1c8ee7 0x77a3f9c01717d1 0x5c60c41df802e) (w 0x1fee00b8a1a8ff3 0x301a3a9c0170ea5 0x5c5ee4803802e 0x205600b8c649023)))) (q (q (q (w 0x31aa40bc01717cd 0x5c44b4819802e 0x21a600b8c5a9037 0x133243fc01713d5) (w 0x5c43944cd802e 0x223e00b8a4890e7 0x204a44bc017149d 0x5c5c94813802e)) (q (w 0x227e0598404802f 0x174245dcc130ba1 0x7c401748c3871a 0x239405d891891b3) (w 0xeea470c7050f06 0xd841de48e59412 0x23ce0f9802e91db 0x2762485c9b503dd))) (q (q (w 0x17c40174919827e 0x1fb24a9cbed1283 0x1d540fe895b8ab2 0x25fe1128a2292c3) (w 0x24324c2c0b70225 0x2c49649998716 0x44c0f381e5003e 0x24b641c85bb022a)) (q (w 0x63a4cec37f138d 0xa4a0c7c1790986 0x3042496c5df125a 0x242438249b18b76) (w 0x4a40988723026e 0x4c439186e5011e 0x26d62b785d09213 0x285a2cac59502b9)))))))) (q (q (q (q (q (q (q (w 0x1c124e0c27308be 0x4bc09987230cea 0x213c3b649cd8d86 0x7f42ab85bb03ce) (w 0x273c039802d0eaa 0x273404781250242 0x1b409249d98252 0x99c03780a893b7)) (q (w 0x2a4c13680cf00fa 0x117c4e086890f06 0x27b423782d50026 0x2764391812b0e0a) (w 0x1cec3ca87df0fc2 0x106c48487d10252 0x24243e8895b139a 0x27660488c8492b7))) (q (q (w 0x25b408081cd17f9 0x276405180a500b2 0x4ac4c0872293b3 0x11d42ac89d90e0a) (w 0x1f444ad876d0252 0xd243d349d99212 0x144c59f89dd0602 0x1e54332845f0cda)) (q (w 0x1f844dc83d30e76 0x27762ac87ed0972 0xca44ee89d90fcd 0x256c09484751372) (w 0x276648487d10fc2 0x1c1409581190e45 0x26e44ec802700aa 0x1f84094895b08ea)))) (q (q (q (w 0x1faa4ecc9090fa2 0x1d5447081af09d2 0x4944e78c79005a 0x4ac3e28723011e) (w 0xa419087051532 0x26e44ad8129004e 0xa648487d10fc2 0x1e0c3e280c10b95)) (q (w 0x1c8c10e80731342 0x260412389fd11f6 0x18c051828d0eda 0x11d44dc89d90052) (w 0x1f443f0895b0252 0x91c3b640299212 0x238603e80f900e6 0x1f4470806d01f1))) (q (q (w 0x1c8c095870503ae 0x4a44ad80290ab2 0x16120ebc9090fa2 0x9f408e88e19166) (w 0x13b40eb832f0e0a 0x1f844dc80290d1e 0x1f44094895b08ea 0x18a014c2911212)) (q (w 0x9c08ec0f9014a 0x1b9401489cc83af 0x9b40fb87508053 0x1882347c10100be) (w 0x9f45f646218336 0x13944d283409213 0x256e0d6804503ea 0x1fda4d2c2e11335))))) (q (q (q (q (w 0x50444841ff83fe 0x22461178bb08fef 0xd024e6c8cb0809 0x6b457649d983da) (w 0x279e0bd84b493bb 0x22fa4f4c5810905 0x54a27fc4e509fe 0x282435548bf86d2)) (q (w 0x27be1b4840493d7 0xc1a4d4c9a90809 0x6ec12d49f1863a 0x188c1e349ff8386) (w 0x281e08783bc8c47 0x26a606089a910a9 0x1dd250bcbf90ead 0xef21cdc7830736))) (q (q (w 0x10a45194a1b86d2 0x28860d48b72943b 0xce2519ca090779 0x28f63008117076a) (w 0xda44eac9d50b09 0x109417b890c9493 0xaf415a88cb084e 0xbcc32c8585135a)) (q (w 0x1244245865c921b 0x55c0ad84da949b 0x293414a890c949f 0x198452783690cb2) (w 0x45a32cc2f30b0a 0x241c2f4490d807e 0x29362218c20920f 0x9a2527c4210765)))) (q (q (q (w 0x59410b45b78b6e 0x198c2f44a5382c2 0x1a2e22f868a94eb 0x6040f74a8989de) (w 0xd0417f8afe8303 0xbcc4834a93867e 0xa0413f816a920f 0x2a7e1798404952b)) (q (w 0x155250bc5bb142d 0x65c4874aa791c2 0x44c12d801b000a 0x22242e8856f05f2) (w 0xf642f64aaf8b0a 0xd245da43d587aa 0x4cc1388750956f 0x11b629a846c9577))) (q (q (w 0xaec472c8e50ba1 0x2a9e1398aa695ab 0x2a0256fc5350ccd 0x2b9619f834105c2) (w 0x268a57fcc810f9d 0x26cc0bd80710906 0x24437149a3835a 0x4ac2044b1d91f2)) (q (w 0x27b40098b629643 0x29344dc84751647 0x16a594c16b010a 0xae18e80130056) (w 0xa14055806f047d 0x21d41698ae712b6 0x8fe02283410616 0xac41d183a502d6)))))) (q (q (q (q (q (w 0xac284897712ce 0x114400831d15ca 0x28242e842859652 0xa2595c2fb12b7) (w 0xd841b48079045a 0x16c05280a31656 0x2744190816b0fde 0xf4c1f489b900a2)) (q (w 0x21e4594828508ea 0x1141a082b31002 0xa1621487008147 0x2aa4e8ca7509b5) (w 0x26fa505ca0b1372 0xa1429685311386 0x198c1b483b70052 0x17442f488cd071a))) (q (q (w 0x11d41e983e900a2 0x19c03a8a0b142a 0x374036816b00e6 0xacc40082eb0fde) (w 0xa1605980450682 0xbfc466c9b908e9 0x1aac3af440f881e 0x14b4014895b1387)) (q (w 0x8dc11e8c5d00ea 0x26e402880270202 0xacc1e9846f07d2 0x200420780450682) (w 0x324c4f64b29810a 0x5ac594847501da 0x28c08c840f050a 0x282a051c0451002)))) (q (q (q (w 0x11d450a806d00ce 0x1a3c45040679002 0x2940b58c5d0ea2 0x26e4572832100b6) (w 0x28c022880100ce 0x3b620486ec80cf 0x2940b58c5d149a 0x20044dc832100b6)) (q (w 0x19e03380a3008a 0x259c1d183a5047d 0xc74022802b0896 0xc740b585091646) (w 0x844400806708ea 0x19e0fb820d0412 0x11d421d802b12ed 0x82403382ff1372))) (q (q (w 0x212a015c801008a 0x4ac37640678086 0x1aac37b40a381da 0x28242b889011642) (w 0x28c5f985d10aae 0x29408085a3123a 0x16c15981c5039a 0xf4c0fb834117fa)) (q (w 0x294c29f83e900a2 0x155a051c02f07da 0x7dc0488119942e 0xbc40f34209805a) (w 0x824053423f82da 0x1a41238118850b 0x7dc2d18209050a 0x33c5264119805a))))) (q (q (q (q (w 0x734141828900fa 0x19ac02c89b90232 0xc84529802f0146 0x26e454085590602) (w 0x28e033802b07de 0x1b9c37b8a3b0ddd 0x14f43f787508233 0x2ac043839b04e2)) (q (w 0x168c2e8838d0232 0x10e45fe81c5039a 0x21d402882d315ce 0x259c15883a3074a) (w 0x106c17581f713da 0xacc23a831d0616 0x71603e80b08233 0xcec08c899f1249))) (q (q (w 0x11d42ac80670056 0x1f422540678146 0xd0402c80b1074a 0x28c23a831d00ce) (w 0x25dc009806480cf 0x19c17f89b908ea 0x196237806480cf 0x19c19f80591532)) (q (w 0x1f40368a4c8147 0x46623a89b9190a 0x16408c846f0389 0xa208cc067067e) (w 0x17440768a091386 0x12c42408c4f07a6 0x74410b8505030a 0xdec02881830652)))) (q (q (q (w 0x19423a83e91372 0xcf402c80550566 0xac0fb8559067e 0xae08c80a300ce) (w 0x1563e180c10f01 0x166a032cbe50ec1 0x28e2a880678636 0x1482032c0650eed)) (q (w 0x64432140ed8a6a 0x7461078afa8233 0xeec1de838906dd 0x2c27c887a8413) (w 0x217420381e90226 0x155c41c85bb0336 0xdee0e08066850b 0x20f21cdc1491695))) (q (q (w 0x6160d681f1030a 0x29c05582e912d1 0x2b402b80aa881f 0x2b606780f680af) (w 0x23ca21cc03f0671 0x1d42225c1f703fa 0x82c0b5450584da 0x19ae61e86d88a7b)) (q (w 0x2c32347c8ef0f95 0xee241ec2931102 0x15cc454841116d6 0x1c8415b85129097) (w 0x228615d8a1a9103 0x1c5a477c1fd0f49 0x23844ab490196ae 0x255e1668050923b))))))) (q (q (q (q (q (w 0x21524b3c1ad09c9 0x10843f94969936a 0x282e175861e933f 0x21e602389db10f1) (w 0x172a4edc1791541 0xbea50ac2f91486 0xb3410d4a1786c2 0x22440e387fe8437)) (q (w 0x294e41986d2838f 0x138450282a90a7d 0x26cc4d181790362 0x71c5d08891013e) (w 0x1ffc6048bf3047a 0xeca0d8ca53107e 0xaec50b41c787b6 0xdf462884829123))) (q (q (w 0x7f461c49a3924e 0x2b960648c7494a7 0x29320c7c215031d 0x53c0154215829a) (w 0x21a608188688057 0x2662526c157151d 0x5240eb49998532 0x2a3e14c8c3683af)) (q (w 0x141a27fc1ad09fd 0x33448141d583aa 0x240e01688d08a0f 0x23a202ec27500b9) (w 0x1c4c390871d1786 0x2c8e0fd86b6961b 0x3ea594cb4d0821 0x16c10c41d383a6)))) (q (q (q (w 0x1e6406087708433 0x30454f4b2d8e22 0xe0411a8530953f 0x1c8410286a8966b) (w 0x2cee0498c848d53 0x1c5a222c8090889 0xfc3d24b3f97ea 0x24c03c4b4b8e42)) (q (w 0x9cc13e86ee969b 0x2d7e2108798969f 0xbea29ec20f0a79 0x27c42714b638576) (w 0x31043d249f188ea 0x1be409986b696e7 0xb419c4b79984a 0x25be1be896e9717))) (q (q (w 0x2d0617d8b410ecd 0x15922bbc5770765 0x2e4e14985550382 0x95c00f81b71499) (w 0x284363425784b2 0x2eda5cdc247172a 0xb740724bb18142 0x1ec0df80e881cb)) (q (w 0xa942f685750ad6 0x3a6000808a80f7 0x1c2a0dfc31b0c55 0x1c822bac6c711f6) (w 0x1f40564bb58ab2 0xe0410d889c815b 0x1aa43a8489d8466 0x106c13e8672976f))))) (q (q (q (q (w 0x1c8c38d89ed0dce 0x287650e870c977f 0x106c299827d0aa5 0x117c34489ed0dce) (w 0x8d42c04bc18e36 0x28744fe8bfe9793 0x1b9c4bb87150e16 0x2efc5e0871b13da)) (q (w 0x2efe4618458943b 0x2f0615d84790c39 0x1dd405c8bd50ddd 0x66c3d14bd397a6) (w 0x28f62b78a3c97ab 0xf3a5ebc19b0ff5 0x4bc3564bdd862a 0x2f9e09786b497cb))) (q (q (w 0x2fa6039806901f1 0x286a5f9cc1f0ebd 0x286e38a87231786 0x2554360812f1259) (w 0x2fd639c87db0f26 0x1e5c3cc8a490f4d 0x1c0c33286fe9493 0x1c845e185ce97f3)) (q (w 0x1c8409587028b9f 0x1bb4095870a9787 0x174451e89cc97f7 0x273601f82f30b0a) (w 0x1f043d48bc10f7d 0x22fc51689d48f53 0x73c10c4a2d86d2 0x86616184a2839f)))) (q (w 0xb0e05d82710ff5 0xe72600c55910c1 0x4a402f4c058902 0xdce1b988f0980f) (w 0x23c636281370db1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(10,6198826668829495689360),(11,10551893420373096783894),(20,16241279009),(21,8412728721339046895761),(23,1425454),(36,932353986195079312),(40,1753174),(42,8855419042361449373723),(43,7969682573058819367055),(46,1711431637256331309),(50,15033172026),(51,4132561623150680703010),(61,3166841946425942723605345694639758560897269789),(64,7859258829188887683222),(65,972895731106570441),(70,215510050594822),(75,1094496220117393614),(81,940869492838205938372159307810),(86,6936818032816577257612),(97,86871888756769),(112,127005875363891),(113,111838699131638170830815314),(114,386577386038335462755241181948123470340122),(115,1491103),(116,152834129715211),(117,2990435),(118,203417369460786),(119,123157517418529),(127,1040418382992457758),(132,788217906391629969),(134,1058448729051619482),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,1288046537603203086),(140,11476099122),(141,120410952949793),(142,4462667431979057076604786407776396),(143,15436537953),(150,133605428519069),(154,16376553623),(156,264946977058585738679398121486),(169,50583642456090),(174,222108060057634),(184,215507366371334),(185,161635054706694),(192,8486322025807343861928),(193,126458401571015),(194,1058448728514699406),(198,128104850071694),(199,8892371075658583056529),(202,1914089222441812010),(206,3948053628023619280902),(207,11585037196439035527179),(208,10994520702001000833034),(209,10994736874783114616842),(210,10994736881380184383498),(216,133603213631566),(217,513465336524578859),(222,517290344560671890502716303202720537919522),(223,2211030263823540322784191168659484),(226,972865490979594376),(227,1585320401323089952),(228,53332488454176),(229,132501755133982),(231,72542080108001297320493192),(232,1085494515534741673),(233,66497783078335928956305556),(234,130307833036989),(235,544759209075239204665674637457),(236,8892389092256384262289),(239,3288653839),(241,1360149213027319846),(245,1035946125621125270),(255,11142342353119804121105),(259,11143157534889330729002),(260,103375628089504463476801558),(266,8301958157414907936913),(268,59485062437019639940397353020015870024),(269,1094501717474140343),(271,20535787571),(272,20536246323),(273,13355951674954057736271),(284,1103507265045233832),(287,91812442529806),(288,1058472370632253645),(289,100615380688935),(292,8966144560948835704986),(299,777458384895057663468281143342),(322,2170465435548038762547291154014222),(323,517972787932479526),(338,14794739153262386675778),(343,73450656103665879947215002),(347,1080992564033462302),(352,1013397337870090382),(353,50031738830877),(354,12027736546106405347334),(360,86871888822305),(369,1441184319505956881),(376,303),(379,12765628834200420605963),(380,17594266632214),(381,1540279456911474758),(382,12175328519691929477130),(388,1053962723422486682),(396,12214607905),(401,282280555681626286357427617864),(403,12550840477),(407,87971601817753),(408,12765583798203945533455),(409,1040456322385240206),(411,109415424419900207481585771),(412,1504245711217672206),(433,1711431087903563868),(437,1522266157846528083),(438,1094504467595583690),(439,1522279352254496851),(440,1080990919330291919),(441,133605831139541),(445,4132561623150680743970),(454,3514715),(457,7453326878972119457838),(461,65289410557456870878118033),(462,16309305499),(463,123155906789409),(467,16309305563),(469,972895727750733974),(472,8634116679520659103951),(473,1585320401323098144),(475,1558296054712582170),(476,1540279456911474710),(477,1540279456911376406),(478,1540278906820018198),(481,102815008759950),(483,1558296054712647706),(484,1080987069697179706),(487,1558296054712647754),(490,123314123386405015691821122),(505,123159866687640),(507,7342524800849396482188),(508,1085463728604979342),(510,120410952908893),(512,747746615026334872448526532642),(514,1558295504352788506),(515,17594266599438),(516,3221487645),(517,3984911101120263831612),(519,68916926097736737762754708),(520,53332488683552),(539,1876150),(540,12322780866295170981919),(546,68916704736807853516595336),(547,3579082729847909646368),(548,1094495120471548054),(549,91268995489841),(550,111834567619477442948628530),(551,63778184716348),(552,106393072887286448926679072),(553,12281339943),(554,28723388447),(555,124829228345221518832894039),(556,12765628834750780792858),(557,10551803340134145040406),(558,100949106358957323512569887),(559,413),(560,981870487184031777),(563,15052993577442286829634),(565,127008761258150),(566,517963990430081053),(568,83572548313167),(573,194620672491619),(574,194621209362531),(575,194621209395299),(577,15705358563),(578,16242229475),(579,16242262243),(594,4929207435027467398317500863725768),(596,13208332681419566997542),(597,128106460790951),(601,133605428519099),(607,1621357445551800392),(611,128108541313192),(612,131957033337000),(614,126034796857422979273547858),(622,63779258597480),(636,117570471193471488694116358),(637,13429734148749316948012),(638,1085496717511073962),(639,8670987630975357657242),(640,113261912653921),(641,1085495067303870637),(642,12683968544),(643,986375740105891990),(644,131957301805228),(650,1013413282802032797),(654,279804675603033000111770050594),(657,1085494518957334697),(659,8523422706478744264861),(670,1085492866602901679),(671,16443408564),(678,4169455110747740192802),(683,432),(686,1751936541212622854),(687,70730683775565250262589585),(688,1769950939722104838),(689,1787965338231586822),(690,213311967035426),(691,1823994135250550790),(692,1842008533760032774),(693,224856839127074),(694,3481969),(695,3514655),(696,3547451),(697,420),(698,12550651934),(699,1010265461218782103974638534688),(701,3318039),(702,222849156487367541195838406662),(703,3318043),(704,1058448728716075162),(705,3514653),(706,416),(707,3383583),(709,2810143),(711,963869287847886934),(712,12618090910408166268950),(714,158886141460514),(715,3350817),(716,216060746104866),(717,4132561623149539852322),(718,220458792615970),(719,14499591248083033849922),(720,3187043),(721,12617998506),(722,3186983),(723,1089999768255258822),(725,3186987),(728,3350827),(729,129207784546474),(731,579412764798945852448534831245),(733,3547439),(734,33853612518726032263757840),(735,1080990919330308294),(736,3186995),(739,3350835),(740,13356375013869389955087),(741,32989308665882),(742,1360149213027287054),(743,886437612163939256875883356190),(744,428),(745,15637995687),(751,3547457),(752,8707921672962785788108),(753,1085496716705767594),(754,3187015),(755,14647165200672710262850),(756,424),(757,14942313105852063088706),(758,15052993570294320398402),(759,3285347),(760,15503646895),(761,252563344724350999822212349958),(762,262473514573395310948597170186),(764,3318091),(767,3481935),(768,3514703),(772,3285329),(773,120960977658043),(775,3187027),(777,3318099),(779,73451099037217024275710150),(781,1080993118353318063),(782,1612350795918622790),(783,1630365194696540234),(784,481917599077490714),(785,1670886045396910106),(787,846853145309220565352855535686),(789,2028478672963555933725056765018140),(790,3318109),(792,16443482301),(794,127008023109787),(796,846849518089030855946956030024),(797,3285353),(799,1035948325248549047),(800,14942313108601580388418),(801,3959832618),(804,53332219920413),(805,123709823844385),(806,7626473246915828823036943607103554),(807,4908937406033245095285073406222536),(808,2941275),(809,1499302),(812,4243233072146943696927),(814,63779392733266),(815,1022611922515631001093226061903),(816,3416427),(817,3481963),(818,63779258556504),(819,7785513052),(820,277331515939597768003812868140),(821,123155906756641),(823,1499175),(824,12282380443),(825,7718273084),(826,10671595673),(827,3383667),(828,927843787484307514),(829,3449203),(830,1657386792527913008),(832,3449209),(833,1103513866007642316),(834,31738103172507354574192674),(835,1053945129088696474),(837,7785513020),(838,128657021952174),(839,8634112177563386011744),(840,1499291),(841,194071050813500),(843,8966153550553756844200),(844,8965919311140156309530),(845,129207382008015),(846,8855477611151066710158),(847,133605831114962),(848,1094503917571096746),(849,129207783759947),(852,1080950781651591198),(853,12618090910408166268998),(857,126039482614136231619428378),(860,481918149437308975),(869,8892384613397849047212),(874,8670987648569691291822),(900,62126366777376),(914,123707273117775),(918,1855546824661360700),(927,1080992568462647392),(929,15100985503),(930,1657386792460812336),(931,1035946125621125279),(932,1008919576832491553),(933,1360181098931675150),(934,113261912653937),(935,123159128227984),(936,4026925088),(937,53330273763357),(942,1053965465220816927),(953,517972787932512298),(980,7261682063566961941832633420562511),(983,26391433527334),(984,1053965468711075873),(1015,981871590655082529),(1016,1053963273782280396),(1017,29319845736439718850330655),(1018,196819561537571),(1019,1013412731167154326),(1020,53332421484570),(1021,32989308600346),(1022,10551947470165694996502),(1023,12617998487),(1024,113813010899089),(1025,409860004838113311),(1026,8264979067335235330075),(1027,1094503917638443206),(1028,1026940026482163865),(1029,3383599),(1030,1693417239149863000),(1031,8486484160886587252763),(1032,62126433886240),(1033,409860003831472150),(1034,63779258589276),(1035,8929233057849191170108),(1036,846820508149126327687409426454),(1037,1585320401054203933),(1038,1080987070502649946),(1039,8854941604723439501356),(1040,3481959),(1041,123159664853081),(1042,208914927550524),(1043,1058466873409683663),(1044,13893189703),(1045,127008023109834),(1046,8855477612254001168582),(1047,1094495670428688586),(1048,16308953238),(1049,16308953241),(1050,8523418188582915293334),(1051,8966158066798841749654),(1052,3547423),(1053,129758144512043),(1054,4280081524296276901920),(1055,133603213631638),(1056,355810211233259542),(1057,213862125977699),(1058,1080949679992578107),(1059,62567150450249943745183770),(1060,123615100291544634567647238),(1061,66194370657973198062354454),(1062,12282380311),(1063,100617260548135),(1064,1058469622188712090),(1065,4169455099202062794786),(1066,10551947470165694996494),(1067,133605160050838),(1068,127005875388585),(1069,1058472916629209118),(1070,11142315338119512449038),(1071,747772004608634805139475251214),(1072,123155906691105),(1073,1013406134097330321),(1074,62678874087468),(1075,968374535870169230),(1076,708167596529302768272017711126),(1077,224856839266338),(1078,131956429406352),(1079,247617025176151133020431597584),(1080,1044962122311065775),(1081,4243188036700492759072),(1082,14430150809),(1083,12282224673),(1084,113811198836895),(1085,1747451634289860642),(1086,3514721),(1087,53332219789341),(1088,111230030895630445860749342),(1089,517963988148158493),(1090,131951596675151),(1091,3383643),(1092,3416379),(1093,86322065391674),(1094,522467590057222173),(1095,4280081524298156048416),(1096,12618523262569463603279),(1097,8855274911783164182555),(1098,3481903),(1099,4280081524847911862304),(1100,1035948325181448397),(1101,131951865233469),(1102,1094503366741582007),(1103,1558330689328922698),(1104,103367400792108542871592982),(1105,14942159963120948469775),(1106,1080977170870575134),(1107,1008908578696323130),(1108,3449175),(1109,3383639),(1110,129206173704365),(1111,1040432131183337622),(1112,123159665098841),(1113,3416445),(1114,14315123807345938333762),(1115,87971601793177),(1116,102815075917977),(1117,409845160357371918),(1118,16309330098),(1119,517964540790104090),(1120,120411020517559),(1121,347),(1122,932341340804694166),(1123,1094504467595583658),(1124,8966176092743230144678),(1125,3416411),(1126,8412728728487684472985),(1127,1094503917571162290),(1128,127008023109774),(1129,23879015370781403396653070),(1130,1085494517078286505),(1131,133605160050840),(1132,96768432914478),(1133,127008090284233),(1134,1040432130981970062),(1135,8486484121853924925523),(1136,381),(1137,1035930179346415677),(1138,48384350666774),(1139,131953609941071),(1140,1612350795918393382),(1141,8633787858466026315806),(1142,1540347076876484630),(1143,1080977165501472815),(1144,123155772538913),(1145,96768164479022),(1146,32039412254177977467748358),(1147,8486340030308973068315),(1148,12550856854),(1149,12550856857),(1150,123159933321309),(1151,3959816224),(1152,1008926173902381086),(1153,127008023109647),(1154,120408805466145),(1155,486447589735653418),(1156,1441214006319906845),(1157,8597218666330316988586),(1158,10551893420373029634070),(1159,3689646076508854370310),(1160,3416435),(1161,11142315338119445266446),(1162,203417369329714),(1163,1053944579131490446),(1164,986375740105826446),(1165,1040455772025569454),(1166,62129588371516),(1167,129207314800782),(1168,120407261962393),(1169,927843787484176442),(1170,121510666248348),(1171,1094498968963571890),(1172,1058448728581857422),(1173,1414189110826254383),(1174,8782530966338077492384473463119886),(1175,846779544954421390),(1176,14021182882811786788912),(1177,120410953302203),(1178,116009215451290),(1179,94904883147790148037869610),(1180,247615514018881117783834509318),(1181,120960977617083),(1182,842269349196808334),(1183,96218677321870),(1184,15503646766),(1185,810742502202261534),(1186,711647913545687070),(1187,31133529501154860041822218),(1188,120410080772283),(1189,1040455773099507878),(1190,53332421574688),(1191,1094503917571063974),(1192,1058466323049865370),(1193,11806956639300933353504),(1194,131951059410991),(1195,127007486173270),(1196,1085494518957596873),(1197,343),(1198,1013428127551529110),(1199,3449191),(1200,1089994816559661105),(1201,134156727582907),(1202,8412728729038447386839),(1203,1062978719843836079),(1204,409860003831472142),(1205,8966144560948835467414),(1206,127005875363990),(1207,1094495670428696791),(1208,1026944424662982860),(1209,2435231454547876593670),(1210,1040432130981740587),(1211,1026944424931451080),(1212,133605160050871),(1213,8560329705972183711912),(1214,12282192022),(1215,14429905077),(1216,12282232991),(1217,2028466291749516060052333485178886),(1218,10551803340134145040398),(1219,1094477526070542490),(1220,34156102421726247030218812),(1221,1008893738108059706),(1222,1008926173902356513),(1223,1013397337601654926),(1224,8892109854235006476430),(1225,133605831123122),(1226,87971601694747),(1227,1094498968963555482),(1228,247616118444883924500302872582),(1229,129207314800838),(1230,1040451924875927702),(1231,3579078225698459222047),(1232,120410617782426),(1233,73450877604221746274427030),(1234,1058466323519627465),(1235,12282405014),(1236,27506087995559712257204238),(1237,1053962173465329862),(1238,481935743771099215),(1239,53332421525578),(1240,15975704609030874193934),(1241,133603213631654),(1242,287),(1243,133603280773274),(1244,1026944424662892697),(1245,12765628834200219279389),(1246,1842034376712790050),(1247,134702725243050),(1248,34155844167298768662126626),(1249,103371201177185291808202822),(1250,60452784991338113027678348),(1251,1040449725517127830),(1252,2028456387322359838346025126608906),(1253,1085496718383661229),(1254,32342123373969347006685210),(1255,788217356233130129),(1256,58830449360938),(1257,1099011914909311159),(1258,63779392602162),(1259,118210788810902),(1260,932353986262294695),(1261,1040434330542088342),(1262,8671005645374336917646),(1263,102815746965565),(1264,916177787583101432530488442964),(1265,1085494518957400233),(1266,122407096840658888262115334),(1267,1040455772025577647),(1268,8486524693838090854554),(1269,15827824379233628250182),(1270,1026944424931295389),(1271,12765664862997775466522),(1272,584378731273543600310540943520),(1273,16443408573),(1274,1526756559844098054),(1275,1819509228327788578),(1276,1558295504352436253),(1277,14497276083),(1278,1728695),(1279,1414190210337841178),(1280,194071587815516),(1281,133603280773277),(1282,1035945575932575944),(1283,103366367679853274331308047),(1284,3514711),(1285,1630414673122517090),(1286,129207314800733),(1287,8296213655892576140887563882840074),(1288,13892698187),(1289,1630361895557636173),(1290,6751778579393078878234),(1291,1540347076943732806),(1292,1013430876934185105),(1293,6937183316949163745128716521685014),(1294,1013431425616298014),(1295,16617195862012337906097615701350277143),(1296,1058442131310518414),(1297,14429905074),(1298,6309308941347003523098),(1299,16308953247),(1300,12282150963),(1301,102816485294234),(1302,56826413126651923451830359),(1303,16376553698),(1304,100067639132328),(1305,1932092074401251350),(1306,1094503916765667511),(1307,8966198612941531087050),(1308,1058469622188753101),(1309,12765561280205473407007),(1310,1062178850905948235338357096462),(1311,67707778953249512037597367),(1312,990895282853224588),(1313,12281339927),(1314,2028466291749552967052931537059846),(1315,7707602885330583078687521311883330),(1316,73148055830984780174442546),(1317,86441553765684210439553055),(1318,3911160128880882573322),(1319,1585320401255989280),(1320,133603213525146),(1321,8855491099951259574315),(1322,972895730301067417),(1323,127558852821031),(1324,113652309221987349571502152),(1325,203417369460818),(1326,118761685926041),(1327,7748434238013682426006),(1328,30225580681285681574830095),(1329,13893156879),(1330,14497276102),(1331,1013410532143865998),(1332,129207717552333),(1333,1085494518957662409),(1334,1053962173465329806),(1335,30226244885683271100768290),(1336,8966203116541158547657),(1337,8966176092744169717970),(1338,363),(1339,208914994790459),(1340,4206317070399367184467),(1341,15100985456),(1342,1008925627301560472),(1343,1085496717980950733),(1344,1026942225639629000),(1345,120960977617053),(1346,247617327739674449402835337250),(1347,1026942225773822109),(1348,63779258589244),(1349,1657388991886753840),(1350,4243215057748501389391),(1351,2332724718724998253256490438705158),(1352,133605831172279),(1353,8523422703179605336206),(1354,1026924631440031901),(1355,1085496717980852429),(1356,14765744330),(1357,175925820260384),(1358,1657386792527913021),(1359,104576031409769848825667615),(1360,102816619479190),(1361,109412029908202684592807978),(1362,16174727264),(1363,7248511035),(1364,12282355881),(1365,977399330800853170),(1366,206715971371081),(1367,2170465435548075710078634101563418),(1368,1914154643182379078),(1369,133051376902172),(1370,129206509478086),(1371,15053052125886106165314),(1372,70730646931632093518160014),(1373,32438814482449),(1374,1044962122311327951),(1375,932333094467485841),(1376,1035947225669820618),(1377,1058466323519676623),(1378,120960977592525),(1379,1058470170803519662),(1380,1026938926232305817),(1381,127008090284239),(1382,851283146125410461),(1383,72544072590563283458965672),(1384,8296213655892576140887563882962958),(1385,8412701696994047139994),(1386,463919145969901590),(1387,208914927550523),(1388,127007486197961),(1389,1058472920723677391),(1390,133605361270971),(1391,7718404188),(1392,8634116677871190270156),(1393,123159866687693),(1394,100615985537169),(1395,1099011915513651410),(1396,1058449279075868826),(1397,1094503917571219669),(1398,1035927981598785678),(1399,124807925784691),(1400,1044962122311000233),(1401,1013397337870123150),(1402,842272098311438490),(1403,8670987648019868508330),(1404,8670987648019868377263),(1405,1040428282691272873),(1406,10551947455322220896270),(1407,16107962480),(1408,100615985512590),(1409,132506989699121),(1410,69823878784448976383066262),(1411,932345739924988058),(1412,16443408553),(1413,1360178899908419598),(1414,886437612163975312065207517214),(1415,113260167282749),(1416,1630427866859126826),(1417,118210050654367),(1418,1058456975590146147),(1419,8265123232005697019962),(1420,1040455773166624934),(1421,129204025663563),(1422,131953946189936),(1423,7969754632302258978961),(1424,3221479453),(1425,1008885487811043375),(1426,54428778446854),(1427,1094501167718318230),(1428,7600761199081552543776),(1429,48384350765126),(1430,8043708259925788049435),(1431,6899906538516784529551),(1432,203421664567378),(1433,8523422703179806228630),(1434,133605831139515),(1435,7600842272125008134288),(1436,1085496717980590253),(1437,968360241816281224),(1438,133054732345422),(1439,8265069173412978876431),(1440,103371644007166285533864018),(1441,1035927977571737699),(1442,2028466291749516073564784185065478),(1443,1058470170803527855),(1444,1657386792527913007),(1445,8855364983772758269967),(1446,7933045805483725889684),(1447,12483526717),(1448,990912328639144093),(1449,1035946675981107400),(1450,1085481321395208337),(1451,981871586695684126),(1452,1094503917571219657),(1453,594282251772298576948570202283),(1454,8892398125847945208020),(1455,981897974974750798),(1456,1008921775722152029),(1457,12618036865563303231567),(1458,927841589400035343),(1459,133605830852786),(1460,1058466322848276625),(1461,120406858768467),(1462,73450914556265487358607560),(1463,131953610006631),(1464,13208386729564038815782),(1465,8855473096552094556231),(1466,927827294809759772),(1467,224308023345251),(1468,123155772473377),(1469,103916131229846),(1470,100616052662429),(1471,1080990919329906854),(1472,824246703410593945),(1473,8707921672960638042284),(1474,842269349196734606),(1475,12282224795),(1476,113811735830687),(1477,1504280895925338182),(1478,13355924648408021327914),(1479,1058442681200779430),(1480,130307833028780),(1481,960756330244685100811729256480),(1482,118209782366361),(1483,1094503364862337193),(1484,13651113095330339184727),(1485,118209782366238),(1486,16242221173),(1487,1089970077414260853),(1488,124806650757288),(1489,8523422685585472848022),(1490,133057014046832),(1491,3689623566208104488970),(1492,129205234262191),(1493,1099011914909573335),(1494,990912328102273181),(1495,1085463728873414798),(1496,118209782145054),(1497,8412710711340798935190),(1498,123705662242846),(1499,8855148803290573307934),(1500,1080993118353236138),(1501,103366643867802),(1502,127005875388591),(1503,481935743771074586),(1504,108203104115611853010952271),(1505,1080950782457413665),(1506,930965972560829891822343438370),(1507,824254950418817166),(1508,1094503914618085530),(1509,409871001766641678),(1510,1711429987989159965),(1511,15100739696),(1512,927840490828922958),(1513,8043618172539943247899),(1514,8634004010904221769771),(1515,481918149437284378),(1516,1008905284121591904),(1517,1035926881885814886),(1518,1558295504352813130),(1519,247616118481759394950677610502),(1520,981886983817895994),(1521,6125535308260188286704046848622598),(1522,100065222074399),(1523,981863889644036127),(1524,990890335050899596),(1525,132506990739505),(1526,1441214007192444960),(1527,1089970077414260850),(1528,777516413555760094553181634604),(1529,981886985562218523),(1530,130875075059018910893596686),(1531,8855419025868774957083),(1532,8855473069064572305436),(1533,100066162606113),(1534,72541969418522507976229004),(1535,1099011913835569335),(1536,132501755527201),(1537,15503646889),(1538,133606435250331),(1539,792713258540826657),(1541,133605830910135),(1542,25233760344),(1543,12282150951),(1546,14942313113000029519938),(1550,30226724577590381214408738),(1552,66498483964537087903039633),(1553,30831297969690008747261958),(1555,1080966171660509242),(1556,30225580658765484414656527),(1557,6973711525362110013470),(1558,1080992567254687822),(1559,1080977172749623354),(1561,126455515504777),(1562,1053962166686457949),(1564,8855491099955487432747),(1565,7600896314764337471503),(1566,86871619936289),(1567,1080962878159519856),(1569,131955221004385),(1570,981883686357368922),(1571,113259899388001),(1572,810742502202146832),(1573,927827291655610446),(1577,1414162721943052317),(1578,113647956303820501631565852),(1580,1040450275608486038),(1582,12282405017),(1583,972895729294246041),(1584,126456119541928),(1585,1657386792460804144),(1588,120408805474463),(1590,1008923976758140986),(1591,118207567044691),(1592,14429937847),(1595,8634112174271495790734),(1596,102815008759953),(1597,91277847339953085911261215),(1598,6899906530270782922905),(1599,116010759012502),(1600,1966177),(1602,707149264204210312),(1603,115458788040793),(1607,1035914782559707169),(1608,842260002139545633),(1610,1842027227270045730),(1611,203417369329699),(1613,91282533141757310917795854),(1614,53332421566496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30263bf84790ef9 0x18725a1cb430ed1 0x26941584c1185ae 0x23c4e749a59586) (w 0x304e30083389587 0x44a60bc55912a9 0x4bc3904c19936a 0x2f9438546c18d82)) (q (w 0x306e1f7847497cb 0x2bae5758b590561 0x307e1bc8a871505 0x101249ac0c91269) (w 0xc44964c258182 0x2e643d64c3183f6 0x124424587bb0fbe 0x2e665f387148f5b))) (q (q (w 0x2f9e3f38c630fd5 0xac0e78163042d 0x2b1a0e7c14f00c2 0x30c42ab4c378602) (w 0x1ddc38487ce9863 0x276e4ed84849883 0x3136038806d12a1 0x1c6e38d812b0df9)) (q (w 0x4a416883e918bd 0x4c0574c4f873e 0xb441cf812907de 0xe940554c518186) (w 0x11d419e831d0562 0x4a438d82d118a2 0x2f4c3114c57873e 0x188e10e822f122a)))) (q (q (q (w 0x188c03c80b3117d 0xe9441b802906d2 0x1fbc20d80510732 0x4a41cf847512ee) (w 0x314462b82d30e36 0x188c1234399989e 0x313c028802906d2 0x28ba1d2c7ef0836)) (q (w 0x14fc1d28233106a 0x317462b82d30732 0x313c094847512ee 0x1c6c168839f18a2) (w 0xe9641982d08733 0x188c03c88fb01b9 0x1fbc0318369014a 0xfb44bb8325070a))) (q (q (w 0x4a41cc8c511372 0xac0488c4f00a2 0x30c168871b073e 0x3761d280290836) (w 0x18644888b31048d 0x2b143f783690d56 0xacc41880510052 0x3182192c2d10122)) (q (w 0x4426488330b4e 0x2ad4190804500c6 0x1564192833d0682 0x314406e83d31372) (w 0x4a4048802b0732 0xe7c627871b05a2 0xaec47440dd8186 0x2ef412286ff02da))))) (q (q (q (q (w 0xe665e28550864b 0x315425c83dd0379 0x24541b285f10dfe 0x1c0c37886e90df6) (w 0x874192453f9566 0x15b441086810a7e 0x17a42b989111166 0x1bcc1d280290b0a)) (q (w 0x1c0c62780dd00a2 0x2fea192c39f0ab2 0x2a9a1d2c2d11066 0x236229fc8ff0a1e) (w 0x2bd22d3c1f703fa 0x4d442b4619845e 0x10442a2844e8c47 0x9b41348b4e8df7))) (q (q (w 0x20c64fe86ec8dff 0x20d636288330dd9 0x20de1c0883707a1 0x1440498831190d) (w 0x288a42bc3db0d8a 0x15424fdc6ed13f6 0x1bc43748b4f10a6 0x1a2447d88351566)) (q (w 0xf7438186ed08be 0x27ec37a86c507ae 0xf4c42b86f90ab2 0x1bd603580aa8dd3) (w 0x1bd403c807f15e9 0x6f62a381bc80ff 0x1be22a3c09b11f1 0x2314090814516ea)))) (q (q (q (w 0x26c36289cf170e 0x2d845a784468deb 0x1a9c37c883103f6 0x4a43628143028a) (w 0x2e1c04d86e90242 0x1bb42a386f50dd6 0x15645598bf8888f 0x2444b6811f0df2)) (q (w 0x1ba441a86c50dda 0x156438487028a8f 0x2d3c5b088728deb 0x1be437488350e0a) (w 0x20c4048824700e6 0x1bbc37a86ed0d8a 0x1b1437688fb0dd6 0x8fc32945478a8e))) (q (q (w 0xc9437986eb007e 0x1b9c376829101ba 0xd0211fc4470a8e 0x1d64557432592ae) (w 0x111e3fd81570ec6 0x2b2c1d88b591501 0xec604b82cd067a 0x191429c847b0cb9)) (q (w 0xbd417985671272 0x151e0a08b7c8a73 0x2e02374c1470211 0x15643bb46eb828a) (w 0x56c5c687368deb 0x2efc3cd483182ae 0x2adc3d348358f9a 0x1b0c26e83370a76)))))) (q (q (q (q (q (w 0x81428889bd0eaa 0x1e5439d81f703fa 0x1db2288c4ef0fbe 0xf6c40d48578be2) (w 0x101c33185c892af 0x15643e845c98bd2 0x1c8c451892c93f7 0x574382814b18fa)) (q (w 0x2a6c13d827d0f06 0x1cec3b689610ea2 0x1b943aa87df0f2a 0xa422f85d50aae) (w 0x34c2db80fc92c3 0x3cc05845b78292 0x104400983d300b6 0x247c2db841b150e))) (q (q (w 0x9f4382405b8292 0x1f4437287e100b6 0x1e9c016881104da 0x1e542ab892d007e) (w 0x1cec4b0802903fa 0x243a02dc7550fbe 0x204402d878304de 0x155c49680390066)) (q (w 0x1cec01481fd0f2a 0x71202dc7550fbe 0xac4208801307a6 0x17b40138387083a) (w 0x1c140a4835517fa 0x1f7c3ca81b504f2 0x204428586e50fc2 0xa43aa87d106a2)))) (q (q (q (w 0x15a43e2815d12c2 0x16c45180390066 0x1e542ab892d005a 0x1d543ef802903fa) (w 0xf6c3db405b8e76 0xb3408f876c838b 0x71c4b087d10f6e 0x258401487d108ca)) (q (w 0x189a13cc5d110fa 0x1f441d98a090842 0x258401485d110fa 0x11fc0e184d886a3) (w 0x129c25181e1128e 0xd443db82cd0fce 0xc541ae829f05be 0x180c30882790766))) (q (q (w 0x228c2ae80030c8a 0x174443e804f0fa2 0x17a4331857312be 0xacc19f82eb0656) (w 0xcc3a8805b0682 0x155c3ca892d0072 0x1f7c39d89610052 0x2d443c141e18eaa)) (q (w 0xcc56882850e0a 0x184430a87eb0006 0x1cec3e2836f123e 0xa43aa87df0f2a) (w 0x2241c5842106c2 0x28242b783bb05f6 0xecc20d83410566 0xa42e8887d0fa2))))) (q (q (q (q (w 0x10843e8427992c2 0xbfc564428592c2 0x1edc16382850f8a 0x1f443f083b304f2) (w 0xcfc2e8887d0052 0x9e637289610682 0x1b943f082c71591 0xcfc3e882ff038a)) (q (w 0x2fba0e2c9610682 0x26440308011064e 0x1e0c05c87050292 0x1f141428a3b076e) (w 0x7840fb8279038a 0xe34372833f05d6 0x16e02d87ed0ba2 0x2bf4382807d00ad))) (q (q (w 0x21c2e8856f0dca 0xa402d802d080e 0x14c54380f8838b 0x52403e80a90736) (w 0x1ac4a8868683c3 0x26143c1805700d2 0x7143e281e10e0a 0x101c04386e50fc2)) (q (w 0x16c01681130166 0x15e2e8856f0052 0xa43e883d31035 0x14c64241c592c2) (w 0x1c140a4807d01f2 0xf4c1d9841b038a 0x44c04380b300ae 0x1b9402d802d080e)))) (q (q (q (w 0x15bc4b080290fa2 0x47202bc5d110fa 0x1f4372405b8292 0x17ac1c382b0823b) (w 0x47405389f70026 0x210404387e103ae 0x155c3ca892d03ee 0x44c05987df0e76)) (q (w 0x5242b78755007e 0x1e9c1a383430dca 0x1f441d9841b00ae 0x258401485d110fa) (w 0x71603e80aa823b 0x1e9c4208087023a 0x524014875500ae 0xf4c0e2411d8dca))) (q (q (w 0x21c3728149023a 0x1d5402b87a71082 0x159c4fb411d8052 0x2d605a8439001a) (w 0x9f42a9839100f5 0x106c20883470686 0x1f1405a82eb082e 0x2cc08e87050172)) (q (w 0xfc420892d0226 0x180445980570f4e 0x16142ab85830ade 0x1f7c3ca873b0ba2) (w 0x258401487d10eaa 0x1e5439d8c3080af 0x1b0c01487550fbe 0x50c197405780ae))))))) (q (q (q (q (q (q (w 0x1ee02b87230dca 0x1c8c37281431241 0x4f445b40b580ae 0x9f43c187050196) (w 0x15c39186e504e6 0x47601487510197 0x1d5403d86c303f6 0x1b0c0fd875080f7)) (q (w 0x32c0148755016a 0x21fc2c180e4816b 0x1e0c05d842f0ba2 0x7ec36181431172) (w 0x1c1405a87c5023a 0x1e5439d80cb00f6 0xa43e887550fbe 0x15c39186e512c2))) (q (q (w 0x1db404886e480af 0x2d642b805680f7 0x1042065c76d023e 0x57460a85eb07be) (w 0x476100835706a6 0xd020e2c17b023d 0x27ea0f0c1f30956 0x214432740cb8196)) (q (w 0x7ce1f380d316a2 0x1d12104c6150411 0x2fc213cc45f0cda 0x91c2d5821d0a22) (w 0x9cc47f82030aca 0x15c0ed87df0e76 0x17a433185570ae2 0x32c3f6802900f6)))) (q (q (q (w 0x14445f340298eda 0xa43c1861b0fd6 0x117c336848500ae 0x32c3f685e90cc6) (w 0x30408b4029816a 0x1ee4aa885c80af 0x17a205ac5350cc9 0x2d4014869f1562)) (q (w 0xacc1df86df0972 0xf4c1808ab51056 0x1b4c1f186dd12e2 0x1b4c44e86cc8197) (w 0x20846088218850b 0x12e433285e90a6e 0xc3c1e983a90db6 0x1b8c01486dd12e2))) (q (q (w 0xa1401484790ab2 0x187a142c6e10dbe 0x156437185bf08ee 0xb3437085e90cc6) (w 0x1b4c142882b05d6 0x156406586e2850b 0x2d401440cb850a 0x20fc1e08bfe816b)) (q (w 0x874555852c850b 0x1b3c060827304b2 0x1b344c086c7050a 0x155c33285710a66) (w 0x2d425286d708e6 0xcac36e83e707a6 0x2d65e786df0196 0x15941b385a101c5))))) (q (q (q (q (w 0x38e29a81c30a9a 0x38c56f842514dd 0x19ec36d86d10d92 0x1532071c4bd0ae6) (w 0x38c2a98551084a 0x1a2429a86d10d92 0x11dc2df40e388be 0x28e41b083bf0a3e)) (q (w 0x19ec2a480e30dae 0x14d422f85730cfe 0x25c418783d30052 0x2d424d84cb0dba) (w 0x29ca071c5590dc6 0x1b740718617077e 0x156405a83e307ce 0x38e13b8672816b))) (q (q (w 0x16fc1598b8b07ed 0x17fc331822308ee 0x1b8c01385e905e6 0xd8432f80288387) (w 0x2f344c48adf0d12 0xa16277842904fa 0xa1436281c308e1 0x32c1f186dd12e2)) (q (w 0x1b842ac86e308e6 0xdf40f941c3816a 0x14d454441f396a2 0x9cc0968029050b) (w 0x1b744b881f30d9e 0x1b842ac86e308de 0x7ce0e186d7016a 0x1a7c23b8a7509a9)))) (q (q (q (w 0xa4417837d05d6 0x7cc11f827d050a 0x1b8c27781c30dae 0x1b841f1855908de) (w 0x26f433e41c3816a 0xd24336853b0bda 0x1b24277845f0cca 0xc3c1e986db0da2)) (q (w 0x32c37086dd12e2 0x1b8c0e186df016a 0x31c436640b58ab2 0x81409788fe8197) (w 0x1b3410e8a228387 0x1b6c408875104ae 0x222420d864b04e6 0x9cc14285850ce6))) (q (q (w 0x156437180b50052 0x81435241f38d9e 0x2d446b81f2858f 0x7ce20d8672816b) (w 0x176c2a8856d1515 0xa21a8c29311c2 0x32c05a435792f2 0x32e13b85ca816b)) (q (w 0xeda1c8c94f0051 0xa3c3d743c188d2 0x107c45a428f8ff6 0x2df436643e3883a) (w 0x4a436c8c3d11e2 0xd0401383f687cf 0x107e2768aa687ef 0x25ba232c9270051)))))) (q (q (q (q (q (w 0xda436b446995d6 0x126411c4471877a 0x11ce29880288473 0x15a23fc2bd1649) (w 0x14142d14057807e 0x129e1d089f2894b 0x13544d6854b0cb9 0x12ae17985e90cc6)) (q (w 0x3062282c041024d 0x294401445118166 0x14de59380288a63 0x14ac4c989f3136d) (w 0x1d422a6c235073a 0x16de3c088451786 0x24c22edc12b047d 0x17b44de860390a6))) (q (q (w 0x185e01f8c188c2b 0x185c3cc88030ee1 0x192e09786bc8c3f 0x1c843f486590f85) (w 0x197e0e0859a8c9f 0x1a96352812f0d8d 0xda4361c5350cb9 0x30413982588dcb)) (q (w 0x109c27a86668e0b 0x2fc17a84048ccf 0x1cee13f8ba08e47 0x2e3a12dc27304b5) (w 0x231c01447458416 0xdf61be80288eab 0xa2113c2270051 0x8b4014422b8456)))) (q (q (q (w 0x14ae2958028845b 0xa2294c5290051 0x14bc014452d8a5a 0x120624080288a5f) (w 0x121a11ac2350051 0xddc01444878a32 0xe1628c838486ef 0xa21c1c3830051)) (q (w 0x8c401443818702 0x8ce11980288463 0xa2242c5190909 0x1a7c014476d932e) (w 0x1e0e53980288d3f 0xa23caca710051 0x289c01447a7900e 0x1f164c980288f6f))) (q (q (w 0xa21b6c36d0051 0x1a5c01447d1945e 0x1f7e56e80288d2f 0xa2096c12d0051) (w 0x26dc01447e1946e 0x1fae4b180288fcf 0xa23f6cb670051 0x2eac014480796da)) (q (w 0x214628c8b9c9037 0x2e7a42bc5191749 0x274c01448b78a32 0x235e4d98028918f) (w 0xa2478cb970051 0x112401446998d32 0x243e4b580288893 0xa2493ca350051))))) (q (q (q (q (w 0x1acc0144135826a 0x1a8635080288d67 0xa2259c4b30051 0x146440b48339066) (w 0x253e5738028902f 0xa2226c5190899 0x92401449619522 0xe761ce80288493)) (q (w 0xa204bc0970051 0x20bc01449639406 0xabe1578028905f 0xa24b5c5191679) (w 0x233c0144979930e 0x6c60d88028919f 0xa241fc83f0051 0x22f401449879346))) (q (q (w 0x86e10d8028917b 0x29224b7c96f0051 0x227401449898a32 0x264e59a8028913b) (w 0xa24cbc5191435 0x301401443b18762 0x20de41b80289347 0x1eb24d9caeb0051)) (q (w 0x14644ed47ad8a32 0x188e31180288a33 0xa24dbcbc90051 0x302c014437386e6) (w 0xe9e1d3802893a7 0xa2464c8c90051 0x1534014446988d2 0xa61d280288a9b)))) (q (q (q (w 0x2de21d2c8450f01 0x49409080430192 0x10a45df48458252 0x27ee461840493b7) (w 0x39a501c37d0611 0x35404e8127165e 0x289e06b8b329437 0x6562f484790329)) (q (w 0x1ee2517c7a10f46 0x241c3ad4a3587b6 0x12e45b849078ed2 0x14761aa851c946f) (w 0x28e63bb8b170821 0x1c2a51dc03b022d 0xa9c53e4a4981ce 0x29be21780e294a3))) (q (q (w 0x143427685170ed5 0x9f4590855103ee 0x1bb4073870b096e 0x117c33f85490d12) (w 0x11ea538c3d30a6a 0x16842ae84f9033e 0x159427b8a58833f 0x9cc2a8819f0caa)) (q (w 0x296413d8284833f 0x17bc31d859d08f6 0x12740cf821f0b86 0xed416d89150cba) (w 0x1a243ac87270ec6 0x155c2b885730cf6 0x14d422f867f0a92 0x2a220cfc08907a6)))))))) (q (q (q (q (q (q (q (w 0x1da43b5875704e6 0x29a41b0855916a2 0xed602889c305f6 0x17b4315886b0ce5) (w 0x67c2c883b906ca 0x27b418783b505b6 0xfa41f789b900a2 0x1d943ac87270ec6)) (q (w 0x1c2c2318a7101be 0x19fc2a485d11412 0x67e1e9853508be 0x14d441281bf0aa1) (w 0x67e0cf86cc837f 0x67a16dc95b0b21 0x2c0c3b5419f81ce 0xa1409887510a92))) (q (q (w 0x3f433f826d0a6a 0xc7c190845f0ed2 0xfac21f8ad30606 0x1d841e987651012) (w 0x1b3453880d3033e 0x1f417480a681fb 0x21c5a8839707e2 0xf4c208884b0836)) (q (w 0x29c4069819f0ec2 0x67c3b0813100a2 0x27ba07ec0fd0d9a 0x2fc089801d803a) (w 0x104416b83e30aba 0xe342b782db0112 0x4c43b042e98ba2 0xf4c4a6819f063f)))) (q (q (q (w 0x1d7c385819f0ec2 0x15aa07ec70b01fa 0x23fc23385510382 0x1c9c3b1854304e6) (w 0x117c34487570eb2 0xf4c0cf87610822 0x14d42a4432185be 0x117c33f8321076b)) (q (w 0x67c3b0813107a6 0x292207ec0fd0e16 0x26e2190c6ed0256 0x23c03680ef042a) (w 0x29c05883210eca 0x2c6190807d0252 0x85603a80730a59 0x11d218cc3190ec1))) (q (q (w 0x27cc10a40f381e6 0x3f402d83ed0202 0x27b40738475014a 0x1d9402c80530632) (w 0x2c400983210252 0x16e03a852c80b3 0x28c407e823d046e 0x4460381cd08ea)) (q (w 0x4c4f6812900b2 0x1d9419080e70162 0x27b40528474842b 0x9c46640a58026) (w 0x3e218cc01313da 0x29418c8101042a 0xc84094876513da 0x48a058c0b10026))))) (q (q (q (q (w 0xc8409480ef0192 0x2f9202cc0b100b2 0x2a202cc05901ce 0x2c601389b901e6) (w 0x14b202cc0590d99 0x259c3b440ef843a 0x1cf43ab84ed09de 0x1d8c61881c309ba)) (q (w 0x1c2c02c87590e4e 0x3ce3b580e70972 0x24c05580a5015d 0x13dc0ae864100a2) (w 0x1ab436684dd09ea 0x14d425c880d01e6 0x1d943ac87270ec6 0x117c33f8485033e))) (q (q (w 0x1b32052c7670ed6 0x156405280f38296 0x4065168756814b 0x19cc028826d04e6) (w 0x11d420d85270a6a 0x2940cf8765029a 0x15643b5874d0ebe 0x11d40a68724842b)) (q (w 0x85421d875b033e 0x1d7c1368100842b 0x106c21d86731382 0xb54366814b1836) (w 0x1443ac87270ec6 0x1dac052819f1596 0x29610a85350ab2 0x2944f680f308e9)))) (q (q (q (w 0x2192052c19f0eca 0x6442d340f38406 0x1dac13988ff0ff6 0x30442a802d0ab2) (w 0x1d5c073870b00b2 0x85621d812c8203 0x26d4080875f014a 0xc86240861a8203)) (q (w 0xc843b484ef06a1 0x40402c896304da 0x15643b58205014a 0x9e613c876887db) (w 0x1cf40d680590949 0x1d8c25c8c3104f2 0x81402c87590e4e 0x30c439e43ef8ed6))) (q (q (w 0x1d8c1f7876707da 0x1c2c02c87590e4e 0xfb6080855901ce 0x2b341a881770895) (w 0x15643b5805904da 0x2adc3ad43518202 0x2a2402289bd0a76 0x258c13683510ea2)) (q (w 0x1d8c190876909de 0x1dac02c87590e4e 0x15643b383ed0d5a 0x17a1a8c0a50202) (w 0x2d9401581cf0632 0x7f449686cd005a 0x155c1a8873d039f 0x1d943ac87270ec6)))))) (q (q (q (q (q (w 0x1dac073870b00b2 0xfb4356814d0ab2 0x1d8c0ed81ce86a3 0x1643b287590e4e) (w 0x1ab40a6876b0e16 0x1564073855707da 0x9941158ba0839f 0x9b40d6861b030a)) (q (w 0x1dac02c829304f2 0x24a4241854c8457 0x8ae5c2822b03ee 0x8d405989e90a99) (w 0x1cf4115802d0226 0x117c2b785d5039e 0xd4424d84b90ba2 0x1dac073870b00b2))) (q (q (w 0x1ab405281010ab2 0x2e4428b410187da 0x73e022833f03c2 0x78637781370eed) (w 0x602115cc6d1471 0x243a0c0c15f034e 0x9e6232839d00de 0xb45b289170e79)) (q (w 0xc0c3ad898711a6 0xb841d082b105fe 0xf44224852d0566 0x35c03680730e16) (w 0x105417580b30966 0xdf43b28059105e 0x96429980ee85c3 0x1643ab8277112e)))) (q (q (q (w 0x21c5d9843f0dda 0x2cc073870b0222 0x18f42b8883906fa 0x1d944b287610766) (w 0xb8420d83d300b2 0x96640486cc81df 0x1d941be80ef1342 0x1d9418e825881df)) (q (w 0x3be07787df05c2 0x3bc22480930d99 0x189c2c5811281df 0x21242b4860f006a) (w 0xb8604485ed116a 0x71c1a383150856 0x1643ac87270ec6 0xd46077805107f6))) (q (q (w 0x1a7c25b82a9100d 0xd844a785330a92 0x18dc455868105f6 0x120445883510c66) (w 0x118c19580ef00a2 0xd1c1a182e086a3 0x1d6439387631162 0x3bc02883fb00b2)) (q (w 0xe2c5b142e188c6 0x16445882e1038e 0x282423180ef00a2 0xd443b385d110fa) (w 0x3cc06542e18eae 0x2dc2ac876b11fe 0xb843b081010dda 0x32e3ab80590ec6))))) (q (q (q (q (w 0x40437683351309 0xd2c2ab87611072 0x32c3b5875700b2 0x8e459c891a85c3) (w 0xac41bb87c5129e 0x6241708a7f0982 0x1d9c24083910f4e 0x1d9406582b30576)) (q (w 0x962065c0ef00a2 0x196c52c42398eca 0x10ac340864c84b3 0x14d42088573062a) (w 0x1643ac87630936 0xb860cf876107a6 0xd461b283950cb9 0xdde16f82b90945))) (q (q (w 0x1524342805d043d 0x17ac29a85c50a42 0x1d9c5a1835106ee 0xc543ac87270ec6) (w 0x1d841e980590822 0x19ec4af8681033e 0x1da42c288b30ae6 0x296460e8284872b)) (q (w 0x152416f85eb0cb6 0x1c9c3b1842b0a6a 0x67c3b083d30eb2 0xda431c43a1862a) (w 0x1d841a582e087db 0x14d412c42e1833e 0x9663ac8763182a 0x1d7c4d283a10ed1)))) (q (q (q (w 0x1d6c3b2849b129a 0x1d841e980590822 0xfbe2b98681033e 0x25343af42e185c2) (w 0x67c3b0805907a6 0xfbc4d2839487e3 0x1ab41a6875b072b 0x1441f980fd0292)) (q (w 0xfc453887650472 0xe5207ec19f0ec2 0x8e61f887650656 0xb843b388910829) (w 0x202402882390eb6 0x1d84208841b0eca 0x22a402c83d3033e 0x3f453880cd0ae6))) (q (q (w 0xe8207ec6cd07e2 0xa9430889e108f2 0x1d8c340854905be 0x15cc33d8759061e) (w 0x253429a84110856 0xea402c83d30ec2 0x8e60cf80fd15c6 0x1da423d8a7f16dd)) (q (w 0x18444f084770472 0xb7c60a82a50c8a 0x10ac340867b0a92 0x253420885730ebe) (w 0xf4c57185350752 0x1d8402c87590ec6 0x3f607e830f033e 0xe120c6c18d02d5))))))) (q (q (q (q (q (q (w 0x7ec55d419f872e 0xb8604389b08473 0x13ea187ca330ba1 0x21b2075c47b01d6) (w 0xe560a283858286 0x19720cac4ef0329 0x2f6c23c836910a2 0x286c43887d90b1e)) (q (w 0x59c0b1816912ce 0x231c3de8497092a 0x8fa1cbc4930932 0xe86136827d0a2a) (w 0xe841f7c8770ea1 0xe862ac87dd03fa 0xba1f7c1fd07dd 0x1f421cbc3970742))) (q (q (w 0xe621d0c4990926 0x19cc34088b3084a 0x1e3439985730b0a 0xe842ac88b70fba) (w 0x1dec13987bd0b1e 0x59c0b48163072e 0x1bf40948b7c8733 0x1aec1028abb0ea2)) (q (w 0x9cc1f7802f10c6 0x12545f543a18142 0x15643ee43ef892e 0xe863bd83a107e3) (w 0x1f721cbc3970732 0x1b921ccc1fd07de 0xfce3ec83ef88f2 0x1264463849712ce)))) (q (q (q (w 0x5fc12544498926 0x126446382db010e 0x58c0b3858f0926 0x1d2c272417f82d2) (w 0x112e24b84930066 0xd6a0ddc1bb0349 0x6ec0ff81e5007e 0x179c2d886070896)) (q (w 0x1f7433e83170bda 0x1e3424487d90ab2 0xf741f7824f08c6 0xbc1cc817f07ae) (w 0x17a42b688950892 0x1ef424c8493118e 0x163c5ed83971286 0x5fe0b1816902ce))) (q (q (w 0x27bc17584e907e5 0x16143fd88cb0322 0x3041398bdb092e 0x5a40b3858f0ef6) (w 0x52c0e941bb82c6 0x54c03a86fd0836 0x1b741b0806b13f2 0x6ec465821d0a5e)) (q (w 0x9cc06085850b96 0x1264249817f0ef6 0x59c1cb89430f7a 0x14aa0bfc16902c6) (w 0x126424985cb043a 0xa143ec41bb8182 0x156427287dd03ff 0x3040dd87fb0322))))) (q (q (q (q (w 0x125c249877b04e6 0x59c1cb89430f7a 0x5fa0ddc16902c6 0x79a0bfc1bb18e2) (w 0x1254249803f14ae 0xda450389ee8377 0xcfc175830b0eaa 0x1ebc0f38191005a)) (q (w 0x12bc2c7816d0566 0x6ec3cf8abd0962 0x17a445488cb112a 0xbc1cc85730b0a) (w 0xe5c4a1817f10e2 0x125c24a82ad0926 0x1ef40b3816902c6 0x1fdc30c417f886e))) (q (q (w 0x2840bf816901b2 0x19ca0ddc7650742 0x124c24c881b07fa 0xab60bf877b04e6) (w 0x250c15680b31429 0x58c3bd82730376 0x7fa0ddc16702d2 0x156401787dd12ce)) (q (w 0x6ec24b87510732 0x124c0bf84991036 0xd8410e89d483ff 0x10ec0698b5104ce) (w 0x7fc136827d0dfa 0x5a40b181bb116e 0x5fc24c881b02ce 0x2d420ddc7650926)))) (q (q (q (w 0x27f449d41ff8876 0x1bf41cc8408855b 0x5fc3b289fd03fe 0x1f6448e83f08617) (w 0x106c185802f12ce 0x7fc37e827d055a 0x5fc24b849313fa 0x2da43cf41ff8eca)) (q (w 0x28dc47487d90576 0x1f740b682051892 0x1d444af85590ca6 0x124c4388bdb0ae6) (w 0x9cc3b2817f092a 0x59c0dd858f0ef6 0x6ee0ff816302d2 0x6ec017881107e1))) (q (q (w 0x6ee0ff877b04e6 0xab60ff88ff0ef5 0x18bc18a853b0869 0x314c4de891d1512) (w 0x1ba427289430fb2 0x190c05988890322 0x81462485cb0b0a 0xe642ac802f0fba)) (q (w 0x6ec45e821d055a 0x124c0ff877b04e6 0x58c39984970912 0xfec231816702d2) (w 0x21c43b241bb82fe 0xab621d847483ff 0x4a40bf8c690e35 0x23ec0e9430b8376)))))) (q (q (q (q (q (w 0x4a436e80d100fa 0xc2c21d81690376 0x163a0bfc17f0eca 0x1b7404380990776) (w 0x59c0b48163048e 0x1b720ddc5731152 0x5a40b18a3111f6 0x47c3b2416982ce)) (q (w 0xc2e0bf87c90936 0x19cc1ef83e11509 0x8740fc852b0376 0x126424986b90f5e) (w 0x1f243c687330912 0x1f640cd827302fe 0x125c0178b8312f6 0x59c0b181690ef6))) (q (q (w 0x12bc15984b102da 0x124c24a830b0faa 0x124c18587d503fe 0x1f407d4163892a) (w 0x298c20341678292 0x20e038808282d3 0x20220bfc1630561 0x58c4b841bb82c6)) (q (w 0xac60b1882c83ff 0x1e0a185c1631371 0x58c0b5431782c6 0xd6e0b18a8682d7) (w 0x2a021cbc1631609 0x58c5d9439982c6 0xfbe0b18ba28743 0x2b4a1f8c163121d)))) (q (q (q (w 0x58c12443f382c6 0xabe0b182ae8493 0x27b21fec16312ed 0x58c54a443782c6) (w 0xae0b1802a8893 0x14f2207c163081d 0x58c549444b82c6 0xec60b183b088cb)) (q (w 0x307a244c1631365 0x58c4d2449382c6 0x11a60b18468892b 0xc6224bc163144d) (w 0x58c058431982c6 0x11160b184448163 0x63213cc16304f1 0x27d41b7416382c6))) (q (q (w 0xaec56a830f0712 0x101c17c80190076 0xdbe3548292831b 0x2fb21c4c3bf0305) (w 0x6440cd876f13be 0x175408980b309b6 0x16e440586610ade 0xefe14d82970b6a)) (q (w 0x1444134826d1021 0x7940c8885d0ede 0x66c4e843bf877e 0x126614d8297005e) (w 0x14b224ec9af0f15 0x2a5c24444a58c62 0xa5c61244898902 0xe8c23444af8532))))) (q (q (q (q (w 0x1e5453f881b02fe 0xa6c36144698902 0xf6c59544b18532 0x13ee1a5878a89d3) (w 0x13a614c829509d1 0x1872288c8c3095d 0x254228ac57312be 0x14be4d185278706)) (q (w 0x2cc05d8af30de1 0x14f624089608a77 0x107c1b6456d8eb2 0xa401f83be883f) (w 0x1a1c06c80d30e1e 0x12643b781b10462 0x1e443a0875903fa 0x15643c943bf8ada))) (q (q (w 0xefe3ac85f1077e 0xa542ac85150f25 0xefe1df878f0536 0x1e1c1df84e90f15) (w 0x1e4c1df84fa8933 0xf4c31983b28a2b 0xb408983570b0e 0x35c3878131123e)) (q (w 0x209c4a8841b0166 0xdf41df878b0eb2 0x227428a87850932 0x1d6424c85150f0a) (w 0xc0c0dd86d086af 0x18fa181c82f12de 0x126644e809f106e 0x1d62181c7590606)))) (q (q (q (w 0x9c451245158932 0x1dbc378853309fa 0x145429683a10166 0x27c12480db01a2) (w 0x1d64181841b0466 0x1e1a181c37d06ae 0xefc3c5830309d2 0xa5c2ac849c8607)) (q (w 0xd5e18187890532 0xdf61ab84fb0f25 0xa541878087107d 0x1d621dfc7590532) (w 0x264368449d907e 0x1d641df8787093a 0x232c44f86ea877f 0x1b4428885850e1e))) (q (q (w 0xa6414b84e90f16 0x1e241df876f0eb2 0x1e3a24ec7870606 0x1894410861d11a2) (w 0x1e3a274c70f095e 0x187404c83e918b2 0x4c4410878b0da2 0xa5425789a90c4a)) (q (w 0x1d6414c829b052e 0xd5c3c983030f12 0x12743c283bf0ede 0x1446119824689fb) (w 0xb427e870f0142 0x187227ec49d0eb2 0x2cc3c784050ca2 0xa5c14a886711a2))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c3ac82990536 0x1e14181878906ae 0x13f427484fd093a 0xa6c14a8785093a) (w 0xd5c3c983030f12 0x96a24ec3bf0ede 0x15c406088dd0322 0x17fc21c87410c52)) (q (w 0xc0c3c484af0c4a 0xa5424e83bf0ede 0x1e3a12dc759052e 0x1894410825b0c3a) (w 0x1e2414d8295095e 0x1e4c1df876f0606 0x13ec24e425b86ae 0x1e2214dc3570f26))) (q (q (w 0xefc3b783030a76 0x27ec14d825b0e1e 0xc0c3c48299052e 0x2ec2a386f084b7) (w 0x12bc3878299080a 0xb419c85fd1196 0xa5c14a849d04b6 0xefc3b783030f12)) (q (w 0x96e24e837d0eb2 0xfca084c13f0211 0x2cc4a8413f95b2 0xa5604380710222) (w 0x43212dc4b104b5 0x2764272429781b6 0x1f843e883070d06 0x156426482a70552)))) (q (q (q (w 0x246c1c887a70312 0x5943f641898902 0x12044e981af0466 0x5961c8818902f6) (w 0x1f4214cc2330f89 0x1d542d98b5d0d06 0x1e9c0c4829902ca 0xb2418341658902)) (q (w 0x12042d986a102fe 0x57c567418982ca 0x15642848bb903e2 0x1d5411983070676) (w 0xaa40b285b30d42 0x62624081890f8a 0x7c6164830102fd 0xa6618b8381059d))) (q (q (w 0x12040f885e1054e 0x2bc20f8c36d02ca 0x2d6c0d7816b02c6 0xcec11a8233045a) (w 0xaac3e285e10ab2 0x12041b681f10552 0x1f820b1c18902ca 0x137c15581f18ab2)) (q (w 0x59214dc18902c6 0x7c20b2c29b0532 0x6240b184df054e 0x274c584817c83e3) (w 0x1f440bf81ed186e 0x7c40b2833f0902 0xa6c0c4816309be 0x1f445848b7e82c7))))) (q (q (q (q (w 0x5fc0b28a9702c6 0x58e240829b03e2 0x59601a80bf0225 0x85a0bec73b055d) (w 0x15aa0c4c9c5039a 0x10341d041cd83f2 0x24f4515816a83e3 0x2020c2c1ad030a)) (q (w 0xcd41dd408186ea 0x10845008a4e842f 0xa6e12d851c8533 0xaa656582e71579) (w 0x2cda173c09f1339 0xc0e04d80c915ca 0x12041c08373062d 0x5543b1892c860f))) (q (q (w 0x22542ab803f03ce 0x6ea19ac25b0bd2 0x242f94357956a 0xbe418783d90032) (w 0x96c1b482db080e 0x128c16c854886db 0x645ef43738976 0x24e45e583cf080a)) (q (w 0x96c1b483dd07ae 0x56c254873486eb 0x9dc439437d82aa 0x96c4e44277885e) (w 0x57c10786ca8723 0xfa40a580aa8743 0x6ac2d143bf80fa 0x7744c243d98502)))) (q (q (q (w 0x17442db87fb0ade 0xe9438187810e42 0x30a44c243f39786 0x1fec2db856f036e) (w 0x1f6c39c85d105f2 0xe9438187810e42 0x1daa24ec25b1786 0x15c449b44a98d22)) (q (w 0x14cc4708552895f 0xe0c119852d04e6 0x12a420a841b0f02 0x99a258c3830ed6) (w 0x8d429683a313e6 0xe0c25484150962 0xe9444985ca8747 0x10ec57f43a58f02))) (q (q (w 0x1a40a481d30963 0x21b225dc4a9044a 0x1a40af80150296 0x4640fa44c980de) (w 0x12c2648c3f02ea 0x1e0410e83a50976 0x9cc0f94119844a 0x314c381814903a6)) (q (w 0x16142ab888917ea 0x1c8408c802f1696 0x1e04034821d0952 0xe1208cc2250746) (w 0x12a408c8c690dd6 0x22143e741198ed6 0x10ec0718702844b 0x1e0420a841b044a)))))) (q (q (q (q (q (w 0x1e941d180770952 0x244422641198232 0xe8c4a8821d0b0a 0x190a112c4a900ee) (w 0x1e044b6802f1872 0x874112876b12a2 0x1dc254811900de 0x464117876a8233)) (q (w 0x89609887208233 0xe8c4a884871235 0xe1625484190676 0x5b44898b1d0f01) (w 0xb419d8385096a 0x121c3f48419005e 0x12a44a885e9112a 0x146c2a943858746))) (q (q (w 0x106c21e8b4f1256 0x1a2444484650f02 0x30e422f858513a2 0xbac20a802f070a) (w 0x2c741d187e90832 0x12721c2c4a912a2 0x2c1c25883a59126 0x11e44e88c39005e)) (q (w 0x12a44a887e90fca 0xcec48b444d8746 0xe1424ec9e702f6 0xbac20a8b1d089a) (w 0x12a44a884870832 0x2c743b543858746 0xbc6178885c8747 0x1eba226c02d1225)))) (q (q (q (w 0x17a444a891314c2 0x27f43b544b184b6 0x12ec1c2876a8977 0x12ee23c87e8870b) (w 0xe9403e89fd00f1 0x24408c83a30952 0x2c618c80b08233 0x4663b581190dc5)) (q (w 0x23c1c283950241 0x46637184a90232 0x25f43b586eb15fd 0x172a047c76b011e) (w 0x23c37143859452 0x18418c805e811f 0x20cc3b540618056 0x15450a43198dc6))) (q (q (w 0x1e0408c808f0e42 0xe5658e878104e6 0x1f41d1c97d01f1 0x1b8c09480910162) (w 0x12a604783950d82 0x12a421b846f0735 0x1b8c048807d0d82 0xefa1cac08f072a)) (q (w 0xe543b5446f8126 0x31c404783a4872b 0x22321d2c3950ed6 0xe943da836910ae) (w 0x46439087030f86 0x1a621d2c08f072a 0x226c214876b0466 0xe543818bf7074a))))) (q (q (q (q (w 0x23c39081190f86 0x67612d819c872b 0x158a254c25b0c81 0x96c00144c984b6) (w 0x137e12d85668007 0x283a274c25b0ad1 0x96c15244fb84b6 0x13f612d85ea854b)) (q (w 0x17b228ac25b1169 0x96c2cf451b84b6 0x14ee12d855c8a3b 0x18aa2aec25b0ac1) (w 0x96c429456184b6 0x159e12d89e48ac7 0x251a2b4c25b1091 0x96c342456d84b6))) (q (q (w 0x163e12d86688b17 0x30522c8c25b1789 0x96c5f1459d84b6 0x119e12d84668b3f) (w 0x13e22d0c25b1145 0x96c2be44f984b6 0x169e12d8a468afb 0x27022dac25b1259)) (q (w 0x96c55745b784b6 0x179e12d886e8b73 0x2ada1eac25b07a9 0x96c07245eb84b6) (w 0x15de12d857681cb 0x6f22f6c25b1861 0x96c29c41bd84b6 0x17be12d89728a73)))) (q (q (q (w 0x307208ec25b0239 0x96c1f145f384b6 0x17f612d861487c7 0x6fa2ffc25b0c05) (w 0x96c17441bf84b6 0x63612d818c85d3 0x27e212dc0cf12f1 0xe044e346039186)) (q (w 0x18560818bd28c0f 0x37204fc09f106d 0xfa457f40dd8206 0x18960fd88fe8c33) (w 0x956149825503c9 0x15bc2ef85bb0226 0x140a314c5d10aae 0x2dc3fd44c7898e))) (q (q (w 0x1d4410286ac8a07 0x18be29d85148c57 0x131a318c21d00f1 0x20ac0d7815f115a) (w 0x6be18082a70bc6 0x91a263c5b50aad 0x2662118c2310ffe 0xfe22f1c2d7062a)) (q (w 0x159231bc17b008a 0x1c4a31cc75104f6 0xc2c23a463b932e 0xfce44983f28c83) (w 0x9d613a89ff0aa9 0x21f41dc8b6b0765 0x17762ea85dd1156 0x1e2326c53b0ac9))))))) (q (q (q (q (q (q (w 0x4c43864079833e 0x194610e86b2833f 0xd7a32ac41b117d 0x174228ec51d0c0a) (w 0x125a302c2bb1826 0x27dc4a0409d813a 0x2362ae808c892f 0x15763398429047d)) (q (w 0x1dda334c5a102b9 0x1f2a178c7cd05e2 0x67c3bb4683991e 0xd6c0098444833f) (w 0x8dc0e9443f887e 0xdfc5a6843f01f6 0xe7c335812900fa 0x74e1cf80d110c2))) (q (q (w 0xdfc16883e914b9 0x10fe21d8a82846f 0x46c0e9837f046e 0x4a44c080588237) (w 0x8de1e98aca83a7 0x1afa342c2730ce5 0x1f3a348c0ff025e 0x20c4ae4225844a)) (q (w 0x1ace23a84370107 0x1a9443080c307d2 0x10dc2ed46bb8252 0x4a423a8083143a) (w 0x2d54017408383a6 0x113c29986228d83 0x2e543b046238ce6 0x1b46022802e8d97)))) (q (q (q (w 0x4c4382821d0d95 0x188a36ec5851112 0x1c5c4c68b5704e6 0x46c4c6819f0dba) (w 0x2f5a041c1d30106 0x1b763d8862384e6 0x6bc30c46e98182 0xc0456384770c3a)) (q (w 0x28fc38b82b30dd2 0x46c4c6819f023e 0x257c1f583e502fe 0xfa4341802f0ae6) (w 0x6be02c81d30106 0x11402f82110ab5 0x5fc0138129035e 0xe7c35d83eb07ca))) (q (q (w 0x17e0e9808307d2 0x1ec41c084790d85 0x17c1b08389156a 0xf941f5868302fe) (w 0x17e0e9808307d2 0x6240b0815f0505 0x9c1fb8a41008a 0x1aca041c2a70886)) (q (w 0xb442ac808303fe 0x4a435d805f0cd6 0x2d4335405f83a6 0x11120c4c1d30107) (w 0xa9c4928a6505ca 0x4a41f4847516a6 0x6be0c4805f0236 0x2d4a0ffc53514ed))))) (q (q (q (q (w 0x13b424285e1054e 0x17c22f868903fe 0x6bc0e9819f0236 0x94422786ca8507) (w 0x11e45518521043a 0x161448886610f62 0x84c5c142518a6a 0x12dc2ad85170422)) (q (w 0x121414183d30a92 0x944276853510c2 0x117c33f868903fe 0x263402f87490d06) (w 0x6240d7819f0236 0x15ac28d41af83a6 0x94604985368427 0x17e02f8189035e))) (q (q (w 0xf2c0bf80751841 0x626049807d10ea 0xc744158685012d 0x46c21b817f033e) (w 0x106c02f887503a6 0x6be1f5839a812f 0x101426a838b14f1 0x16141c68661076e)) (q (w 0xbcc19484ed0ba2 0x126c4d187b1061a 0xa0e3a4898d0166 0x13b42c288b303fd) (w 0xe341e08b3e85a3 0x162172c5d11796 0xbac172802f115e 0xacc14182d10652)))) (q (q (q (w 0x67c4c683d10e92 0x2cc03a80730c6a 0x9c0c480f907d2 0xea40d7817f012e) (w 0x24c0e9811b0252 0x1ce03e805f10ea 0x74c03983bf10c1 0x4ac50e40738126)) (q (w 0xfa446d823f08ea 0x74c0948073073e 0x844017405f80be 0x74c02f808280e7) (w 0x21413f80f680bf 0x9414080ac810b 0xe7c335805f0252 0x4459d402590c2))) (q (q (w 0x4a4067808502d6 0x21841cf866b00be 0x8a40404085804a 0xe6c008817f02d6) (w 0x1114067809300fa 0x9404280270376 0x4a4335839f10c2 0x4c21b401180be)) (q (w 0x1ac23a80a900fe 0x24c1e5807500ee 0x441f4805f0252 0x9423780c2804b) (w 0x1782008c0830022 0x2c4c008402589da 0x131a008c12900be 0xcbc380405f83fa)))))) (q (q (q (q (q (w 0x118c3d886e1026e 0x21e4017406b8252 0x13242fb82fc80ff 0xf5416b83ba8103) (w 0xb12041c42d08ce 0x212a042c5150bca 0xec2b440978166 0x13f432d84be8153)) (q (w 0x7c01089d081ef 0x4de2b389f68237 0xba0c4c20b005d 0x9bc20041a7834e) (w 0x101c5048216835f 0x61401741d38ba2 0x5f414082ae830b 0x13a45bb837682fb))) (q (q (w 0xc840174217968a 0x115417489ea8507 0x1e7439585e2855f 0x6400481d30822) (w 0x28241dc82f9080e 0x28243cd83bb0ba2 0x1e8200cc5d115aa 0xf8a00cc01903a6)) (q (w 0x1aac16b83ed0bca 0xb162e884111412 0x1c743888a8d0e29 0x106c20842d18e26) (w 0x189c307851485cb 0x22a418a842b068e 0xba174c5730822 0x137c2d44301968e)))) (q (q (q (w 0xc8640287b8863b 0xca63ba8c6d1299 0x13a2197c3db149d 0xdb43fc83d50112) (w 0x82c0c04389858a 0x1c7c1b484aa8303 0x82e38988eb0e2a 0xeee3b486590ebd)) (q (w 0xf4c082865508e9 0x282409486ab061e 0x7a21dfc3690ba2 0x1bb21e0c15702aa) (w 0x744b443d58202 0x1d843ab8bf30712 0x244464b85d1071a 0x24443d683690b0a))) (q (q (w 0x11b200ec0510b0a 0x7dc14943e386d2 0xfb634981c687cb 0x244200c0d114bd) (w 0x1d6a21bc3830466 0xf6c00c40cb8196 0x110e0fc84ae8033 0x11160f48a5303cd)) (q (w 0xbe4236c08712d9 0x15bc198811288df 0x2fcc198c7610ba2 0x1d7c2f885851196) (w 0x27fc07544ab8be2 0x101417681ff0dca 0x67c1b480c1153e 0x12ac0088051131a))))) (q (q (q (q (w 0x232c444850b0936 0x3ae08185851166 0x1bec43583df0a35 0xd0c1a38421129a) (w 0x185c42a83210ef2 0xfc1e085d10ade 0x155c2dd80eb005e 0x191c23d86e485db)) (q (w 0x1c8c04484ab89d2 0x67c1b48057153e 0x126c176801100a2 0x15bc08185851196) (w 0xbc01f83c10ba2 0x15e2ab85bb01d6 0xbb6005853b10f5 0x137c17e800d0871))) (q (q (w 0xbb4489815d0bf2 0x21a412a80bd03f2 0x26343ba83430c2e 0xf0402b87bb0f72) (w 0x16ec075802f007e 0x155c2b786010bbe 0x15e19581030ba2 0x279c2358307059d)) (q (w 0x31b2075c48102f6 0x30452784bf860e 0x15c2e8887d0642 0x15c19580eb0662) (w 0x26b228ac5851196 0x1dfc0e383470646 0xd0c2108a4f0ef2 0xcc22f0c3210182)))) (q (q (q (w 0x15c28a85e108de 0x174443e85851196 0x178425f894c8663 0xbc30b8a4b0642) (w 0x17442b7887d0662 0x6443fd433180ae 0x1640bd81ef04e6 0x40c0608c010422)) (q (w 0x64457b86a0897f 0x1ec424082730ff6 0x30425f802f139a 0xcc40088051033e) (w 0x15e02b832b0206 0x1d7c198c59d092d 0x23fc13981c9068e 0x1eec3dc898d0eea))) (q (q (w 0x156408180570e5e 0x2224070870480af 0x38623687fd0b12 0x11b608185591319) (w 0x23440288a1113dd 0x16144b488cb005a 0x187c01744978182 0x15c0818b2d08de)) (q (w 0x8de11b8050897f 0x1ddc19784210822 0x12fc2e8887d092e 0x240c4b4432f8ab2) (w 0x7228ac757097f 0xcbc3ad85150ab2 0xba00ec0570936 0xc92197c80301c2)))))))) (q (q (q (q (q (q (w 0x15643cd4325805a 0x1dc4197875a8a2b 0x13043d345e180ae 0x8cc3e2817f0592) (w 0x17822f1c481152e 0x293a10dc01d0436 0x18cc2ac877718da 0x86e197821b08be)) (q (w 0x26a41b08093138d 0xd0452882eb005a 0xb345658ae11056 0x2b2c24487570ab2) (w 0x7610d85e1003a 0x1d82244c21b0ead 0x86c0288559133e 0x113200ec01d0912))) (q (q (w 0x86e25a834102da 0x2b2c16683570dad 0x91c0298be886af 0x1240488c850292) (w 0x272c62240498682 0x194c57785d318ba 0x1bdc36b80491806 0x1ee4439841b04ee)) (q (w 0x9cc1ab8051146a 0x12608185590eea 0x168427c800b0229 0x20e44fb887b0962) (w 0x66c2ab88ff17ae 0x17c401780490f82 0x1dd413987bb0e5e 0x155c22188fe8093)))) (q (q (q (w 0x1f042f8802f0336 0x1eec13980490bc6 0x743ba80570f32 0x1d2200ec01d0ebe) (w 0x67a024c1030ab2 0xf4c05543578ab2 0x103c1d1444d8122 0x29c055805315c6)) (q (w 0x1134423807d0122 0x1441b4812900fa 0x3042ac866b0022 0x40c600846d06ae) (w 0x7402b804901ba 0x2ae36e802e80a7 0xd5c06085e30ab2 0x40c600863708da))) (q (q (w 0x15c00e804900a6 0x73a00ec01d00b2 0x14e02282111322 0x3040708617005d) (w 0xe41c4808c80af 0xbc02f88130066 0x1e943ce872b01c2 0x236060849b00ae)) (q (w 0x38630b846f005d 0x2074060808d0f36 0x1daa046c01d0792 0x1d6c1a58211803a) (w 0x2360468761011a 0x25021d1c8411281 0xe8c207c10f00be 0x1dc43c083a381c2))))) (q (q (q (q (w 0xcbc00e87790e52 0x9cc052855c889b 0x236046844d0eae 0x1dd4244c27312a5) (w 0x174e2ab85df0f86 0x23600e808d0ebe 0x126c203836d0649 0xba192c7290656)) (q (w 0x103c192436d92da 0x142192c7290ef2 0xb401988d10712 0xc942378113005e) (w 0xcac24d85d10ade 0x31b2192c7290ef2 0x1dda1c4c3d31596 0x2502192c781064a))) (q (q (w 0x1ca43bc86af0bda 0x53c0308b4e881f 0x17c01686cf029f 0x254c20785f1005e) (w 0x1ca43bc85570bbe 0x743ba83250f02 0x2b2c0284325811a 0xc922f0c3d307b6)) (q (w 0x177c24445e5865e 0x17943e184898aae 0x1d5c192c01d064a 0xc943af808d092e) (w 0x15442d98024811b 0x1fec34484770322 0x9cc012c45f0dca 0x1543e188570c9e)))) (q (q (q (w 0x7408187a50f02 0xc96046801100a2 0x24340f38087109d 0x8745de802f167e) (w 0x40c14682910b96 0x155c41c85bb0262 0x137c15e86aa892f 0x1c8c23d86450952)) (q (w 0x14d432c86e50cce 0x1dc42e88a09071a 0x16ce1b487790e52 0xb6400483d70109) (w 0x243418782db022e 0x101418985571072 0x22fc1b485d1071a 0x217401184aa8013))) (q (q (w 0x24085808903ca 0x325c2f8802f03fa 0xe3448884050f5a 0x155c2e885850b76) (w 0xc942d980c106d2 0x126c046801100a2 0x194c01f8b0a810b 0x16ec2f8802f03fa)) (q (w 0xc9404287990aae 0x23d2042c08d00b2 0x22442e81e50046 0xbc0fe80090216) (w 0xe3420285f10626 0x155c2e888bf0b76 0x4402883690936 0x1cc4081819f0656)))))) (q (q (q (q (q (w 0x16409887cf0f8e 0x74081898d0642 0xc4e042808d0262 0xacc03180130561) (w 0x2441df84770162 0x1abc367802b0dca 0x37400880510252 0xbac41483be8027)) (q (w 0x17441c684050057 0x304008805106d2 0x4bc04283130026 0x23402c801d011a) (w 0x16433781e68027 0xbc0fe85570b76 0x1b5c030802d008a 0x4c3e187ef1732))) (q (q (w 0x23409480850626 0x1daa009c01d0206 0x743d2805501c2 0x15e02b88a680ab) (w 0x216408826f0cd1 0x2cb44b4846f005e 0x15c3ce872b0ee2 0x1d8202bc81d0206)) (q (w 0x7402a80570696 0x7402a80570eb6 0x7422685d280af 0x191c23e8222811b) (w 0x25a401d876909d2 0x20e40b288310eae 0x2c62c286610aae 0x1d6a111c08d0ebd)))) (q (q (q (w 0x58c04682230162 0x4c24d805500ae 0x260c0ab825c80ab 0xd54606884710ca) (w 0x155c2b887f907b6 0x193202bc45f0cfe 0x15e02b87310f8e 0x1ddc046c3891299)) (q (w 0x234402b80508163 0xe4019826f005a 0xbc40881fd0c52 0xc6405880c108de) (w 0x15e02a8013003a 0x1722058c32f0f01 0x25b45d384ef010e 0x1de40ed846f017e))) (q (q (w 0x155c2ef89530efe 0xb40a786ae8447 0x7f42da80310d9e 0x177c4a98223005e) (w 0x58c3bc87290aae 0x4c02a80570162 0x1cdc3344031803a 0x144a0a7c8650c42)) (q (w 0x53c111c48d091e 0x18a422f826f0cda 0x11bc017881103fa 0x58c05880310182) (w 0x174c009801d00ae 0x15e3ab8031803a 0xc1c458894d0ec1 0x2c6009803102c6))))) (q (q (q (w 0x16e20a7c0310421 0x10741aa851b192a 0x1c9c3b487f30ff2 0x14406087610ec6) (w 0xc402a814f097e 0x16e202ac0570162 0x4043b486ed04e2 0x15406087630e4e)) (q (w 0x1d7c01880b100ae 0xaf42b340318062 0x191401789cd0872 0x198426a847d0be2) (w 0x161417984ef0c02 0x1e040b1877f0ba2 0x126c3948771033e 0x40c0088051003a))) (w 0x2ac0310026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220454363152390),(4,2332729674414459505956166010355734),(8,1761313),(9,1040451373173202975),(10,6198826668829495689360),(11,10551893420373096783894),(12,569520125517668801050474438678),(14,1085494518420553759),(18,39050494451541859108208262753091543066),(20,86871888511009),(21,557135583832747193117473775647),(23,1425454),(24,1040451373172523039),(36,1085480765128712223),(40,1753174),(41,596757828733772546174040121489),(42,571994192207911012803864379423),(44,1490977),(45,134152365236338),(46,1711431637256331309),(47,34155843964615892427595790),(48,68009715026031669142495374),(50,15033172026),(51,4132561623150680703010),(53,128649974784033),(57,132503030603822),(60,539807449250148082442568892531),(61,91282754466637057448337422),(63,113810192195630),(64,32039854976035746496987142),(65,123323051624051888446169110),(66,279804674200913796430628642831),(70,571996005633533875616045547552),(71,16107430000),(75,66192267688615845080293398),(78,127008291610783),(79,127008022913138),(81,940869492838205938372159307810),(82,123707273224307),(84,123615579906890551015989263),(85,70730425372514029140189210),(86,6936818032816577257612),(90,15101255832),(97,86871888756769),(101,581898014753648958112138518551),(110,932345738648887327),(112,8523219964218478682138),(113,63228093095965),(114,47189622319132746696953925366389645338),(115,1491103),(116,152834129715211),(117,8671010159419391860850),(118,203417369460786),(119,120410953138290),(121,513472486638510129),(123,33853797224887239108558920),(126,14564114547),(127,1040418382992457758),(128,15100985501),(132,788217356501598353),(134,1058448729051619482),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,1288046537603203086),(140,16107921520),(141,58830448975883),(142,3689785690846082105361),(143,15436537953),(150,120960977182834),(154,16375799922),(155,247615512727464894893350150150),(156,264946977058585738679398121486),(159,8523382164185217736858),(169,50583642456090),(174,222108060057634),(177,1058472921126355058),(178,10551947481160811274251),(179,8117414155484147163281),(180,932353976664580118),(181,12081004712),(184,215507366371334),(185,161635054706694),(190,68613440133636077340803186),(191,14228750536),(192,8892366574258851537069),(193,126458401571015),(194,1058448727105191982),(196,132503030833198),(198,2312449737668424247267662166745110),(199,8892371075658583056529),(202,517976086736068650),(206,481940138864500742),(207,1008908581716049953),(208,10994520702001000833034),(209,10994736874783114616842),(210,10994736881380184383498),(211,102815948431406),(215,6125540270296214944489640691056674),(216,102816619053134),(217,513465336524578859),(221,119311441690777),(222,7708226808319566984376082311479330),(223,7707600405823358069161214672863260),(225,62126366646289),(226,100617059360865),(227,1585320401323089952),(228,53332488454176),(229,132501755133982),(230,1842027226464641058),(231,596757828733772546724802691217),(232,1085494515534741673),(233,3247018813573319352342),(234,130307833036989),(235,544759209075239204665674637457),(236,8892389092256384262289),(239,3288653839),(240,1008908581581832225),(241,1360149213027319846),(245,1035946125621125270),(248,8154447287109207810198),(249,14832001084),(255,208914927681595),(259,11143157534889330729002),(260,123323051687098434535866390),(261,579421832738645061460455710750),(265,3689727158896883499042),(266,123709756252274),(267,32702370422052108453716446717818917153159797358598),(268,59485062437019639940397353020015870024),(269,747785607533313106172325617711),(271,20535787571),(272,20536246323),(273,202317723639856),(274,1080987066475348001),(275,100617462112370),(277,67707889642707956456177696),(278,12148170866),(280,103366643867762),(281,12282388594),(282,12550824050),(283,127007485272150),(284,32438747373585),(287,1277980),(288,1058472370632253645),(289,100615380688935),(292,986406528176308338),(296,1035946125620879474),(298,792372901218956279758641651726),(299,777458384895057663468281143342),(300,7626636655908077801837824024707144),(301,842273747042017394),(314,14020939676883748233242),(315,4243188034499523117085),(316,124259512541298),(321,8855495628299160141870),(322,63229502775356),(323,517972787932479526),(327,2176927492972508094490),(330,86446867058562757462065183),(331,1058466321506164911),(332,4280131067192793563168),(333,4169414573953047207970),(338,1805998431794724936),(340,1040455773166624969),(342,1013430327178428573),(343,2332724721747608004249684594130975),(347,1080992564033462302),(352,1013397337870090382),(353,50031738830877),(354,2332729674414680884921992781348896),(355,83572548313137),(360,569518312424578215683681878046),(365,517963990832963606),(368,15975704552955713871886),(369,1441184319505956881),(370,121502545149984),(371,1040451924875927735),(372,2312442312143919440337592943951904),(374,30224953482975578148757514),(376,70730425426523139070091278),(379,12765628834200420605963),(380,17594266632214),(381,1540279456911474758),(382,12175328519691929477130),(384,1058470170803527726),(385,927842140230508701),(388,1053962723422486682),(389,123709622419609),(391,47834259308566),(395,1058472920253874290),(396,16107061360),(398,162180246880262),(399,123157516394527),(400,8265123232001669980187),(401,282280555681626286357427617864),(403,12550840477),(404,67707889642707952496754720),(408,571983610195878771326026391586),(409,1040456322385240206),(410,6714970653592272502815),(411,109415424419900207481585771),(412,1504245711217672206),(424,517967839459205205),(427,1085469775381348385),(429,121510733349021),(433,1711431087903563868),(437,1522266157846528083),(438,127005875159086),(439,96722920717973624549802014),(440,1080990919330291919),(441,13873563895874768879689),(442,57491443542417545648572998807860822022),(443,1612345298024849481),(445,4132561623150680743970),(446,1612415116274950179),(448,14430134386),(449,14698569842),(450,824241199207899162),(452,8523404682182280290362),(454,3514715),(456,247614305093061503704348508170),(457,7453326878972119457838),(458,16107970672),(459,8523382168583801094294),(460,121510599155912),(461,65289410557456870878118033),(462,15167873138),(463,123155906789409),(464,8892384613397849039017),(465,571983610675507620342225174559),(466,131956495769712),(467,15168397426),(469,972895727750733974),(472,1040453024588947570),(473,1585320401323098144),(474,206715904393304),(475,1558296054712582170),(476,1540279456911474710),(477,70730204047590304023961631),(478,1540278906820018198),(479,68006320514335243818508319),(480,166029410197518),(481,102815008759950),(483,1558296054712647706),(484,1080987069697179706),(487,1558296054712647754),(490,15100985372),(492,129205167038621),(497,517963990765625373),(498,175933739204640),(499,15033630753),(502,3984933619668491927584),(503,1040434330542112918),(504,986406526230118514),(505,8855274911783164182575),(507,62569475050789542951002254),(508,1085463728604979342),(510,123709890977992),(512,8080619758073603629206),(514,1558295504352788506),(515,17594266599438),(516,3221487645),(517,3984911101120263831612),(519,69822329095778155331059743),(520,53332488683552),(527,8671010157215737413691),(539,986388934245425266),(540,12322780866295170981919),(543,123709756686493),(545,1072090532096617398152554995754),(546,91282754872004453815599118),(547,55010072665945816676163610),(548,103916399558813),(549,132503232192687),(551,63778184716348),(552,106393072887286448926679072),(553,12281339943),(554,28723388447),(555,124829228345221518832894039),(556,12765628834750780792858),(557,10551803340134145040406),(558,100949106358957323512569887),(559,413),(560,981870487184031777),(562,1040451924674601102),(563,1837523630058872904),(564,8892389116448727556210),(565,127008761258150),(566,1085487363003785247),(567,8523220016995036815386),(568,103371201042077302919839766),(569,124258908258418),(573,194620672491619),(574,194621209362531),(575,3652847183197546840074),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(580,1040432126820311072),(585,120410819068061),(586,1058466323519627468),(587,4685791277847567292596158418116634),(588,1053962723757842546),(590,579425762190501391540126408879),(594,995410979054829682),(595,16443449533),(596,1824012830639841356),(599,130870426281325365985378346),(600,264949393729489237530288341023),(601,120960977428594),(605,8855491060922825105507),(611,30224916589484681816432654),(612,218255339896838),(614,126034796857422979273547858),(622,63779258597480),(623,222653386407942),(628,224852409663494),(636,14351832620417824284678),(637,1012721393541430119660534218762),(638,1824012830304206920),(639,8670987630975357657242),(640,113261912653921),(641,270248416054075421),(642,788217356300238993),(643,986375740105891990),(644,131957301805228),(648,12282151026),(650,132504976359502),(652,8375664083211111284851),(653,1837523629186318408),(654,33853612730416107618893840),(657,1085494518957334697),(659,1058466322848104562),(660,134155586912370),(661,134155586650226),(662,134154512908402),(663,1058472920723611762),(664,102815746965618),(667,1035946125620854898),(668,19109721492803252088469610600157429766),(669,213857293385734),(670,1058472920723415154),(671,62128581468192),(675,123707340349597),(678,15168135282),(683,432),(686,85769625231420),(687,70730683775565250262589585),(688,247617025508246573941046968348),(689,508966686914314274),(690,213311967035426),(691,14942272545964605792262),(692,15089702383366206349318),(693,224856839127074),(694,3800479664988381044746),(695,3514655),(696,3547451),(697,420),(698,12550651934),(699,123323420558933362301591584),(701,3318039),(702,27202970916779489044283398),(703,3318043),(704,1058448728716075162),(705,3514653),(706,416),(707,3383583),(709,3874280172425214001186),(711,33853944816845430664527916),(712,113643307197366930154094626),(714,158886141460514),(715,3350817),(716,216060746104866),(717,4132561623149539852322),(718,1824012831176761416),(719,747746009124579027384191434758),(720,1823983689890258959),(721,12617998506),(722,3186983),(723,940869492838205942222597816392),(725,3186987),(728,3350827),(730,1072086298937728802744458010638),(731,4169414571203462914082),(732,264949393766436764474786701338),(733,3547439),(734,33853612518726032263757840),(735,1080990919330308294),(736,3186995),(739,3350835),(741,32989308665882),(742,1360149213027287054),(743,886437612163939256875883356190),(744,428),(749,10469253151),(750,794823699591872109683300106262),(751,3547457),(752,127007485337689),(753,8892389116447921987698),(755,30226687643573136355033104),(756,424),(757,1837530777085706319),(759,261236818215780358),(760,15503646895),(761,3689785715037888290850),(762,262473514573395310948597170186),(766,7708226807412392932254452313194530),(767,940945655201636057420910690338),(768,3514703),(769,50033282244637),(770,463918595677175822),(771,1040449725315334258),(772,3285329),(773,120960977658043),(775,3187027),(777,3318099),(778,981886983817388059),(779,355810211233259546),(781,1080993118353318063),(782,1612350795918622790),(785,58827831894042),(786,32438747398161),(787,846853145309220565352855535686),(788,2176931999320511864846),(789,819734304602423328),(790,3318109),(791,30226244885683268952866822),(792,945840594210684979),(794,127008023109787),(796,1747451634222645280),(797,6937153602761295863205643621220374),(799,1035948325248549047),(800,1013430876128936089),(801,3959832618),(804,53332219920413),(805,1035907085977788447),(808,126034722966855094764986394),(809,1499302),(812,4243233072146943696927),(814,63779392733266),(815,4132561623149539893282),(816,3416427),(817,3481963),(818,63779258556504),(819,63779258458189),(821,123155906756641),(823,1499175),(824,12282380443),(825,7718273084),(826,10671595673),(827,3383667),(828,927843787484307514),(829,3449203),(830,1657386792527913008),(832,3449209),(833,1035951070201561121),(834,7718273083),(835,1053945129088696474),(837,7785513020),(838,128657021952174),(839,8634112177563386011744),(840,70730683554865774146175009),(843,8486344547653704286322),(844,6567554351181762887706),(845,129207382008015),(846,8855477611151066710158),(847,124259042738290),(849,129207783759947),(850,86871620321313),(852,1080950781651591198),(853,12618090910408166268998),(860,481918149437308975),(864,1085481321059459118),(872,113809185431598),(874,8670987648569691291822),(882,63228496011351),(885,1013410532143874201),(890,132503634182202),(895,93468958605373),(898,1414180314733232159),(900,62126366777376),(913,12765556771658379026443),(918,1855546824661360700),(927,1080992568462647392),(929,15100985503),(930,1085496714558021798),(931,1035946125621125279),(932,1008919576832491553),(935,123159128227984),(936,4026925088),(937,53330273763357),(942,1053965465220816927),(950,1017933926604423282),(953,517972787932512298),(980,7261682063566961941832633420562511),(982,1666451723256750181),(983,26391433527334),(984,1053965468711075873),(987,12282224754),(994,124259109585010),(1007,120410080764018),(1011,103366643630194),(1013,134153036587122),(1014,124256894992498),(1015,981871590655082529),(1016,1053963273782280396),(1018,196819561537571),(1021,32989308600346),(1024,113813010899089),(1030,1693417239149863000),(1031,8486484160886587252763),(1032,62126433886240),(1034,63779258589276),(1035,8265123215510271164476),(1036,846820508149126327687409426454),(1039,8854941604723439501356),(1040,3481959),(1041,123159664853081),(1042,208914927550524),(1045,127008023109834),(1048,1630431714076123171),(1049,12282175602),(1050,70730425516595134570651674),(1052,3547423),(1053,129758144512043),(1054,4280081524296276901920),(1056,355810211233259542),(1057,213862125977699),(1058,1008920126656004129),(1061,66194370657973198062354454),(1062,12282380311),(1063,100617260548135),(1067,131949248012400),(1068,127005875388585),(1069,1058472916629209118),(1070,11142315338119512449038),(1071,747772004608634805139475251214),(1072,123155906691105),(1073,1013406134097330321),(1074,62678874087468),(1077,224856839266338),(1078,131956429406352),(1080,1044962122311065775),(1081,4243188036700492759072),(1083,12282224673),(1085,1747451634289860642),(1086,3514721),(1087,53332219789341),(1088,111230030895630445860749342),(1089,517963988148158493),(1091,3383643),(1093,86322065391674),(1095,4280081524298156048416),(1097,8855274911783164182555),(1098,3481903),(1100,1035948325181448397),(1104,103367400792108542871592982),(1106,1080977170870575134),(1111,1040432131183337622),(1112,123159665098841),(1113,3416445),(1116,102815075917977),(1117,409845160357371918),(1119,517964540790104090),(1120,120411020517559),(1122,932341340804694166),(1124,8671010163818981802098),(1125,3416411),(1127,1058472920119394418),(1130,1085494517078286505),(1131,102816619479154),(1132,96768432914478),(1135,8486484121853924925523),(1137,1035930179346415677),(1138,48384350666774),(1139,131953609941071),(1140,1612350795918393382),(1141,8633787858466026315806),(1142,1540347076876484630),(1143,1080977165501472815),(1144,1053945129424199794),(1145,96768164479022),(1147,8486340030308973068315),(1148,12550856854),(1149,12550856857),(1150,123159933321309),(1151,3959816224),(1152,1008926173902381086),(1154,120408805466145),(1155,8634004068082115108906),(1156,1441214006319906845),(1157,8597218666330316988586),(1158,10551893420373029634070),(1161,11142315338119445266446),(1162,203417369329714),(1163,1053944579131490446),(1164,986375740105826446),(1166,62129588371516),(1167,129207314800782),(1168,120407261962393),(1169,927843787484176442),(1171,1058466321506164850),(1172,1058448728581857422),(1175,846779544954421390),(1176,14021182882811786788912),(1177,120410953302203),(1178,116009215451293),(1181,120960977617083),(1183,96218677321870),(1184,15503646766),(1186,711647913545687070),(1188,120410080772283),(1189,1040455773099507878),(1190,53332421574688),(1192,1058466323049865370),(1193,11806956639300933353504),(1194,131951059410991),(1195,1585320400987095069),(1196,1085494518957596873),(1199,3449191),(1200,124259512279154),(1201,103366643654770),(1205,113257550340174),(1210,1040432130981740587),(1212,842273747041992818),(1215,14429905077),(1216,12282232991),(1217,2028466291749516060052333485178886),(1218,10551803340134145040398),(1220,65894353303266140340469810),(1221,1008893738108059706),(1222,1008926173902356513),(1223,1013397337601654926),(1225,124259243876466),(1226,87971601694747),(1229,129207314800838),(1232,120410617782426),(1233,129208119681138),(1235,12282405014),(1237,1053962173465329862),(1239,53332421525578),(1240,15975704609030874193934),(1242,287),(1243,1058448728514576498),(1245,12765628834200219279389),(1247,134702725243050),(1251,1040449725517127830),(1254,32342123373969347006685210),(1255,788217356233130129),(1256,58830449360938),(1257,124257364795506),(1258,63779392602162),(1259,118210788810902),(1261,481935193209544730),(1262,8671005645374336917646),(1264,916177787583101432530488442964),(1265,1085494518957400233),(1267,1040455772025577647),(1271,12765664862997775466522),(1272,584378731273543600310540943520),(1273,16443408573),(1275,1819509228327788578),(1278,1728695),(1279,1414190210337841178),(1281,8634062633025789968498),(1282,1035945575932575944),(1284,3514711),(1285,1630414673122517090),(1286,129207314800733),(1289,1630361895557636173),(1290,6751778579393078878234),(1291,1540347076943732806),(1292,1013430876934185105),(1293,118210050777247),(1295,16617195862012337906097615701350277143),(1296,1058442131310518414),(1297,14429905074),(1301,102816485294234),(1303,70730646877534465519370282),(1307,13208386732862775025702),(1308,67707889516590669651984416),(1309,10551893411576601034759),(1310,1062178850905948235338357096462),(1313,12281339927),(1314,2028466291749552967052931537059846),(1316,1490974),(1318,3911160128880882573322),(1319,1585320401255989280),(1322,972895730301067417),(1324,113652309221987349571502152),(1325,203417369460818),(1326,118761685926041),(1327,7748434238013682426006),(1329,13893156879),(1331,1013410532143865998),(1332,129207717552333),(1333,1085494518957662409),(1334,1053962173465329806),(1335,63228428640285),(1341,15100985456),(1345,120960977617053),(1348,63779258589244),(1350,4243215057748501389391),(1351,2332724718724998253256490438705158),(1356,14765744330),(1357,175925820260384),(1358,1657386792527913021),(1359,104576031409769848825667615),(1360,102816619479190),(1361,109412029908202684592807978),(1362,16174727264),(1363,7248511035),(1364,12282355881),(1366,206715971371081),(1370,129206509478086),(1372,70730646931632093518160014),(1374,1044962122311327951),(1375,932333094467485841),(1376,1035947225669820618),(1377,96217938993297),(1378,120960977592525),(1379,1058470170803519662),(1381,127008090284239),(1386,463919145969901590),(1387,208914927550523),(1388,127007486197961),(1389,1058472920723677391),(1391,7718404188),(1394,100615985537169),(1396,1058449279075868826),(1398,1035927981598785678),(1399,124807925784691),(1402,842272098311438490),(1404,8670987648019868377263),(1405,1040428282691272873),(1408,100615985512590),(1414,886437612163975312065207517214),(1415,113260167282749),(1416,1630427866859126826),(1418,1058456975590146147),(1420,1040455773166624934),(1421,129204025663563),(1422,131953946189936),(1423,7969754632302258978961),(1425,1008885487811043375),(1428,7600761199081552543776),(1430,8043708259925788049435),(1432,203421664567378),(1436,1085496717980590253),(1439,8265069173412978876431),(1440,103371644007166285533864018),(1441,1053968768856645731),(1444,1657386792527913007),(1445,8855364983772758269967),(1446,7933045805483725889684),(1447,12483526717),(1450,1085481321395208337),(1451,981871586695684126),(1455,981897974974750798),(1457,12618036865563303231567),(1458,927841589400035343),(1464,13208386729564038815782),(1465,8855473096552094556231),(1468,123155772473377),(1469,103916131229846),(1470,100616052662429),(1472,824246703410593945),(1473,8707921672960638042284),(1474,842269349196734606),(1475,12282224795),(1476,113811735830687),(1477,1504280895925338182),(1481,960756330244685100811729256480),(1482,118209782366361),(1484,981871589849776161),(1485,118209782366238),(1488,124806650757288),(1492,129205234262191),(1494,990912328102273181),(1495,1085463728873414798),(1496,118209782145054),(1498,123705662242846),(1499,8855148803290573307934),(1501,103366643867802),(1504,108203104115611853010952271),(1507,824254950418817166),(1512,927840490828922958),(1514,8634004010904221769771),(1515,481918149437284378),(1516,1008905284121591904),(1518,1558295504352813130),(1520,981886983817895994),(1522,100066162507809),(1528,777516413555760094553181634604),(1529,981886985562218523),(1536,132501755527201),(1540,8634112156672665083962),(1542,25233760344),(1543,12282150951),(1547,123704722202671),(1553,30831297969690008747261958),(1555,1080966171660509242),(1557,6973711525362110013470),(1558,1080992567254687822),(1559,1080977172749623354),(1561,126455515504777),(1562,1053962166686457949),(1565,7600896314764337471503),(1568,8855446063958139985952),(1569,131955221004385),(1571,113259899388001),(1573,927827291655610446),(1574,129207314800791),(1582,12282405017),(1588,120408805474463),(1590,1008923976758140986),(1591,118207567044691),(1592,14429937847),(1595,8634112174271495790734),(1596,102815008759953),(1597,91277847339953085911261215),(1599,116010759012502),(1600,1966177),(1603,115458788040793),(1607,1035914782559707169),(1608,842260002139545633),(1613,91282533141757310917795854),(1614,53332421566496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec0f3816d1191 0xbc0fe803f0aae 0x58c2f887490f9e 0x15e09880110206) (w 0x9cc01689750ff5 0x273454f802f147a 0x1443d287e905e6 0x17441c680c10022)) (q (w 0x53e0bd89168163 0x45c04382330499 0x20e40bd814f005a 0x15406080570aae) (w 0x53e00e80310026 0x24340f38087181d 0x7f431187a3007e 0x20e4058814f005e))) (q (q (w 0x30402b85570b76 0xc4009801d00aa 0x8cc04888ae80ab 0xbc0fe8c7a80af) (w 0x1f042ab85bb00ae 0x1f0c4c686d702c6 0x7402a87990eea 0x16401880130206)) (q (w 0x64c43240558062 0xbc14685cb0ff6 0x17c40cf83210f8e 0x4c4009810302c6) (w 0xf5c2f340578062 0xa345eb40b187ba 0xc843d8855f005e 0x4c4081819f10c2)))) (q (q (q (w 0x53e02b80550062 0x8cc048884f03cd 0xb401785bb03fa 0x1b3c030855f0aae) (w 0x1c445741938d5e 0x14cc017821d0a5a 0x9cc5448bd70b96 0x40c5cc86bf0182)) (q (w 0x20cc3704071825e 0x1841fb8a6c8423 0x16ec108885d005a 0x157c01781fd0aae) (w 0x53c1ca819300e2 0xa4094801d00ae 0xc409780130206 0x114030401380aa))) (q (q (w 0x16200ec6af0d9e 0x2b7a009c0310026 0x7e44fb859b0b3a 0xbc61d85b50686) (w 0x1dc43bb83470be2 0x132c08187790e52 0x1fea018c5570a16 0x21ec47f405583ba)) (q (w 0xe43ce872b09f2 0x28c3394057807e 0x9540fc82730a6a 0x16ec2ef80570782) (w 0x1c622f86890aae 0x44c139805511fd 0xc42f8802f00e2 0x142c26585571072))))) (q (q (q (q (w 0xf4c4608c6c8063 0x28e23d89e080ab 0x22cc2a880670aa5 0x137c2d7414f8b12) (w 0xc428041938346 0x1c603886168347 0x68e01881a30ec1 0x28a108c0310ead)) (q (w 0xa941ed86450c22 0xd1c21582590b3a 0x22cc34088250686 0x17542eb85d90cee) (w 0x1a2a051c5350ec6 0x28c54d85bd0382 0x1d8c39382730a6a 0x1c426583fb0936))) (q (q (w 0x68c02782110996 0x1d6c009850b0062 0xc601887610062 0x17a051c03f1281) (w 0xc42ad4085810a 0xd1c19885b48063 0x7a20d1c5570822 0x68a108c173003e)) (q (w 0x40c075802f1876 0x31b43ab87290ef2 0x1ddc018801308d2 0x1592126c777184e) (w 0x16ec60683c109f2 0x155c04481f90cfe 0x74c30b862908be 0x4a12ec3db007e)))) (q (q (q (w 0x74a137c0310a7a 0x14413780cb07b6 0x156c018801308d2 0x22427c887a8197) (w 0xfc42086170c52 0xbc07587608563 0x4c23480510562 0x1f1c398824d0062)) (q (w 0xfc02f40318196 0x1f1c39883a281d7 0x32c01887610f9e 0x167416b86268063) (w 0x10ac43d89f70c1e 0x115447f81c91412 0x1cac065c3db04e6 0x9bc3ad424d8f3a))) (q (q (w 0xd6c34d40318062 0xf6c1728a9884df 0xb961828adb00a2 0x1ddc13981f31531) (w 0xc4009830505ca 0xc600980310a5e 0x10ec172cb4f0ce5 0x156401843078836)) (q (w 0x5ec63f84148627 0x38401780870166 0x28c183805f080e 0x1de439487710f02) (w 0xc1e00980310626 0xbc31481fd0231 0x4c18980a30be2 0x12243d24325860e)))))) (q (q (q (q (q (w 0xc1e1898307064a 0xd44c243258eae 0x1fec101856f149a 0x1d8c3b588ff0ba2) (w 0x8fc5a780b70c2e 0x1d6c01884cb014a 0x2961838313064a 0xc1e24089a30ed9)) (q (w 0xc1e1838383062d 0xff2052c013014a 0xc1434d831395b2 0x4c01880a5064b) (w 0x29620d8ad68063 0xc3c1dc83d70721 0x2cc05e841506c2 0x1744504856f121a))) (q (q (w 0xcbc0828496865f 0x14d433985510636 0x117c34480a504e6 0x14400985f1005e) (w 0x1f1c3988011033e 0xc408187490262 0xd6c16a85b6865f 0x162198c39f0836)) (q (w 0x9ba197c031065e 0xcbc137c30515b2 0x40c018839f0026 0xc5c206841e865f) (w 0x4b41cf841b087a 0x40c1cf819f0026 0x1b3a18bc32f0062 0x1642197c43b0c82)))) (q (q (q (w 0x117c33f853506a2 0x6440fe81e48747 0x17c4272802f0146 0x154427683a308ee) (w 0x117c2ab86890b76 0x1b2413985350ce6 0xc5c2ac80510dc6 0x1902051c0310022)) (q (w 0x28c36943a38876 0x8fc094832f0746 0x4c0188a690256 0x1a6c0188059062e) (w 0xc5c095823f0876 0x8fa051c0130062 0xc40958317042a 0x169a018c0a30026))) (q (q (w 0x10b429a845f0d12 0xb92051c29d0542 0x71c3bb429d8836 0x1f3459f891285cb) (w 0x18cc2dd82e5038e 0x5b4017845f0aae 0x1304235805110e2 0xc5e243810314d6)) (q (w 0x117c31981c70ec1 0xc5c1d1c051065f 0xc5e018848714d6 0x310462183eb14a9) (w 0xb2e16589e7005e 0x71c3e683630f9d 0x18cc34482cb00a2 0x1da2165c48708be))))) (q (q (q (q (w 0x117c344876b06c6 0xa741ad83170596 0xa7620d80310026 0x106c14e8685033d) (w 0x154208429d8206 0x15452c42cb8eee 0x126c165859d0cb6 0x19fc29a87770ef2)) (q (w 0x1dc43bb834708be 0xf1463f40558a16 0x71405984150597 0x716243846f13ce) (w 0xf04005831d02e5 0xfc4208913017a 0x16ec24d807101c2 0x2c20340718aae))) (q (q (w 0x21ec02b84f90962 0x66c13988ff0ff6 0x1c43ce872b0f46 0xbac5c5891680e3) (w 0xacc165879b0826 0x279c0bd81c50166 0x142c038802f08de 0x1804009829d090e)) (q (w 0x279a0e2c0310ba2 0x714038802f059e 0xc402a84870a16 0xa9c3f840558026) (w 0xa74018801300aa 0x1d8c39385bc80ab 0x2782038c53500ba 0x1844248848b0546)))) (q (q (q (w 0x2c05e800305da 0x210448986170782 0x1a241a68071007e 0x16ec2b9867b08be) (w 0x1d8447f83a90aae 0xfec3ad87690eae 0xc402a850b0026 0x9741a68070838b)) (q (w 0x1d8447f845f0d12 0x1443ad87690eae 0xc42858055038a 0x1fa4176891280ab) (w 0xf0405e81fd0fb6 0xfc07088410c52 0x1e92038c5570b76 0x1c43ce872b010a))) (q (q (w 0xc42f8802f0792 0x239c3ad407180aa 0x15403880858ec2 0x1c60e0858e80ab) (w 0xfc0e2c29105e1 0x16409885f1005e 0xc408180550e92 0x146c1ef857680ab)) (q (w 0x5ca14ec343068e 0xe42d0859f0b52 0x152416f80f68547 0x104418a85350856) (w 0x126c3bc87770712 0x3de22f867f0a16 0xa8e31482a30ea1 0x15242a882df00e1))))))) (q (q (q (q (q (q (w 0x9cc29a88ff0856 0xc5422f86890cfe 0x2cc50b841280e3 0x279c237849d0566) (w 0x12c2165c5d11412 0xa8e0cd82a31846 0xb7e15181590c85 0x66c15988e50112)) (q (w 0x1c4165802f0436 0xf6c0e38c0d0836 0x155c2dd850b0936 0x3dc22f867f0c66) (w 0x121c02a82e700a2 0x2962038c0130062 0x195c05b8435053e 0x16642dc862d0952))) (q (q (w 0x1742a8831b02ba 0x1f1c13985350ce6 0x14403887cd0e62 0xfec24d80f705ce) (w 0x1a2433f850b0026 0x1c6018805508be 0x96207bc0fd1595 0xf6c29a8259955a)) (q (w 0x18cc285849b038e 0x3dc028845f0cfe 0x1c602a80710ec2 0x1ddc17283550be5) (w 0x18cc02887790e52 0x4c08c881108be 0x17c4017805506e2 0x1c24018848700e2)))) (q (q (q (w 0x4c2f88119005e 0xa6c54d40f780e2 0x30342ea8465070e 0xa7e22f867f07b6) (w 0xb4022805f005d 0x1dac1ac86ad053e 0x19fc1ed8c0d0e4e 0x3dc3ab876108be)) (q (w 0x4c038837100a2 0x1c602a8031090e 0x18c207bc08909f1 0x9c0bf86b906f2) (w 0x3ec07c82c904da 0x1a242dd80a50436 0x244017845f0aae 0x67c09484870abe))) (q (q (w 0x344335807d0f62 0x164068c39f10c2 0xc408180550026 0x10bc0e4405580e2) (w 0x1ddc038c6ef169e 0xfec4458a0281f3 0x43c0d1802e81f7 0x31b407081d30be2)) (q (w 0x15407c80fb00a2 0x1dc439487790026 0x27a07cc0310eee 0x974126409f80aa) (w 0x4c1fd85f1005e 0x27c02880f900aa 0x1e6c158894081f7 0x14407d87310f8e))))) (q (q (q (q (w 0x71204fc0f9013e 0x3e62f8802f167e 0x3ee3e783310259 0x40c04f813101f1) (w 0x3e63ab809f8062 0x119c39385690b71 0x74c1a3808904e6 0x19fc3ad8769181a)) (q (w 0xf6c04f832f08be 0x3e4077803100a2 0x1d8404f80550026 0x27e04f8059013e) (w 0x104420d812d00e1 0x1c6173805107b6 0x32a04bc09705f1 0x66c16f40cb8e6e))) (q (q (w 0x126c2f8802f0196 0x25c04485570b76 0xfec22f867f181a 0x144018807107b6) (w 0x12ba038c01305ce 0x23fc01781f90336 0x1f342ab85f104e6 0x1c43e387770062)) (q (w 0x1ce2038c055013e 0xe7a065c15503c6 0x40c038866b086e 0x14a038c01300aa) (w 0xbc37686ad0292 0x23fc1518957023a 0x22436687570e4e 0x1441ed8097181a)))) (q (q (q (w 0x19fc2dd876901de 0x126c22f85570c66 0x27c00980550062 0x3e6038876100e2) (w 0x1bb41c3829b0ea5 0xbc022812d08ca 0x106c04486ad0546 0x104404b83590b76)) (q (w 0x1c9c3b4876b0aae 0xc424d87570ec6 0x3bc02883db01f2 0x4c02a809f00e2) (w 0x25e1ed809680ab 0xc7c03880550ec1 0x2a417c405580e2 0x156402a4071880e))) (q (q (w 0x1e0461d805e813f 0x2a608187790e52 0x15bc08a805705f1 0x1c245a540578ba2) (w 0x2c48940f98206 0x7f43ed87e90546 0x3e408982550782 0x17c401780a900ae)) (q (w 0x17542b785bb013e 0x126c22f85d10aae 0x30ec2e640578062 0x2f5414740a98f02) (w 0x2a42228107007e 0x19bc2ab85bb0206 0xc42ac85f1005e 0xfd202bc05700aa)))))) (q (q (q (q (q (w 0x16fc18582c90926 0x10ec1b88ac508ea 0x3e6384840e8153 0x2d3c07c814d0151) (w 0x4c08c80551022 0x15c24385f1005e 0x2a207cc09f0062 0x121c2ac80dd0252)) (q (w 0x4c02a803101f2 0x224c08940a980ae 0x17442ea856f12a6 0xd04016810308be) (w 0x10ec1fe8b4f0592 0x27c009805700aa 0xbc4a983f281f3 0x40c22f85f10baa))) (q (q (w 0x110a04fcb4f013e 0x27a0a4c8ff04e6 0x4c05480f9025a 0x27c10a80dc813f) (w 0x15400980570152 0x111a02bc7570027 0x4045a786ed016e 0x154018876900ae)) (q (w 0x11f450540318026 0x1c40598647082e 0xa143c0405585f2 0x16401840578efe) (w 0x20d43dc40138026 0x1c613885028063 0x4c04fc11f0ead 0x3e631f80508153)))) (q (q (q (w 0x197a0a6c65f0aa1 0xd0c13985510e4e 0x47c3ad88ff0a6a 0x117c344850b0152) (w 0x1542054c0130996 0x9cc47f855306f6 0x5563bb87310a6a 0x132c22f86890152)) (q (w 0xf842d340a98a16 0x1a24210894d07be 0x1cbc2cd419f88be 0x1544227842d0382) (w 0x14d413988ff0392 0x7fa0d1c45f0d12 0x68c18284e309da 0x1a242658485013e))) (q (q (w 0x1a240aa801308be 0x2a428584cb08be 0xf7c1f081bc813f 0x117c332866d0d12) (w 0x1ca43c0877d0a6a 0x27c64040a98ef2 0x68e5ca805082ab 0x95c2c886d9043a)) (q (w 0x1d8433f8571071e 0x117c2ab88ff0ce6 0x199425c827309ba 0x1f2c3e78c410a6a) (w 0x5543bb87310f8e 0x27e00984cb013e 0x2b7c278811d06b9 0x18242ce829d0c72))))) (q (q (q (q (w 0x170c2e285c70b82 0x19ec1b98521043e 0x142c43e867f12be 0x14d42e8845f0ae6) (w 0x1dfc3be8c090152 0x135a054c7790e52 0x53208ec19709e6 0x23fc0e48689085a)) (q (w 0x1cdc0a6c27308be 0x1c9c1b9821282ab 0x1745a187670ec6 0x1a244af842d0856) (w 0x15cc0e481550cfe 0x47c29a827308be 0x4c04f80a90a16 0x71628787e882ab))) (q (q (w 0x1f9440f847906e5 0x10ac0e081c5050a 0x14d40e48551085a 0x1a244af827311fe) (w 0x55422f85730cfe 0x2a604f80130152 0x174509838b0425 0x257c330867306e6)) (q (w 0x9cc32e867f0d12 0x14d422f85730b0a 0x1ddc39887c70f96 0x27c054868f0f9a) (w 0x70426b405d8026 0x156402e409f832e 0x6c00281928153 0x26140ab81dd036e)))) (q (q (q (w 0x17442b7807108b6 0x187400781708037 0x28dc04f81fd0b32 0x1b6c36486df08f2) (w 0x1a6a007c6e10dc6 0x90c48a40718876 0xf2c159836111d2 0x12a4028809914aa)) (q (w 0x1b3c27a84f702ba 0x257c33d84dd0eae 0x19942b984b907a6 0x1de4394877d0f02) (w 0x12a4028409f8a6a 0x1b7c05a880d02ba 0x68a05ac6e30d92 0x95c2a4821d0952))) (q (q (w 0x1cd4384850d02ba 0x70424782730fca 0x5c639c859a82ab 0xe3c10e85910345) (w 0x12e440682570fea 0x4040aa81710e12 0x257c33f801b047e 0x123c2ab85710ae6)) (q (w 0x15440e086730636 0x14d4139845f0d12 0xe2c40f401b91fe 0x1f9423c865d06e6) (w 0x70405a801b09de 0x257c2a8848f0636 0x23fc339867f0d12 0x9cc29a845f0ae6)))))))) (q (q (q (q (q (q (q (w 0x4c054805d013e 0x1760f984148037 0x1974290836104a6 0x2cc2b9867b0a6a) (w 0x19cc1c581be813f 0x2a606080b704a6 0x2d61d982dd0b4d 0x6320aac5590f95)) (q (w 0x5aa0b8c605021e 0x298a0c9ca21178e 0x65e089802d1572 0x14420d1ca0d038d) (w 0x71617c81c1810e 0x1b3a0e9c2731429 0x20cc36b41dd9066 0x7ce00d81dd0182))) (q (q (w 0x6c0f981d303b9 0x172c0d987fa83a7 0x23fc5f987630367 0x6c0e9875704e6) (w 0xfc404c86ce83a7 0x106c13e8b928133 0x22420b853b0afa 0x5c40c682eb0042)) (q (w 0x117c34485d507f6 0x120c4b041718166 0x5c43b8852703bb 0x74c059809900a2) (w 0x1df439487790036 0x27dc31c40998026 0x5c601985a10a76 0x26600d80990389)))) (q (q (q (w 0xce418880210101 0x7ce05982488103 0x1f2a040c0890101 0x257c1be818d0032) (w 0x1c240a640198ae6 0x5745f884910f8e 0x170c1108643036e 0x132400184df0b5a)) (q (w 0x23fc1be80190112 0x155c2b8857312be 0x47c3cd401984e6 0x3dc5c940198032) (w 0x1f1c016841b022a 0x68c48f84170e62 0xfec2658019060a 0x175405e80b304e6))) (q (q (w 0x15bc22f86890c66 0x7cc02881dd0ba2 0x95c07987e48033 0x63400b87d302aa) (w 0x155c2b885d10ade 0x3ce2b9895f06fa 0x3de248848f0aa1 0x15c40798a4304ad)) (q (w 0x10ec02a40f38aae 0x40c0c688f70fca 0x15cc4af837d07f6 0x15940da816a80ab) (w 0x91c27c8175044e 0x15404380890496 0xac4017855901e6 0x257c47f83fb06fa))))) (q (q (q (q (w 0x118c2c286610ae6 0x9cc22f868901ee 0x11d40eb830a80ab 0x52c3d281c30d62) (w 0x1bcc369843b0ab2 0x154c18d856081e7 0xb641eb85450aa2 0x1a7c1b0830f0772)) (q (w 0xb448f84830eda 0x174450483fb080e 0x70422f868901ee 0x64231805501e6) (w 0x7cc02888ff03ee 0x6c00980b3016e 0x6604c827303a6 0x1a240db80f710c9))) (q (q (w 0x23fc22f85cb0ff6 0x6c04c82730032 0xbea02ac7570033 0x13ec1b0846705ae) (w 0x212c20d810f082a 0x4043b088b1038e 0x2dc05e86ed0e4e 0x28242b786330166)) (q (w 0x117c34480f70ba2 0x15413980ef00a2 0x6cc00d81d30032 0x23fc22f868901ee) (w 0x6600d805504e6 0x18cc1e38c6f149d 0x10842c485871196 0x228404483748037)))) (q (q (q (w 0xe345048a8d0576 0x11456340558ba2 0x1b9204cc861067e 0x1d2404c80b78d1e) (w 0xe344f782eb00aa 0x4c34184850ba2 0x4c43e387310206 0xc8400c801100a2)) (q (w 0x640988103131a 0x1dd413981be8133 0xf741eb880f1142 0x40c0828b2d1032) (w 0x1a24098812b00a2 0x1eb42e88a0908be 0x3ce00885730cf6 0x1f8c13985350049))) (q (q (w 0x1df43df88df153e 0x442e8838d00a2 0x96009801901e6 0xf740a6c3d70379) (w 0x68e29a818d8cca 0x9402a85590f86 0x1a24336805106fa 0x19ec3d6895f08be)) (q (w 0x6404c80110ae6 0x164426e40258026 0x1e9429a84250972 0x1e843958049117e) (w 0x14407980250f32 0x64008845f0cfe 0x128437240258026 0xbc0fe83bf03ce)))))) (q (q (q (q (q (w 0xd5c00e87750f02 0x4bc00880510252 0x3ce30a81070206 0x154433284f50161) (w 0x15643e182730a6a 0x203c07980c10163 0x264098812f00a2 0x155c2dd845f0d12)) (q (w 0x4c2b9867b0f5a 0x9419580190022 0x1efc01589ee81e7 0x2862015c01100a2) (w 0x6ce35786cf1582 0x440948ac108e9 0x22fc4f7841b05d6 0x17441c6801100a2))) (q (q (w 0x6dc0588774836f 0x9419580f30056 0x1a241c6867b0f5a 0x14422f85d10ae6) (w 0x4c409780130022 0x1552012c0990032 0x260a015c3b71636 0xec01a8ad507ba)) (q (w 0x14420286050216 0xf7450f40998022 0x2641ff8b63061e 0xe345048427084a) (w 0x4402882bb0ba2 0x2c401580308163 0x263413987fb0322 0x1a243e387310206)))) (q (q (q (w 0x1e6c2e8838d08be 0xc5404c40f38262 0x163a04cc45905e6 0x11dc2a8837313fe) (w 0xd8429684730a66 0x15c42b9895f0cfe 0x109421384cb0aae 0xe343fd81910056)) (q (w 0x6de22f86890ba2 0x8c50282d50be9 0x10940db840505d6 0x44265802b084e) (w 0x17441c6845f0d12 0x6de3fd81910656 0x6440db8b550155 0x9cc38287fb043a))) (q (q (w 0x1f1c430898d0a16 0x3cc2ab85710262 0x2c520dbc1030d06 0xcfc159861d008a) (w 0x1c47441c3867a 0xf741d681171306 0xa4433e4007875e 0x179a0e9c80d0a96)) (q (w 0x1ec20ebc1d307ba 0x75a015c91d0056 0xac0ebc427084a 0x1f3c13987fb0322) (w 0xe34079832b036e 0x1744336867f0d12 0x4bc008805108be 0x4c341898d004a))))) (q (q (q (q (w 0xc843e381030eee 0x144a015c0190262 0x12f42a482910a96 0x109c21285fd07ba) (w 0x9cc382821d0d32 0x19b433f86890ae2 0x203c22f85570fca 0x1f4c39a87bf0ab2)) (q (w 0x4c00880510efa 0x3ce0158019004a 0xaec30284030779 0x79c27b856c836f) (w 0x77601781fd1692 0x1e040db8b2d003a 0x30405f877906ae 0x1440948105020e))) (q (q (w 0x40c0128029025e 0x117c33680f30056 0x155c2dd85d11412 0x85a00ec0190022) (w 0x26456a82f50112 0x257c2e8838d06fa 0x26600880510ae6 0x30613986510e09)) (q (w 0x1e0439c87db0162 0x155c2b885850f4a 0xac079801d0ab2 0x2620dbc019004a) (w 0x1441a282f5000e 0x12e43fa856f0022 0xedc0a9857312be 0x1dc2003c5d1071a)))) (q (q (q (w 0x15c42c280070182 0x94079801d0aae 0x1e0db80130032 0x1dc41ee82730bf9) (w 0x109c21280b103a6 0x19fc3368051000e 0x1fd400e845f0d12 0x257c07981b70972)) (q (w 0x1e00c80110ae6 0x2662478a9d01ed 0x1a2433681b7000e 0x120a003c0f308be) (w 0x6cc220869f0386 0x9d443240b18d5e 0xd8417580b10e0a 0x117c3448153076e))) (q (q (w 0x155c2b885d1071a 0x1440eb857312be 0x19fc3368131025e 0x264195801108be) (w 0x742ac80070632 0xac08180250052 0x117c344866d01e6 0x1582003c0130032)) (q (w 0xd1456a85b707ae 0x7600880510692 0x2cb4030804503b9 0x41408380bd003a) (w 0x4c409581290206 0x1cbc2ab85bb0cda 0x1b5c22f87750f76 0x15841c781d2803b))))))) (q (q (q (q (q (q (w 0x19b41a483450b6e 0x1d7a022c45f0cfe 0x1840168117109a 0x172c10e80450f32) (w 0x1b5c3e18273003a 0x1cbc3dd85591732 0x17442b780070eea 0xa4098812b0252)) (q (w 0xac00c8103004a 0xc4428e400781e6 0x2b5430283dd07ae 0x760088051008a) (w 0x197429083730151 0x14d4052869b0d1e 0x257c22f86890cfe 0x743a485730cf6))) (q (q (w 0x1cc43e38105020e 0x4ac09883fb0d06 0x14a2012c103025e 0x154c29989510906) (w 0x106c139845f0d12 0x2cc0128383082a 0x414083801d0e92 0xfec34187310f8e)) (q (w 0x40c097812b0262 0xd41ee8a8e803b 0x45c56a8a3b077a 0x139c3d840258576) (w 0x42c30282eb09a2 0x154418d84ed004a 0x14424285350ce6 0x15bc22f86890022)))) (q (q (q (w 0x40c34185d11412 0x13a4104402b8322 0x15bc08b8a3b006a 0x134c1bb40359412) (w 0x17ec30682fd06be 0x1814188802309d2 0xac01a810b0112 0x4402882bb008a)) (q (w 0x257c2e8812b025e 0x1cc408186830ae6 0x9cc3fd81310f8e 0x2ac5aa873e8047) (w 0x19cc2a8841b0d36 0x218422f86890a6a 0x1d2413987fb0322 0x4c43bb801d0046))) (q (q (w 0x40c00c801307f6 0x2ebc055402b800e 0x100201ac861123e 0xd40168117010e) (w 0x40c1cf866b0706 0x8c3a4802b01f6 0x172c3fd821d0322 0x1cc43e3801d04e6)) (q (w 0x4c40818777073e 0x17442b7800707f6 0xab200ec0130032 0x23b420a402387a6) (w 0x4402880b3020a 0x27c27b847e8057 0x2f421d85510056 0x23dc3d087e504e6))))) (q (q (q (q (w 0x144081877d0ab2 0x282422f8689000e 0x4c00c80110ba2 0x2b52015c535003a) (w 0x4402881290046 0xf741eb81be806b 0x1e943b8866504e6 0x41401580350f3a)) (q (w 0x1a241fd813100a2 0x8fc2ac801108be 0x1c00c801d0256 0x20ec3f1402b8a6a) (w 0x154414287fb09da 0x1a243be87e504e6 0x121400e855908be 0xd601585350026))) (q (q (w 0x1e041a4814d0cc9 0x117c344866d0ef2 0x1442b9895f06fa 0x13443f440618022) (w 0x9408584e50c0a 0x11418d84ed0322 0x3dc33985510ff6 0x1441be806104e6)) (q (w 0x117c34483fb0262 0x257c2e88a090ade 0x4ac2ac80110ae6 0x12140038019003a) (w 0xd401585350026 0xf741eb8562804b 0x1cac25c866509ba 0x14d401a80250f4a)))) (q (q (q (w 0x742ac801100a2 0x8c1dc40258032 0x10ec012812c8047 0x6400e812b047e) (w 0x22641854025800e 0x4432586df1432 0xae095823f0876 0xf4c185880d0dc5)) (q (w 0x4a429a82ad1132 0x8fc008845f0cfe 0x1564012802b025a 0x4c00e823f0876) (w 0x1e00380190256 0x4e2dd83c10b69 0x1dd200cc06b0f99 0x8da00ec777011a))) (q (q (w 0x174443e8411038e 0xae1ef80b4804b 0x274201ac4c502fd 0xcb415d864508fa) (w 0xf6c0e382e90b3a 0x1162e8887d068e 0xba030c94d05d1 0x6a4017406b82ea)) (q (w 0x2660d6802e811b 0xba026c1db0099 0x83c01740a583de 0x2ae0fa802e8153) (w 0xba058c17b005d 0x7b401740418082 0x11e023802e816b 0xba05ec177005d)))))) (q (q (q (q (q (w 0x200401740c1841a 0x3ee49f802e81e7 0x1a5a08bc1db0d19 0x2354017412d83b6) (w 0x4c6576802e825f 0xba0a6cafb005d 0x2ce4017415395f2 0x5de462802e82eb)) (q (w 0xba0bdcb89005d 0xcdc01741a990c6 0x6ce291802e835b 0xba0dbc1db1705) (w 0x2e1401741bf978e 0x74e554802e8387 0xba0ebc1db0da9 0x76c619410d821a))) (q (q (w 0x7b60ed868683bb 0xba0f7c90b005d 0x2ba401741f39752 0x8262c0802e83eb) (w 0xba106c4ff005d 0x24a401741d183a2 0x84e4e7802e841f 0xba10ac44b005d)) (q (w 0xfe401742179586 0x89e4db802e8443 0xba11bc61b005d 0x1d1401742438a0a) (w 0x93634e802e8493 0xba0c0c181005d 0x286c01741cf839e 0x95614b802e84a7)))) (q (q (q (w 0xba0bec17d005d 0x76c181425793ba 0x9761d0802e83b7 0xba084c109005d) (w 0x14c01741938326 0x14e0088050805f 0x18ba13ac12900fd 0xe0c52f428f87ba)) (q (w 0x5160a28920852f 0xa6e248848b0a41 0x102a064c0c90211 0x13ac27282eb09da) (w 0xa7e1ed82c48213 0x10ec06689350829 0x85c1f340cd8282 0xf4c208421796f2))) (q (q (w 0xac6003870c8547 0x1f92164c0d702ed 0x9cc1b742cb8976 0x32e0ab80ca85af) (w 0x1fa0abc08f0e41 0x4cc380407f8282 0x106c2db41418d7e 0x1c640871685bb)) (q (w 0xb7c0bd80e685bf 0xb9e08f871685cb 0xb22174c09b06d9 0x26c09242c98136) (w 0xbb64a08058824b 0x1b1a17ac0071491 0x177c16b819318ba 0xbd4003870d0aae))))) (q (q (q (q (w 0xb5e36882d68327 0x1c342ab85df0326 0x64e17a817b000e 0x203421283dd0379) (w 0x1c541b483cf0a6a 0x1c1c02982eb060a 0x1a2433f866d0e32 0xe34003871d08be)) (q (w 0x74c00a41bd8ba2 0x30c352809100fa 0x1c39081bd01e6 0x30e0c980590252) (w 0x1b1a079c0470249 0x30c0dec0071066 0x64c094805901e6 0xacc16b83408187))) (q (q (w 0x11e42ef895f0946 0x1c842ab85730972 0x1c386871f0e3a 0x299c00740f38186) (w 0x19845a780570ea2 0x1fc2b9858512be 0xbd417280f3008e 0x7dc0d6400f8186)) (q (w 0x23fc15b8661176e 0x1c3438f858504e6 0x3c3db80c3000e 0x1aa4440400f85ea) (w 0x11d2023c7210972 0xb4c0c182d505ba 0x19b402386d10682 0x1c84383871908be)))) (q (q (q (w 0x9d415880070e3a 0x30c00781290022 0x1c385400f85ca 0x3c4a082f4808f) (w 0x72c08f82f4801f 0x3e0078057800e 0x1be203fc3290eed 0x3a061c7b907c6)) (q (w 0xbd44a082f502f6 0x3ce2ac82e6801f 0x1c39087090e19 0x60e6408c4082f7) (w 0x24243624193801e 0x26c1d282c1131e 0x64c007845f0baa 0x64e00782f502f6))) (q (q (w 0x10c4aa809b1361 0x5ec2ab8193005a 0x5ea0c9c00f05ea 0x64c17a800f0f6e) (w 0x2bc0ee824a8327 0x904363830b0122 0x44094800705ce 0x260417a800f0326)) (q (w 0x2be17a81930252 0x1640d6c7090ed5 0x1ea0eec00f0eae 0x220203dc02d0086) (w 0x1c8438e81fd0972 0x492120c45f0cda 0x2df40a041258252 0x50609481250086))))))))) (q (q (q (q (q (q (q (q (w 0x3c00381250481 0x49605781dd0326 0x1abc0998b7d0ddd 0x504092804300f6) (w 0x9042ab85bb0252 0x1c05781dd0326 0x15e02b80af801e 0x108c05d80e50765)) (q (w 0x21f42c182710ea6 0x39c02b40e58ba2 0x2bc08f86f4824b 0x7e40334133824a) (w 0x9cc54d81ff0ce6 0x1cc4265850b00cf 0x1a242ea800f0f6e 0x4cc057811f08be))) (q (q (w 0x2bc2ac8057024a 0x9cc27984ae83bb 0xcfc17584d90ee6 0x1f343e587c70336) (w 0x15642c286610aae 0x774099811f015e 0xbc2099c00f024a 0xb402185591646)) (q (w 0x15c057811f0266 0x49600781dd024a 0x1564099c09b1089 0x2bc092805900ae) (w 0x2be139887280af 0x25344398a0d0e29 0x216c38b85e104e6 0x49600380570e1a)))) (q (q (q (w 0x3c38687091769 0x6ba092c125000e 0x7f42ab88110b76 0x1c64383849b0e42) (w 0x2c420d7c71f0336 0xb34415821b05d6 0x3a406241dd8336 0x15ac2bd857f0106)) (q (w 0x21fc5eb81f913ee 0x14413988ff149e 0x21f42dd866103ba 0x155c2c280251412) (w 0x1c7c38c87070ba2 0x1784007870d024a 0x6bc0e5800700ae 0x1c3402b800f024a))) (q (q (w 0x6640014083800e 0x22c016857903ca 0x1aac159800d0682 0x1784137871505b6) (w 0x1c1c386839f0e2e 0x7f402b885b00a6 0x155c2dd85d11412 0xe0038083001e)) (q (w 0x154433984250b21 0xc9438a853504e6 0x117c33f86890006 0x20c02987070e1a) (w 0xe003805710b6 0x14d413984570e59 0x9bc2f0871516ae 0x14c386839f0e2e))))) (q (q (q (q (w 0x1c02b885b0106 0x1c00187210ab2 0x9cc2a18a888007 0x1c3439081fd1102) (w 0xc38f845f0cda 0x86a045c007001e 0x1c5424386ab0566 0x2824029870d01a2)) (q (w 0x1c7c2ab85bb0ba2 0x20c385800f0006 0x1c02b87170bc2 0x3460488296818b) (w 0x2d5c55384f310c9 0x87405980c501a2 0x1c5c139864317ae 0x66c38c866b073e))) (q (q (w 0x3c001871f0e1a 0x1564003870b0106 0x20e07380038116 0x266c4a884ad18fd) (w 0x3c0eb809b01ae 0x271a045c00300ae 0xc02b80a113fa 0x34609e8980818b)) (q (w 0x9dc64e86d70dee 0xc062807f00a2 0x20c02b85e10116 0x49606886d881d3) (w 0x1fc02880e90186 0x20c0458003018a 0x1fc2f1805680ff 0x326a03fc55b0106)))) (q (q (q (w 0x1abc13b86a70cea 0xb402189b103f6 0x16ec04d80d71602 0x1fc00785e10aae) (w 0x22e041800300ae 0x17843bf8c35015d 0x2be02b807f0116 0x14416286750dad)) (q (w 0x303447e801d03ba 0x16142dd867f0cc2 0x2bc2ab802508be 0x126c007832b0bc2) (w 0x76045800300ae 0x2c0417180430d6d 0x49437c402581ae 0x177c01287b90586))) (q (q (w 0x1ddc3e685570336 0xc03f800f003a 0x1edc001401d8106 0x155a00ec01d0106) (w 0x204453d40258292 0x1b94421863880ff 0x1b5c1f186c48107 0x742ac81928117)) (q (w 0x1644828002803b 0x2f8433940af803a 0x2e1c37540c5969e 0x58c02980c50116) (w 0x4cc0948b7d015e 0x15c00e80590006 0x7f4277893080af 0x2f5a045c77f0f02)))))) (q (q (q (q (q (w 0x22c0a0807b132a 0x19b434485bb169e 0x15c007845f0aae 0x74094805916fa) (w 0x16409985590006 0x1d5a001c003003a 0x5b43d7400f835a 0x2d7c48c8c4a803b)) (q (w 0x30bc436853f0082 0x15e16f80030696 0x23a03dc0950425 0x1b6202bc2df00ae) (w 0x1d841a786b700f6 0xc16f87cf0f36 0x138a02bc18300ae 0x181404682eb0a12))) (q (q (w 0x5b40fb81df014a 0x1445868a6911fe 0x1c4424280570c7e 0x2084003870d0e3a) (w 0x1ee00182f50bd2 0x1ec38f8bc101f1 0x1c390871d0e22 0xc17a85e91042)) (q (w 0x2c15d837480f7 0x18ec0288b0d05a2 0x1c1c03d871503d6 0x20842c288cb0e32) (w 0xbd42e88a090bd2 0x1c001871d0e22 0x1ec5d8863a8117 0x1744504808b010e)))) (q (q (q (w 0x1ee17a80070006 0x1d42045c0030c7d 0x15c0a28b4f058e 0x23603d8057019a) (w 0x15c046809b0351 0xbd2046c07b05ea 0x2be001807b0e8e 0xdd2062c0030cf1)) (q (w 0x228454688e90016 0x81435886b50576 0x17441c68a0911fe 0x17a441084b90fea) (w 0x1b7a066c1a90006 0x8143a888e30cea 0x6a406280cd0d7a 0x1b4c15d86de819b))) (q (q (w 0x334043809508e2 0x19ec05780510f5a 0x2342e885731412 0x1ec17a800300ae) (w 0x234047807a811b 0x9c405d838480f7 0x6f2046c6b50d4e 0x39a023c04700f6)) (q (w 0x39c02340af8f6e 0x2ec03d87b68177 0x3e0078047808e 0x260203dc17b008d) (w 0x15c007807b028e 0x3143848046801f 0x1ec47f878080f7 0x3e023800f12aa))))) (q (q (q (q (w 0x1c2c39084890e19 0x254a023c00f000e 0x151c5a7845f0baa 0x15c02380e7001e) (w 0x2c32007c00702ae 0x442f488210cde 0x3c02c80070006 0x1652023c00f05da)) (q (w 0x24c4218813b09ee 0x7f413985b70bfe 0xd243368689008e 0x1c1c386800f08be) (w 0xc00387110e32 0x251416f8463009e 0x21dc00380030e22 0x1c0ab800f00b2))) (q (q (w 0x11e2ce89f6801f 0x13e47f8273104a 0x1c38580f3001d 0x1ee4a0870a80af) (w 0xd1c02740bb800e 0x2ec027c45f0d12 0x1c4438c87070e1a 0x15c2ac87170006)) (q (w 0x1c3205dc00f000e 0x66c0038719004a 0x1c3405d80ff1282 0x96003870b00ae) (w 0x15a05dc559001d 0x252a03dc00700f6 0x1ec4243819b003a 0x27a00ec0110006)))) (q (q (q (w 0x6d44ff81b708ee 0x1544480859b09da 0x132c29a86730146 0x1c342858291003a) (w 0x117c34487190e0e 0x1c38b85570ae2 0xc7200ec28d001e 0x217c1038037007a)) (q (w 0x7407f819b0522 0x16ec24d87070e1a 0xc00387110aae 0x1ec012800f0ab2) (w 0x26c121400780ae 0x205a00ec00701ae 0x2d3c00e8025823e 0x7600380e70192))) (q (q (w 0x154201bc0030e9d 0x10cc29a82010b36 0x1be435b829301c6 0x1a2422887770e62) (w 0xc22f85d50c66 0x1445a7800f0a16 0xdc04a808b0a0e 0x3445a78024807b)) (q (w 0xf601b803d004b 0xf401b811f0db1 0x311c36c403d8996 0x7401e40578006) (w 0x47c01b403d800e 0xd442c584a280f7 0xaec412811d1426 0x1f2c34787cd04e6))))))) (q (q (q (q (q (q (w 0x1ec3bb87310f36 0x1a2401b808b00a2 0x17a4331882108be 0x9402b407b8006) (w 0x7401b803d00f6 0x13c3ad401d800e 0x1d5c39387630ec2 0x1cc403340258006)) (q (w 0x1754007850b0eee 0x132c08f845f0d12 0x13f201ec01d004a 0x147c1b989f70716) (w 0x14d447f82730aa6 0x1f340cd84db05de 0x1cc43cd87cb0d1e 0x1a2433f87770f8e))) (q (q (w 0x17a4331882108be 0x13e00185730cf6 0x1bca02bc0031245 0x13a033c6b10472) (w 0x74012803d023e 0x88405880e6803b 0x9600780070082 0x9401b82e9000d)) (q (w 0x50c6344025803a 0x208c43f86d8807b 0xf4572823f013a 0x7600382f5003a) (w 0x321c5cd83611661 0x141c2288b2900a2 0x18cc0818003012a 0x311c2b9867b08be)))) (q (q (q (w 0x7400380370006 0x1ddc31286b6806f 0x9400e80370083 0x50c1e983aa803b) (w 0x8ac3678a390142 0x1b2436d80e4806f 0x8fa027c6d70d8a 0xbd4572803714de)) (q (w 0x205a01bc007003a 0xdc3bb86f904e2 0x1c17a801d15ca 0x1ee00181da806f) (w 0x22e00382f5004a 0x13c04a834d0119 0x22c001805700ce 0xbd400e8025000e))) (q (q (w 0x9401b8041006e 0x162001c00f0ab2 0x76094800716fa 0x156400e8217000d) (w 0x1a007c003001e 0xc02c800f00f6 0x30c45f8460801f 0x2de4029803d11fa)) (q (w 0x1c1f38b810166 0xc0f080590252 0x1062001c0bb001e 0xc057400f93fa) (w 0x1e1278003800e 0x7600183050fbd 0xc1828301090a 0xde1138002804b))))) (q (q (q (q (w 0xc13580770611 0x1060ca8766807b 0xa027c2290005 0x6ac001405784fe) (w 0x1ee04c800280cf 0xa045c2350005 0x34c001408d81b6 0x27606c80028133)) (q (w 0xa04fc2630005 0x33c00140a181aa 0x2be13280028147 0xa058c2690005) (w 0x9ac00140bb84ce 0x31600381a48187 0x682064c007043d 0x1c06340cd800e))) (q (q (w 0x33e0d38002818f 0xa068c22f0005 0xa0400140d384be 0x35e130800281ab) (w 0x222a06cc8b90005 0x23ec00140db800e 0x3964df800281c7 0xa074c1170005)) (q (w 0x24ec00140f9825a 0x40e298800281ff 0xa08bc5a30005 0x1c4c5411d9542) (w 0x4b61e18002824b 0xa099c7e70005 0x1fac001413d82a6 0x50e1c980028283)))) (q (q (q (w 0xa0a2c8d70005 0x2524001414991e2 0x55e1f7800282a7 0xa0b1c3270005) (w 0x12cc001417b924e 0x64e0e180028307 0xa0ccc1d90005 0x31c4001419b9856)) (q (w 0x6965dd80028343 0xa086c10d0005 0x324400141a798f2 0x6ae4b180028353) (w 0xa0d6caf50005 0x2eb400141af83da 0x6de4bc8002836b 0xa0dec8f90005))) (q (q (w 0x7d400141c383e6 0x766104800283af 0xa0eec20d0005 0x1c03241df8892) (w 0x78658e800280cb 0xa0f5c60b0005 0x83c00141b18362 0x7ce497800283db)) (q (w 0xa0fac5750005 0x146400141ff9326 0x1e00385ee8403 0xa102c2370005) (w 0x1534001420793a6 0x83651580028413 0xa0c0c1810005 0xa0c001420f84a6)))))) (q (q (q (q (q (w 0x85e12a80028427 0xa0bec17d0005 0x24cc001421b84b6 0x88612b8002843f) (w 0xa0c2c1850005 0x8c4001422787b2 0xe05680028453 0x1daa056c0fb02d5)) (q (w 0x255c37640fb8c56 0x8be24183a68457 0x30a118c099047d 0x131412e4235811a) (w 0xdfc0f589a106b6 0x9741bc8034846f 0x71c20d80ff158a 0x15c0b5823700a2))) (q (q (w 0x117c319807b0302 0xdfc5a686cc806b 0x8dc1158050846f 0x18cc01a81ad0476) (w 0xd62ad80bb08be 0x8ae02883db1681 0x8aa11bcb4314b5 0xd842e88a0906fe)) (q (w 0x1ec3b080350612 0xf6c2084035811a 0x14403b80ff0836 0x3fc4d081f10ec2) (w 0x27c037807702a6 0x18a01ac03501a6 0x61c14480f501e2 0x8540b580ff014a)))) (q (q (q (w 0x75c106804b00ee 0x60411a808d030a 0x18e01280350ab6 0x5ac4d081ef04b9) (w 0x8340618077042a 0x156c046809f8302 0x73a01ac063006a 0x16401a406380e6)) (q (w 0x21c4258064806b 0x14407181bd1046 0x6fa032c0350342 0xe7c43081df0da2) (w 0x19601a81a500ca 0x34e10b89fd0611 0x2ba01ac03500ca 0x23401a406584da))) (q (q (w 0x3c6142876a806b 0x3d6089802d0441 0x1d9c3af8aa30eb5 0x44c016813081ff) (w 0x6c07a41539072 0x6fe6168a2e8037 0x454059802d0309 0xcec0c241cf8222)) (q (w 0xedc1b080b3079a 0x73c04382eb079e 0x1a240288839110e 0x153c1e983db0d2a) (w 0x1d7c29a84210532 0x121427284eb09da 0x1b400d41cf80f6 0x6e03d81030166))))) (q (q (q (q (w 0x1440e381530c79 0x2cc3af84210036 0x1ec01a81cf0206 0x218200dc7610e16) (w 0x1ec2ad801b0d82 0x54e242813c8037 0x1d7c4a68545033d 0x132c2858763039f)) (q (w 0x7be3b080350ab6 0x7bc1cf80a3006d 0x6e01a801b02a6 0xf7c0e4886b0a35) (w 0x2534210835307c2 0x1c9c3b1875f0d5a 0x6c2ad818100c6 0x18c4308761006a))) (q (q (w 0x60600d855b0302 0x113c0dc85b10199 0x14d407f8165053a 0x1d7c3b187690eb6) (w 0x117c31985571072 0xd438585e90cc6 0xc8a066c01b0302 0xd1c4a689af07b6)) (q (w 0x1d7c3ad82f30686 0xd406687630ed2 0x1643b0801b0302 0x4241b487aa8037) (w 0x2bc13688fd1446 0x6c08680d10146 0xd43dc848500f6 0x6da066c01b023e)))) (q (q (q (w 0x1ec06682330ce2 0x13c456f40cd8036 0x3242e182a5084e 0x1974290837306ce) (w 0x208422f867f0a6a 0x1f2c2b9867b0bd2 0x1a3c3e687b90f8e 0x6c01a80cd023e)) (q (w 0x3fe1ed82ae806b 0x3342418035040d 0x1b440c9401b8036 0x336073801a806b) (w 0x6c04e82c901a5 0x208c16d409d819a 0x4940bb8087012a 0x6c408f87b90f56))) (q (q (w 0x1972069c20f0656 0xda454684a30a82 0x17a410384791042 0xaec3dc84830f9a) (w 0x432084c7ab0f96 0x47c3cd8109024a 0x6c107809d01a6 0xe0c184401b819a)) (q (w 0x33613681a4813b 0x15643b480410231 0x34e012801b0322 0x46413686d10c55) (w 0x34c04f81170262 0x19ec11b4025804a 0x1ec184857306c2 0x1dc21f409f804a)))))))) (q (q (q (q (q (q (w 0x45c06181dd0512 0x6c04f803d041a 0x8ba012c025090a 0x14aa012c025006e) (w 0x1564102409f93e6 0x65438f40d3890a 0x3c43b441098e3a 0x1efc0ca87c0821b)) (q (w 0x5de01688ba824b 0x6441ca80410ed1 0x6c2ac801b01a6 0x49609287c28083) (w 0x1da4078826d0161 0x6c069804101e3 0x241a0c0c01b0ab2 0x1b4407d41438286))) (q (q (w 0x9b40ff8c770327 0x1ec24181810266 0x9f41494195804a 0x1d7a0dbc1010dda) (w 0xc340c883950286 0x6c012819500f6 0x1d7c05c83d4804b 0x50e2e8856f0226)) (q (w 0x9600d85590049 0x1da437689bb0eb5 0x40a0cac75f0202 0x1c82012c181004a) (w 0x23401241098212 0x6e6069801a8303 0xdcc37284250431 0x23ac25c83630cce)))) (q (q (q (w 0x1c7c29a87210e2a 0x208408987190e3a 0x17a433f86890ade 0xb4195845f0ba2) (w 0x6c0dc85590262 0x60402080250166 0xe340ca801a8083 0x60402081530ba2)) (q (w 0x61c05240418e16 0x2cc07a41318316 0x3d638589b5004a 0x120c0ff80b3032d) (w 0x60438585d10ade 0x9607a80250082 0x6da020c06d0a6d 0x54e0fb85570bbe))) (q (q (w 0x61e2e8838d0329 0x1c2a04fc09f015d 0x3d40c08187830e 0xda012c01b004a) (w 0x28c01440378372 0x9602c802481eb 0x60638e820b0e21 0x6fc45086590fc5)) (q (w 0x1d0c00d418b824a 0x34c0d84025804a 0x34e012801b0656 0x173a0cbc08d006d) (w 0x1442f48821038a 0x121405180290082 0x940cb813d08ee 0x156401b80b301a6))))) (q (q (q (q (w 0x27f402e40378036 0xcac0d881a504da 0x74c0b54041804a 0x34e0d2805701aa) (w 0x5dc63b4197804a 0x6444bf81250212 0x8fc06880c3035a 0xcac0d88041006e)) (q (w 0x30a020c197004a 0x34c06e410981a2 0x1564012804103ea 0x27f401240418036) (w 0x34e02080370612 0x137a0bbc1a10049 0x8fc0ae88bb0076 0x1d44035820303be))) (q (q (w 0x15bc0f08165048a 0x17a433188310ba2 0x9b40c88125037e 0xd2402a85388077) (w 0xda40828089080a 0xe3450480530316 0x17a433188310ba2 0x19ec3d68125037e)) (q (w 0x6440f0803b0ae6 0x81c2b9867b0f5a 0x60401280bb0906 0x34c0bb8483040e) (w 0x34401b80250082 0x15640128109004a 0x1417c403b8036 0x162e8856f0226)))) (q (q (q (w 0x1572020c08d0075 0x28c035c23f04fa 0xec0c88041024a 0xdc241839d006e) (w 0x34e00d85590076 0xb43688113176d 0x15bc3a881f711b2 0xec05980650ba2)) (q (w 0x28c06e406581a6 0x9401d806503ea 0x3765cd818080cb 0x2cc06e884d05f1) (w 0xdc02080650076 0x28c01d4041804a 0x1040fa812b047e 0x27a01dc02501a2))) (q (q (w 0x9401d82330f8a 0x156406980370906 0x2d408e401b8036 0x6c012809b024e) (w 0x28401280d10186 0xf94479401b8036 0x9b40ec810c804b 0xa1438f40378176)) (q (w 0x60c1c184a48077 0x64c2ef80248083 0x960c983330aae 0x19605d820904da) (w 0x27e47980c117c9 0x1b4434884ef09ad 0x2f42f48663013e 0xe54032802902fa)))))) (q (w 0xdc10484770ab6 0x1960c881d90036 0x2740ca4085810a 0x2140ec85d1071a) (w 0x30c03280370e16 0x6f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,846764701413220492),(2,17594266632199),(3,28039828291590),(4,2332729674414459505956166010355734),(7,120410080731290),(8,1761313),(9,130869909538296972857040910),(10,6198826668829495689360),(11,10551893420373096783894),(12,128657893703713),(13,1884206),(14,129207314800754),(17,846818997028947997464743002134),(18,594281042698819431433006071840),(20,86871888511009),(21,63145469495199932299237655110908321824),(23,596757828733772537927501488174),(24,70730425570698803507068954),(26,113811064496174),(27,8855256908379905540142),(29,8633787858466697084958),(30,1053962723153756314),(32,120409208275058),(34,2312459644211422063796644600954912),(35,30226724577590380073443362),(36,1085480765128712223),(38,113259362508847),(39,1482931),(40,1753174),(41,704545),(42,284757342565251230070105980959),(43,12685058205),(44,1490977),(45,134152365236338),(46,986403777450762300),(47,34155843964615892427595790),(48,282280555681621783307287576608),(49,72846414640353093813936174),(51,15772000427),(53,10469924955),(56,1058469622188728477),(57,132503030603822),(60,539807449250148082442568892531),(61,15771983918),(63,1013409975743406112),(64,454634856302950227096738079994153219055630),(65,2332739578539568758235396445585440),(69,1466482),(70,1794203),(71,16107430000),(75,8080110801279542091798),(76,14698127515),(78,1053962723153625202),(80,1302683),(81,1286299),(82,96768433111086),(84,132503030800430),(85,93469629595694),(86,810742502336348206),(87,12617924778),(88,12617859226),(90,94019452526638),(91,70730646958599258006839383),(93,12617924762),(94,127004935774254),(96,97318121644078),(97,11946770586),(98,1342130966025822218),(99,1270064574820999178),(100,2506803),(101,166042362306595),(102,12282183741),(103,11611234350),(104,1499315),(106,12684992669),(107,12684976283),(108,10738720921),(109,10537361498),(112,8523219964218478682138),(113,1499289),(114,16443154602),(115,1491103),(116,15705202735),(117,34155844108738227463258143),(118,203417369460786),(119,120410953138290),(120,8855491097760357367923),(121,1085493966315700254),(122,86871821402145),(123,25502195772),(124,1035928530884378671),(125,1080963975791214624),(126,14564114547),(127,284756435760206054652947726367),(128,15100985501),(129,11409768562),(132,12282314906),(134,1080992565644124220),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,1540266),(140,16107921520),(141,58830448975883),(143,15436537953),(150,10671562894),(151,1085494517078237230),(152,93469830881326),(153,12617728114),(154,16375799922),(155,247615512727464894893350150150),(156,264946977058585738679398121486),(158,1058470171877425198),(159,8523382164185217736858),(160,16376103026),(161,8302016717945770860558),(162,12282282098),(164,128655142756466),(166,1040428282355720238),(167,86744707706436180309803042),(169,123707273388064),(170,132506587021408),(171,127005875339414),(174,222108060057634),(177,1482909),(178,10551947481160811274251),(179,8117414155484147163281),(180,932353976664580118),(181,12081004712),(184,30224879637448639662645254),(185,161635054706694),(186,1085496717980573742),(189,129207314604146),(190,8375578500523533156398),(191,14228750536),(194,129202952192046),(195,8634089656272821862558),(196,132503030833198),(198,940945655312447143297476648994),(199,8892371075658583056529),(204,1085496714423672977),(205,851272699154243614),(206,481940138864500742),(207,35062981316933299599007776),(208,1761463),(209,940945655275553655150057545762),(210,12617965722),(211,10671562897),(212,86871821262881),(213,12617752690),(214,98967993155738),(215,128654807089199),(216,12281856078),(217,1085494518957285422),(218,120960977551517),(221,119311441690777),(222,1499286),(224,12281856023),(225,15772123182),(226,824221406119321626),(227,1585320401323089952),(228,53332488454176),(229,132501755133982),(230,1842027226464641058),(231,65893172288301559391723552),(232,1085494515199189038),(234,130307833036989),(235,129205233991726),(236,129204562903086),(237,927842139223859247),(239,12684951709),(241,1360149213027319846),(245,14765744343),(246,129204428587054),(249,103364764582030),(250,1294366),(256,1022417732069671027),(260,1851506),(262,12148097178),(264,747804643539458836346993467398),(265,1080993118688264238),(269,100616723734642),(271,14698602698),(273,202317723639856),(274,1080987066475348001),(275,15772000413),(276,12617965682),(278,12148170866),(280,14698111004),(281,12282388594),(287,1277980),(292,1085496714423746606),(294,8855477611150462533678),(296,1035946125620879474),(300,7626636656210419982244668896944216),(311,1058472920723611805),(316,124259512541298),(323,517972787932479526),(327,247614909666674293456846798854),(330,86446867058562757462065183),(333,203417369485362),(334,15054128486197920129056),(335,284757040333823350210137014304),(337,119303521927200),(340,1040455773166624969),(342,1013430327178428573),(357,8855491124144945102947),(365,517963990832963606),(368,15975704552955713871886),(371,1035951071879741470),(372,127005875232814),(379,12765628834200420605963),(381,1540279456911474758),(387,129208120205426),(388,1053962723422486682),(391,47834259308566),(393,8523409193480704614602),(409,1040456322385240206),(410,6714970653592272502815),(429,121510733349021),(437,1522266157846528083),(448,14430134386),(454,3514715),(456,247614305093061503704348508170),(459,8523382168583801094294),(460,121510599155912),(461,65289410557456870878118033),(462,15167873138),(463,123155906789409),(465,1008923976489730080),(466,131956495769712),(472,1040453024588947570),(474,206715904393304),(477,70730204047590304023961631),(479,68006320514335243818508319),(480,166029410197518),(487,1558296054712647754),(499,15033630753),(502,3984933619668491927584),(510,123709890977992),(514,1558295504352788506),(515,17594266599438),(516,3221487645),(520,53332488683552),(540,12322780866295170981919),(543,123709756686493),(553,12281339943),(558,100949106358957323512569887),(559,413),(565,127008761258150),(566,1085487363003785247),(577,15705358563),(578,15436898419),(579,15705333875),(586,1058466323519627468),(588,1053962723757842546),(595,16443449533),(596,1824012830639841356),(611,30224916589484681816432654),(614,126034796857422979273547858),(623,222653386407942),(648,12282151026),(650,132504976359502),(661,134155586650226),(662,134154512908402),(668,19109721492803252088469610600157429766),(683,432),(691,14942272545964605792262),(693,224856839127074),(694,3800479664988381044746),(695,3514655),(697,420),(703,3318043),(706,416),(707,3383583),(712,113643307197366930154094626),(715,3350817),(717,4132561623149539852322),(718,1824012831176761416),(720,1823983689890258959),(722,3186983),(725,3186987),(730,1072086298937728802744458010638),(733,3547439),(735,1080990919330308294),(736,3186995),(744,428),(749,10469253151),(750,794823699591872109683300106262),(751,3547457),(756,424),(757,1837530777085706319),(761,3689785715037888290850),(767,940945655201636057420910690338),(768,3514703),(769,50033282244637),(770,463918595677175822),(771,1040449725315334258),(777,3318099),(779,355810211233259546),(794,127008023109787),(804,53332219920413),(809,1499302),(812,4243233072146943696927),(821,123155906756641),(825,7718273084),(827,3383667),(829,3449203),(833,1035951070201561121),(839,8634112177563386011744),(849,129207783759947),(850,86871620321313),(872,113809185431598),(882,63228496011351),(895,93468958605373),(913,12765556771658379026443),(932,1008919576832491553),(936,4026925088),(942,1053965465220816927),(980,7261682063566961941832633420562511),(982,1666451723256750181),(987,12282224754),(1014,124256894992498),(1015,981871590655082529),(1030,1693417239149863000),(1032,62126433886240),(1034,63779258589276),(1042,208914927550524),(1052,3547423),(1054,4280081524296276901920),(1056,355810211233259542),(1057,213862125977699),(1067,131949248012400),(1068,127005875388585),(1072,123155906691105),(1081,4243188036700492759072),(1085,1747451634289860642),(1086,3514721),(1087,53332219789341),(1089,517963988148158493),(1095,4280081524298156048416),(1098,3481903),(1100,1035948325181448397),(1106,1080977170870575134),(1112,123159665098841),(1113,3416445),(1119,517964540790104090),(1127,1058472920119394418),(1143,1080977165501472815),(1150,123159933321309),(1156,1441214006319906845),(1162,203417369329714),(1176,14021182882811786788912),(1184,15503646766),(1189,1040455773099507878),(1190,53332421574688),(1192,1058466323049865370),(1195,1585320400987095069),(1196,1085494518957596873),(1199,3449191),(1205,113257550340174),(1220,65894353303266140340469810),(1222,1008926173902356513),(1235,12282405014),(1237,1053962173465329862),(1242,287),(1254,32342123373969347006685210),(1256,58830449360938),(1258,63779392602162),(1259,118210788810902),(1261,481935193209544730),(1265,1085494518957400233),(1272,584378731273543600310540943520),(1273,16443408573),(1275,1819509228327788578),(1278,1728695),(1284,3514711),(1314,2028466291749552967052931537059846),(1319,1585320401255989280),(1326,118761685926041),(1345,120960977617053),(1356,14765744330),(1362,16174727264),(1370,129206509478086),(1374,1044962122311327951),(1375,932333094467485841),(1381,127008090284239),(1391,7718404188),(1399,124807925784691),(1415,113260167282749),(1420,1040455773166624934),(1423,7969754632302258978961),(1425,1008885487811043375),(1441,1053968768856645731),(1444,1657386792527913007),(1445,8855364983772758269967),(1451,981871586695684126),(1458,927841589400035343),(1464,13208386729564038815782),(1465,8855473096552094556231),(1469,103916131229846),(1488,124806650757288),(1512,927840490828922958),(1516,1008905284121591904),(1518,1558295504352813130),(1536,132501755527201),(1547,123704722202671),(1573,927827291655610446),(1574,129207314800791),(1582,12282405017),(1600,1966177),(1607,1035914782559707169),(1614,53332421566496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c2a032c3fd0829 0xb403280858286 0x1ec243824d08d6 0x5ac05e855b00ee) (w 0x6c01b80cf009e 0x27e05386a480cb 0xdc045805900c9 0x156c02e808480cb)) (q (w 0x75c1368185005a 0x3c202ec03700ee 0x7d202ec05d00ca 0x8340b580d50bb6) (w 0x21602e80650162 0x304034806f013d 0x4a4042814d0262 0x19401b801b00ba))) (q (q (w 0x7aa01bc0650206 0x2b2c154821f0732 0x1d84217887280bb 0x58c032c6ed1162) (w 0x121c034c1b302d6 0x156413680cf00f6 0x2c6405a8340810b 0x33c034409f859a)) (q (w 0x1ec243809f04da 0xdc00d80bb0ab2 0x6c0d9816b009e 0x1ec24380cf006e) (w 0xc241bf808480d3 0x1ec03480370036 0x156447e867280d3 0x29e1dd875a810b)))) (q (q (q (w 0x9b403480570109 0x121c0d9816b0176 0x33c00d803700f6 0x1bb405c89da80d3) (w 0x1c2c3b4875b0ebe 0x6cc027816a816b 0x33c00d8037090e 0x11b2027c07b00d2)) (q (w 0x58c0b540698cb2 0x13c2ac839f0366 0x6c03d80cf090e 0xe7c032404f806e) (w 0x5d42ac84ad07a2 0x9b40b582270492 0x75c106807700de 0x6c01b81d103b2))) (q (q (w 0x15640324077809e 0x5ac02e80d500cb 0xf4058820d04da 0x21202ec48703a2) (w 0x834136816b01aa 0x17602e81d10162 0x1c9c02880ff0ec1 0x17401b40858ec6)) (q (w 0x17603b804f0036 0xbc024803d00d1 0x641cf886103ea 0x17409480530ab2) (w 0xf601b804f00ee 0xe0456584a70a59 0x4d400a86cc809f 0x5f411e823b02a2))))) (q (q (q (q (w 0x5610480cf02d6 0x1d7c3b0842107d9 0x130c054851709da 0x1ec0318559002a) (w 0x13c028826d019e 0xf4099808b0082 0x27400ac0370036 0x14b2020c03d00f6)) (q (w 0x145a027c23d0702 0x27cc155805d83aa 0x130c05483810a5a 0xdc00d804f02d6) (w 0x1ec01e80bb019e 0xb3c153805c809f 0x5ac26180a9025e 0x10402780b500ae))) (q (q (w 0x1ec01b801b0176 0x274200ac015019e 0x27423b846d05e6 0x7d401787ed0092) (w 0xa400c886100ae 0x22c05d80150252 0xf42ac819100f6 0x5601e8103006e)) (q (w 0x43200cc429117d 0xbe051823f04fa 0x5201bc01500f6 0x643f7403d811a) (w 0x2cc04680a3047e 0x2143af401980a6 0x6c04f85590e16 0xf401b807b090e)))) (q (q (q (w 0xf2c15180308083 0x1b4051807511fa 0x1ec00a80b30ab2 0xc6020803d006e) (w 0xc402880a70e15 0xc603d803d0082 0xc42ac80a3073d 0x92018c015006e)) (q (w 0x6ac1ce823f04fa 0x6c018801501ae 0x1d8413e888e804b 0xde299875f1162) (w 0x23431a8141047e 0x35c01285590356 0x9600d8031002a 0xc400a80d70355))) (q (q (w 0xf4012807b016a 0x940d58028804b 0x9600a80d70062 0x275a018c6350035) (w 0xb40a1404180da 0x13c0a981ec809f 0x13e01e870b0ab6 0xbe027802f0029)) (q (w 0x70c027c26d00c9 0x54018805d8146 0x1cc0254031805e 0x10457780ab014a) (w 0xc401e805d027a 0xc600a8025005e 0x28c017804f022d 0x5400d80250c6a)))))) (q (q (q (q (q (w 0x5405180b4805f 0xbe01e802f0062 0x6601780190029 0x8b407283330a55) (w 0xd436880ab015a 0x45c13680fa805f 0x6c0128019005e 0xbc0c3855a805f)) (q (w 0x23400d80190426 0x6400a80f5002a 0x14b41e88036805f 0x1b403a823f095a) (w 0x294051839d0116 0x6c0178559011a 0xc600a80250032 0x5ac11680e500b5))) (q (q (w 0xbc0e880310312 0x5401280190036 0x250400a801901ea 0xba407380158036) (w 0x30a00ac01b002a 0x1d6a00cc21d0322 0x843af843912a2 0x5bc2b684a10ace)) (q (w 0x31200dc7630e4e 0xd8400d81e9003e 0x170406489d50a42 0x7e44fb887b0b56) (w 0x1c9c26581130026 0x18042b785570ec6 0x19ec2f488950ba2 0xe40b8401b8ae6)))) (q (q (q (w 0x1c2c29a801b0043 0x5439387630ece 0x5bc00682868037 0x101c089811b000e) (w 0x19ec29085d10ade 0xcc00340258ae6 0x1da429080250072 0x1d9c3858b430a6a)) (q (w 0x6c2b9867b0e4e 0x323c0aa401b802a 0x6e02c801a805f 0xc62f4889503c9) (w 0x22cc210802b149d 0xae2c386330b12 0x44c3b1872702e1 0x155c41c870b000a))) (q (q (w 0x1600a801b0166 0x543b1872700bd 0x6740f4401b8ed6 0xa740e683348067) (w 0x21f438587630e4e 0x6c552875b0ba2 0x6e385801516ca 0xd608089090dd9)) (q (w 0x20441aa85f3038d 0x1c9c3b085d110fa 0x2b2c028876b0ec6 0x155c2ef803501fa) (w 0x1400d80150ed6 0x22c412c81c6806b 0x156429a80510ec2 0x142c22f86330cfe))))) (q (q (q (q (w 0x3f400d8acb006a 0x692002c0050936 0x9b4379801b8146 0xde04c81a4806b) (w 0xfc2ab82e11081 0x9b401b8b0e8073 0x540fe88110072 0xe201bc0050232)) (q (w 0x684002403d83fa 0x22409b87c28083 0xe442080e101d6 0x12e2ab85bb0196) (w 0x12c47780830f31 0x16ec33d80cb0f5a 0x10402885570ae6 0x126c2658015006e))) (q (q (w 0x38c3634037800a 0xde0028037009f 0x3aa02dc1cd0539 0x117c33681fd0446) (w 0x1545b9808080bb 0x1743ed87b50fca 0x180401f88410c2e 0x12a40ae405d8ba2)) (q (w 0x2d2440684f509ee 0x1e743d2879712d6 0x19fc065805d0f42 0x155c22f85bb0cda) (w 0xdc26580150082 0x27c202fc8a500bb 0x52c27683d3055a 0x14d43638b49101a)))) (q (q (q (w 0x117c373866d0cfe 0x7f402f87170812 0x121402e871d0e42 0x1b4a01bc015006e) (w 0x205202ec03d01c6 0x1e8c40883550be6 0x1e74395879b12d6 0xdc00a8005007a)) (q (w 0x131c43e805a807b 0x2d2c3d287cf0ba2 0x5401e87db0e72 0x5402e8004807b) (w 0xf2c1f486e280b7 0x1ed4184804a80bb 0x32448a836100ba 0x21c059887b0b82))) (q (q (w 0x131c20386170cf6 0x1ce43ed80150ae6 0x215c012404b8f4a 0x1fa402582cb0fca) (w 0xf402d87391696 0xde01b8015000a 0xde01b804f0009 0x21ec2d281730065)) (q (w 0x24541b083968067 0x148201ec247043a 0xa6c29a887b1086 0x21c1e08247043a) (w 0x210401c85bb0cf6 0xfc24d85570ae6 0x1694108404b8996 0xf044fb887b09be))))))) (q (q (q (q (q (q (w 0x12e0258014809f 0xa2c33980f7008d 0x11e22f8689068e 0x10e40f484d30a41) (w 0x1704006800b0192 0x1f34006c87b0066 0x126c29a80470f8e 0x15cc33d85d10c02)) (q (w 0x155c2dd83c11082 0x540258039007e 0x3140f44047800a 0x16ac000800b0097) (w 0x16e0fc887b009e 0x176210842f018d 0x19ec2e886010019 0x155c2dd83c10ae6))) (q (q (w 0x1564023400d807e 0xa2c0a74047806e 0x17c010811480bf 0x334149406383f2) (w 0x6843cb83db0bba 0x1e64066883c80cb 0x132c03180b300ca 0x142c3ce872b0a6a)) (q (w 0x2340324069802a 0x1a4088802b0f32 0x1e74285801500c6 0x132c02385350e56) (w 0x312a015c005006e 0xa2c0ab88250332 0x1ac401e86770d12 0x21ca01ec01503f6)))) (q (q (q (w 0x19c0cc86ff1896 0x1b4c0c789a717a2 0x55a031c08707b6 0x1e6405c823f0332) (w 0x2cc0318051007a 0x540fd86b1010e 0xf40108112807b 0x142c00a81f900be)) (q (w 0x132c29a872b0f3a 0x55c06a81a4807b 0xf6c324823f0132 0x20f202fc1a10f2e) (w 0x17c3cc8883006a 0x14d40158087007a 0xae0028037008e 0x2b7a01ac021080d))) (q (q (w 0x148402e81e9099e 0xcc06480010016 0x15fc2b9867b021e 0x643d85c113ee) (w 0x27dc00085a10225 0x842634001806a 0x16ec41c80018002 0x5401587a30aae)) (q (w 0x14d4395879d0936 0xdc0238515008e 0x1f4c02d85b48017 0x202015c5bb0782) (w 0x166c56f403d8576 0x24541b582a10716 0x21ec30985c10192 0xf042da81f913ee))))) (q (q (q (q (w 0xa2c01c40478b76 0x180401e804701ee 0x19ec22f86890ba2 0x16ec01f83c10ae6) (w 0xe642086170aae 0x21ec2b685ab0095 0x16ec1e085b503f2 0x128c15f8006807b)) (q (w 0xf4246848b0536 0xf04015803902ca 0x142c01f88410c2e 0x155c2dd85d10ade) (w 0x542b9867b12be 0x127c2a4402b8996 0x32448a8521075e 0x7c2e0804703d2))) (q (q (w 0x16d401e887b017e 0x16ec2e8856f0226 0x15cc33d845f0cfe 0x8400fc0350aae) (w 0x1e843ce872b12d6 0x5428584cb0056 0x1f8c00685b48057 0x16ec01f83c10fa6)) (q (w 0x92006c8410aae 0x16ec1e0801f08f2 0x1a00fc5350aae 0xa6c5b8811b02de) (w 0x7c246848b0fae 0x185c1e08535001a 0x257c2ab85bb007e 0x7a003c5730cf6)))) (q (q (q (w 0x1e843ce872b0042 0x54005802b000e 0x1e01b850b000a 0x2e2b5829d0395) (w 0x3638c870703f2 0x343a8827b0015 0x1c1c01b85d110fa 0x1c00a87110e32)) (q (w 0x64406880ae800f 0x9b4329816d03c6 0x156a005c0151022 0x361828a990626) (w 0x9600a80d1035d 0x320400583a50f9d 0xae00285570b76 0xb340b480870379))) (q (q (w 0xe614a81bc806f 0x5c4089804f098d 0x17442b780350112 0x3b201ec5570b76) (w 0xf4023c15902b6 0xdc02880390f5a 0x17442b9856f0cf6 0xed201bc49b002a)) (q (w 0x2b2c1e9845f0cfe 0x121c025cabd096e 0x234012404f806e 0x1ecc00087aa80b7) (w 0x16ec2e8856f007a 0x11c3d685350aae 0x16c2ac85730cf6 0xdc24d8015009e)))))) (q (q (q (q (q (w 0x6003802b000a 0x1eac0448171003d 0x47c02380350f96 0x15642b9867b0f5a) (w 0x6842e8856f0072 0x14003850b0002 0x1eaa00fc02b002a 0x47c34787b90dca)) (q (w 0x7c020805b0ab2 0x6002802b0002 0x7e0688c4d048d 0x2b2c55a81bb0d8d) (w 0x7c38a4035859a 0x1c5c01a8713193a 0x14000802b0ab2 0x3cc390401f800e))) (q (q (w 0x7c2ab85bb0016 0x1a005c0050002 0x7e00584870096 0x16c38a829f0395) (w 0x126c015801f0e26 0x1438c80070656 0xaa003c0010016 0x14000800701e6)) (q (w 0x1600487988003 0xaf41c88a4517b9 0x2602c8000800f 0x10fc1b081290045) (w 0x2e02985d11412 0x16fc24384e10211 0x4a421c82b308ea 0x644ea401f85d6)))) (q (q (q (w 0x7c477896b0062 0x1744300800b0216 0x10fc21d8361036a 0x4ac118855b047e) (w 0x2e00a80090002 0x3b200cc5db0001 0x30c10e894b08ee 0x6440b680db0022)) (q (w 0x1f0c0fe803103ce 0x15cc33d85570b76 0x14e41c783ce803f 0xc3c16c82bd000e) (w 0xda42e8838d05b6 0x14e415a83be800f 0x1c0828089080a 0x126c00f83690e46))) (q (q (w 0x16ec06585d1071a 0x15cc33d87ad0aae 0x156c00c801100a6 0x7e00080150016) (w 0x25ac0f384531311 0x16ec008801f11de 0x2400a800b0aae 0x41c002401f8002)) (q (w 0x1eb400f803f0216 0x5400585730cf6 0x126c00080530022 0x63c0ef81a4800b) (w 0x15641cf866b0132 0x6644d3816a8017 0x1964003875d010e 0x126c1cf866b031e))))) (q (q (q (q (w 0x11b402483690e46 0x19ec3d685d1071a 0x300400580530ae6 0x16ec1e085590022) (w 0x14024803f0aae 0x160048001002a 0xfc30282eb001d 0x1a0c1cf87490132)) (q (w 0x27f421f400b80a6 0x24000800b0032 0x2632005c015000a 0x1eb4341874900aa) (w 0x4402985730cf6 0x11743518b48801f 0x443df87c30f52 0x101200fc48500a6))) (q (q (w 0xd2408280890a72 0x1c8c02a87e5000e 0xe34300801f06d2 0x257c22f866d0ba2) (w 0x442b9867b0f5a 0x14c2ab85bb0196 0x5400080050016 0x1e844b5818c800f)) (q (w 0x32c3d680070f4a 0x16ec33686890cf6 0x2c2ab845f0ae6 0x1400080530022) (w 0xefc0074007802a 0x11b42ab85bb0782 0x12415d803f0016 0x540028007005e)))) (q (q (q (w 0x4fa002c00100a6 0xde454140078132 0x2e1cf835b02fe 0x10ec0da830501d1) (w 0x1400a8019087e 0xda4301400f8ab6 0x3c02987ef047e 0x38c36b40198002)) (q (w 0x14c15983be803f 0x87442c40238002 0xae23b8ba10a4a 0xac25a817902d5) (w 0x69406a80570046 0x7c1b485730cf6 0x3c2ad80190012 0x64051800100a6))) (q (q (w 0x1a0c0d182248047 0x1eb422f86890cda 0x32c00885730cf6 0x14c01185570b76) (w 0x8e00a800f0002 0xb4015c1fd0061 0x14c1df82b30682 0x34405180c30322)) (q (w 0x2400a801f074a 0x400280230032 0x2564005400f801e 0x1c13782ff090e) (w 0x41cf800f000a 0x66462e816a800f 0xa3a00cc66b073e 0x282418782fb0112)))))))) (q (q (q (q (q (q (w 0x9c001401f8ba2 0x7c15989ab03be 0xbdc2668425084e 0x1b941c6815b0916) (w 0xe7c09485d10b0a 0x14d402983690cd6 0x240c780190eba 0x14600800708da)) (q (w 0xe000866b001e 0x1254048807d0735 0x4444c80250016 0x3c600866b0146) (w 0x14004839f0006 0x1e458f40058002 0x15c048807d17b2 0x28c0cc81a501a2))) (q (q (w 0x1423680b7023e 0x19ac0018009023e 0x30040298011073e 0x3c2ac8001001e) (w 0x63c00c80248007 0xc38b81a90012 0x156c000866b10c2 0x14173870a800b)) (q (w 0x10c42ff40058006 0x1b9c29a827d0aa6 0x1a2433681fd0e0e 0x1e001801508be) (w 0x2752004c5970bd5 0x170400483650192 0xd3c09d40098b26 0x1c06f85350012)))) (q (q (q (w 0x118c38c87110692 0x14c0018721000a 0x3401d40078002 0x1b9c035827d0fde) (w 0x40018721000e 0x109403887148013 0x24c4339803b0b22 0x1c29a8009051a)) (q (w 0x19b40fe80050e0e 0x1c8422f86890cfe 0x402980150006 0x1c0d1871c800f) (w 0x1c8422f866d0d12 0x1c64383800100a6 0x600285590006 0x7cc0c8802d0061))) (q (q (w 0x2044001c26d0162 0xc3a8400583fa 0x23c00280148007 0x1600080a10002) (w 0x409480d907cd 0x1340964005800a 0x400a86cd034e 0x76c5bd81ac800f)) (q (w 0x5406881a50136 0x2003c0070002 0x26c000400981ce 0xc408f8b228017) (w 0x19c0b5820113c6 0x10c5bd80c30322 0x49c0d280d1005a 0x1400080150016))))) (q (q (q (q (w 0x2840048007004a 0x51c55f40058002 0x5460b80028013 0x1c00080050012) (w 0x156401583a48007 0xb400a80c30322 0x484091800500de 0x28400080030252)) (q (w 0x70400b40018002 0xe00081b1002a 0x27f44674005936a 0x86a003c0010466) (w 0xa240f480098322 0x8a40b0815f02da 0x5400080f9028a 0x1c5c003811e8017))) (q (q (w 0x36366866b000a 0x3e36680050d8d 0x6c401f802b0dc5 0x410d8191002a) (w 0x156400780290d8e 0x3600086cd001a 0x712007c26d0451 0x273436b40118002)) (q (w 0x14c09582310dc2 0x40d880150022 0x3436680250166 0x4183400d8d8e) (w 0x3400087b68023 0x4128400d8d9a 0xaec0304017801a 0x1d843ad87671162)))) (q (q (q (w 0x400b80510ec6 0x5ec000801d0022 0x73c3b040118002 0x142c00884cb0ec6) (w 0x225400540178ab6 0x54001803f0b1a 0x5c00080070362 0x67c2a284108007)) (q (w 0x1c6438b8b570e2a 0x442ad850b0006 0xe0452e40038996 0x1fa003c001001a) (w 0x5408086ed04fa 0x1d42008c0030017 0x1439081fd001e 0x5400180110ab2))) (q (q (w 0x24400640038002 0x1640008233048e 0x24c30340038006 0x4a007c00d0002) (w 0x225404480210066 0x1442f48557012e 0x1d8c3b0876901de 0xc00080150e4e)) (q (w 0x2cc0b340118936 0x1d6c1a681390d5a 0x1084006801516ca 0x1d7c00083b1001e) (w 0x9b413e86ed0746 0x1da43af84210392 0x3e00180110ec2 0x27dc17d82b90b39)))))) (q (q (q (q (w 0x84541801306c2 0x21fc504841b0dda 0x22c42e885570822 0x1c9c3b187610ece) (w 0x120c000827900a2 0x3e0078003002a 0x25341e980071161 0x1c2c00787610ebe)) (q (w 0x3e0008498800f 0x1b9a008c005000d 0x18cc4ab80450012 0xfec007871308be) (w 0x1c7c38c80010362 0xf6c0d087128013 0x1c5c0048715129a 0x1e00180070022))) (q (q (w 0x5b40a2400980b2 0x644000801503d2 0x522007c5e9112a 0xe00180090002) (w 0x3c01f819b0035 0x240d8821b0006 0x400a80070052 0x14001c0590016)) (q (w 0x86c0078002800b 0x5401f80050052 0x7d400080030362 0x1442002c0e70007) (w 0x40018005012a 0x1a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  intro h28 h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h95 h96 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1196 32),Z2287,Z3686⟩,⟨(R u73 Z489 73),Z1534,Z2525,Z3860⟩,⟨Z723,Z1881,Z2789,Z3956⟩,⟨(R (R Z967 u67 67) u81 81),(R u73 Z2106 73),Z3451,Z4061⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1259 u9 9) u26 26) u27 27),(R u62 Z2332 62),Z3735⟩,⟨Z557,(R u34 Z1723 34),Z2610,Z3885⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3977⟩,⟨Z1044,(R u98 Z2157 98),Z3495,Z4108⟩⟩,⟨⟨Z334,Z1381,Z2368,Z3769⟩,⟨Z634,Z1766,Z2679,Z3914⟩,⟨Z807,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u60 Z3085 60),Z4020⟩,⟨(R u18 Z1089 18),Z2200,Z3553,Z4128⟩⟩,⟨⟨(R Z404 u104 104),Z1481,(R u63 Z2402 63),Z3803⟩,⟨Z674,(R u98 Z1827 98),Z2745,(R Z3935 u12 12)⟩,⟨(R u82 Z907 82),Z2064,Z3319,(R Z4041 u27 27)⟩,⟨Z1141,(R u60 Z2240 60),Z3620,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R Z2300 u61 61),Z3692⟩,⟨Z530,(R (R Z1552 u96 96) u126 126),Z2541,Z3873⟩,⟨Z728,(R (R Z1901 u69 69) u97 97),(R Z2805 u126 126),Z3963⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3462,Z4083⟩⟩,⟨⟨Z289,(R u73 Z1267 73),(R u62 Z2339 62),Z3741⟩,⟨Z613,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3897⟩,⟨Z777,(R Z1955 u104 104),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨Z1053,Z2170,Z3505,Z4114⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1391 u92 92) u123 123),(R Z2379 u126 126),Z3784⟩,⟨(R u73 Z645 73),Z1778,(R Z2699 u124 124),(R Z3920 u12 12)⟩,⟨Z814,(R u40 Z2017 40),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4025⟩,⟨(R u82 Z1108 82),(R Z2218 u111 111),Z3589,Z4134⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1497 u95 95) u125 125),(R u40 Z2450 40),Z3816⟩,⟨Z697,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨(R u82 Z914 82),Z2076,Z3327,(R Z4045 u27 27)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2256,Z3637,Z4158⟩⟩⟩,⟨⟨⟨Z184,Z1218,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R u73 Z541 73),(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1906 34) 40),(R u40 Z2878 40),Z3969⟩,⟨Z1023,(R u34 Z2131 34),Z3467,Z4093⟩⟩,⟨⟨Z308,Z1274,(R u62 Z2348 62),Z3756⟩,⟨(R Z617 u92 92),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R u32 Z787 32),(R u40 Z1962 40),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R (R Z1072 u69 69) u81 81),Z2175,Z3525,Z4118⟩⟩,⟨⟨(R u40 Z362 40),Z1452,(R u63 Z2388 63),Z3791⟩,⟨(R u73 Z651 73),(R (R Z1795 u67 67) u97 97),Z2710,(R Z3926 u12 12)⟩,⟨(R Z827 u96 96),(R u40 Z2025 40),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4029⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3596,Z4138⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1503 32),(R u128 Z2477 128),Z3829⟩,⟨Z713,Z1860,(R u62 Z2761 62),Z3947⟩,⟨(R (R Z938 u20 20) u27 27),Z2091,Z3339,Z4053⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2270 u124 124),Z3644,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1232 u96 96),(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z751,(R u40 (R u34 Z1918 34) 40),Z2912,Z3973⟩,⟨Z1037,(R u98 Z2148 98),Z3488,Z4104⟩⟩,⟨⟨Z317,(R u82 Z1323 82),Z2357,Z3762⟩,⟨Z622,Z1754,(R u60 Z2652 60),Z3910⟩,⟨(R u32 Z797 32),(R Z1984 u55 55),(R u62 Z2971 62),Z4009⟩,⟨(R u18 Z1081 18),(R Z2193 u59 59),Z3542,Z4124⟩⟩,⟨⟨Z385,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3797⟩,⟨Z660,(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),(R Z3931 u12 12)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2031 40),(R u128 (R u127 Z3298 127) 128),(R Z4036 u27 27)⟩,⟨Z1126,Z2228,Z3616,Z4144⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1514 32),Z2499,Z3835⟩,⟨Z719,Z1874,(R u62 Z2773 62),Z3952⟩,⟨Z952,(R u73 Z2097 73),Z3427,Z4057⟩,⟨(R u32 Z1184 32),(R Z2275 u124 124),Z3668,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1197 32),Z2294,Z3689⟩,⟨(R u73 Z491 73),(R (R Z1548 u96 96) u126 126),(R (R Z2537 u81 81) u97 97),Z3861⟩,⟨Z724,Z1886,Z2795,Z3957⟩,⟨(R (R Z969 u67 67) u81 81),(R u73 Z2109 73),Z3456,Z4062⟩⟩,⟨⟨(R u1 Z213 1),Z1262,Z2333,Z3737⟩,⟨Z600,(R u34 Z1726 34),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨Z1046,(R u98 Z2160 98),Z3496,Z4109⟩⟩,⟨⟨Z335,(R (R Z1388 u92 92) u95 95),Z2370,Z3771⟩,⟨Z638,Z1768,Z2680,Z3915⟩,⟨Z808,(R u40 Z2013 40),(R u60 (R u28 Z3086 28) 60),Z4022⟩,⟨(R u18 Z1094 18),Z2205,Z3559,Z4129⟩⟩,⟨⟨(R Z405 u104 104),Z1490,Z2435,Z3806⟩,⟨Z675,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨(R u82 Z909 82),Z2065,Z3321,(R Z4042 u27 27)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2250,Z3632,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,(R Z2302 u61 61),Z3694⟩,⟨(R (R (R Z533 u9 9) u12 12) u27 27),(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z729,(R (R Z1903 u69 69) u97 97),Z2859,(R Z3964 u27 27)⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),Z3463,Z4085⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1268,(R u62 Z2341 62),Z3745⟩,⟨(R Z614 u92 92),(R u98 Z1739 98),Z2630,Z3900⟩,⟨(R u32 Z780 32),Z1958,(R (R Z2960 u123 123) u125 125),Z3993⟩,⟨Z1058,Z2171,Z3517,Z4115⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2380 u126 126),Z3786⟩,⟨Z647,Z1780,Z2700,(R Z3922 u12 12)⟩,⟨Z816,(R u40 Z2019 40),(R u62 Z3194 62),Z4026⟩,⟨(R u82 Z1109 82),(R (R Z2219 u111 111) u123 123),Z3591,Z4135⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1499 u95 95) u125 125),(R u40 Z2453 40),Z3823⟩,⟨Z701,Z1852,(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2086 u9 9),Z3328,(R Z4046 u27 27)⟩,⟨Z1156,Z2258,Z3639,Z4159⟩⟩⟩,⟨⟨⟨Z185,Z1224,(R Z2324 u111 111),Z3704⟩,⟨(R u73 Z542 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R Z748 u31 31),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨Z1025,(R u34 Z2132 34),Z3469,Z4095⟩⟩,⟨⟨Z314,(R u73 Z1277 73),(R u62 Z2349 62),Z3758⟩,⟨Z618,Z1746,(R (R Z2645 u119 119) u123 123),Z3907⟩,⟨(R u32 Z791 32),(R u40 Z1963 40),Z2965,Z4002⟩,⟨(R (R Z1074 u69 69) u81 81),Z2181,Z3536,Z4119⟩⟩,⟨⟨Z380,Z1453,(R u63 Z2390 63),Z3792⟩,⟨Z654,(R (R Z1796 u67 67) u97 97),Z2719,(R Z3928 u12 12)⟩,⟨(R Z829 u96 96),(R u40 Z2026 40),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4030⟩,⟨(R u82 Z1119 82),Z2223,Z3613,Z4141⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u62 (R u32 Z1504 32) 62),(R u128 Z2480 128),Z3830⟩,⟨Z715,Z1866,(R u62 Z2762 62),Z3949⟩,⟨(R (R Z941 u20 20) u27 27),Z2093,Z3341,Z4054⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2272 u124 124),Z3651,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1233 u96 96),Z2329,Z3719⟩,⟨(R u73 Z550 73),(R u34 (R u1 Z1669 1) 34),Z2594,Z3882⟩,⟨Z752,(R u34 Z1922 34),Z2921,Z3974⟩,⟨Z1038,(R u98 Z2151 98),Z3489,Z4105⟩⟩,⟨⟨Z318,(R u82 Z1331 82),Z2359,Z3763⟩,⟨Z628,Z1763,(R u60 Z2655 60),Z3911⟩,⟨(R Z799 u12 12),Z1997,(R u62 (R u60 Z2977 60) 62),Z4011⟩,⟨(R u18 Z1083 18),(R Z2195 u59 59),Z3543,Z4125⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3799⟩,⟨(R u73 Z663 73),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),(R Z3932 u12 12)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2033 40),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R Z4038 u27 27)⟩,⟨Z1129,(R u60 Z2229 60),Z3617,Z4145⟩⟩,⟨⟨(R (R (R (R Z483 u2 2) u9 9) u12 12) u26 26),(R u62 (R u32 Z1515 32) 62),Z2511,Z3837⟩,⟨Z720,Z1875,Z2776,Z3953⟩,⟨Z961,(R u73 Z2100 73),Z3428,Z4058⟩,⟨(R u32 Z1190 32),Z2276,Z3670,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u32 Z1202 32),(R Z2297 u61 61),Z3690⟩,⟨Z497,(R (R Z1549 u96 96) u126 126),(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨Z725,Z1892,(R Z2801 u126 126),Z3958⟩,⟨(R u82 Z997 82),(R Z2111 u97 97),Z3458,Z4079⟩⟩,⟨⟨Z287,(R u73 Z1264 73),(R u62 Z2335 62),Z3738⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),(R Z3895 u12 12)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨Z1048,(R u98 Z2161 98),Z3498,Z4110⟩⟩,⟨⟨Z336,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2376 u126 126),Z3773⟩,⟨(R Z640 u9 9),Z1769,Z2692,(R Z3918 u12 12)⟩,⟨Z810,(R u40 Z2014 40),(R u60 (R u28 Z3087 28) 60),Z4023⟩,⟨(R u82 Z1103 82),Z2211,Z3560,Z4130⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1495 u95 95) u125 125),(R u40 Z2446 40),Z3809⟩,⟨Z694,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨(R u82 Z910 82),Z2067,Z3323,(R Z4043 u27 27)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2253,Z3633,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,Z2307,Z3696⟩,⟨(R (R (R Z536 u9 9) u12 12) u27 27),(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z733,(R (R Z1904 u69 69) u97 97),Z2872,Z3965⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),Z3464,Z4088⟩⟩,⟨⟨Z300,(R u73 Z1271 73),(R u62 Z2343 62),Z3747⟩,⟨(R Z615 u92 92),(R u98 Z1740 98),Z2636,(R Z3901 u27 27)⟩,⟨Z781,(R u40 Z1959 40),(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨Z1064,Z2172,Z3521,Z4116⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z3787⟩,⟨Z648,Z1789,Z2706,(R (R Z3923 u12 12) u27 27)⟩,⟨Z818,(R u40 Z2020 40),(R u62 Z3196 62),Z4027⟩,⟨(R u82 Z1113 82),(R Z2220 u123 123),Z3594,Z4136⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1500,(R Z2458 u64 64),Z3826⟩,⟨Z706,Z1854,Z2753,(R Z3944 u27 27)⟩,⟨Z917,(R Z2088 u9 9),Z3335,(R Z4047 u27 27)⟩,⟨Z1167,Z2262,Z3641,Z4162⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1227,(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨Z544,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R Z749 u31 31),(R u40 (R u34 Z1916 34) 40),(R u128 Z2900 128),Z3971⟩,⟨Z1027,(R u34 Z2134 34),Z3473,Z4097⟩⟩,⟨⟨Z315,(R u73 Z1280 73),Z2351,Z3759⟩,⟨Z620,Z1751,(R (R Z2646 u119 119) u123 123),Z3908⟩,⟨Z792,(R u40 Z1965 40),(R u62 (R u60 Z2966 60) 62),Z4005⟩,⟨Z1076,Z2185,Z3538,Z4120⟩⟩,⟨⟨Z382,Z1455,(R u63 Z2392 63),Z3793⟩,⟨(R u73 Z656 73),Z1799,(R (R Z2721 u55 55) u61 61),(R Z3929 u12 12)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2028 40),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4031⟩,⟨(R u82 Z1120 82),Z2224,Z3614,Z4142⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u62 Z1509 62),(R (R Z2483 u104 104) u111 111),Z3832⟩,⟨Z717,Z1867,(R u62 Z2767 62),Z3950⟩,⟨Z948,(R u73 Z2094 73),Z3417,Z4055⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2273 u124 124),Z3661,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1235,Z2330,Z3722⟩,⟨(R u73 Z551 73),(R u34 Z1719 34),Z2597,Z3883⟩,⟨Z755,(R u98 Z1936 98),Z2922,Z3975⟩,⟨Z1039,(R u98 Z2152 98),Z3491,Z4106⟩⟩,⟨⟨Z319,(R u82 Z1332 82),Z2362,Z3764⟩,⟨Z632,Z1764,(R u60 Z2664 60),Z3912⟩,⟨Z804,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3001,(R Z4017 u27 27)⟩,⟨(R u18 Z1087 18),(R Z2196 u59 59),Z3546,Z4126⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3800⟩,⟨(R Z668 u69 69),(R u40 (R u34 Z1810 34) 40),Z2732,(R Z3933 u12 12)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u40 Z2034 40),Z3317,(R Z4039 u27 27)⟩,⟨Z1132,(R u60 Z2231 60),Z3618,Z4146⟩⟩,⟨⟨(R u73 Z486 73),(R u62 (R u32 Z1516 32) 62),Z2512,Z3854⟩,⟨Z721,Z1877,Z2782,Z3954⟩,⟨(R (R Z964 u67 67) u81 81),Z2102,Z3445,Z4059⟩,⟨(R u32 Z1191 32),Z2277,Z3682,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1205 u20 20),(R Z2299 u61 61),Z3691⟩,⟨Z512,(R (R Z1550 u96 96) u126 126),(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨Z726,(R (R Z1900 u69 69) u97 97),(R Z2804 u126 126),Z3961⟩,⟨(R u82 Z999 82),Z2117,Z3460,Z4081⟩⟩,⟨⟨Z288,Z1265,(R u62 Z2337 62),Z3739⟩,⟨(R Z612 u92 92),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1950 98),Z2958,(R Z3983 u27 27)⟩,⟨Z1051,(R u98 Z2163 98),Z3500,Z4111⟩⟩,⟨⟨Z346,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2378 u126 126),Z3774⟩,⟨(R Z643 u9 9),Z1777,(R Z2697 u124 124),(R Z3919 u12 12)⟩,⟨Z812,(R u40 Z2016 40),(R u60 (R u28 Z3091 28) 60),Z4024⟩,⟨(R u82 Z1107 82),(R (R Z2217 u111 111) u123 123),Z3561,Z4133⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1496 u95 95) u125 125),Z2448,Z3813⟩,⟨Z695,(R u98 Z1839 98),(R Z2749 u119 119),Z3940⟩,⟨(R u82 Z912 82),Z2070,Z3325,(R Z4044 u27 27)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2254,Z3635,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1215,Z2311,Z3697⟩,⟨(R u73 Z539 73),(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨Z735,Z1905,(R u40 Z2875 40),Z3967⟩,⟨(R Z1021 u92 92),(R u34 Z2128 34),Z3465,Z4091⟩⟩,⟨⟨Z302,(R u73 Z1273 73),(R u62 Z2345 62),Z3749⟩,⟨(R Z616 u92 92),(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3902⟩,⟨(R u32 Z785 32),(R u40 Z1960 40),(R Z2963 u125 125),Z3997⟩,⟨(R (R Z1070 u69 69) u81 81),Z2174,Z3524,Z4117⟩⟩,⟨⟨Z353,Z1447,(R u63 Z2385 63),Z3789⟩,⟨(R u73 Z650 73),(R (R Z1794 u67 67) u97 97),Z2707,(R Z3924 u12 12)⟩,⟨Z821,(R u40 Z2021 40),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4028⟩,⟨(R u82 Z1114 82),(R (R Z2221 u111 111) u123 123),Z3595,Z4137⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1502 32),(R u128 Z2473 128),Z3827⟩,⟨Z707,Z1855,(R u62 Z2755 62),Z3945⟩,⟨Z936,(R Z2089 u9 9),Z3337,Z4051⟩,⟨(R (R Z1177 u95 95) u119 119),Z2267,Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1230 u96 96),(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨Z545,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R Z750 u31 31),(R u40 (R u34 Z1917 34) 40),(R (R Z2908 u104 104) u119 119),Z3972⟩,⟨Z1032,(R u98 Z2145 98),Z3475,Z4103⟩⟩,⟨⟨Z316,(R u82 Z1319 82),Z2356,Z3760⟩,⟨Z621,Z1752,Z2647,Z3909⟩,⟨(R u32 Z793 32),Z1973,(R u60 Z2968 60),Z4007⟩,⟨(R u18 Z1077 18),(R Z2191 u59 59),Z3540,Z4121⟩⟩,⟨⟨Z384,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3794⟩,⟨(R u73 Z657 73),(R u40 (R u34 Z1800 34) 40),(R (R Z2722 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2029 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4034 u27 27)⟩,⟨(R u82 Z1121 82),(R u60 Z2226 60),Z3615,Z4143⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u62 Z1510 62),Z2488,Z3833⟩,⟨Z718,Z1872,(R u62 Z2768 62),Z3951⟩,⟨Z950,Z2096,Z3424,Z4056⟩,⟨Z1182,(R Z2274 u124 124),Z3665,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z1256 u9 9) u26 26) u27 27),Z2331,Z3733⟩,⟨(R u73 Z554 73),(R u34 Z1720 34),Z2598,Z3884⟩,⟨(R Z772 u111 111),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨Z1043,(R u98 Z2154 98),Z3493,Z4107⟩⟩,⟨⟨Z320,(R Z1337 u92 92),Z2364,Z3765⟩,⟨Z633,Z1765,(R Z2670 u20 20),Z3913⟩,⟨Z805,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3017 u124 124) u126 126),Z4018⟩,⟨(R u18 Z1088 18),Z2198,Z3547,Z4127⟩⟩,⟨⟨(R Z403 u104 104),Z1478,(R u63 Z2401 63),Z3801⟩,⟨Z671,(R u40 (R u34 Z1811 34) 40),Z2736,(R Z3934 u12 12)⟩,⟨(R u82 Z906 82),(R u40 Z2037 40),Z3318,(R Z4040 u27 27)⟩,⟨Z1135,(R u60 Z2235 60),Z3619,Z4147⟩⟩,⟨⟨(R u73 Z488 73),Z1532,Z2513,Z3858⟩,⟨Z722,Z1880,Z2783,Z3955⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2103 73),Z3447,Z4060⟩,⟨Z1192,Z2281,Z3684,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
