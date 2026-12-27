import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 128108608413863) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 1482925) (lf 3195173) (lf 1482925) (lf 1482925)) (node (lf 101717107875993) (lf 123155503644696) (lf 101717107875993) (lf 101717107875993)) (node (lf 1712209) (lf 15704997994) (lf 1712209) (lf 1712209))) (node (node (lf 1728663) (lf 139104127639725) (lf 1728663) (lf 1728663)) (node (lf 1400875) (lf 3490139) (lf 1400875) (lf 1400875)) (node (lf 139100906021045) (lf 14362591318) (lf 139100906021045) (lf 139100906021045)) (node (lf 1540279456911376406) (lf 123159664394326) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 118209782210711) (lf 66528306159701) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688270) (lf 3482023) (lf 96768768688270) (lf 96768768688270)) (node (lf 125358554317000) (lf 1523886) (lf 125358554317000) (lf 125358554317000)) (node (lf 1558296054712647706) (lf 136354475212896) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 1286173) (lf 2072817) (lf 1286173) (lf 1286173)) (node (lf 12685058227) (lf 3506557) (lf 12685058227) (lf 12685058227)) (node (lf 50033081294923) (lf 15033876576) (lf 50033081294923) (lf 50033081294923)) (lf 193520556802128))) (node (node (node (lf 1171471) (lf 1908841) (lf 1171471) (lf 1171471)) (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (node (lf 1116994424628641944) (lf 138548666662936) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1728595) (lf 16912957564) (lf 1728595) (lf 1728595))) (node (node (lf 945853788618670228) (lf 16175145137) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 129205167055019) (lf 3490145) (lf 129205167055019) (lf 129205167055019)) (node (lf 1135011022027194524) (lf 1876126) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 118211594469526) (lf 133055269191766) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 14564139161) (lf 1693419988130267224) (lf 14564139161) (lf 14564139161)) (node (lf 132503030849709) (lf 3506547) (lf 132503030849709) (lf 132503030849709)) (node (lf 56630687948871) (lf 14631157850) (lf 56630687948871) (lf 56630687948871)) (node (lf 120960977617050) (lf 128658296356966) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 10671595673) (lf 138555110064352) (lf 10671595673) (lf 10671595673)) (node (lf 16443220149) (lf 12214992912) (lf 16443220149) (lf 16443220149)) (node (lf 129207314800843) (lf 1966262) (lf 129207314800843) (lf 129207314800843)) (lf 63229100089443))) (node (node (node (lf 113811198828687) (lf 1630361895557480490) (lf 113811198828687) (lf 113811198828687)) (node (lf 127005875364007) (lf 3408207) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 12483526684) (lf 102816351084699) (lf 102816351084699)) (node (lf 16309215443) (lf 15704342595) (lf 16309215443) (lf 16309215443))) (node (node (lf 152833727062022) (lf 1666395641519816754) (lf 152833727062022) (lf 152833727062022)) (node (lf 12684992683) (lf 3408231) (lf 12684992683) (lf 12684992683)) (node (lf 581699) (lf 16241639538) (lf 581699) (lf 581699)) (node (lf 66526426882073) (lf 15369715802) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 102815008792731) (lf 16711884985) (lf 102815008792731) (lf 102815008792731)) (node (lf 168228769128482) (lf 3424633) (lf 168228769128482) (lf 168228769128482)) (node (lf 117661570236615) (lf 16241770610) (lf 117661570236615) (lf 117661570236615)) (node (lf 53332555817045) (lf 16108044394) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 15100797081) (lf 3260675) (lf 15100797081) (lf 15100797081)) (node (lf 101167352135830) (lf 133050571571216) (lf 101167352135830) (lf 101167352135830)) (node (lf 1695823) (lf 1523779) (lf 1695823) (lf 1695823)) (lf 133056612303075))) (node (node (node (lf 14027202705) (lf 129758144315562) (lf 14027202705) (lf 14027202705)) (node (lf 15637749927) (lf 3473751) (lf 15637749927) (lf 15637749927)) (node (lf 103366643761306) (lf 1491102) (lf 103366643761306) (lf 103366643761306)) (node (lf 16443482325) (lf 16107814990) (lf 16443482325) (lf 16443482325))) (node (node (lf 118208171548823) (lf 1099011914909499570) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906349229) (lf 3359083) (lf 15906349229) (lf 15906349229)) (node (lf 11953940565911115726914) (lf 1490979) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 136904298930391) (lf 126458870415456) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 12550660251) (lf 16980549821) (lf 12550660251) (lf 12550660251)) (node (lf 16308953267) (lf 3375485) (lf 16308953267) (lf 16308953267)) (node (lf 14564270279) (lf 1491011) (lf 14564270279) (lf 14564270279)) (lf 68725987057693)) (node (node (lf 10773348927599370633250) (lf 3522833) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 8120639541) (lf 12215058456) (lf 8120639541) (lf 8120639541)) (node (lf 1504245711217672206) (lf 15033909344) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1941733)))) (node (node (node (node (lf 1543626759) (lf 127558852821158) (lf 1543626759) (lf 1543626759)) (node (lf 1876141) (lf 3326259) (lf 1876141) (lf 1876141)) (node (lf 136901614297257) (lf 126454038577176) (lf 136901614297257) (lf 136901614297257)) (node (lf 53331750412305) (lf 1966266) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1466523) (lf 9298240007367613317292) (lf 1466523) (lf 1466523)) (node (lf 102816082665643) (lf 3375457) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399599773) (lf 14631026778) (lf 103916399599773) (lf 103916399599773)) (node (lf 1540278906820018198) (lf 126458199326806) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 1253401) (lf 68727597867093) (lf 1253401) (lf 1253401)) (node (lf 96768768655502) (lf 3359091) (lf 96768768655502) (lf 96768768655502)) (node (lf 1630279) (lf 1425475) (lf 1630279) (lf 1630279)) (node (lf 1558296054712582170) (lf 1966309) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 10671579279) (lf 2072801) (lf 10671579279) (lf 10671579279)) (node (lf 12685090997) (lf 3383707) (lf 12685090997) (lf 12685090997)) (node (lf 58829979623499) (lf 1491045) (lf 58829979623499) (lf 58829979623499)) (lf 193520556769360))) (node (node (node (lf 43431850270731) (lf 13282128667113555558440) (lf 43431850270731) (lf 43431850270731)) (node (lf 100617059377319) (lf 3178821) (lf 100617059377319) (lf 100617059377319)) (node (lf 1116994424494424216) (lf 10604478492) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 63228026216531) (lf 14362001475) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 954862087519273109) (lf 1085497268139327664) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 128654538801323) (lf 3514795) (lf 128654538801323) (lf 128654538801323)) (node (lf 499769) (lf 15436333158) (lf 499769) (lf 499769)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753))) (node (node (lf 1269787) (lf 1693419988130136120) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 3539315) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834057990151) (lf 15033811040) (lf 47834057990151) (lf 47834057990151)) (node (lf 120960977551514) (lf 16108011622) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 10671595665) (lf 3162371) (lf 10671595665) (lf 10671595665)) (node (lf 101717107957927) (lf 12483428368) (lf 101717107957927) (lf 101717107957927)) (node (lf 119860593524939) (lf 16241836146) (lf 119860593524939) (lf 119860593524939)) (lf 133606435250403))) (node (node (node (lf 113261375783055) (lf 129207851638955) (lf 113261375783055) (lf 113261375783055)) (node (lf 126455515512999) (lf 3440975) (lf 126455515512999) (lf 126455515512999)) (node (lf 846779546229620890) (lf 117658213859356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16309248211) (lf 1966147) (lf 16309248211) (lf 16309248211))) (node (node (lf 10671562903) (lf 1666395090623021106) (lf 10671562903) (lf 10671562903)) (node (lf 11611234445) (lf 3424615) (lf 11611234445) (lf 11611234445)) (node (lf 614467) (lf 16644292728) (lf 614467) (lf 614467)) (node (lf 66526963769369) (lf 126458467762266) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 120407194837147) (lf 2072701) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816619602099) (lf 3449251) (lf 102816619602099) (lf 102816619602099)) (node (lf 126457663258823) (lf 16644423800) (lf 126457663258823) (lf 126457663258823)) (node (lf 68725987057755) (lf 16242311282) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 15100797073) (lf 3449251) (lf 15100797073) (lf 15100797073)) (node (lf 101167352037526) (lf 138548129792016) (lf 101167352037526) (lf 101167352037526)) (node (lf 1504246261309063238) (lf 13825949774) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 860261))) (node (node (node (lf 7674638247921714299016) (lf 129207784521898) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416589993) (lf 3490135) (lf 12416589993) (lf 12416589993)) (node (lf 102816283967642) (lf 1523870) (lf 102816283967642) (lf 102816283967642)) (node (lf 1761367) (lf 133054732320846) (lf 1761367) (lf 1761367))) (node (node (lf 12282224791) (lf 133605831098546) (lf 12282224791) (lf 12282224791)) (node (lf 97318524510375) (lf 3391851) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679561) (lf 1523747) (lf 1679561) (lf 1679561)) (node (lf 136903762043081) (lf 128657893703776) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 14698143899) (lf 16980353213) (lf 14698143899) (lf 14698143899)) (node (lf 16308986035) (lf 3391869) (lf 16308986035) (lf 16308986035)) (node (lf 15638012103) (lf 13825917006) (lf 15638012103) (lf 15638012103)) (lf 123709890977949)) (node (node (lf 1417385) (lf 3277079) (lf 1417385) (lf 1417385)) (node (lf 8120639513) (lf 12483493912) (lf 8120639513) (lf 8120639513)) (node (lf 114363102478478) (lf 1523813) (lf 114363102478478) (lf 114363102478478)) (lf 2007269)))) (node (node (node (node (lf 109962438312073) (lf 127558852591782) (lf 109962438312073) (lf 109962438312073)) (node (lf 1876149) (lf 3350935) (lf 1876149) (lf 1876149)) (node (lf 136901614297241) (lf 133051108442136) (lf 136901614297241) (lf 136901614297241)) (node (lf 114912858316945) (lf 16241868914) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 1728667) (lf 16175177905) (lf 1728667) (lf 1728667)) (node (lf 129204361732267) (lf 3408225) (lf 129204361732267) (lf 129204361732267)) (node (lf 139100906021037) (lf 15033679968) (lf 139100906021037) (lf 139100906021037)) (node (lf 118761685926038) (lf 128657222615126) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 12416393367) (lf 9298276040562678857908) (lf 12416393367) (lf 12416393367)) (node (lf 96218677297294) (lf 3391859) (lf 96218677297294) (lf 96218677297294)) (node (lf 47834058006599) (lf 13825851470) (lf 47834058006599) (lf 47834058006599)) (node (lf 121510733439179) (lf 16644874360) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 10671546511) (lf 2040049) (lf 10671546511) (lf 10671546511)) (node (lf 12416622741) (lf 83572547584016) (lf 12416622741) (lf 12416622741)) (node (lf 58829979639883) (lf 1876150) (lf 58829979639883) (lf 58829979639883)) (lf 1843417))) (node (node (node (lf 96217938927759) (lf 132506789404841) (lf 96217938927759) (lf 96217938927759)) (node (lf 127005338443943) (lf 3342661) (lf 127005338443943) (lf 127005338443943)) (node (lf 103916399648939) (lf 11678220316) (lf 103916399648939) (lf 103916399648939)) (node (lf 133605361377491) (lf 15033172035) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 1237015) (lf 1990771) (lf 1237015) (lf 1237015)) (node (lf 128655344107691) (lf 3539297) (lf 128655344107691) (lf 128655344107691)) (node (lf 466993) (lf 15704768618) (lf 466993) (lf 466993)) (node (lf 66526963769431) (lf 138552827412566) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 155033018785802) (lf 1693419987324829752) (lf 155033018785802) (lf 155033018785802)) (node (lf 132503030849681) (lf 3252619) (lf 132503030849681) (lf 132503030849681)) (node (lf 56630151012359) (lf 1876142) (lf 56630151012359) (lf 56630151012359)) (node (lf 120410617757850) (lf 133056342933606) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 15100797085) (lf 3187075) (lf 15100797085) (lf 15100797085)) (node (lf 101717107859607) (lf 9664225296) (lf 101717107859607) (lf 101717107859607)) (node (lf 128656686547147) (lf 16644489336) (lf 128656686547147) (lf 128656686547147)) (lf 128658297356515))) (node (node (node (lf 1187857) (lf 129758144512170) (lf 1187857) (lf 1187857)) (node (lf 7046897705) (lf 3359063) (lf 7046897705) (lf 7046897705)) (node (lf 103366643826858) (lf 16107405340) (lf 103366643826858) (lf 103366643826858)) (node (lf 16443416787) (lf 119860592590926) (lf 16443416787) (lf 16443416787))) (node (node (lf 12282175639) (lf 134156727894194) (lf 12282175639) (lf 12282175639)) (node (lf 12685025453) (lf 3178857) (lf 12685025453) (lf 12685025453)) (node (lf 680003) (lf 16912728188) (lf 680003) (lf 680003)) (node (lf 66526426767385) (lf 16107913306) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 12550643867) (lf 1711436585662906428) (lf 12550643867) (lf 12550643867)) (node (lf 12550856883) (lf 3187075) (lf 12550856883) (lf 12550856883)) (node (lf 126458200129735) (lf 16912859260) (lf 126458200129735) (lf 126458200129735)) (node (lf 53332555816989) (lf 16913399932) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 123155772539024) (lf 3547567) (lf 123155772539024) (lf 123155772539024)) (node (lf 100617260679318) (lf 10604445720) (lf 100617260679318) (lf 100617260679318)) (node (lf 1504246261309063182) (lf 14362820694) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1876195))) (node (node (node (lf 1269911) (lf 1941613) (lf 1269911) (lf 1269911)) (node (lf 12416524425) (lf 3359067) (lf 12416524425) (lf 12416524425)) (node (lf 1548349) (lf 1294403) (lf 1548349) (lf 1548349)) (node (lf 1540279456911474758) (lf 138552290541646) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 14429708439) (lf 2007157) (lf 14429708439) (lf 14429708439)) (node (lf 96218744414351) (lf 3457387) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745097) (lf 15435874339) (lf 1745097) (lf 1745097)) (node (lf 1794139) (lf 16107962464) (lf 1794139) (lf 1794139))) (node (node (lf 120409073901723) (lf 139104664395965) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 3416479) (lf 1482805) (lf 1482805)) (node (lf 13490512009) (lf 14362787926) (lf 13490512009) (lf 13490512009)) (lf 1843297)) (node (node (lf 1482921) (lf 3244315) (lf 1482921) (lf 1482921)) (node (lf 101717107974297) (lf 10201096216) (lf 101717107974297) (lf 101717107974297)) (node (lf 114363102445710) (lf 1876154) (lf 114363102445710) (lf 114363102445710)) (lf 1612345848116297766)))) (node (node (node (node (lf 24740152582155) (lf 127008761233574) (lf 24740152582155) (lf 24740152582155)) (node (lf 125356406571176) (lf 3522881) (lf 125356406571176) (lf 125356406571176)) (node (lf 1116994424628740248) (lf 136349643374616) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 132505178595529) (lf 16644522104) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1728691) (lf 16175145169) (lf 1728691) (lf 1728691)) (node (lf 129205167038635) (lf 3440993) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100906021021) (lf 1294437) (lf 139100906021021) (lf 139100906021021)) (node (lf 118761685827734) (lf 16107880534) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 119309428007061) (lf 2039929) (lf 119309428007061) (lf 119309428007061)) (node (lf 1450033) (lf 3473779) (lf 1450033) (lf 1450033)) (node (lf 56630151028807) (lf 14362722390) (lf 56630151028807) (lf 56630151028807)) (node (lf 120960977617098) (lf 16913309820) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 87421510402190) (lf 1974497) (lf 87421510402190) (lf 87421510402190)) (node (lf 16443187381) (lf 9663963152) (lf 16443187381) (lf 16443187381)) (node (lf 50033081278475) (lf 15704965226) (lf 50033081278475) (lf 50033081278475)) (lf 1859683))) (node (node (node (lf 113810124972175) (lf 9150634525732254580904) (lf 113810124972175) (lf 113810124972175)) (node (lf 127005875314855) (lf 3359055) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399583387) (lf 12215091228) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698602707) (lf 15435874371) (lf 14698602707) (lf 14698602707))) (node (node (lf 47830433718279) (lf 1666395641519816786) (lf 47830433718279) (lf 47830433718279)) (node (lf 11879686315) (lf 3359079) (lf 11879686315) (lf 11879686315)) (node (lf 175925887434800) (lf 1966238) (lf 175925887434800) (lf 175925887434800)) (node (lf 53332287348761) (lf 123159932829786) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 10671595675) (lf 16712016057) (lf 10671595675) (lf 10671595675)) (node (lf 1466419) (lf 3375481) (lf 1466419) (lf 1466419)) (node (lf 127008023109831) (lf 1966254) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810525) (lf 138553901154406) (lf 1810525) (lf 1810525))) (node (node (lf 10671562897) (lf 3227907) (lf 10671562897) (lf 10671562897)) (node (lf 101167352135846) (lf 119856431841296) (lf 101167352135846) (lf 101167352135846)) (node (lf 15906480331) (lf 16912924796) (lf 15906480331) (lf 15906480331)) (lf 133056343867619))) (node (node (node (lf 10035389090457605750796) (lf 1062978719843958954) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416524455) (lf 3424599) (lf 12416524455) (lf 12416524455)) (node (lf 103366643826842) (lf 1425566) (lf 103366643826842) (lf 103366643826842)) (node (lf 14564368533) (lf 123159127523406) (lf 14564368533) (lf 14564368533))) (node (node (lf 100615985504407) (lf 134156727763122) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906250925) (lf 3211625) (lf 15906250925) (lf 15906250925)) (node (lf 811075) (lf 1425443) (lf 811075) (lf 811075)) (node (lf 136903762043093) (lf 15369764960) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 120409073885339) (lf 1711436585126035516) (lf 120409073885339) (lf 120409073885339)) (node (lf 133603213631667) (lf 3219847) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399367) (lf 1523894) (lf 14027399367) (lf 14027399367)) (lf 68725718605853)) (node (node (lf 417827) (lf 3383707) (lf 417827) (lf 417827)) (node (lf 1515577) (lf 11678187544) (lf 1515577) (lf 1515577)) (node (lf 1504246261309030414) (lf 14631256154) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1908965))) (node (node (node (lf 1466519) (lf 132507057873069) (lf 1466519) (lf 1466519)) (node (lf 15637881001) (lf 3391835) (lf 15637881001) (lf 15637881001)) (node (lf 8389107741) (lf 13825720398) (lf 8389107741) (lf 8389107741)) (node (lf 1540279456911474710) (lf 119861129461846) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 14429905047) (lf 68727597867123) (lf 14429905047) (lf 14429905047)) (node (lf 96768768688294) (lf 3285391) (lf 96768768688294) (lf 96768768688294)) (node (lf 1876173) (lf 1491118) (lf 1876173) (lf 1876173)) (node (lf 1558296054712647754) (lf 133055940280416) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 14698373275) (lf 2072825) (lf 14698373275) (lf 14698373275)) (node (lf 12416622771) (lf 3441021) (lf 12416622771) (lf 12416622771)) (node (lf 1663051) (lf 14631223386) (lf 1663051) (lf 1663051)) (lf 193520556802136)) (node (node (lf 1876137) (lf 3277083) (lf 1876137) (lf 1876137)) (node (lf 136901614297269) (lf 117657945423896) (lf 136901614297269) (lf 136901614297269)) (node (lf 113813011087502) (lf 15436562534) (lf 113813011087502) (lf 113813011087502)) (lf 1612345298024710182)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0xa1a157c2e3055d 0xb4c168427584ea 0xf5e16982a6850f 0x92c0f183d985a2) (w 0xf7607d824a87b7 0x3c21efc26106d1 0x16408b43e1812e 0x9841c143e381b6)) (q (w 0xf9e08a838287cb 0xc6a1f4c05b0391 0x19a1f5c3410022 0x80410743ed8082) (w 0x39c122420182b6 0xfc6048820287df 0xfce16d82dd0549 0xd6e19f801106b5))) (q (q (w 0xa72154c2ab0551 0xa5a14ec2a305c6 0xb8c14a43f585a6 0x92c0d082cf052b) (w 0xfd61fa829287ef 0xdb21fcc09101e9 0xfee1b0835d035a 0x4521fec2dd05b5)) (q (w 0x28c08cc1190046 0x1006147817687ff 0x692201c1fb0469 0x9dc2004405831e) (w 0x10060f082778546 0x92a203c01100cd 0xb8c1474409859e 0xa7a205c2a3051f)))) (q (q (q (w 0x244102429f85ba 0xc3408f8354840b 0xcc40f4832c881b 0x104606a80f0881f) (w 0xb8c15c4035806a 0x42403e81068573 0x41e17182c280fb 0xb7a084c0d5022d)) (q (w 0x9ce168825504e6 0xb0e06f80e3022d 0x45c08d80b10155 0xb4616a826a8157) (w 0xb1216ac23f0665 0xb5419a42c585ba 0x9b4135800085ab 0x5ec0ab815484d7))) (q (q (w 0x2bc056415782fe 0x9b611f8254815f 0xaf20f7c1f503dd 0x2d406042bd8582) (w 0xb7415d42c18162 0x3e00780748577 0xe7216fc23d0495 0x65c01542e3847e)) (q (w 0xaca015c02901ca 0xf84049419785a6 0x5ee008817a8567 0x92a169c23f0811) (w 0x5fa1f0c23f0362 0xb4414544098022 0x912145c1390002 0x3d212ec25d01d2))))) (q (q (q (q (w 0x35c08d42d181ae 0x7b60fa81ec8827 0x8ea20ac097010d 0x59c145441781ae) (w 0x5b40e3416182c2 0xa2e02e8116838f 0x1604e815d0009 0x4a204ec14f0351)) (q (w 0xa740ef414f84c6 0x8d220cc1c102bb 0x102c0b9441b81ae 0xf5c0ef441d83c6) (w 0xa940ef4297852e 0x4e216dc2db05ba 0xfc0d24139851a 0xa6e155829a851b))) (q (q (w 0x45a0aec15d037d 0x10c01842dd81d2 0x10e131834a8063 0xa8213bc27703c5) (w 0x50c0bb42a18556 0x8060fb82008557 0x9121ebc1fb07dd 0x7e4111424583f6)) (q (w 0x83e0fb820e8447 0x82a12ec19904b9 0x1dc06841f383e6 0x346099816080ef) (w 0x20b0c26f0001 0xa0403c400184e2 0x82e144827880f3 0x58203cc2d700f1)))) (q (q (q (w 0xafc0004161859a 0x9be14282828003 0x8020f8c1f503e1 0x7ec12e40998132) (w 0x80614f829083f7 0x5e212ec0250155 0x65411d427187ea 0xec0784195846a)) (q (w 0x8040df427981b2 0xa061fe82b08403 0x47c139c2730495 0xc5a141c23f03ae) (w 0xd34043428580da 0x7ce04a81f28513 0x92a148c0390349 0x80a0f9c24903e6))) (q (q (w 0x3c20adc20702b6 0x5240ce429f8046 0x976013825c857f 0x72a166c11d04a9) (w 0x5b60e3802502da 0xaaa0e3c0d701dd 0xaae03381a70012 0x5060dd81b70281)) (q (w 0x70a0dbc0d501e9 0xafa0ddc1df053a 0x35c08b41c38316 0xb5e14a819c853b) (w 0xa321ecc3d903bd 0x17c0e6428d8322 0x8f416643ef8326 0x107e01b80f0859b)))))) (q (q (q (q (q (w 0x8da210c23d046d 0x67a166c117059a 0x9bc09c419f8316 0x9be11f82728273) (w 0xdba211c1af068d 0x9941b4442587be 0x10a61338368884f 0x1c417c442b86c2)) (q (w 0x66c1b683fb0362 0xfbc1af419b884e 0x90c11f80d106d6 0x90e0af83630672) (w 0x9ac03c8007002d 0xadc04a80f9025a 0x7cc124824b056a 0x5140a4814b0486))) (q (q (w 0xa3c143817702ea 0xab415182a70416 0x10a41b0818303c6 0xd8c19c835906da) (w 0x240cd842706ae 0xcfc00682e906b6 0x45c1ab4007884a 0xe417c4017823a)) (q (w 0x7540a184008073 0x94187835f0352 0x60c004804f00b6 0x1c1ae803d06b6) (w 0x1e619f800d05d2 0x6a40d5814304ed 0x2a408d4095834a 0x5941b3835701f3)))) (q (q (q (w 0x4b6151828f02ea 0xd7a0a2c1d503c2 0x254013818f025a 0xd6c00682e90306) (w 0xcfc01e80790012 0xdba096c00706ba 0x6cc0e9836d04be 0xbe409681e303c2)) (q (w 0xd7c0a2830f00d2 0x1e404a8027031e 0xba41ad80090306 0xd7419f803d001a) (w 0xe2003c42b000e 0x7741b683fb0366 0x1e602c83568073 0xd7a01cc4270071))) (q (q (w 0xd840e781d307d2 0x1e403380210852 0xb341ab4095800e 0x1e400b412d80f2) (w 0x9bc096836a802f 0xda4132836d01f6 0x5c0ef82a507fa 0xbe41ef836f012a)) (q (w 0xcc010801f0072 0xd84003807900ce 0xd9404340078852 0x30c05780c4802f) (w 0x1e604682028073 0x2360a482710385 0x86c10a816f02d5 0x2be130832e812b))))) (q (q (q (q (w 0x4b608382cf07b9 0x6a40d2815902a5 0x66e04880f2828b 0x440e1c03b00cd) (w 0x80e024807483e7 0x8f40ff828104a9 0x82e11d823703ce 0x7fc10882bb0561)) (q (w 0x3cc00f80ee8487 0x5560c38154803f 0x5be10a816f0435 0x10620c3c14902ed) (w 0xffc043421b835a 0x69419042498652 0xcc2135c1ab035a 0x75c14182730842))) (q (q (w 0xc94133832e84e3 0x94191827104d6 0x3b4075811b00be 0x2c419a830b017e) (w 0x21c08e81250246 0x3f418b80f70492 0x414199831b0202 0xffa135c3290632)) (q (w 0x9ac04380b5816a 0xc6408080fd062e 0x21a135c3290636 0x6541eb42718652) (w 0x1640334273846a 0xa42019c0330503 0xf6412542ad8092 0x24e0088092856b)))) (q (q (q (w 0xade08d80b1022d 0x54215dc0270399 0x38c08a415182b6 0x26c04b80be82b7) (w 0x86e0c5821a859b 0x524104820506fd 0xa1c0bb824d0286 0x78c15182a7051e)) (q (w 0xdcc0c18375035a 0x4417583790522 0x1bc03880490012 0xe1c13580f700ce) (w 0xe2024c341020a 0x12201cc0c5014a 0xa4607a80d5004e 0x97608d80a704b9))) (q (q (w 0x3f41a082b70511 0xade14880eb0202 0xce08d80bd0065 0x6441ba81ad057d) (w 0xa541fe826d070a 0x7640f082a3054a 0xb5a15fc189023e 0xf941c442d78292)) (q (w 0xdfc1c38183057e 0xbe61f58066857f 0x9da185c06704d5 0xafc1bc42778306) (w 0x12403480710622 0xdcc185800d05d6 0xadc048803305f2 0x414135829101d6))))))) (q (q (q (q (q (q (w 0x126003826a8067 0x56a019c0450066 0x1641bc404581be 0x32407583e682b7) (w 0x12406080c50582 0x316135803300c6 0x314148c0590681 0xab2062c26b0066)) (q (w 0xdf404342ad804a 0xcc06282b780b2 0x9ac024810101fa 0xa1c16f8238818b) (w 0x86c0f682a7070a 0x6b40ea809103be 0x3dc038815b0072 0x2941ba83870096))) (q (q (w 0x41408082b70682 0x94011804901fa 0x16c1bb804f0622 0xe6019826b018a) (w 0x8c01c80bd01e9 0xcc02480370682 0x9ac02c80c504d6 0x9ac01982ad0066)) (q (w 0x1d40dc810a8067 0x20402080f5012e 0x42c0c281408073 0x20c05980390036) (w 0x2ec00280970102 0x10407a809102a6 0x82c1c2400582b2 0xe2408f81d70506)))) (q (q (q (w 0x3fc1c3838304c2 0x244002808706fe 0xd041be831106ee 0x13c01980f700c6) (w 0x3d404b808900b6 0x50c0d281ab0046 0x1602080250352 0xe0c06681e50405)) (q (w 0x10401281a5009e 0x161a080050182 0x4e0a280910025 0x1200dc09d0125) (w 0x99c1c1400580c6 0x3401980750073 0xde2024c00507da 0x6ac0a182770072))) (q (q (w 0x3d401381a50352 0xdcc02080090122 0xfb400682eb0022 0x9fc026841880c7) (w 0x59c068800103a2 0x5340a3828f02ea 0x60c0f182770546 0xe24110821680e3)) (q (w 0x7840f481d30702 0xa8c043816b03fe 0xa3c07f813b032e 0xe1c0a181530526) (w 0x6ac0d981a70556 0x25c05e818300e2 0xe1407a83790112 0x184036837703de))))) (q (q (q (q (w 0x6240c78191004e 0x18c0a2837f0092 0xcec17d837305d6 0xcc1b8837d06f6) (w 0xfb4008800d0012 0x161a08041000a 0x6a40d5814304ed 0x141ab4049834a)) (q (w 0x18e05e811a800b 0x692038c0d501ea 0x1c4174402b8056 0x16401e8067001a) (w 0x94403e4071800a 0xcc01580d5034a 0x1d2049c005007a 0xcc1618117029e))) (q (q (w 0x9c0518071002a 0x1402c80050126 0x27601e80668127 0x19405e81b7000d) (w 0x140498051013a 0xd6c024836080cb 0x4c0db40498012 0x1f40dc80488127)) (q (w 0x1c400a81a50126 0x1402c80670022 0x46a00ac033007a 0x19402c8015004e) (w 0x1ac0094015800a 0xac03380970036 0x10402c80d5036e 0x97416182888027)))) (q (q (q (w 0x6dc04b833f01aa 0xcfc009804100b2 0x160198005002a 0xe6a009c20102f1) (w 0x8fc178401585c6 0xa5c0cf401b85e6 0xf605480948057 0x5ca024c1fd0655)) (q (w 0x722032c19d07ea 0x994197407180ae 0x24e057833480fb 0x2561c381b105f5) (w 0x2760d681b10601 0x27418381af0781 0xe840d982fe813b 0x8ea04ec09d0756))) (q (q (w 0xec20840b383da 0x65412282348177 0x5ec0aa8408818b 0x38607080f081a3) (w 0x1407880270289 0xe740a483ce81fb 0xec06c80f4820b 0x5060ea81ba8277)) (q (w 0x50c0a482050655 0x8540b78222828b 0x5360a88206828f 0xec203803b053d) (w 0xea411f83ac829f 0x54e00280f082a3 0x266061809902f9 0x21a0aac0d704e5)))))) (q (q (q (q (q (w 0x34c043415983ea 0x17c15d811682d7 0x5be012823a80bf 0x44a060c0cd0181) (w 0x7408d405580aa 0x3fc077411381e2 0x5ce194827102d6 0x8140d8814307ed)) (q (w 0x9c4081809f0666 0x8ec161823d03da 0x8400e8321046e 0x35c168802d007e) (w 0xc5c05180a90632 0xcc17a80f70636 0x3d400e82c282f3 0x28c194827102d6))) (q (q (w 0x5f618b831b0632 0x2be12580af05a9 0x6161998295059e 0x73c12d826f0669) (w 0xc8c08b811d0392 0xc840d88185033e 0xfc010801d005a 0xbd407b80d5036e)) (q (w 0xc6c18c83310066 0xc8a0c2c33302f2 0xc6c0af816500be 0xccc07b80ae80bf) (w 0x1dc1208138815f 0xc7a03bc233045e 0x57c02f813982fe 0xae40ff82110286)))) (q (q (q (w 0x38c05782cf055e 0x22404580bd04e2 0xcb405180a1030a 0xc6418b831b0152) (w 0x17c1f8832a80bf 0x2a411681f10632 0x12202fc3170636 0xb3c0448091055e)) (q (w 0x82404f824d02fa 0xccc07b83170632 0x7b407382348093 0x5e4045809104e2) (w 0x28c054831901ae 0x17a04fc31b062e 0x22c13880ff0092 0x244195840f0146))) (q (q (w 0xc5c18d80a90632 0xb1403b405f845a 0x90c19182b102c6 0x50c0c4818f03fe) (w 0x6ac0da81a7034a 0x3fc207833300be 0x3b4138832b01ba 0xc74044808b0122)) (q (w 0xcb405180a1064e 0xbd418b831b0152 0x17e18c822d0066 0x40c0b94077830a) (w 0xc6402f807701bb 0x17e18d83170146 0xc640c280dd0635 0x1de18b831b0146))))) (q (q (q (q (w 0x50c0a2815f0271 0xabc15c81ff0422 0x6c402480af059e 0xcac07f840f0666) (w 0x22c04880bd04e2 0x28418c80770112 0xc6c054832d0146 0x8b401982f5062e)) (q (w 0x42a024c05f0642 0x17e01980e300fa 0xc5c18d80810491 0x7407a407780be) (w 0x12602483308103 0x2a412981ed02aa 0x202044c3170636 0x45408b80890122))) (q (q (w 0x67a040c3170636 0x3fc04040898362 0x17c03b816b04e2 0x12202fc31b0652) (w 0x17c0494049813e 0x25c02480be80bf 0xc6402f83170136 0xc6406a81130093)) (q (w 0x2dc10a405f8636 0x740784077828e 0xc64024831b0222 0x734191408180be) (w 0x42418c409382be 0x842040c0810636 0xa5415c80890126 0x6c4169805f0142)))) (q (q (q (w 0xc5c054832d01f6 0xc6c040810f0662 0x1f4199408980be 0xbd4054840f0112) (w 0x3c40168021006a 0x22c1388121066a 0xc64024810d01de 0x20402f83170146)) (q (w 0xfc07840358636 0xcac04880ee80fb 0x43403e8321006a 0xc5c18c80490102) (w 0x2ca01ac31b00be 0x71c07880910042 0xc5c054803501ae 0x17c18c80490636))) (q (q (w 0x3cc047816a806b 0xfcc136404981e2 0x1040cd405f83be 0x11416681588103) (w 0x3fc08181588113 0x26e16e841a8127 0x105204cc0110131 0x27e07a80f101c6)) (q (w 0x28e1cb8165075d 0x1de10a822500ed 0x5d40a481650791 0x35c11b40af82ee) (w 0x2de00680c08167 0x42a060c267074d 0x2ec04580450066 0x2a403b8045817e)))))))) (q (q (q (q (q (q (q (w 0xd41ae8375068e 0xe940f383a704c2 0x51c05c811881bb 0x312076c0a9042a) (w 0x35c1f1825901d2 0xdd401a835d0836 0x3740f483a901d3 0x9941d340dd83ce)) (q (w 0x83403c40dd81ba 0x3be13083a680f3 0xfc4048824f003d 0xe8c0f3835d068e) (w 0x2640a640f381ba 0xfc40488229044e 0xe9c1ae8035068e 0x79c06e83a301e6))) (q (q (w 0x29605280928133 0xdd406b805901f1 0x3761a3835d006a 0x244079c03b036d) (w 0xd1c1ba835d006a 0x1dc132804481f3 0x37407c81ef01da 0xd7401a83750152)) (q (w 0xec1684045868e 0x3a40f6809100ef 0xd1c1ae803506ea 0x274019841e81bb) (w 0xaa411881df019e 0x9b416c82e1020e 0x35408d40e983ba 0xaf410880a101db)))) (q (q (q (w 0x6240af822f058e 0xc4c02b80710396 0x73c0e981d9073e 0x3741d4815101d2) (w 0xd404c82650756 0x94c02283a506ba 0xe82022c3a706ea 0x422022c0450182)) (q (w 0xd408f831300a2 0xeb4022811d06ea 0x952022c35d01de 0x22c00f405783a6) (w 0x46c058812880e3 0x3061618099822e 0x37617981d305dd 0x1360b0827d0099))) (q (q (w 0xdd2074c3c3010d 0x54a077c2fb035e 0x34c04d40f98082 0x10602080fc8137) (w 0x27a069c0e301c1 0x28c046409f8162 0xdd2046c397075e 0x6b41bc4095812a)) (q (w 0x35407c40a386ea 0x3f613b82ea81c3 0x1f2051c0a3070d 0xfc202407d81b2) (w 0xc241368304821b 0x312087c0fb0256 0xacc168409b8136 0x2ec01a40c581ae))))) (q (q (q (q (w 0x15a089c0330223 0x3d202bc1d305b6 0x7741344027804e 0x35415981b6822b) (w 0x49c00680748233 0x47602c811700ce 0x27409cc0330175 0x4720a1c0e103ba)) (q (w 0xd4089803b01aa 0x4540ee8383069e 0x6b40d28044822b 0x2a4076411d8356) (w 0x394023810a828b 0xa3407a80290116 0xfc06c819100fa 0xc5c01d81188053))) (q (q (w 0x3409c8074807f 0x77401a803b00ce 0x6c0c180ae808f 0x43c15a8151002a) (w 0xa3c1fe8009001a 0xa8c1528067080e 0x5601a81df0076 0xe74082800904ed)) (q (w 0x1ac0f9806701ba 0x540e983ad0076 0x50c01a804700d2 0x45401f8261006a) (w 0x6e0708034802b 0x5601f8145002a 0xfe062803b062d 0x2a40f682610135)))) (q (q (q (w 0x5401f80d70236 0x9dc1774015822a 0x19c0a48009001a 0x7cc01d839f072a) (w 0xd41a480e10286 0xd0400ac0150766 0x11e09582b4807f 0xe2411f81d300ae)) (q (w 0x1140d68057870a 0x1f600a811504c2 0x1f401a81f30081 0x52407e407d807e) (w 0x19c1b98009001a 0x11401a81f30076 0xfc03e837f0052 0xa402281ad002a))) (q (q (w 0x2fa014c03f00fa 0xdda01fc0cb0116 0x42a00ac0150052 0x3d41618033012e) (w 0xd401d80d50176 0x6b408680448053 0x11c02f407d8356 0x4b417d4047847e)) (q (w 0xc440c48069045e 0x11c0e781d90392 0xe0401a823f03d2 0x17e1bf83850712) (w 0x52420e818305d5 0x1041b9806b008a 0x72c188815f02d2 0xd402381cf03b2)))))) (q (q (q (q (q (w 0x17c1bf83850712 0x5403e80150052 0xdca014c11504c2 0x77c06882a305ae) (w 0x6241bf81cf038a 0xa40c981c8808f 0x7ec059405f802a 0x1f606b81170326)) (q (w 0x54014805f0682 0x8dc0cc83d68137 0x2be01a80d904f2 0x63405180470089) (w 0x4540ee8035015e 0x17c04d801500fa 0x5608a82610052 0x54014c0590069))) (q (q (w 0x11c02b8376808f 0x74012811c808f 0xd2023c015008e 0x98400a804700b6) (w 0x8c0b74047822a 0x11c00a81ed00af 0x7408c834080bf 0x604115407d802a)) (q (w 0x83c064821f07b6 0xf5c045813d02b2 0x47411e80f701ce 0x15c11b80f101ea) (w 0x984011801d004a 0x54023805f00fa 0x761a98015822a 0x30a023c0fb0505)))) (q (q (q (w 0x36c0554057819a 0x1f600a838680bf 0xc6204dc2650705 0x4541de40a3800e) (w 0x15606a80548157 0x19a057c40b03c1 0x48c02a400f801e 0x2ce0ed812880ab)) (q (w 0x17408480b101d9 0x32608180f0818b 0x2aa009c1650025 0x3c2055c25f04c6) (w 0xf0c0b580e901c6 0x62c00940cb8116 0xe641da814903ae 0x101c1d38009018a))) (q (q (w 0xf4401a80e100ce 0x104c1e981ef042a 0x2c409183150052 0x2441e580cb0172) (w 0xa408480ab07aa 0xec1974013836e 0x29c10c40138026 0xbdc211834a8053)) (q (w 0x2ae0548214814f 0x2e604b82c3010d 0x3161a082910211 0x72007c03b001d) (w 0xdc02480d50192 0x7741a6800f0066 0x4840928289024e 0xd1406282910682))))) (q (q (q (q (w 0xa4401a400f8086 0xde01d833e803b 0xd4c00a808f036d 0xa14043834b0192) (w 0x34c08d80990162 0xd0401b810901aa 0x3c00e833f069a 0x4a007c035067e)) (q (w 0x3c051803904ce 0xd401d80a2803b 0x10e0278406806f 0x10c03a8033029d) (w 0x3c01a80a3006e 0x3e4077401d803a 0xc441bb80230282 0x12c140805b02b6))) (q (q (w 0x44203815f006f 0x1bc039801902f6 0x55a00cc03b00d6 0xdc011815f01f2) (w 0x1ac00c80c30122 0xec203807300de 0x3c01a8011003a 0x1641b940118146)) (q (w 0xd40338011006a 0xdcc031800e8033 0x16406a80f50022 0xd400883730032) (w 0xd4051803b0146 0x2e40ac8402801f 0x25c06b84130162 0x3c407a829d01c6)))) (q (q (q (w 0x9dc007401181ae 0x5612380148033 0xe2200ec263076d 0xfe2011c311023e) (w 0x79c0f78233019e 0x2bc0c34037845a 0x1600280348087 0x42024c2650785)) (q (w 0x8620b80250042 0xc3417b804706a5 0x24409d81f0804b 0x2d40444047806a) (w 0xe1400f80a9017e 0x28c048804703d6 0x7ac02c805e808f 0xd4023834106a2))) (q (q (w 0xd040108350808f 0x3c0b8814c8043 0x14040404b8122 0x18e048814d00bf) (w 0xd405180470042 0x18a010c00f02e2 0x92023c00f02e2 0xd3c1328267013a)) (q (w 0x18e02c80c0804b 0x8402380330049 0x11c1a080bb006a 0x11c1a080e1006a) (w 0x3ac0314025806a 0x24a031c341006a 0x57c1a9821d0052 0xb640df83e104ae))))))) (q (q (q (q (q (q (w 0xb2408382a1059e 0x18c07a80cf0466 0x2ec07b803305ee 0xc340eb840d03ce) (w 0x6c1a3818b03e2 0xd411680250682 0xd401d802104a6 0xe1c05280be8053)) (q (w 0xb3c09783e1018e 0xdc165810704ea 0x8c02282fb0316 0x7c401d803301ee) (w 0x6dc1298035045a 0x24402f801f0076 0x8401a80250052 0x11a010c035000e))) (q (q (w 0x51403b802383e2 0x8a012c09100a2 0x12a011c0910276 0xbc0d1402983d6) (w 0x7040b3804d0296 0xb2414d82a1037e 0x11c0c5803b006e 0xcc17d8029070a)) (q (w 0xdc40228023003e 0x24402f80250676 0x132011c061001e 0x57420c802f02ce) (w 0x29c014c18b0056 0x441a8806d0696 0xcdc1a18061001e 0xd04028806905ee)))) (q (q (q (w 0xd0400d803b068e 0x28c01080350046 0x8e036834a8037 0x94015c06d06f1) (w 0x28c00d81d30046 0xd200dc0350042 0x70c01a4021809e 0x60c02140218042)) (q (w 0xac011c00f03a6 0x341758041008a 0x5c401a80210012 0xd5c00d837f001e) (w 0x2f402a80868043 0x6dc04e80c901fe 0xedc04680d50176 0x241dd83a1077e))) (q (q (w 0xa60d78028804b 0xbc417282e705da 0x1140e9800f0046 0x1ac03480e100c2) (w 0x14400880670012 0xf401280350042 0x4403381ef00da 0x6c070800f02e2)) (q (w 0x840288069037a 0x8e01a803b006a 0xf32012c03b0069 0x940e980290022) (w 0xe3c1d1800f0772 0xc0c036801b067a 0x28c070802300d2 0xd4030802100a2))))) (q (q (q (q (w 0x21404f40118036 0x35408d8099022e 0x94c01a801100b2 0x4601a8007004a) (w 0x99403e40218072 0xd5c00d802106f2 0xcfa008c0110706 0xcfc08c8011004a)) (q (w 0x4600883410036 0x19a00dc0910029 0x441c44021801a 0xd5400883488047) (w 0x8e0118376804b 0x42200ec1dd0039 0xf12014c16d0166 0xfc41db80150092))) (q (q (w 0xa200ac1f503ee 0x5c409f801d00ba 0x7e40fa80ab001e 0x5c144801506fa) (w 0xd4041808500fe 0x4413183c6803b 0xa2400a801d0762 0x20c042807f002e)) (q (w 0x99c1c940118172 0x6bc08982fc802b 0xe4200bc35906e2 0x2dc05080a90422) (w 0xa641c982ed057a 0x5c032819d0306 0xdc41a180e10716 0x4dc0998131001e)))) (q (q (q (w 0xd41c68359026a 0x4c1c14015802a 0x37c0854013869e 0x9941c340178066) (w 0xbac00680570036 0xa5415181e30306 0xd0401a8357001e 0xd402d8020801b)) (q (w 0xc403a401b8682 0x19c000805304f6 0x6400580090006 0x684016801b05d6) (w 0x52419d8379001a 0x5401a800f06fe 0x1f2000c37704ce 0xe1ab83790136))) (q (q (w 0xd5c00182670025 0x7c00b83f88007 0xc04880350076 0xe04d834106ae) (w 0x261a0835700e2 0x73410980790001 0x11401181bd00b6 0x4040028261012a)) (q (w 0xfc05680090206 0xd041ab80350706 0x9a000c00300f6 0xc04580350076) (w 0x6000834106ae 0x98400940038222 0xd402c8000800b 0xd414080008013)))))) (q (q (w 0x2005c0350076 0x46a006c03501e6 0x3e00080d50012 0x2c00780bd0019) (w 0x3e08d80008017 0x9414580b10021 0x3ac005800f000a 0xd40018009001a)) (w 0x1a80070002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h67 h69 h73 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z2630,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u82 Z910 82),Z3489,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1428,Z3931,Z1428,Z1428⟩,⟨Z2011,(R Z4060 u29 29),Z2011,Z2011⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z2788,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z1023,Z3739,Z1023,Z1023⟩,⟨Z1533,(R Z3970 u15 15),Z1533,Z1533⟩,⟨(R (R Z2195 u47 47) u59 59),Z4115,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z557,Z2968,Z557,Z557⟩,⟨(R (R Z1179 u95 95) u119 119),Z3830,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z4018 u23 23) u29 29),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4139,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z671,(R u128 (R u127 Z3292 127) 128),Z671,Z671⟩,⟨(R u82 Z1319 82),Z3878,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1854,(R Z4041 u27 27),Z1854,Z1854⟩,(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨⟨Z300,Z2647,Z300,Z300⟩,⟨Z917,Z3620,Z917,Z917⟩,⟨(R Z1445 u96 96),Z3939,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2064,(R Z4064 u29 29),Z2064,Z2064⟩⟩,⟨⟨(R u73 Z455 73),(R u128 Z2903 128),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨Z1064,Z3762,Z1064,Z1064⟩,⟨(R Z1552 u96 96),(R Z3974 u15 15),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4121,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z3092 u59 59) u64 64),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1212,Z3840,Z1212,Z1212⟩,⟨Z1763,(R Z4024 u23 23),Z1763,Z1763⟩,⟨(R (R Z2325 u111 111) u125 125),Z4153,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨(R u80 Z804 80),(R u128 (R Z3316 u96 96) 128),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u82 Z1332 82),(R Z3901 u27 27),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1892,(R (R Z4046 u27 27) u56 56),Z1892,Z1892⟩,Z2499⟩⟩,⟨⟨⟨Z346,(R (R Z2726 u55 55) u61 61),Z346,Z346⟩,⟨Z961,Z3682,Z961,Z961⟩,⟨Z1490,(R Z3945 u29 29),Z1490,Z1490⟩,⟨(R u73 Z2106 73),Z4093,(R u73 Z2106 73),(R u73 Z2106 73)⟩⟩,⟨⟨(R (R (R Z533 u9 9) u15 15) u27 27),(R (R Z2934 u59 59) u61 61),(R (R (R Z533 u9 9) u15 15) u27 27),(R (R (R Z533 u9 9) u15 15) u27 27)⟩,⟨(R u82 Z1107 82),Z3786,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3978 u15 15),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2233,Z4126,Z2233,Z2233⟩⟩,⟨⟨Z647,(R u128 Z3116 128),Z647,Z647⟩,⟨(R (R (R Z1256 u9 9) u27 27) u29 29),Z3860,(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R (R Z1256 u9 9) u27 27) u29 29)⟩,⟨(R (R Z1794 u67 67) u97 97),(R Z4031 u23 23),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,⟨Z2330,(R Z4158 u56 56),Z2330,Z2330⟩⟩,⟨⟨(R u80 Z810 80),Z3323,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3915,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1958,(R Z4051 u29 29),Z1958,Z1958⟩,(R (R Z2539 u81 81) u97 97)⟩⟩,⟨⟨⟨(R u80 Z399 80),(R (R Z2750 u119 119) u125 125),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u82 Z1000 82),Z3721,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3964 u15 15) u27 27),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z2160 98),(R Z4110 u56 56),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z545,(R Z2962 u123 123),Z545,Z545⟩,⟨(R u82 Z1120 82),Z3801,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3983 u27 27),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2255,Z4135,Z2255,Z2255⟩⟩,⟨⟨(R u73 Z656 73),(R u128 Z3216 128),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R u73 Z1277 73),Z3873,(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R u98 Z1827 98),(R Z4036 u27 27),(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2345⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3399,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1407 32),(R Z3923 u27 27),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4056 u29 29),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,(R u98 (R u82 Z2586 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z2642 u119 119) u123 123),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z912 82),Z3561,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1429,Z3934,Z1429,Z1429⟩,⟨Z2020,(R (R Z4061 u29 29) u56 56),Z2020,Z2020⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z2805,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨Z1051,Z3758,Z1051,Z1051⟩,⟨Z1534,(R Z3971 u15 15),Z1534,Z1534⟩,⟨(R (R Z2196 u47 47) u59 59),Z4118,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z565,Z2977,Z565,Z565⟩,⟨(R (R Z1180 u95 95) u119 119),Z3833,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1746,(R Z4020 u23 23),Z1746,Z1746⟩,⟨(R (R Z2300 u47 47) u61 61),(R Z4146 u56 56),(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨(R u80 Z752 80),(R u128 (R u127 Z3293 127) 128),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u82 Z1325 82),Z3881,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1860,(R Z4042 u27 27),Z1860,Z1860⟩,(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨⟨Z304,(R Z2670 u56 56),Z304,Z304⟩,⟨Z948,Z3632,Z948,Z948⟩,⟨(R Z1446 u96 96),(R Z3940 u15 15),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2076,Z4081,Z2076,Z2076⟩⟩,⟨⟨(R Z511 u66 66),(R Z2908 u119 119),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3763,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z3975 u15 15),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2223,Z4122,Z2223,Z2223⟩⟩,⟨⟨Z618,(R (R Z3094 u59 59) u64 64),Z618,Z618⟩,⟨Z1215,Z3841,Z1215,Z1215⟩,⟨Z1764,(R Z4025 u23 23),Z1764,Z1764⟩,⟨(R (R Z2326 u111 111) u125 125),(R Z4154 u56 56),(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩,⟨⟨(R u80 Z805 80),Z3317,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1369,(R Z3902 u29 29),Z1369,Z1369⟩,⟨(R (R Z1900 u69 69) u97 97),(R Z4047 u27 27),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,Z2525⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z2745,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z966 u67 67) u81 81),Z3683,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1494 u95 95),Z3950,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u73 Z2109 73),(R Z4095 u56 56),(R u73 Z2109 73),(R u73 Z2109 73)⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z2938 u59 59) u61 61),(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u82 Z1108 82),Z3787,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3979 u15 15),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2242,Z4127,Z2242,Z2242⟩⟩,⟨⟨Z648,Z3177,Z648,Z648⟩,⟨Z1262,Z3861,Z1262,Z1262⟩,⟨(R (R Z1795 u67 67) u97 97),(R Z4032 u23 23),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,⟨Z2332,(R Z4162 u56 56),Z2332,Z2332⟩⟩,⟨⟨(R u80 Z812 80),Z3333,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3917,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4053 u29 29),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,(R u34 (R u18 Z2557 18) 34)⟩⟩,⟨⟨⟨Z402,(R (R Z2752 u119 119) u125 125),Z402,Z402⟩,⟨(R u82 Z1007 82),Z3722,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3965 u15 15) u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2170,Z4111,Z2170,Z2170⟩⟩,⟨⟨(R u73 Z550 73),(R (R Z2964 u123 123) u125 125),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z1156,Z3803,Z1156,Z1156⟩,⟨(R u98 Z1735 98),(R Z3985 u29 29),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2257,Z4136,Z2257,Z2257⟩⟩,⟨⟨(R u73 Z657 73),(R u128 Z3219 128),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u73 Z1280 73),Z3874,(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R u98 Z1828 98),(R Z4038 u27 27),(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2359⟩,⟨⟨(R u82 Z906 82),Z3427,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1413 32),(R Z3924 u29 29),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4057 u29 29),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z2645 u119 119) u123 123),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z914 82),Z3613,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1430,Z3937,Z1430,Z1430⟩,⟨Z2041,(R Z4062 u29 29),Z2041,Z2041⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u128 Z2900 128),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨Z1053,Z3759,Z1053,Z1053⟩,⟨Z1535,(R Z3972 u15 15),Z1535,Z1535⟩,⟨(R (R Z2219 u111 111) u123 123),Z4119,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨(R u80 Z597 80),Z3017,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3835,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1751,(R Z4022 u23 23),Z1751,Z1751⟩,⟨Z2307,Z4150,Z2307,Z2307⟩⟩,⟨⟨(R u80 Z755 80),(R u128 (R u127 Z3295 127) 128),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u82 Z1328 82),Z3895,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1866,(R Z4043 u27 27),Z1866,Z1866⟩,(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨⟨Z334,Z2680,Z334,Z334⟩,⟨Z950,Z3641,Z950,Z950⟩,⟨Z1478,(R Z3943 u23 23),Z1478,Z1478⟩,⟨Z2102,Z4085,Z2102,Z2102⟩⟩,⟨⟨Z512,Z2912,Z512,Z512⟩,⟨(R (R Z1074 u69 69) u81 81),Z3764,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z3976 u15 15),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2229,Z4123,Z2229,Z2229⟩⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),(R (R Z3096 u59 59) u64 64),(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨Z1218,Z3854,Z1218,Z1218⟩,⟨Z1765,(R Z4027 u23 23),Z1765,Z1765⟩,⟨(R (R Z2328 u111 111) u125 125),Z4155,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨(R u80 Z807 80),Z3318,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1375,Z3904,Z1375,Z1375⟩,⟨(R (R Z1901 u69 69) u97 97),(R Z4048 u27 27),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,(R (R Z2537 u81 81) u97 97)⟩⟩,⟨⟨⟨Z353,(R (R Z2748 u119 119) u125 125),Z353,Z353⟩,⟨(R u18 Z985 18),Z3716,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3957 u56 56),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z2151 98),Z4104,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u73 Z541 73),(R (R Z2960 u123 123) u125 125),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u82 Z1113 82),Z3793,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3980 u15 15),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2243,(R Z4129 u56 56),Z2243,Z2243⟩⟩,⟨⟨(R u73 Z650 73),(R (R Z3200 u61 61) u64 64),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R u73 Z1273 73),Z3866,(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z4033 u23 23),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨Z2333,(R Z4164 u56 56),Z2333,Z2333⟩⟩,⟨⟨(R (R u80 Z829 80) u96 96),Z3339,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3919 u15 15),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4054 u29 29),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z2753,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u82 Z1010 82),Z3733,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1500,(R Z3967 u15 15),Z1500,Z1500⟩,⟨(R (R Z2191 u47 47) u59 59),Z4113,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u73 Z551 73),Z2965,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨Z1167,Z3806,Z1167,Z1167⟩,⟨(R u98 Z1736 98),Z4005,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2276,(R Z4137 u56 56),Z2276,Z2276⟩⟩,⟨⟨Z660,Z3222,Z660,Z660⟩,⟨Z1288,Z3875,Z1288,Z1288⟩,⟨(R u98 Z1829 98),(R Z4039 u27 27),(R u98 Z1829 98),(R u98 Z1829 98)⟩,Z2435⟩,⟨⟨(R u82 Z907 82),Z3445,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1423,Z3926,Z1423,Z1423⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4058 u29 29),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z250,(R (R Z2646 u119 119) u123 123),Z250,Z250⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3619,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R Z1443 u96 96),Z3938,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2043,(R Z4063 u29 29),Z2043,Z2043⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u128 Z2902 128),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z1058,Z3760,Z1058,Z1058⟩,⟨Z1536,(R Z3973 u15 15),Z1536,Z1536⟩,⟨(R (R Z2221 u111 111) u123 123),(R Z4120 u56 56),(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨Z607,Z3071,Z607,Z607⟩,⟨Z1182,Z3839,Z1182,Z1182⟩,⟨Z1752,(R Z4023 u23 23),Z1752,Z1752⟩,⟨(R (R Z2323 u111 111) u125 125),Z4152,(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u128 (R u127 Z3298 127) 128),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1329 82),Z3898,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1867,(R Z4045 u27 27),Z1867,Z1867⟩,Z2488⟩⟩,⟨⟨⟨Z335,Z2697,Z335,Z335⟩,⟨Z952,Z3680,Z952,Z952⟩,⟨Z1481,(R Z3944 u27 27),Z1481,Z1481⟩,⟨(R u73 Z2103 73),Z4091,(R u73 Z2103 73),(R u73 Z2103 73)⟩⟩,⟨⟨Z521,(R (R Z2933 u59 59) u61 61),Z521,Z521⟩,⟨(R u82 Z1103 82),Z3784,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z3977 u15 15) u56 56),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2230,Z4124,Z2230,Z2230⟩⟩,⟨⟨(R u73 Z645 73),(R u128 Z3115 128),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1235,Z3858,Z1235,Z1235⟩,⟨Z1789,(R (R Z4030 u23 23) u56 56),Z1789,Z1789⟩,⟨Z2329,Z4157,Z2329,Z2329⟩⟩,⟨⟨(R u80 Z808 80),Z3321,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3908,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1937 98),(R Z4049 u27 27),(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R (R Z2538 u81 81) u97 97)⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z2749 u119 119),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u82 Z998 82),Z3719,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3963 u15 15) u23 23),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z2158 98),Z4105,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨Z544,(R (R Z2961 u123 123) u125 125),Z544,Z544⟩,⟨(R u82 Z1115 82),Z3794,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3981 u23 23),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2252,Z4134,Z2252,Z2252⟩⟩,⟨⟨Z654,(R (R Z3201 u61 61) u64 64),Z654,Z654⟩,⟨Z1274,Z3868,Z1274,Z1274⟩,⟨(R u98 Z1826 98),(R (R Z4034 u27 27) u29 29),(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2339⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3341,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1394,(R Z3922 u23 23),Z1394,Z1394⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4055 u29 29),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z2783,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u82 Z1011 82),Z3735,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 Z1516 32),(R Z3969 u15 15),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4114,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u73 Z554 73),Z2966,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3823,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1740 98),(R (R Z4017 u23 23) u27 27),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4138,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u73 Z663 73),(R u128 (R u127 Z3291 127) 128),(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u82 Z1316 82),Z3876,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1852,(R Z4040 u27 27),Z1852,Z1852⟩,(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨⟨(R u82 Z909 82),Z3446,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1424,Z3929,Z1424,Z1424⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4059 u29 29),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
