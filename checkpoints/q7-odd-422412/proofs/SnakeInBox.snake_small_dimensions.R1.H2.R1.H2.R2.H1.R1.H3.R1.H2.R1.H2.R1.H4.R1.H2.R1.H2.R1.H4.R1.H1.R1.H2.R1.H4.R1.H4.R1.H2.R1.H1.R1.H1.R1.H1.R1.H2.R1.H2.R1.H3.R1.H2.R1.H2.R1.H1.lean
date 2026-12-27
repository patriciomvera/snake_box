import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577650 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13087473688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 15906480269) (lf 132506990739632)) (node (node (lf 14027202705) (lf 11677728814) (lf 14027202705) (lf 14027202705)) (lf 8929061901273685835922) (lf 7852433429) (lf 208914994659388)) (node (node (lf 50031738724379) (lf 133054732320846) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 120410684874907) (lf 3440955)) (node (lf 88858040197222780681601030) (lf 98531217821732469624815622) (lf 127008761233574) (lf 3457387))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 11812593830) (lf 62128917192783) (lf 16309313747)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 48934106488855) (lf 3547567)) (node (node (lf 12550627467) (lf 131956025983066) (lf 12550627467) (lf 12550627467)) (lf 4094124085) (lf 121510733455517) (lf 3293509)) (node (lf 3288670247) (lf 5973352521) (lf 136905372803273) (lf 3277173))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 941365585509941392) (lf 1117027414004498644)) (node (node (lf 10268893331) (lf 131953878499386) (lf 10268893331) (lf 10268893331)) (lf 828762948696850582) (lf 53332287348821) (lf 3178789)) (node (node (lf 10537345169) (lf 16241279077) (lf 10537345169) (lf 10537345169)) (lf 175925887434800) (lf 1585320401457315920) (lf 3408215)) (node (lf 32438747504683) (lf 58829979639883) (lf 15906726059) (lf 3359103))) (node (node (node (lf 918828892453732493) (lf 15436374118) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225878470707) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 7896026202252887867526) (lf 15704342595) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639513) (lf 136903762043081) (lf 3522863)) (node (lf 1482915) (lf 1745097) (lf 1876195) (lf 3539297)) (node (lf 129204361715851) (lf 8634004080183119200394) (lf 1080994218402152652) (lf 117657408552976)))) (node (node (node (node (lf 1597575) (lf 10201333784) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 5302214727) (lf 1990771)) (node (node (lf 1812127763) (lf 128654538260526) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 14295916693) (lf 3187075)) (node (node (lf 10404368996933625331722) (lf 14362124374) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 12685107379) (lf 1810525) (lf 3350935)) (node (lf 96218610196615) (lf 127008023060679) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 26941189365777) (lf 53331750395921) (lf 1099011914909499570)) (node (node (lf 10182981059645284720658) (lf 133053121708086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772796967) (lf 12617996333166656897046) (lf 3490065)) (node (node (lf 1286173) (lf 1876064) (lf 1286173) (lf 1286173)) (lf 499741) (lf 121510666272924) (lf 3342663)) (node (lf 7046832169) (lf 14027399367) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 12282175639) (lf 13826023502) (lf 12282175639) (lf 12282175639)) (lf 101167352037526) (lf 53332287348761) (lf 3309861)) (node (node (lf 352291) (lf 128658296356966) (lf 352291) (lf 352291)) (lf 680003) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 58827831894059) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 5301739527) (lf 16107462768) (lf 5301739527) (lf 5301739527)) (lf 92487031301390908245950482) (lf 8929206034056162730178) (lf 1990875)) (node (node (lf 48932092846089) (lf 16241279043) (lf 48932092846089) (lf 48932092846089)) (lf 101717107875993) (lf 136903761928345) (lf 3309875)) (node (lf 1482925) (lf 1876181) (lf 1892455) (lf 3359079)) (node (lf 8633913991695749628042) (lf 6241755211) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 26941189349415) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 16443482325) (lf 3285391)) (node (node (lf 14698127515) (lf 131955757547606) (lf 14698127515) (lf 14698127515)) (lf 12550824091) (lf 53332555816989) (lf 3473729)) (node (lf 100617059360903) (lf 127008023044231) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 7583703087) (lf 101553901283135817486237712) (lf 66528306159669)) (node (node (lf 117110136316053) (lf 113262180548666) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828646) (lf 119311441748119) (lf 3522841)) (node (node (lf 10478164998020038606860) (lf 16241279072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 103916332548252) (lf 6510338127) (lf 3457359)) (node (lf 11342766217) (lf 14564335817) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 909820593553113227) (lf 14630469667) (lf 909820593553113227) (lf 909820593553113227)) (lf 1080961229026328720) (lf 63227757748243) (lf 1693419988130267192)) (node (node (lf 118209782161559) (lf 14631329882) (lf 118209782161559) (lf 118209782161559)) (lf 3825655849) (lf 53332287332377) (lf 3309863)) (node (node (lf 1400995) (lf 131957099724906) (lf 1400995) (lf 1400995)) (lf 1728707) (lf 8634112179769926238370) (lf 3490139)) (node (lf 90068884532266470469812234) (lf 113813212455051) (lf 7315742797) (lf 85771570872336))) (node (node (node (lf 1216014781417340934) (lf 16644333688) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 133602945179827) (lf 8929206034056095482002) (lf 1794235)) (node (node (lf 14563877015) (lf 117661569302606) (lf 14563877015) (lf 14563877015)) (lf 136901614182553) (lf 51133398278171) (lf 3424567)) (node (lf 1368103) (lf 56630151028807) (lf 1612345848116068390) (lf 3506535)) (node (lf 7315234859) (lf 7315628109) (lf 1657386792527921232) (lf 136349106503696)))) (node (node (node (node (lf 188423) (lf 10940022812) (lf 188423) (lf 188423)) (lf 97318524510375) (lf 1712209) (lf 16443662563)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 1761367) (lf 3416479)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 4094124085) (lf 6510321741) (lf 3178821)) (node (lf 6715398561535624495238) (lf 1646665) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 221195) (lf 11678277678) (lf 221195) (lf 221195)) (lf 3288670225) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 47832447000599) (lf 12483076154) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 118761685926038) (lf 3293467)) (node (node (lf 1261718) (lf 15704342629) (lf 1261718) (lf 1261718)) (lf 175925887434800) (lf 53332555800657) (lf 3277139)) (node (lf 12416524425) (lf 1663051) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 95118293049483) (lf 1876003) (lf 95118293049483) (lf 95118293049483)) (lf 32439284441139) (lf 102158438020455122562727954) (lf 136904835801273)) (node (node (lf 12282159239) (lf 1597541) (lf 12282159239) (lf 12282159239)) (lf 3825639449) (lf 103972048106303450790821912) (lf 3326251)) (node (node (lf 434221) (lf 136355548954736) (lf 434221) (lf 434221)) (lf 1646787) (lf 827491) (lf 3408225)) (node (lf 102815948431499) (lf 120410416439435) (lf 110016382146554406048989228) (lf 100065222246416))) (node (node (node (lf 10035389090457605734408) (lf 13087653934) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 133602945163411) (lf 6241853525) (lf 7852499005)) (node (node (lf 1269787) (lf 15369617486) (lf 1269787) (lf 1269787)) (lf 1116994424494424216) (lf 12765570287955624935450) (lf 3211577)) (node (lf 30239724199943) (lf 56630151012359) (lf 127008828350631) (lf 3342697)) (node (lf 7315365933) (lf 13758980237) (lf 132507057856689) (lf 95667712540696))))) (node (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 1695823) (lf 132506990543024)) (node (node (lf 936845489248239752) (lf 11677769774) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 14564368595) (lf 208914457788476)) (node (node (lf 50031738707987) (lf 136353267253326) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272303001626) (lf 14698569883) (lf 3473723)) (node (lf 88859811084653856798556166) (lf 118211393167559) (lf 1908841) (lf 3539307))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (lf 11745444006) (lf 53331750412305) (lf 16309313715)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 52232641470487) (lf 3383707)) (node (node (lf 14698111115) (lf 133055537627226) (lf 14698111115) (lf 14698111115)) (lf 4094124061) (lf 121510733389981) (lf 3342661)) (node (lf 3825541159) (lf 7047094345) (lf 136905372803241) (lf 3309941))) (node (node (node (lf 5033517067) (lf 1597475) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 1080978823225868432) (lf 1103514964915290292)) (node (node (lf 100615582834835) (lf 133053390143546) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 66526426882133) (lf 3195173)) (node (node (lf 10470228112) (lf 16242221170) (lf 10470228112) (lf 10470228112)) (lf 1597507) (lf 1585320401323098192) (lf 3424599)) (node (lf 58827026571307) (lf 50033081278475) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 3154255883) (lf 15704342563) (lf 3154255883) (lf 3154255883)) (lf 63225610002451) (lf 133605361377491) (lf 136904768684216)) (node (node (lf 1253401) (lf 15705071722) (lf 1253401) (lf 1253401)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3211569)) (node (lf 1417385) (lf 1876169) (lf 1908965) (lf 3162467)) (node (lf 8633913991695816810658) (lf 8634058123378647646346) (lf 1080994218402152620) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 12322848423588720623686) (lf 64329148555347)) (node (node (lf 3422740499) (lf 131953073193006) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 14832836821) (lf 3195139)) (node (node (lf 10537361555) (lf 15369683030) (lf 10537361555) (lf 10537361555)) (lf 12685107371) (lf 53332555817045) (lf 3375425)) (node (lf 127005338443943) (lf 127008023109831) (lf 66527500755017) (lf 3375473))) (node (node (node (lf 13355901063) (lf 10469769244) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 62128917192777) (lf 2007157)) (node (node (lf 99516339626131) (lf 136351656640566) (lf 99516339626131) (lf 99516339626131)) (lf 31339772796951) (lf 12617996333166656798742) (lf 3277077)) (node (node (lf 51131384569883) (lf 15435874400) (lf 51131384569883) (lf 51131384569883)) (lf 103916399665309) (lf 121510263619740) (lf 3424585)) (node (lf 7046897705) (lf 14564270279) (lf 9150666052578913616040) (lf 3424633))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 14429659287) (lf 14362001475) (lf 14429659287) (lf 14429659287)) (lf 100617260679318) (lf 66526426882121) (lf 3326245)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 811075) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 58827831861259) (lf 99740291233316286277107722) (lf 1941613) (lf 3506559))) (node (node (node (lf 5301985297) (lf 16241279011) (lf 5301985297) (lf 5301985297)) (lf 92487031319405306755432466) (lf 8043744303020015894674) (lf 1990843)) (node (node (lf 10330573028832560988180) (lf 16241942642) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614297257) (lf 977398781112287384) (lf 3326259)) (node (lf 1876141) (lf 1026937276964864194) (lf 57731273482279) (lf 3408231)) (node (lf 1417261) (lf 6241787981) (lf 62129722695729) (lf 128652524994576)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 13960339658) (lf 1666395641519816754)) (node (node (lf 5570453523) (lf 12214362166) (lf 5570453523) (lf 5570453523)) (lf 7852171285) (lf 14832803989) (lf 3293443)) (node (node (lf 102814874558611) (lf 133055269191766) (lf 102814874558611) (lf 102814874558611)) (lf 12550758555) (lf 6241869853) (lf 3506497)) (node (lf 127005875364007) (lf 7896134315035445444742) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 132505178595533) (lf 7852679221)) (node (node (lf 954848893111279762) (lf 117660227125306) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828630) (lf 119311441649815) (lf 3162395)) (node (node (lf 14832345229) (lf 16643981408) (lf 14832345229) (lf 14832345229)) (lf 103916332482716) (lf 6376087639) (lf 3490127)) (node (lf 15637749927) (lf 15638077641) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 14631067738) (lf 86321394720907) (lf 86321394720907)) (lf 1080961229026295952) (lf 63228026183699) (lf 1693419988130136120)) (node (node (lf 12282159251) (lf 786499) (lf 12282159251) (lf 12282159251)) (lf 3825655833) (lf 66526963769417) (lf 3162411)) (node (node (lf 1466531) (lf 133056611369066) (lf 1466531) (lf 1466531)) (lf 1859779) (lf 8929260084949279064226) (lf 3539291)) (node (lf 102816082665643) (lf 129207314784459) (lf 7315742765) (lf 9663963152))) (node (node (node (lf 1216014783430606854) (lf 100067235512366) (lf 1216014783430606854) (lf 1216014783430606854)) (lf 102816485367955) (lf 1744981) (lf 133056612221114)) (node (node (lf 119309428007061) (lf 119860592590926) (lf 119309428007061) (lf 119309428007061)) (lf 833265998702641304) (lf 12765570287955625001034) (lf 3473719)) (node (lf 56628003282983) (lf 56630687899719) (lf 1612345298024710182) (lf 3539303)) (node (lf 4094042157) (lf 6241755149) (lf 1657386792527921200) (lf 85772107743256)))) (node (node (node (node (lf 319495) (lf 95667980976156) (lf 319495) (lf 319495)) (lf 96768768688294) (lf 53331750412365) (lf 16443662515)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 52232775721043) (lf 3449251)) (node (node (lf 120409073885339) (lf 15369715802) (lf 120409073885339) (lf 120409073885339)) (lf 4094124077) (lf 53332555702301) (lf 3195205)) (node (lf 8486285992611741450374) (lf 5436416071) (lf 132506789404841) (lf 3424627))) (node (node (node (lf 352267) (lf 12214255651) (lf 352267) (lf 352267)) (lf 7583703081) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 47832446984211) (lf 15369453626) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 118761685827734) (lf 3375389)) (node (node (lf 1286297) (lf 15705350250) (lf 1286297) (lf 1286297)) (lf 21475328056) (lf 12986944728738600517712) (lf 3293523)) (node (lf 15637881001) (lf 50033081294923) (lf 15906726115) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 1335397) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 14429642887) (lf 1876163) (lf 14429642887) (lf 14429642887)) (lf 8120639541) (lf 103972048137830297449857048) (lf 3359023)) (node (node (lf 10773348927599370633250) (lf 136355683172466) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1679555) (lf 860261) (lf 3440993)) (node (lf 129205167038635) (lf 129206509461643) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 14026940557) (lf 113261375242286) (lf 14026940557) (lf 14026940557)) (lf 6863008549520194945170) (lf 7852466261) (lf 7315628093)) (node (node (lf 50029725442067) (lf 126457662455886) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 12765570287405265141786) (lf 3326265)) (node (lf 56628540203047) (lf 56630687883271) (lf 127558852821190) (lf 3359083)) (node (lf 7315234829) (lf 14832771277) (lf 132507057660081) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 5436465227) (lf 132506722107568)) (node (node (lf 1204243) (lf 15369355310) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 14832804051) (lf 3129438)) (node (node (lf 50031738707979) (lf 119861129461846) (lf 50031738707979) (lf 50031738707979)) (lf 1414163272302936090) (lf 14698504347) (lf 3506491)) (node (lf 88859811120682653817520134) (lf 127007486189767) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 62127843434513) (lf 16309182643)) (node (node (lf 15944596496403) (lf 128655075131446) (lf 15944596496403) (lf 15944596496403)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 3211535)) (node (node (lf 14698373275) (lf 136354072559706) (lf 14698373275) (lf 14698373275)) (lf 499765) (lf 121510666338508) (lf 3162439)) (node (lf 2751782921) (lf 7047159881) (lf 9150666052579048063176) (lf 3342709))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 1728595) (lf 1117027413064843444)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135830) (lf 53332287348809) (lf 3227941)) (node (node (lf 1335331) (lf 16643981413) (lf 1335331) (lf 1335331)) (lf 581699) (lf 1859683) (lf 3490135)) (node (lf 58827831877675) (lf 58829174300683) (lf 15772442795) (lf 3408255))) (node (node (node (lf 5301739531) (lf 15704809578) (lf 5301739531) (lf 5301739531)) (lf 63225878437907) (lf 120410953375891) (lf 1121530463204868280)) (node (node (lf 31337759301653) (lf 16107044931) (lf 31337759301653) (lf 31337759301653)) (lf 101717107974297) (lf 136903762043033) (lf 3162419)) (node (lf 1482921) (lf 1745101) (lf 1941733) (lf 3309923)) (node (lf 8633859947400709554314) (lf 1679437) (lf 1067481769849749676) (lf 9664462864)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 114912858300615) (lf 64329148555315)) (node (node (lf 5570224147) (lf 133052584837166) (lf 5570224147) (lf 5570224147)) (lf 3825639445) (lf 16443449557) (lf 3227907)) (node (node (lf 10537361547) (lf 126458199326806) (lf 10537361547) (lf 10537361547)) (lf 102816351084699) (lf 53332555817037) (lf 3408193)) (node (lf 100616656707719) (lf 118211393151111) (lf 66527500754985) (lf 3408241))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 53331750363153) (lf 8121131123)) (node (node (lf 99516339658901) (lf 12482797626) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 12617996332616565440534) (lf 3162391)) (node (node (lf 51131384569877) (lf 15704342624) (lf 51131384569877) (lf 51131384569877)) (lf 103916399599773) (lf 6510338139) (lf 3162443)) (node (lf 11879653543) (lf 15638012103) (lf 1925227) (lf 3449251))) (node (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 63228026216531) (lf 66527500640313)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 66526426882073) (lf 3162407)) (node (node (lf 811043) (lf 133056342933606) (lf 811043) (lf 811043)) (lf 1630403) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 90067113590792198824411146) (lf 120410416455883) (lf 7584194667) (lf 3539327))) (node (node (node (lf 5301985291) (lf 16241680498) (lf 5301985291) (lf 5301985291)) (lf 102816619602099) (lf 8929188018558074372242) (lf 1925339)) (node (node (lf 10330573028832560988168) (lf 16643981379) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136901614297241) (lf 1117012018828214424) (lf 3359031)) (node (lf 1876149) (lf 1630279) (lf 1612345848116297798) (lf 3424615)) (node (lf 3288703019) (lf 7315529805) (lf 62129722499121) (lf 131951059927056)))) (node (node (node (node (lf 873787397950750854) (lf 133051108442136) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719399) (lf 13960339654) (lf 1666395641519685682)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 16443416725) (lf 3326211)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 6510321749) (lf 3522881)) (node (lf 127005338427527) (lf 8486430125394151096454) (lf 108807751488355205353373736) (lf 3506545))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702993) (lf 114912858316945) (lf 8121131061)) (node (node (lf 954862087250813074) (lf 119859250413626) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 118211661586583) (lf 3244315)) (node (node (lf 8117414155484147122316) (lf 15435874405) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094107697) (lf 6376087631) (lf 3244369)) (node (lf 12416589993) (lf 15638143177) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 95117487743115) (lf 786467) (lf 95117487743115) (lf 95117487743115)) (lf 1080961228892078224) (lf 102157552558725185994768402) (lf 1693419987324829752)) (node (node (lf 14429642899) (lf 1597536) (lf 14429642899) (lf 14429642899)) (lf 8120639543) (lf 53332287234073) (lf 3244331)) (node (node (lf 1859747) (lf 136355146301546) (lf 1859747) (lf 1859747)) (lf 630857) (lf 8929278099347788546210) (lf 3318163)) (node (lf 96218878664843) (lf 120410282221707) (lf 7584194637) (lf 10939924496))) (node (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 5973385299) (lf 7852630109)) (node (node (lf 14564139161) (lf 13825212494) (lf 14564139161) (lf 14564139161)) (lf 1116994424628740248) (lf 104575551798932480008470554) (lf 3506487)) (node (lf 30239321546759) (lf 56629748359175) (lf 128108608643239) (lf 3211625)) (node (lf 3288702989) (lf 14027432139) (lf 1657386792527724592) (lf 10200834072)))) (node (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 96768768688294) (lf 44535523155985) (lf 134706483716307)) (node (node (lf 12013756563) (lf 12214599734) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 48934106587207) (lf 3482023)) (node (node (lf 12550627475) (lf 126458467762266) (lf 12550627475) (lf 12550627475)) (lf 4094124061) (lf 6510321693) (lf 3227973)) (node (lf 8486322021408760414342) (lf 5973286983) (lf 136904835915977) (lf 3506547))) (node (node (node (lf 614411) (lf 12215148598) (lf 614411) (lf 614411)) (lf 7583703057) (lf 132505178579089) (lf 134706483601589)) (node (node (lf 47832446984199) (lf 126456320278586) (lf 47832446984199) (lf 47832446984199)) (lf 101717107859607) (lf 118211594469526) (lf 3490077)) (node (node (lf 1286289) (lf 16107044965) (lf 1286289) (lf 1286289)) (lf 21475328048) (lf 1585320401457348696) (lf 3342675)) (node (lf 15637749897) (lf 58829174317131) (lf 130307900334251) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 1876131) (lf 112711552868493) (lf 112711552868493)) (lf 63225878454323) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 14429905047) (lf 15435874371) (lf 14429905047) (lf 14429905047)) (lf 3825541145) (lf 136903762043093) (lf 3408175)) (node (lf 1384611) (lf 1745091) (lf 893029) (lf 3490145)) (node (lf 102816082649227) (lf 8634058124478226456770) (lf 132507057873069) (lf 13087408144))) (node (node (node (lf 114910844559501) (lf 117659421818926) (lf 114910844559501) (lf 114910844559501)) (lf 8929043885775664726162) (lf 5973385237) (lf 208914994790492)) (node (node (lf 32437539397643) (lf 128656685744206) (lf 32437539397643) (lf 32437539397643)) (lf 33539064487979) (lf 14832853195) (lf 3359035)) (node (lf 56628003266567) (lf 98530627489893313900199942) (lf 127558852821158) (lf 3391851)) (node (lf 11879686315) (lf 15906513101) (lf 132506789224625) (lf 102264782405656))))) (node (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 5436465223) (lf 1085497268139327664)) (node (node (lf 5570207763) (lf 126455514972206) (lf 5570207763) (lf 5570207763)) (lf 4094074931) (lf 16443416787) (lf 3162371)) (node (node (lf 10404224881745549475850) (lf 14362083414) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3522875)) (node (lf 100617059377319) (lf 113812943986823) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 3288719405) (lf 62128917192781) (lf 133605898215603)) (node (node (lf 29139004497941) (lf 131953610063926) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 103366625961301253300994070) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 827488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 499757) (lf 121510666338460) (lf 3211591)) (node (lf 3825606697) (lf 99135754527527676485877768) (lf 8855486620552901755048) (lf 3252619))) (node (node (node (lf 11476770955) (lf 1597603) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 50033618231379) (lf 2039929)) (node (node (lf 10268893319) (lf 13825065027) (lf 10268893319) (lf 10268893319)) (lf 828762948696850582) (lf 66526963769431) (lf 3260709)) (node (node (lf 319523) (lf 16644874360) (lf 319523) (lf 319523)) (lf 614467) (lf 63229100089443) (lf 3539287)) (node (lf 32438747488267) (lf 99739700883462732043010058) (lf 15772246187) (lf 3441023))) (node (node (node (lf 3154255879) (lf 16107044899) (lf 3154255879) (lf 3154255879)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 1990891)) (node (node (lf 48932092846101) (lf 16107724912) (lf 48932092846101) (lf 48932092846101)) (lf 136901614297269) (lf 136903762026649) (lf 3277107)) (node (lf 1876137) (lf 1876173) (lf 2007269) (lf 3342691)) (node (lf 8633913990596238000266) (lf 5436448843) (lf 1080994217999302828) (lf 9664503824)))) (node (node (node (node (lf 1597579) (lf 126454038577176) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 114363102478534) (lf 64329148424243)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 14564368533) (lf 3260675)) (node (node (lf 12550643867) (lf 128657222615126) (lf 12550643867) (lf 12550643867)) (lf 12550824107) (lf 6510321755) (lf 3440961)) (node (lf 127005875314855) (lf 127007486173319) (lf 66528037642281) (lf 3441009))) (node (node (node (lf 891803995751907463) (lf 128653330300956) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288719377) (lf 62128917192721) (lf 66528306159701)) (node (node (lf 117108525703317) (lf 13087752250) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 119311441748167) (lf 3490073)) (node (node (lf 10478164998020038606868) (lf 16107044960) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103916332548268) (lf 6510338135) (lf 3342667)) (node (lf 12416524455) (lf 13490512009) (lf 59930565173323) (lf 3506553))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 50033618214931) (lf 1693419988130267224)) (node (node (lf 118207768879239) (lf 14630469699) (lf 118207768879239) (lf 118207768879239)) (lf 3825655861) (lf 66526963769429) (lf 3260711)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 1663171) (lf 133606435250403) (lf 3391835)) (node (lf 90068884478223274941366282) (lf 129206509478091) (lf 62129722712109) (lf 83572547584016))) (node (node (node (lf 5301985287) (lf 16643981347) (lf 5301985287) (lf 5301985287)) (lf 100617462112403) (lf 8929206032956583854226) (lf 1925307)) (node (node (lf 12416393367) (lf 16644595832) (lf 12416393367) (lf 12416393367)) (lf 136901614280857) (lf 1794139) (lf 3408183)) (node (lf 1026919682631073954) (lf 47834058006599) (lf 1612345848116297766) (lf 3457383)) (node (lf 4094009387) (lf 5436448781) (lf 62129454063665) (lf 133050571571216)))) (node (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 1360113478899417126) (lf 13893189830) (lf 1666395090623021106)) (node (node (lf 10403111059) (lf 113261912113206) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 102814874558603) (lf 14630518874) (lf 102814874558603) (lf 102814874558603)) (lf 1548349) (lf 53332555767837) (lf 3547567)) (node (lf 127005875298439) (lf 8486466154191170060422) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (lf 7583703085) (lf 132505178595529) (lf 112434528969722038816768052)) (node (node (lf 1237015) (lf 12483035194) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 118761685926086) (lf 3277083)) (node (node (lf 1269911) (lf 15436914790) (lf 1269911) (lf 1269911)) (lf 175925887434800) (lf 6376054863) (lf 3162451)) (node (lf 15637815465) (lf 15638012041) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 112709673787531) (lf 1335392) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 102158438002440724053245970) (lf 136905641107641)) (node (node (lf 118209782145171) (lf 1876035) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 66526963769369) (lf 3309867)) (node (node (lf 434217) (lf 133057014022256) (lf 434217) (lf 434217)) (lf 11953940565911115726914) (lf 1876069) (lf 3375457)) (node (lf 129204361732267) (lf 129207314800843) (lf 7584194605) (lf 95667175669776))) (node (node (node (lf 3288473609) (lf 11677491246) (lf 3288473609) (lf 3288473609)) (lf 133603213631667) (lf 6241820755) (lf 7852630077)) (node (node (lf 7969822186296669536392) (lf 13825253454) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424628641944) (lf 12765570287955625000986) (lf 3522871)) (node (lf 56628540153895) (lf 56630687948871) (lf 128108608413863) (lf 3309929)) (node (lf 7315267629) (lf 15906480331) (lf 1657386792259289136) (lf 10939990040)))) (node (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 11812593834) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 52232775720983) (lf 3514795)) (node (node (lf 14698111123) (lf 128657491050586) (lf 14698111123) (lf 14698111123)) (lf 499771) (lf 6241755165) (lf 3260741)) (node (lf 8486322024707295297670) (lf 7047028807) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 136905641074869)) (node (node (lf 10256632912558071889926) (lf 128655343566906) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 100617327796375) (lf 1777753) (lf 3522845)) (node (node (lf 1253521) (lf 16108003440) (lf 1253521) (lf 1253521)) (lf 21475295280) (lf 1585320401457348688) (lf 3359063)) (node (lf 1400875) (lf 58829979623499) (lf 15906726091) (lf 3539325))) (node (node (node (lf 918828892453707914) (lf 15435874339) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 118209782145159) (lf 15436636262) (lf 118209782145159) (lf 118209782145159)) (lf 8120639529) (lf 119311441764505) (lf 3457327)) (node (lf 1417379) (lf 1679561) (lf 958565) (lf 3514795)) (node (lf 129205167055019) (lf 8043708269824413548682) (lf 132507057627309) (lf 113259361976336))) (node (node (node (lf 114910844559497) (lf 119858445107246) (lf 114910844559497) (lf 114910844559497)) (lf 8929061900174174208146) (lf 7852499029) (lf 208914994790460)) (node (node (lf 50029725442059) (lf 131955220676686) (lf 50029725442059) (lf 50029725442059)) (lf 33539064422427) (lf 14698569931) (lf 3391803)) (node (lf 56628540137479) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3441003)) (node (lf 12684992683) (lf 15906611405) (lf 132506990739664) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257611e82310fad 0x257e21085310815 0x25861a2834b0ad9 0x258e0a3814d0add) (w 0x104a4b2c3b106d5 0x1da24b3c4170752 0x161449949698f86 0x135c407496b9256)) (q (w 0x1c2a4b7c58512db 0x135c40949718f86 0x104a4b9c959125e 0x1a8438a4975886a) (w 0x24aa4bbc33f0e2b 0x1eaa4b6c94f12da 0x1c3e38789798f5a 0x1e3e3d587ad0f1d))) (q (q (w 0x10524bdc23d067d 0x138c1b5497d8766 0x1b6e3e186da89c7 0x1eac4bfc7ad0eb5) (w 0x260632985410f57 0x1a124c1c5850c9d 0x1ea24c2c6a30f82 0x1f0c3ab49878f86)) (q (w 0x262e3e187c09313 0x15044c6c6850eae 0x26464b487a8931f 0x1d5c4c9c7c30df9) (w 0x252c21787e8932b 0x1c843aa86c8932f 0x266e1ab899982b6 0x15cc4cec69d0edd)))) (q (q (q (w 0x262e4c587a8933f 0x268e4c189a18d0a 0x1bb24d2c7a90ca1 0x12d420b4987930e) (w 0x26a616682c4934f 0x25924d5c1b30b55 0x26be20a89ad87ea 0x1e2a4d8c3f50829)) (q (w 0x26d63e089b38f86 0xdaa4dbc6850bee 0xdaa21ac4350872 0x1d7c354443987a2) (w 0x26e60ef82228d53 0x10524ddc17b042d 0x8c419f49bd8832 0x24842888830937f))) (q (q (w 0x270e3e586849383 0x271634286a10f99 0x10524e3c31d1061 0x10bc2a049c986da) (w 0x14b429789049397 0x241c2998916939b 0x26bc20b49cf939a 0x2314263898e935f)) (q (w 0x209a4e8c8b3116e 0x241440285110276 0x150429f84c709ae 0x275632685f693a7) (w 0x1d5c3c5833f0a82 0xe2c3f449d78e16 0xe2c48e49d98fc2 0x1ec437249db920a))))) (q (q (q (q (w 0x1b960ad82690d82 0x16a24eec0dd0271 0x103a4efc3ad0aee 0xce24f0c43307a2) (w 0xa7c32249e3863e 0x279e012803493cb 0x27a61d483b10975 0x17c43b4c9b30ed1)) (q (w 0x26ce2e685850ae2 0x161432a878f0be5 0x10cc1b549eb8b9a 0x87a4f6c3a9072a) (w 0x27c60eb89ef8486 0x1c2a4f9c29504f5 0x64c2be49f59326 0x27e6272866293ef))) (q (q (w 0x27ee3db87b90eb1 0x27f6466884f0029 0x1d724ffc6a30f69 0x280e3898a018ebe) (w 0x1e4c3984a058a7e 0x1cce3af87328e63 0x1c3234dc69b0de1 0x52378c7b70f72)) (q (w 0x1d32503c1150232 0x28263ab874d8f86 0x1bfa34fc69f0e09 0x1a7c3a84a0b8f72) (w 0x210450388b48d3f 0x214c00a4a07915e 0x44c08b885391a2 0x1ed2089ca070236)))) (q (q (q (w 0x235400a411b8e9a 0x210400a4a0790ae 0x42c0868841915e 0x1aac3c486c6941b) (w 0x103a054c0a902b6 0x1f1c34246ab8716 0x27164e286f68f8f 0x1b7a271c4df09c5)) (q (w 0x14dc48346df8d3a 0x14bc4404a0f8a62 0x217400a4a1190fa 0x47c091801490bb) (w 0x24a4296891a9427 0x285e3e186ec942b 0x1c2a50cc70f0ca5 0x287615a8a1b942e))) (q (q (w 0x1cfa50fc7ad0e85 0x20f400a473f8f86 0x1e4c3e4483d912a 0x1b8635086e09443) (w 0x2452511c1d5043d 0x289e44c8a2585aa 0x22aa514c1930595 0x28ae44e8899098e)) (q (w 0x1eda516c73f0ead 0x6cc0b74a2f8f72 0x28ce16a89329463 0x1ecc3614a35913a) (w 0xb1237cc15b0df2 0x1a443734a3785da 0x5ba135c6c704d6 0xd5a348c90b109e)))))) (q (q (q (q (q (w 0x1a5c36546e78e32 0xa344cc469782b6 0x77411146cb86ae 0x159c31d8a30909f) (w 0x26660a7865f0cc6 0x28c6503852d10a5 0x22ca51cca030679 0x281a51dc8b70a5e)) (q (w 0x12e251ec88103ba 0x54c1654a3f88ca 0x4744294a41829e 0x4e2521c1250242) (w 0xd4425e4a458242 0x47400a4a47869a 0x282c3774a498242 0x293615b83031497))) (q (q (w 0x882527c11f0029 0x1ee43a74a518326 0x1052529c7410e9f 0xe0c20a4a558716) (w 0x24442cb890c94af 0x62c2cd857e94b3 0x227450e833694b7 0x297e166865e94bb)) (q (w 0x15fa530c34d072d 0x64c1114a638326 0x104c1cb804f14cb 0x113448e4397882a) (w 0x25c43e04a67929a 0xca4534c685067a 0x22f418e882c94d7 0x29be194881a94db)))) (q (q (q (w 0x1602538c329105d 0x15c2539c34d06a6 0x1be41714a758b0a 0x21e400a46f9928a) (w 0x290400a4a779072 0x212c00a4a41948e 0x151c496484b9192 0x29ee0ee821e94f3)) (q (w 0x12e253ec9ed0c09 0x66a53fc4df08be 0xecc2d4419b829e 0x9fa540c6030c02) (w 0x1f2a30dc2990c36 0x159c32e47cb8ebe 0xed43024a838ac6 0xfd42214a858762))) (q (q (w 0x2a1e20a84170762 0x223a544c69d0f21 0x245a545c87d098e 0x179a546c82b0a26) (w 0x110a2f3c56507fa 0x194a547c36106ca 0x1f0c3bd4a918c5a 0x17c43c786549527)) (q (w 0x2a5608881388f1f 0x2a5e19181c90609 0xbd617b816505e9 0x1e6a17bc22f067d) (w 0x1f0c3cb479b8f5a 0x2a661c684148f87 0x93a3bdc9710ef5 0x1bc419d424f836a))))) (q (q (q (q (w 0x247254dc68112e3 0x1bba54ec89b02f6 0x1e5a54fc7990f72 0xc8c309868113fe) (w 0x35400a49ff84c2 0x15942f24aa181b6 0x17342c2878e9547 0x26564ca85428f1f)) (q (w 0xcea552c1d3043d 0x27d41814aa78e16 0x14d448b4aa98676 0x1ec43434aab91ea) (w 0x56c00086c1155b 0x2ac63dc8798955f 0xaca559c7c30f51 0xaca55ac613153e))) (q (q (w 0x1ea43778653093e 0x1e5c3cc86a30d32 0xacc4c38652893f 0x127c30a84a30936) (w 0x184c54f82b68937 0x128e12b82c0893f 0x1a1e34486870001 0x150a344c3a914c1)) (q (w 0x282c3b5479789ae 0x1e36517878c8f33 0x18524c3c02b0829 0x47c5034a9f8c5a) (w 0x105c3448412956f 0x2ae60fe81e68d13 0x2aee16982d5102d 0xcec55ec9f50609)))) (q (q (q (w 0x223a560c31f157f 0x2242561c8c50392 0x14c44804ac585a6 0x14c444b4ac79262) (w 0x14c44814ac9913a 0x14c44794acb9266 0xdaa555caab0a5a 0x9841834acd886e)) (q (w 0x1a863508706959f 0x1a02383c62d0d01 0x2012568c51d0646 0x35409c4ad385a6) (w 0x2b5e05b813895ab 0x15ca56cc0d30271 0x15842a94adb82f6 0x264c3da455382aa))) (q (q (w 0x105a56fc30315bb 0x2b7c3404ae187b6 0x42c546882b0646 0x292445b8261140e) (w 0x215e07c885711aa 0x126a524c3d7082d 0x14bc478449b8c5a 0x273c1eb8adf91ea)) (q (w 0xb5419f4ae3941e 0x10bc11985f695cb 0x2ba62c2865495cf 0x2aa2575c69d0e21) (w 0x2bac3c84aa9863a 0x2bae16a88ee8f23 0x2322576c2610c2d 0x2b7a577c8d50a62))))))) (q (q (q (q (q (q (w 0x286c1594adf941e 0x292c1804af18676 0x1e4e3c987809497 0x7fe0ff8205043d) (w 0x2b3a579c1ad043d 0x5ec0e485730f32 0x9841814af58a8e 0x1df63dc877c95ef)) (q (w 0x14c44254af98dde 0x10ec0a14afb940e 0x2bfe243846c95fb 0xc02580c4370829) (w 0x14c445b4b038d42 0x14b445b4b059162 0x47c08e8b07916a 0x2c2e2e585fe9613))) (q (q (w 0x2c36495852d1239 0x2c3e496852d123d 0x2c46495853111f5 0x1cda589c2d51595) (w 0x2c5638c87378f62 0x1cb258bc5830ad9 0xf1c38c872d8f62 0x23bc52743c786ae)) (q (w 0x8bc3f64a4f924a 0x83c1188b199116 0x2c664ae8b189637 0x1a0a58ec1710569) (w 0x95c1624b1f8b9a 0x2c8e01481389643 0x17d2592c09d0271 0x1eb43b64b278b9a)))) (q (q (q (w 0x2ca61c584168edb 0x2cae014802d0979 0x1042596c48b06d5 0xe0c2074b2f805a) (w 0x2cce025821e9663 0x2cd6014802d0975 0x95259bc11f0271 0x6dc2d44b3982d2)) (q (w 0x12f259dc5ff0c06 0x95c1654b3d871a 0x2d060b182f8967f 0x196c331829f0c85) (w 0x85c2b585b49687 0x1e2c36e87810be6 0x1c0c35186990d3a 0x173418286fd0dfe))) (q (q (w 0x94234cc1c90646 0x141a128c25302c6 0xf342084253934e 0x1b7602684128d3b) (w 0x19f42c1862b0cb5 0x1bf63c587b50be6 0xb3437fc5830cc5 0x197c0dd85a68f03)) (q (w 0x1da42b849a78cb6 0x78411147698bee 0x2d1e3c985b6968b 0x66a5a4c34d082d) (w 0x2d2e16582c5035e 0x1fde40087f70029 0x1c625a4c34f1691 0x1c661ab8001155a))))) (q (q (q (q (w 0x2ab612c825f155d 0x2d0a0aec15d0029 0xb2a5a6c65b0ace 0xb341614b4f84ee) (w 0x25340bd888c96a3 0x1bb415982b504c2 0x1a8e19f870b0d46 0x1bb643982d30ff1)) (q (w 0x24b22a8c5610aa1 0x22025a9c8fd0a62 0xe4a5aac87b0a62 0x28e429e4b578756) (w 0x149c1b285289473 0x14a63af87948a4f 0x197a3cac4630971 0xcfa5acc65b0376))) (q (q (w 0x56a50dc2b31436 0x15e42a9426b84d6 0x2d7613782c496b7 0x262e342898b0ca5) (w 0x263429e4b5f8c5a 0x2d8e3a787c496c3 0x143c5b2c68509e6 0xf0c38c4b678a5a)) (q (w 0xea42bf43bb8776 0xca419d43c38766 0x286650c833a96d3 0x16ca2f2c3ff0bc9) (w 0xebc01a4b6b8b9a 0xebe0dc8027804e 0x15025b6c5970c09 0x1c625b7c4ab145a)))) (q (q (q (w 0x18125b8c44f088e 0x2dd61128b738b06 0x2dde170833f0caa 0x18142ff82090bc9) (w 0x18042ef836a96f3 0xe2c25e4b7b950a 0x2dfe28784f896fb 0x104a579caf30445)) (q (w 0x282429e4b818772 0x1c243974b8389ee 0x2e1600083c90d2a 0x17c2294c5290eb9) (w 0xaca2c3c5870856 0x25fc29e49c5938a 0x10842f847438e86 0x63c2cd857c92ff))) (q (q (w 0x2e2620f8540970f 0x1f2e34287cb0e89 0x2d825c5c7c50d09 0x1ee45c54b8d8a3a) (w 0x2e4633e8b8f8f6e 0x1f125c9c50f16c1 0xd5a3e2c7b70f72 0x1d6429e47238e46)) (q (w 0x1dba3dbc7b70f72 0x16142b686851442 0x1bc4341476f9116 0xc7c510c33b0f73) (w 0x2e5e20c853e972b 0x1f063e089890a75 0x1a0a3a2c75f0e89 0x102a3e2c6850f8a)))))) (q (q (q (q (q (w 0x1a843e649898832 0xc1e34283071733 0xc0c5cdcadd0d05 0x21e45094b9d8646) (w 0x1c5c37b4a139072 0x12dc01584b88def 0x2e86176865e973f 0x21ea5d1c3230605)) (q (w 0x1ef43414ba58826 0xada3aec75d0ebe 0xe5425b47bd8dee 0x108429f4ba7973e) (w 0xb401582c89753 0x2eb617586629757 0xb0c16280290335 0x26d64da8684975f))) (q (q (w 0xb225d8c5850ad9 0x6bc3314bb3836a 0x15f25dac59f0afa 0x2ee62cf8bb7831e) (w 0x19f238ec71d06ad 0xe4a5ddc5f10f1a 0x2ef62bd857d005a 0x16025dfc38f0b01)) (q (w 0x196a4d5c57b1356 0xf6c2094bc18b2e 0x2f1620c8b809787 0x2a825e3c7570a7d) (w 0x169a41cc8791072 0x2f263318aa18366 0x13b25e5c62b0d01 0x2f3625b84bd01a2)))) (q (q (q (w 0xcea390c72106ad 0x1f243424bcf85c2 0xf3c21984128f93 0x1a125e9c36b17a3) (w 0x2c541ab47c18f82 0x2f56273865e962b 0x1a123a8c75f0ea1 0x268c4454b999732)) (q (w 0x1dbe3b7888697af 0x14ea5ebcbd7110d 0x2bc24b4bd9937a 0x2f7607c813897b7) (w 0x14fa5efcb990605 0x2d8c27b4be1931a 0x10643e04b638d0a 0x2f961bb840a97c7))) (q (q (w 0x12da4afc37712bd 0x2b743404be78716 0x2fa62cb85fe95bb 0x28625f5c0db0975) (w 0xb4c19f4bed85c2 0xb1401482c297df 0x154e1a9855297e3 0x2d6a0d8c1b113cd)) (q (w 0x5542a849e7869a 0x9fe0a9827e8aa3 0x67a0ccc14f0331 0x159c320419f829e) (w 0x11ae1a8846a8c83 0x1552321c5670c85 0xd341c9455582aa 0x9f60a9827c8727))))) (q (q (q (q (w 0x78a237c35108dd 0x5440f341e382a2 0x7960a881e483cf 0x11a21efc34f07bd) (w 0xd44236446986a2 0x11c61a8847088db 0xa020cec14f0339 0x158c4ef428182a6)) (q (w 0xe561a6839493bf 0x279213dc15304f5 0x159c32249e58ace 0x7a60a881e88c8b) (w 0xf821f1c34f07c5 0xd3c1ee43e1869e 0x26b61a789ac87bb 0x169a2d2c5630b49))) (q (q (w 0x158c2d545a78ac6 0x17862b285e08b57 0x16a22f1c5650bc5 0x54c4f945a98ac6) (w 0x186e0a9861a93e7 0x2ae257fc35115fd 0xd345ab4ab982a2 0x73e0a481ce96af)) (q (w 0xe022c8c55b0b21 0xd1c1e54381868a 0xf261a383c88797 0x164a0e8c14903a1) (w 0x156c2ca45938ab6 0x18de2af86368b2b 0x99a134c14b04d1 0x51c0c042678296)))) (q (q (q (w 0x17662ae85d88303 0x115222cc34908b1 0xd2422b44558692 0x7360a481cc88af) (w 0x60a0c2c1470309 0xd141bf4183828e 0xdf61a2837c86ff 0x15222a5c14d0a95)) (q (w 0x5342a64549829a 0x29fe0628a7e8a9b 0x27b25adc52d16fd 0x21c452749ed869a) (w 0x1b960a586e4949f 0x2e1237cc86f0df1 0x27344e94b7f868e 0xe5e0078396939b))) (q (q (w 0xeea4e9c52f16dd 0x14b45c943bb868e 0x2dc61a48b7096df 0x29f25c1c52d1705) (w 0x1a4c0004a7d869a 0x1a5634a80008d27 0x2345c68b0001 0x1a3c000468d8d1a)) (q (w 0x1a3e360815a8003 0x56a360c6c302b5 0x1b1c0ad46c38d8a 0x56e364815a8d8b) (w 0xd5a363c71b06ad 0x1cac1d343578e3e 0x1a163e68684874f 0x1aba1d3c7ad074d)))))))) (q (q (q (q (q (q (q (w 0x1d7c35e46af8ebe 0x1ac638b86b08d7b 0x1d8a35fc7170d7d 0x1ec439246c98f62) (w 0x1ab63d886ac8e2f 0x1b32359c7b10d65 0x1ec436946cd8f62 0x1a2e3d9868a8da7)) (q (w 0x1b1a360c7b30d81 0x1e9c34646c78f66 0x1b0e3d386c28d1b 0x1b3a38dc7a70e39) (w 0x1e2400046cf8f12 0x1b163c486c48003 0x1ae21abc78906ad 0x1d5439d46b98eaa))) (q (q (w 0x1a4e3aa86928e3b 0x1a9a38fc7550e41 0x1c2436c46a78e12 0x1bae38486ea8db3) (w 0x1a5237dc7090df5 0x53c00a46958e12 0x5860b08014829f 0x520aac1550029)) (q (w 0x54400a4145828a 0x54e0a9801482a3 0x520afc15f0029 0x216c00a4709908a) (w 0x1c9643080148e43 0x52395c86d0029 0x206400a473b90d2 0x1d7e43880148eab)))) (q (q (q (w 0x523b1c8650029 0x1c0b740158faa 0x36006816e800f 0x5ba008c01102dd) (w 0xd2c2a5416f908e 0x15261a585488a97 0x152a2a6c34b0a99 0x15642a4454b8ab2)) (q (w 0x15362ac854c8a93 0x15423c4c8db10b9 0x15842aa47a786a6 0x1eb60d989de8aab) (w 0x5120aac35302a9 0xd0c38441459086 0x1c8646c87208e13 0x1c920b7c8db02dd))) (q (q (w 0x23ac395472591be 0x1cee473873a8e57 0x1d7a3aac8230ea9 0x238c3b1475f91de) (w 0x563ee80148ec7 0x27421cbc003072d 0x130c38f47b19476 0xdb420744c38996)) (q (w 0x1ece1e08be48997 0x18123e6c5cd0be1 0x2a8c10481630b52 0x2e8a40ccb3b0fab) (w 0xcd432848458202 0x28bc3d485f30cfe 0x1f245c589851512 0x340038152908f))))) (q (q (q (q (w 0x21761e8841290b7 0x2e2a430c31d0675 0xf045b248658e9e 0x21b61d0899a90d3) (w 0x21c62c5858d1335 0x236e002809b1695 0x17d2475c9850e15 0xbfc2db49d1936a)) (q (w 0x2d960b882c893bf 0x2a8a5c2c3cd0825 0x2e8e2ff86050412 0x222c5b587930f91) (w 0xc9c34b4be59112 0x1a0c08d84f897e7 0x2fd619185130202 0x1f125fbc6391781))) (q (q (w 0xcf23e2c88b0b9a 0xc7c5e74bf9844a 0x26d64da85f097f7 0x11aa5fec7b90679) (w 0x65c1644bff8136 0x1a543b34c0181b2 0x1e363c6867e9807 0xcf2602c8eb067d)) (q (w 0x1c3c32a4c078e16 0x1c53b4c09867e 0x49a605c00d0022 0x7144cd4c0d800a) (w 0x1f163e28888981f 0x304613c80d30589 0x26a25bcc59716f1 0x8945fe49a984ae)))) (q (q (q (w 0x165c2ff86050b96 0x304e2e6888a97fb 0x21fa4e8c5cd13a1 0x114c1dd4c158cd2) (w 0x46e08d84f6982f 0xcea60ccb8f0d01 0x46c3404c1b91d6 0x19f208dc3230202)) (q (w 0x28bc27986110b5e 0xc5308414983b 0x211430784f6983f 0x282c3a78c218d02) (w 0xc8c4c28b8b0f6a 0x2e42544c238202 0x309e3158610984b 0x1e1a614c71f0eed))) (q (q (w 0x7e43c3c5d90e3e 0x1b043ba85909857 0x15266018548985b 0x266a08dc5130235) (w 0x12e2617c5d70baa 0x18ac32f4c31888a 0x30d634082cd1867 0xc7c5344c3796d2)) (q (w 0x144c0808c209873 0xcfc3c885f69843 0x236e05088da9877 0x30f61b68445096d) (w 0x115a605c8851815 0x741c04457962a 0x1f0621087c08703 0x193c2c8c1ab0b21)))))) (q (q (q (q (q (w 0x32c3fc4b159316 0x32c25c4c3f8972 0x310e30884451883 0xe02622c24b1815) (w 0x14e4363840b0e4e 0x173433e438189a6 0x5044ae89d6988f 0x144426b881b0ff2)) (q (w 0x2614500853f0a82 0x257644784211386 0x12ec25b809b08dd 0x1f5a625c3891893) (w 0x313629f8423027e 0x15ea2ecc7850bb1 0x1fe23c2c3890b32 0x270c50084d7189a))) (q (q (w 0x160c5854c4d911e 0x56a627c64f0cfa 0x31345b04c518ba6 0x314e0688198989b) (w 0x1fe4288813b1035 0x3156626888f09ae 0x1f5c0a08b770ff1 0x28042a084190846)) (q (w 0x1c544bc888f1386 0x144440d86850f8e 0x31544ae888b189a 0x31361c4857a92bb) (w 0xdb462ac0cb0975 0x199c4444c578ede 0x316e01c868698b3 0x60262ec22514d1)))) (q (q (q (w 0x19540d28017055a 0x107c2c583a70ae2 0x21dc44186cf06ae 0x56a00bc9790eda) (w 0x162c145871f064e 0x2d7c327867f0356 0x5c39c84590c5a 0x21dc44185cb0a32)) (q (w 0x2e2c5178979106e 0x1294255808d08ee 0x6061bb87c7143e 0x6961f583e90815) (w 0x1f5c01e80690d29 0x17fc20c843f0816 0x2cea156c83710ee 0xd5e2b488850832))) (q (q (w 0x102c01e80190d29 0xe9c1568356874f 0x2a2c25584a5011a 0x21dc41b887d06ee) (w 0x193c2c1858b0e46 0x5c39c84590c5a 0x11dc0468181034a 0x25e439984a50956)) (q (w 0xddc3e389c3143e 0x257444788771106 0x116200bca8b10fa 0x60625284ab011a) (w 0x23422c83a70e79 0xf82046c4a50956 0xdbc04642ad87ee 0x25e458a408d883e))))) (q (q (q (q (w 0x101c2a043578f8e 0x220c37387370302 0x270c399808d1402 0x21dc41b87c7143e) (w 0x2341f58540811b 0xd5a046c9c31402 0x2e241abc6c70eea 0x220c04685190c5a)) (q (w 0x21f44ae888f10ee 0x280400b85e91516 0x194a00bc5151386 0x1dd4046c64f0b22) (w 0x10844c744598d8e 0x2a2c00b888b0b23 0x18440498454802f 0x7dc19e40938c26))) (q (q (w 0xb6c0ad83270cfe 0xf2a22ac8371106 0x115201ec40b007a 0x193c2c6858b0e3e) (w 0x21dc4418b5f0c5a 0x1f1c4bc86850e2a 0x145428c8b8b145e 0x220c20f842106ae)) (q (w 0x18b428a851910ee 0x223c334888d0a82 0x270c500895d10fe 0xf2e18f867e86af) (w 0x21d42a383810b5e 0x220c33686711112 0x1464267849910ee 0x1ccc049887f0c5a)))) (q (q (q (w 0x2e2c4e1879b145e 0x18b437387370f8e 0x126443b88830a32 0x223c1ab84cf09a6) (w 0x16ca00bc95d002e 0x22321abc3f107d2 0x257443f8669002e 0x1de21c0cb61002f)) (q (w 0x19b443f44558d2e 0x19c418f88748d9f 0x21fc5c58a2f0d02 0x30fa39cc88d0c5a) (w 0x1ce423184bf09ae 0x257443f8a8b002e 0x311a00bc88f0702 0xeb42be43818c5a))) (q (q (w 0xc7451c47398b02 0x25761c884ba8e7b 0x29da58ac70b067d 0xb12062c0cf018a) (w 0xb7c4f140cf813a 0x277c27c4c3f8476 0x311e2e5860693bf 0x1a0262fc3770949)) (q (w 0x17542f84c618c96 0x312e1b08c4a98c7 0x2e8a623c583188d 0x22022ccc35f0b32) (w 0x111430a4017802e 0x28bc4bc8c4e98cb 0x319e13b82c2989f 0xcea634c6970f49))))))) (q (q (q (q (q (q (w 0x14841b54c6b859a 0x18ac32e45238a46 0x28bc19d8681059a 0x14fc3b087590e2a) (w 0x73a5fecbfd0832 0x2ff20e7c6c30daa 0x1cb437346d58b2e 0x30a42c94bfd807a)) (q (w 0x6a41d285150a32 0x17c42fa853f0a82 0x1f244e18a891402 0x28bc5378c3698db) (w 0x206c34287151716 0x30de5b084bf027a 0x1474191875d0a7d 0x147409e881a8ebb))) (q (q (w 0x5c61b84230fae 0x1a5a61bc4230fae 0x1c8c0d3823505b2 0xc7c26a833d0676) (w 0x4f409d87d70ff2 0x147428a85191036 0x1c5461b853f0a82 0x21d44e186851402)) (q (w 0x20dc43b88830ce2 0x66261bc88110fe 0x31be2be857b005a 0xb2c164829504fd) (w 0x31ce06c819718e3 0x31d61c484e10975 0xb3463bc4bf0cbd 0x31ee19d8b6118f3)))) (q (q (q (w 0x29da63ec2cd067d 0x31fe5cf84b901aa 0x11024d6c4831359 0x18042ff81b5188a) (w 0x320e166865c9903 0xdaa642c5a106d5 0x15ea643c4e109ba 0x16746264c898b3a)) (q (w 0x15ec1d58bbc989b 0x13a4273836a9917 0xb1414c864289d3 0x323e2488b42991b) (w 0x2592648c5971782 0x2d0a4b2c48b07f6 0xcea649c3610b42 0xc7c19e4c95863e))) (q (q (w 0x128e16684a2992f 0x32661b083b31685 0x326e34786d30399 0x32763e3879b0c21) (w 0x2ea44454c9f8a8e 0x328e13a82ca9943 0x197a652c5830ae1 0x143c5f04ca785ce)) (q (w 0x108c09e87d69953 0x2234611881b1952 0x19bc43a8c370a1e 0x10845e34c239102) (w 0x32a605b8bdc978f 0x10842e6860b1775 0x21a41e0888b17ca 0x22244468c370a1e))))) (q (q (q (q (w 0xfc2e887189777 0x16e42d9837906e2 0x165c44385470ada 0x1db43be8b5b1776) (w 0x2e2c22584530ea2 0x220c43489c30f8e 0x223400b883710ee 0x30dc28788890782)) (q (w 0x320444543798b06 0x18fc33e85cb0b9a 0x198c1b083650c56 0x26143da8b430cb6) (w 0x222400b8403110a 0x22041bc8c370a1e 0x112c60b43799846 0xde425f8b6e9777))) (q (q (w 0xc7c51c4379986e 0xde61bc8880982f 0x2202611c44d18bd 0x220261bc4bf16de) (w 0x317e4c287570a7a 0x1f2c6114c81897e 0x308e31d8ca68f97 0x1b52653cbb518dd)) (q (w 0xec42cc4cab863e 0x302e2ef8c0a8b33 0xbb43fc84c90a81 0x30de61b8c14995b) (w 0xde2657c4210f99 0x30dc1bc4cb18cce 0x19f420c8b0a986f 0x143c3ab87b50a76)))) (q (q (q (w 0x2f0431589851617 0x5c3e0888b0b2e 0x1f06440850f186e 0x222c3c58caf18b1) (w 0x5c2c18597130a 0x102a659c88106f2 0x24422b841f073a 0x21a42e88b5b08ea)) (q (w 0x19f433388890782 0x1ccc3a8865b0c56 0x220c4c289c30f6a 0x5c1bc860910ee) (w 0x1f04440850f186e 0x11145d347c19966 0x328265ac88910d2 0x26143ab88810a1e))) (q (q (w 0x16843338cb49943 0xde420188791942 0x22042878c37002e 0x2f1a3e0c7c110fa) (w 0x2f1e4c288810a1e 0x102c23a839d08ad 0x6d46224ca18a76 0x106421186070fae)) (q (w 0x17445ad80911942 0x32c444483c110d2 0x19f42e58bc71116 0x196c331862b0c76) (w 0x1ed439987510f82 0x220c4c289c30eae 0x5c1bc860910ee 0x1f06440850f186e)))))) (q (q (q (q (q (w 0x106c01c801b0e31 0x2d6c223844f083e 0x143c1e088690f66 0x31644e187510e66) (w 0x221c3b683770ae2 0x220c2c18cb30f8e 0x22041bc883710ee 0x30dc32d8016888f)) (q (w 0x17fc24e8988802f 0x1ed433e85cb1616 0x21a42e6888b0a1e 0x19f465888890782) (w 0x1ed439980170c56 0x220428789851386 0xde460a87c1088e 0xde6192833a802f))) (q (q (w 0x132a223c54f1899 0xc8c61044cb8772 0x262642e836a8f83 0xdaa585c3d70825) (w 0x5c5d24bc78bb6 0x30561c5857a974b 0xf1a610c4bf16c1 0xd541bf43c78086)) (q (w 0x22434a8b7f0e52 0x13cc27b80210082 0x31fa1aac4a9094a 0x151c2b64b7f888a) (w 0x1aac61bc36d110e 0x30dc25b4c45881e 0xee45b3844517ce 0x2dfc5b34c37988a)))) (q (q (q (w 0x21ec5d283b907b6 0x30dc62cc889002e 0x1db42c1801710f6 0x197a61bc88d0f8e) (w 0x1b043714c7f8c7e 0x173462c423f847e 0x19f42e585ff1116 0x196c31589850f6a)) (q (w 0xee420b46e3986e 0x3166243836a986f 0x1b8c650c41917c1 0xf22371c8811902) (w 0x14fa1e4c6e70e5a 0x220c2d683c907ce 0x66a396c04110ee 0x222a658c5a30b2e))) (q (q (w 0x1f362c185970f9a 0x1f343318cad194d 0x160c1bd856c8f9b 0x18ac047865b0d0e) (w 0x32b62a386110c2e 0x106465687cd110d 0x15541df86e7174a 0x220c43c872d1112)) (q (w 0x131400b883710ee 0x26143c587570982 0x2d843e3879b0eda 0x13cc27b80410772) (w 0x223422689c30ea2 0x320444086e310fa 0x5c524887a8dc7 0xf345cb8c448e5b))))) (q (q (q (q (w 0xdac2c187570eda 0x313460a89850f8e 0x116c39688890aaa 0x21e443e8be70716) (w 0x5c43d888d110a 0x30962648c248e5b 0x1f12367c6e30d9d 0x329a622c597063e)) (q (w 0x1a5a626c66305da 0x7cc3198ca78476 0x109c2f9867d0e46 0x165c44587c50b9a) (w 0x13243fc8c4d0b06 0x21dc44184c50982 0x1e2c3e687b5106e 0x2d8444489850eae))) (q (q (w 0x21e439686cf0aaa 0x21fc640888d1102 0x2e8c60946cf8dc6 0x2d0c31583650cfa) (w 0x1cb644488850cb6 0x21cc01b82630d29 0x34441c87290c2e 0x12dc25d837d088a)) (q (w 0x15bc1b6839d0046 0x21f441b88770ada 0x160c4e4856c8e53 0x151c00b887b0e5a) (w 0x1f1c3b689850f6a 0x221c336888d1112 0x26143ab8b9710fe 0x320444086e30d9e)))) (q (q (q (w 0x18ac16686608d9f 0x199631586648dc7 0x12a4252802106fd 0x1cb65458b6086ff) (w 0x13ca1aac44d06a9 0x2e941dc83db16fe 0x270c3a8801710f6 0x1cb44e18a01172e)) (q (w 0x21fc36788811842 0x1d64627875a8f9b 0xd841c18c4896ff 0x1f3633687cc9827) (w 0x135c25d80c50ff1 0x27ec34040c5897e 0x1fe40018c529843 0x12fc26b80c50976))) (q (q (w 0x25e4316864e818b 0x295420c853b0eb6 0x16042c181b3018a 0x223c440838b182a) (w 0x1f342aa888d0d9e 0x31600b887b10f2 0x222c4c287b50701 0x2dfc29e4c4f9112)) (q (w 0x2f8c4468c4f0c5a 0x223c44080c51516 0x14f2062c7cd0d9e 0x1c9c1be47ab8f56) (w 0x18bc2b786c70046 0x2f5c2c2842b084e 0x21dc441888b0ede 0x1f1c3b68887002e))))))))) (q (q (q (q (q (q (q (q (w 0x172c5c085b28edf 0x221420a83831676 0x21ec29d876f16ff 0x26143ab8547002e) (w 0x223c4438b8b0efa 0x151c62b476f8932 0x1fe425f888d110e 0x21ec3b78b7f09ae)) (q (w 0x2e2c3be8547002e 0x1dbe446888f110e 0x1fe439486491885 0x106429d84bf09ae) (w 0x151c00b84990ede 0x1e6c3b689850eae 0x223444788870f8e 0x17cc0f685b48e53))) (q (q (w 0x1c7c0d1815b0b9e 0x18bc31886550ade 0x2f5c2c2842b084e 0x20dc43b88831116) (w 0x26143d4878b0a8e 0x2e2c3be87c70eda 0x10c38c45cf910e 0x172c2d985b507ce)) (q (w 0x7c2c1858b0bfe 0x12ac2b6844908a2 0x2f641b68573094a 0x2a2c29d84190b9e) (w 0x21dc441872910fa 0x151c00b887b106e 0x270c3a289850eae 0x2e2c3be87c70eda)))) (q (q (q (w 0x2234444888f110e 0x173e36387268a77 0x22043e680c50a75 0x8dc65340c58d9e) (w 0x16340bb856e8a77 0x18be14286e48b1b 0x1b3e38f87a30c6d 0x2952372c3831379)) (q (w 0x18646264729972e 0x13243fc8c450cb6 0x21d44c6872910fa 0x21ec25f866b0cce) (w 0x1b3a394c88f002e 0x19f44ef847b077e 0x1ed43a8877d0b0e 0x270c5c583210f16))) (q (q (w 0x22242e687c5130a 0x19a4333887510fe 0x182443b88830cd6 0xefe39488871116) (w 0x1b3a394cc690c6d 0x103a3b7c29108f6 0x35c25c47a3875a 0x1dbc33e47cd88ce)) (q (w 0x199c062476f8d06 0x3141df8c5e931b 0xe2c62a43bf9102 0x1fe425f801710f6) (w 0x2a2e3238a8b09ae 0x6842b8801d06f9 0x1c7c363815b0e4e 0x19f421381f30c6a))))) (q (q (q (q (w 0x1ed43b685f10be6 0x26143e387c50f16 0x220c4c688890b9a 0x131c269883710ee) (w 0x221c2c28017099e 0x222c4408c5f1516 0xf3c4ba43bf877e 0x1c9e1fb85fe8c6b)) (q (w 0x1f1621985970d56 0x2b324c6c3f70825 0x187460a4a8b8866 0x2dfe2cb8bc117ce) (w 0x12e432f82bb0c51 0x2e8a5ebc45d0c72 0x2f661b584370b42 0x12e2598c4371661))) (q (q (w 0xf4441c8a7708ce 0x6d460548398826 0x17fc3028ba30c76 0x2f8e2cb8bc10cc6) (w 0x104c60f866907c5 0x2f62605cbd906c2 0x1f345eb8a7710ba 0x2dfc43c8551110a)) (q (w 0x12fc54c888f0cce 0x20e242ec01710f6 0x5c43d84bf1532 0x19ac04c89f29073) (w 0x27ce25c865f0c52 0x20e45ec845d0c72 0x199c2a8888510ba 0x223c25f8b7f10f2)))) (q (q (q (w 0x27ca41cc01710f6 0x2f6422e863917ae 0x199c2a888390866 0x21ec442887916fe) (w 0x20e625f888f002e 0x21d4082801b0d29 0x15c441b88770cd6 0x17fc227849d0b06)) (q (w 0xee41fb84f309f2 0x2e14209872310fe 0x131443b888307ca 0x302c443887d0982) (w 0x270c3e387510eda 0x221443c866717c6 0x21ec44784bf1072 0x220462f8ca1002e))) (q (q (w 0x1812227c3bf018a 0x1174545449d836a 0x221443c8be714aa 0x277c1dc8ba49073) (w 0x106459d85cb0d06 0x1d3c32388850a7e 0x14fc3728b8b0efa 0x22244c287570f6a)) (q (w 0x19a4333887510fe 0x5c43d88390cd6 0x1f561fb87d48dcb 0x2e8a396c6470e59) (w 0x1f5459d47278e4e 0x20e606482c48fab 0x217620a83ad1745 0x221621b835f0cce)))))) (q (q (q (q (q (w 0x220464086e50e59 0x31622783bf018a 0x1d5c39f874d06a9 0x161c1e343558a7a) (w 0x2f943be8a890b6a 0x220c2a38b8b0f92 0x222c2e6801710ee 0x131c2a043bf9112)) (q (w 0x113e2cb8c14878f 0xf342b685831745 0x1b9620a841306da 0x1cb620c8b851745) (w 0x15024dec36d1379 0xe3c20b472d8e5a 0x193c1d1845893bf 0x27ce3ab87a90a82))) (q (q (w 0x2a6618f826115e1 0x2dc06e88730dda 0x21d408881390276 0x131c63646ed8ce2) (w 0x26143ab842f1396 0x220c44583bf0b9a 0x12aa1dfc88910ee 0x2cee1b6888b95ae)) (q (w 0x2cec50f875b0e59 0x21e42aa85970af6 0x44409e87d7077e 0x147440d86ed10fa) (w 0x21fc336801710f6 0x143c28a8519111a 0x222a396c881018a 0x220c3278459073e)))) (q (q (q (w 0x105222cc56910ee 0x28042a084191676 0x27cc39f84590f5e 0x15a4396888f0c5a) (w 0xefc2f488771106 0x21f4088813d0fae 0x21ec28e881b0dda 0x223443f866d002e)) (q (w 0x31428785150a32 0x72c2dc44599102 0x150420c86e48397 0x26143e387570eda) (w 0x222422c88870a8e 0x21f409e87d7077e 0x21ec28e881b0dda 0x223443f866d002e))) (q (q (w 0x31428785150a32 0x4ec3fc40179102 0x1bb443e80170992 0x206c287887f111a) (w 0x19a444080c50a3a 0x2204062850f10fe 0x65c1c7857e802f 0xefe1c78414818b)) (q (w 0x2f9a22cc48308dd 0x1bb61c584bb0136 0x1cb604f809716f9 0x1ebe2bd83b51355) (w 0x198a40dc7450f39 0x322243cc59f05e2 0xff41b5487b870a 0x19542f7833e9117))))) (q (q (q (q (w 0x28044bc870b0a82 0x27ce4e187c7130a 0x12a2294c5290bed 0x138c62a4b3b889a) (w 0x11342524b7f8716 0x26864d08654970b 0x12b250cc62d1431 0xc12529c4f314a6)) (q (w 0x1bac391469f8d3e 0x1a84182426784ce 0xdac1ff85fe8dd7 0x2f5e2cb857a974b) (w 0x190a5a1c6691685 0xa8432e4be3891a 0xb24069827e97cb 0x14a42a04c0b8586))) (q (q (w 0x310e08084f68a53 0x3116014809b029d 0x12ea626c0db0271 0x1b4c0e84c4f871a) (w 0x4f43ec46d38d1e 0x305e2878c1698a7 0x11f414680870151 0x13dc0d381f501ce)) (q (w 0xcec19e8131025e 0x1d5c38a86bf0e9a 0x1b2a043c31d0ec2 0x69c0fa83ef08fa) (w 0x20f2054c131025e 0xb8445540e78216 0xb7c145815a83eb 0x32c3fd428d83f2)))) (q (q (q (w 0x143c5028c9688fb 0x28ac26b847c8d7f 0xc8c341447d9156 0x28160df821e8d97) (w 0x140420b4c55860a 0x317e59e838d18af 0xe3425d8483135d 0x4340734c69967a)) (q (w 0x1ee63dc8c9681cf 0xde23c8c791164d 0xa3c340437985b6 0x1a3a636c3250676) (w 0x325a640c2270456 0x328618f8c89957a 0x13d629f8a0909e9 0xcea39ec5110e79))) (q (q (w 0x56a504c31905b2 0x198a653c2270456 0x32b601383af037a 0x301e4c2831d180d) (w 0x2284008800d1079 0x32d631686109967 0x32ca5c1c5111705 0x92410f4cb3800e)) (q (w 0x32e62fd821e996f 0x4e265dc5fd0441 0x32fe08f8cbd8182 0x33062bd86690aa9) (w 0x330e579819d0445 0x88a662c02d0445 0x3082663c2211572 0x9241104c218c5a))))))) (q (q (q (q (q (q (w 0x332e0c5857c9993 0x2ffa666c5c10c05 0xfd41f14bff8906 0x48408e883c999f) (w 0x32ce4508cb299a3 0x302611885851811 0x161432a89910ae1 0x6cc0ce499185c2)) (q (w 0x3356035889699a7 0xdaa66bc101152d 0x13944044385870a 0x88a66cc2d3146a) (w 0xe342084cdb82e2 0x264c3da8ad099bb 0x323e647865a95a3 0x103a257c4af135d))) (q (q (w 0x27b44c44cdf886e 0x338614c827c9313 0x338e25b8c450975 0x2a02672c671116d) (w 0x2ad2673c1630486 0x2c5a674c62d05ae 0x18ac379865b133a 0x20aa55acab50566)) (q (w 0x142429086810646 0xf8633683e0962f 0x2caa675c0d5166d 0x4e40928cc70a02) (w 0xf541e98afb01b6 0xf4e5558adf19d6 0x2cac1eac66d198d 0x33ac0918afb024a)))) (q (q (q (w 0x2aac2818adf1556 0x2bc61698af099db 0x2dc677c261063e 0x2b245558669158e) (w 0x4e4065880901ba 0x2aac6728adf19da 0x286e1698a1a99cb 0x5c4678ca1d067d)) (q (w 0xb4c53d8223044a 0x22744048a07147a 0x37406d80cb01aa 0x12ea679c20f016e) (w 0xe3459e8cf588b2 0x2c240908a0719ef 0x19ac4e78cf30272 0x33ce45b8ce50ce2))) (q (q (w 0x54a67cc0db140d 0x4fc2214cfb8132 0x64c551860101c2 0x87c11081d50aee) (w 0x297267ec3a914c2 0x15f40b88193146a 0x2045478bc10bfa 0x120c18f8cfd044a)) (q (w 0x11b45308aff06ca 0x281c05b8cf3096a 0x297646a85550752 0x32407782810549) (w 0x90c0a1800d0666 0x2bfe0408a8f048e 0x151c32d8ce91265 0x22744958cd304c2))))) (q (q (q (q (w 0x32c06e838b1012 0x124c57f822119fa 0x2594291852b0922 0x24c452e850707f6) (w 0xea43368669125a 0xf6409184170826 0x339446a8929140e 0x297605b8cf305f6)) (q (w 0xa420b8ae3198d 0x2bfe00180db0056 0x330c54785fd1981 0x33f620a8ab90102) (w 0x20ac15b83231495 0x13f4498813504c2 0x79c10081ff0cd2 0x235467e821f037e))) (q (q (w 0x227404b8095016e 0x2b8c663817101a6 0x2bfc52e800b01aa 0x8066728cf305f6) (w 0x330c0ce816303cd 0xecc66044fd998e 0x24a420a820106d6 0x2b8c27e83cd11aa)) (q (w 0x297400580d301aa 0x339467982fb15fe 0x87c1128c968403 0x24bc2e685b7037e) (w 0x285c3c9870b1746 0x24c413082b70de6 0x8042bb840d0cd2 0x24b4663817109fa)))) (q (q (q (w 0x2dc1dc8ae3079a 0x34c44e80d50016 0x33cc17d8aff14ba 0x28cc24d420199ca) (w 0x15dc1308c8f1266 0x25945308cc71262 0x141c1d4866d0cd2 0x227410084170826)) (q (w 0x25c04d80d3120e 0x2bfc52e800b01aa 0xbec67288d51252 0xbec1ea420199e6) (w 0xb4282841687ab 0x47c503849b87aa 0x339410081390246 0x12c27e420199e6))) (q (q (w 0x333c20a4a4b9986 0x25d40a14a5d882e 0x2bf4497497581ea 0x15cc4b487a915d2) (w 0x24cc31489310a8e 0x25d41b58c87091a 0x5c446a8929081a 0xe2c586838306da)) (q (w 0xb3410089cf19ca 0x20a571c4bf01ea 0xb9c0a180110482 0xf8c1b283f909da) (w 0x3d40138ae30826 0x27c0c382c50972 0x1544525810b013a 0xe341c58383029e)))))) (q (q (q (q (q (w 0x339446a892914ba 0x8044e78cf305f6 0x50a571c92d0272 0x186c32e4ae985da) (w 0x1da44b58ae9058a 0x186e112892f0b4e 0x137c05882e501ed 0x27b41218143001a)) (q (w 0x67458680330c36 0x2bcc1b6838b0102 0x10644f48417043e 0x43436e804d0096) (w 0x5c457180030016 0x33cc17d8ce51252 0x2c609c8201139e 0x2b8e111804b198d))) (q (q (w 0x4e467982fb0162 0x279c2fd85c88163 0x5c420c86670c36 0x674586808106da) (w 0x105c10f8af30716 0x1340258b4513d2 0xc005810d0dba 0x273c67982fb19ca)) (q (w 0x186e05881390402 0x24bc64389911265 0x20240a182490c6a 0x12e41b684bf01ea) (w 0x2c3466182c5097a 0x1cb4085809d013e 0x339446a8929029e 0x2c409c8201139e)))) (q (q (q (w 0x2bf610f81710c36 0x10544d6c9ad0975 0xe3459e84171983 0x10ec4c8892e999f) (w 0x137440489330286 0x12fc1b6817114fe 0x13944b5876899fb 0x18d43f28143047a)) (q (w 0x33f44f6836b125e 0x42c0b880b10832 0xdb425c872d161a 0x53c04f84bd0706) (w 0x235430d8929199e 0x8044e78ce50272 0x186c2e384128c37 0x273c66780b115fa))) (q (q (w 0x2c64948ce50402 0x88c11281bf1941 0x4e407c80b10442 0x174c33f40b199e6) (w 0x1a3c315861b8636 0x97c49886870c52 0x5fc12b826104b2 0x28bc15a82b302ee)) (q (w 0xcfc385870d142e 0x12d4586855105a6 0x13c49684170716 0x8841118b45044a) (w 0x215449388d511a6 0x22740658809016e 0x354503803701ba 0x2c457f8201139e))))) (q (q (q (q (w 0x2bf66728cf305f6 0xad450b870b1929 0x2024672c0b705a6 0x273c06e889d0196) (w 0x5c467980b10402 0x287419d40b195fa 0x287618e82d30403 0x12f425c83ab0729)) (q (w 0x2aba679c46515fb 0x140c5954cfd83de 0x494458800307aa 0x14bc47880db0272) (w 0xf5605885311556 0x2dc0658a1b1005 0x212c112804b0272 0x23c467582210446))) (q (q (w 0x2aac058852f0a62 0x33fe563826107aa 0x14c467f86711161 0x2aac3348aab0162) (w 0x48c08f8afa99ff 0x1e4464b4afb9556 0x34062178791847a 0x2a465658b131521)) (q (w 0xfec5bc8cd30bfd 0x321c1e9850707fe 0xadc50b87a91522 0x23e43348ac704c2) (w 0x5c41538aef1556 0x12c425f80b719fe 0x2c4297853111e2 0xf4e1ea8afb0272)))) (q (q (q (w 0xffe56584d71521 0x2e8c25b8577174d 0x2aac1b5844108b6 0x165c6694a9195de) (w 0x324c54883651686 0xadc50b87a907fe 0xf4c3348ac704c2 0x5c41538aab11f2)) (q (w 0x32c40180b719fe 0x23c41ea8afb0272 0x2c429888b10a5e 0xf4c68088fe87a7) (w 0x2c429888b10fbe 0x287441243d396a6 0x200c45883d3027a 0x2dc29788f10196))) (q (q (w 0x2bec67f81710272 0x19b4058853107aa 0xf4e55586711556 0xb221eac191198d) (w 0x33b409c43ff8326 0x23c41e98ac901ba 0xf4e05885310a5e 0x110c23683fb0a0d)) (q (w 0x2042be85fd151e 0x19b433482210aaa 0x104c1d48a610326 0x23344fe83d9082e) (w 0x14bc06e80d301b2 0x2a461e981390162 0x1e442be85fd1221 0x1f8451d86690aaa)))))))) (q (q (q (q (q (q (q (w 0x2c42978a61121e 0x105c1d48419001e 0x104c1108081168a 0xf4c11181dd07b2) (w 0x22ec1308a1a9597 0x148c4a1880d1142 0x19a425a85070286 0x2040ee8acb0196)) (q (w 0x2dc1108223044a 0xea40078a910272 0xf4c1ec84170826 0x80655d8200901b) (w 0x228c45382e10f1d 0x22ac23e88a50ff6 0x23144d988c08f1f 0x80418f8a6d117e))) (q (q (w 0x148c64786010f1e 0x75410c81670bca 0x674338850703c2 0x12d42598cc319a6) (w 0x2dc06586690716 0x10641b6800f0272 0xf6420b84130752 0x18b454d420182e2)) (q (w 0x147448a8a25063e 0x209c3318a3b1226 0x3bc2bb86710cd2 0x384530813b01e2) (w 0xea440682011132 0x2c1ec84170826 0xf4c09c80b10a5e 0x19c445942019522)))) (q (q (q (w 0x1e3a406c31f0f1f 0x2dc4068af104c2 0x3044028a911132 0x244c09c820113fa) (w 0x1e3e33480b10a5e 0x20360a8814f0445 0x2d24100878f19d6 0x19c457f420187a6)) (q (w 0x8061e981390402 0x47c406849b1475 0x80409281231692 0x203457f8c5f07a6) (w 0x8040928123023e 0x333a100c3d31692 0x20c0a1449b81b6 0xb141fc80f5075e))) (q (q (w 0x171c27e83e31572 0xb9c52743af881a 0x90449080111322 0x3d40a188070492) (w 0x330c10f8171058a 0x12fc1d7822315e6 0x2c3425e84b906da 0x1cb4085809d013e)) (q (w 0x4e4521804d10a6 0x246c29789050936 0xf4c058852d0402 0x20407a8142875f) (w 0xfe6661821f058a 0x50c4c8843b1241 0x105c4ed836d0826 0x12e425f810b075e))))) (q (q (q (q (w 0x24141e98139013e 0x2c429688070a5e 0x25d46438a4f0402 0xb2c162817101ea) (w 0x27404f84b91692 0xebc42981390216 0x246c29789050936 0xf4c058852d0402)) (q (w 0x2b3c28e899489fb 0x226c52586671246 0x3e41fc81bf09fa 0x105c1c58a43116a) (w 0x2741d784130832 0x12e425f810b1052 0x246c24d8853013e 0x80448283d30272))) (q (q (w 0xfe6058852f0a5a 0x1da227ec0810285 0x10cc49289210b0a 0x2d2427e84e309ca) (w 0x43420c89db06da 0x246c2978905082e 0x5c4058852d0402 0x12c10f82250446)) (q (w 0xebc209813907f2 0x3dc0a144e387a6 0xae4312827f052e 0x88c086800b1486) (w 0x204019838b1986 0x105c1c18413043e 0x2bcc48d849b075e 0xf4c09c83f90096)))) (q (q (q (w 0x80448284e30972 0xa5e058852f0a5a 0x90c2b885851241 0xb94385800d12d2) (w 0x2ba40a18925067e 0x20414b82c5059a 0x330c10f8171044a 0x434025822315e6)) (q (w 0xdb44ed838b07f2 0x4e41d784170826 0x246c29789050936 0xf4c058852d0402) (w 0x13c594819c852f 0xae6110821f035e 0x104c1c5804f1985 0x314433f43af882a))) (q (q (w 0x5dc0bf8693063e 0x28bc31482b50c56 0x1c2c3868923142e 0x95c12c826104be) (w 0x24641698a1b067e 0x201c05b88cf10a2 0x2c3401b889b0196 0x154448f81dd116a)) (q (w 0x105c25a8b4903c2 0x214c06e8cc3009e 0xf4c48d849b01aa 0x14b41008905052e) (w 0xfe611280b10a5e 0x5c4271c2d319e1 0x105c027822309fb 0x2dc11283f90716)))))) (q (q (q (q (q (w 0x37444d80cb100e 0x126c14b80d510a6 0x80448d852f120a 0xfe61e980b10a5a) (w 0x226c0658ce5100d 0x29ec1108171116a 0x246c24d885307f2 0xa5c06e80d507a6)) (q (w 0x14bc2968201120a 0x35442940b18162 0x6cc0cc420181b6 0x1f8a14bc57b0b02) (w 0x8c411789210876 0x984601854c87a7 0x7240e380190116 0x85c15a82b10ae6))) (q (q (w 0x1c2c36d8a1712d2 0x24b200cc17b067e 0x199c49643f98392 0xc1413081c91262) (w 0x189605888810606 0x22723c7c31d0679 0x120c25d496999b2 0x624bac38d167a)) (q (w 0x1f9200cc2d3045e 0x8c4117892f0876 0x265661b85b89323 0x1e3a4d9c123156d) (w 0x22dc415831d157a 0x1e3e07c81250222 0x19c433683f9116d 0x28961ec8a0687f3)))) (q (q (q (w 0x292e40280d50fed 0x1972536c38b0b01 0xe2c14b4a918b4e 0x151c3368762956f) (w 0xc0c381899d0ae6 0x1e642b94ab98646 0x5ec1308ab88f33 0x2b2e62b84bc9573)) (q (w 0xdb41c58ab90e49 0x20f4334872b1596 0x284c3aa88411482 0x4940888123023e) (w 0x14745ce4a1381f2 0x2bd448f85c90b96 0x2c4296887f04c2 0x6bc13f82c49573))) (q (q (w 0x2b2e638819b02ca 0xe2c2a98ab91136 0x126420b836d13b6 0x20a4026804b01f2) (w 0x48429688b5021a 0x2c409b8a131462 0x33d425e4ab98c12 0x1b7c1e98216959f)) (q (w 0x14b4058887f0e06 0x3e448f81c9152e 0xf4e058852d10fe 0x105c4ed817b0cce) (w 0x21fc02684990dba 0x14b445a810d1052 0x48405881371426 0x95c1668aa893b7))))) (q (q (q (q (w 0xf4c0b882cb0592 0x20a407c86dd0cce 0x226c09088b5021a 0x2c409b8a1313b6) (w 0x14b455c89230a5a 0x2c409b8a131462 0x2c4118888087a7 0x220407c869893b7)) (q (w 0x48445b810d1056 0x2c409b8a131462 0x1a661e9892f13b6 0xff44c98c870df9) (w 0x9842e488450b96 0x25ac33389310aa6 0x4dc523817b0ed2 0x15a44ed80b11102))) (q (q (w 0x199c56546fd8832 0x2c454686fd113a 0x1340258a15026e 0x22dc086882b122e) (w 0x28c436e85690242 0x1a64496841706da 0x4dc5098a31009a 0x1a661e9892f0162)) (q (w 0x22742e58b9b0c49 0x199c2a98acb0b92 0x3e40588a8d0646 0x20ac026804b026e) (w 0x28c409088b7021a 0x144c1918b9a8c4b 0x2bd444e46fd99ae 0x4dc07c89311596)))) (q (q (q (w 0x1da645b80b11102 0x15c40be8173155d 0x4bc05380a510e2 0x24cc404899d0d7a) (w 0x1c0c38285d30ba2 0xc8c37e84dd09be 0x117454684b919ae 0x11cc312892d0ed2)) (q (w 0x1b7420b89ed06da 0x22dc5948b0d0d32 0x215444089171056 0x4841e988d3124e) (w 0x28c401b810d009a 0x4dc5098a1501f2 0xc8c56e40a58162 0x18a4546862b19ae))) (q (q (w 0x16b457a85511262 0x245c0588881161a 0x39415840a79056 0x1af434d8809025e) (w 0x24cc382870109ca 0x9843168845149a 0xc8c333893110ae 0x4dc25c80f90a26)) (q (w 0x2c4440817b122e 0x20ac44e80a7125a 0x2d2c5868a4701f2 0x4dc25e836d0162) (w 0xe8c0d5899a814f 0xa4c24083ef03f6 0x150c15886810d06 0x1ed42b8812f0262))))))) (q (q (q (q (q (q (w 0x267435e8a010d36 0x1c0c38287011326 0x199c49182610606 0x3e448f851d0646) (w 0x5ec46788511232 0x396058852d10fe 0x18a43158ad1152d 0x16b457a85511246)) (q (w 0x21fc414889b01ca 0xdb425f80a70a5a 0x2c345a584bd0972 0x2c24085809d013e) (w 0x284c052800b0e5a 0x4dc52380f90162 0x291c50a8c68814b 0x29462f8137014a))) (q (q (w 0x29e09c80a5826e 0x160c315878d0be5 0x33c2072c6630cbe 0x277444e817b13b6) (w 0x2dc0588881014a 0x2274065880905a6 0x29409c80a513ba 0x199c2a985c8825f)) (q (w 0x201c0bd84e28263 0x14b4058887f0462 0x4e406580b7025e 0x173c1be4137814a) (w 0x19c443a41fb868a 0x56c2eb85f48527 0x5dc38886931512 0x223412d826302fe)))) (q (q (q (w 0x286c16984e312f6 0x29dc01b823d0cd2 0x5de4418877106e 0x5dc0bd823309c5) (w 0x35405b80b1085e 0x8c4271417781b6 0x984149423382f6 0x29bc3348af1111a)) (q (w 0x5dc11987d7027a 0x20420bbc0b70162 0x1c345178b1f0cda 0x1ff212dc231067a) (w 0x1fe412d831f0ce2 0x5de06580b102ee 0xf643fb823314ed 0x2c40bb850904a6))) (q (q (w 0x32c06a80b7025e 0x4dc052813901b6 0x5de1fd8442826f 0x96e26b82e113d5) (w 0x226c5ca86711121 0x98e28485cd0a5a 0xc7c20b84b301c9 0x98c16686711122)) (q (w 0x94c118825b1156 0x1734296889b07b2 0x20f43fd866d114a 0x226c06a80cb01b6) (w 0x2c4439812f0a5a 0x4e405289dd026e 0x2ac430a40e5814a 0x4de3708216825f))))) (q (q (q (q (w 0x96e3f2852d0fc5 0x98e404852d100d 0xa4e440852d10fd 0x24da1bec2610561) (w 0xf4e2b08563182a 0x2ca414b83d902a9 0xb4c35143ef8716 0x2dc33888bd0462)) (q (w 0x32c40788871146 0x2c44ee83ef0cd2 0x39409c8ceb01b6 0x8c45f74481814a) (w 0x16e43c1871509c7 0xee43358b070392 0x10541fa8b7f04c6 0x1554587854507a6))) (q (q (w 0xa5c06a8a3107b6 0xe2c05289dd01b6 0x2c34594834f0162 0x226a1fac0e50902) (w 0xa4a2a1c89d0a5a 0x26b45be42938162 0x10542a1829307ea 0x1204586838b1652)) (q (w 0x2944ee80e507a6 0x2ca46608b7c81cb 0x120c25743f58716 0x24bc29689208903) (w 0x24c42968922895f 0x28cc29689248aa3 0x10544f08acc8ba3 0xe0c4c445d7801e)))) (q (q (q (w 0x175e00785d70716 0x1bdc312c2d30569 0x5ec2b886998ee6 0x150c1b6838b161a) (w 0x2dc14980a513ba 0x160c05380cb04c6 0xf6c22e86728d47 0xbec3518417096e)) (q (w 0x36c06a8a310bae 0x285407284af014e 0x151c34c856e8d47 0x154455b8b0d02f6) (w 0x19bc3358b0f0aaa 0x2c42c186a3160e 0xa4c05289dd0a86 0x3c0658263016e))) (q (q (w 0x29c06d80d51462 0xb5c33185d08d33 0x14b449945d1859a 0x8bc10b46a3924a) (w 0x10ec0e4825b0dfb 0x15443358ba3160e 0x1c461498b0f0a8e 0x104c21d801904b5)) (q (w 0x1c4433783db160e 0xd2c0a6829302f6 0x1b7c4ce85730033 0xdb40bd82b50de6) (w 0x121c5f384b7161a 0x175c1b280b70526 0x39425780d51462 0x98c34c85d1142a)))))) (q (w 0x150c05380db0196 0x1542396c0a513ba 0x1e3633387698c5a 0x2c343ebc38b0afd) (w 0x20de149817102f6 0x2adc1ed845d0aa9 0x21160078b2917ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,11677712430),(12,27588530960235477685663048829016880268023194640409),(19,109412682498185),(30,6775141880085588885621298107613254),(67,58654213787730314096133783631901728794),(70,931039717331005828323848421448),(73,916177787583101432530488442964),(82,118211392790623),(83,118211392749663),(84,25942769225122153660684405521167855167062856146970),(88,1433695),(98,1044962121035997319),(103,828762947153215635),(114,118211392446559),(115,819741454247182390),(137,707150362641645626),(141,4280068013498871275549),(151,1878064824006098994),(152,1062978720112394410),(155,1950085030084952102),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(187,1080985420631179408),(192,6937420966373282454330931436748870),(193,10847144907794660253702),(194,10847144912192706764806),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(207,1035927981531652230),(210,12322848430735546228806),(216,109962371203209),(229,13355924648406880313355),(230,10994520702001000833034),(231,2150183021712667094620374800023562),(232,10994736881380184383498),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(250,1116992766971658265),(253,247614002861602096447494873094),(255,12685009069),(256,981902926401323098),(281,4169428061659701911574),(287,2271877479334687806636249575604240),(295,833263249520951440),(296,131953275027600),(297,66499000721096622287831191),(301,119856431882256),(305,119856968753176),(307,16617053857906804222975521130776256530),(308,11289920813158069854226),(309,2312442300355490579888528234397714),(317,837769598330101906),(318,1089971177462849682),(319,1089973376486105234),(320,1089973376620322962),(326,122105972384090723415695394),(329,14630510638),(331,8523413684433464967302),(342,1067481768373346442),(348,532376785629993634439898423430),(378,136351858475160),(379,175925618925585),(387,423370803921633306),(426,1282437145588709881296579900271908926656102434),(427,1630361895557636173),(444,21475827765),(446,11437499272096421175334),(447,6937391252185562137352696987500616),(448,14020070494803673833564),(450,69823878752919380542677186),(457,963883583378350214),(458,1035941177416278150),(459,64685206127272410331078795),(467,67963555842068352477073370509482319890),(471,64987437582166171482939526),(477,2028466290842674116885172300431366),(479,127007553347719),(481,127007620407462),(483,12987052816779059060816),(484,2150183031385254387290908018622474),(485,208914994790459),(489,125908511481958),(490,8633913996643820191879),(494,1053962173398221003),(495,981897982156300426),(496,986401581783670922),(497,1053962173263995018),(503,571994494771501884835919708294),(506,1040456872678252694),(508,120402966077483),(511,1040432681274695830),(538,8412670175645416308881),(540,68916594069877852527411339),(547,9187573052624927908041),(551,9187564043226314367183),(554,13318999609771288756258),(555,2312442308819152052944432278290450),(556,1089990971155439762),(564,1089990970954121427),(565,981902380739747986),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(574,9150404798711757217846),(576,8412692696942356586690),(589,125358755668103),(590,1085495067505270953),(591,35063091961344202671177750),(593,824250001340702771),(599,131956025983071),(609,122408203798455938494070850),(613,114363101438023),(625,1441214006856900633),(628,9187505488733100589209),(634,240188780772735499330029961242),(638,752131377562066966),(657,8412710713539151020189),(659,14832844956),(660,34155991763781452579864624),(669,15089945614031377539106),(673,119858982019126),(676,262474119589653374185372729350),(677,194621209362531),(678,194621209395299),(680,133055537627231),(681,16242229475),(682,133056612294850),(707,13577312604388663763017),(710,13208413748962376736809),(712,508960090515767375),(713,13282196222757367775272),(714,13282196226605859799080),(716,1085496168560664777),(722,1117024664621465800),(723,1080992019110232232),(724,1117020816129196200),(725,1117024664621220008),(743,12064621030353373036610),(744,70125741290894379637465113),(747,72846193315469501341458566),(748,14610325769466728251436),(752,131957302051020),(753,131957302050988),(754,1067481769849888940),(755,131957301846188),(781,1711431637256331309),(786,1396146123604959254),(791,282280554205729115229634494482),(794,129206509478033),(795,13724918087124272185396),(800,136355885498580),(801,134706416484532),(802,136355885252788),(818,1121523865061097589),(834,3539038),(835,14351864145614343323654),(836,1035945575932575878),(837,14499438098204019736582),(838,14647012050793696149510),(839,14315123789751604543522),(840,963869287847886934),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,8597164641829103722591),(845,3449143),(846,986402681496641734),(847,1562782060006162458),(848,3547451),(849,136354072559711),(851,3350799),(852,3514641),(853,1040449725382910154),(854,3186967),(855,3514649),(856,3547417),(857,3186971),(860,3318043),(862,3514653),(863,3579091738697774096432),(864,14499591230488700059682),(865,14647165183078376472610),(866,14794739135668052885538),(867,14499591248083033849922),(868,3187043),(869,1711427238203187229),(870,3186983),(871,2434178864865468816033824912195636),(873,2150183023526277184971203076702218),(874,75264524642039040674857020),(876,3350827),(877,3383599),(878,114363102093451),(879,3481903),(880,3547439),(881,1121523865060548665),(882,886437914543026687413114953826),(883,14315123807345938333762),(885,1950091627960025114),(886,1040450275608486035),(888,3121473),(891,3547447),(892,614054529363309102598229131288),(893,3350841),(894,1360112928808026129),(895,136903694680169),(899,1711434386572542012),(900,80273610948675),(903,3088705),(904,411101146980525001781242088451238192209958),(906,3547457),(907,3187015),(908,2028448957264014187361744988487686),(909,14647165200672710262850),(910,3318099),(911,14942313105852063088706),(912,80273610948709),(913,15052993570294320398402),(914,1035908187906162790),(915,1085496168627699915),(916,2434178864865468816020628893401122),(917,1089951383434608754),(918,9039886499598132961375),(920,3481935),(921,3514703),(923,3187027),(924,127008761258150),(925,1080944184179867760),(926,29319919523416563444482077),(927,3383639),(929,1544788004811014232),(930,3514711),(934,3383643),(935,3416411),(936,3514715),(938,702641815480746012),(942,3984933620767533785117),(943,1116972981198831736),(945,1053922586415644778),(948,1089990964712218719),(950,3449191),(951,63140763971218915807341201539184787522),(957,2974017),(958,3416427),(960,136903694032953),(962,1085494518957662409),(963,2271899778577775247328590166507564),(964,125903880405126),(966,1058465767320625247),(967,986373536988135466),(968,508965587134144529),(969,3481963),(970,1094495120471548054),(971,12987052816778924785689),(972,1418690514047778854),(973,3449203),(977,1049453076279804105),(979,15705358563),(981,1697910392141611096),(982,136355079839911),(983,74962256293719262833090758),(984,1117010367814959162),(985,826976288808761382545797021775),(987,1715924790651093080),(988,486439341317906480),(990,1950088878576943126),(992,940939013525358918276846411805),(993,3383667),(994,9187564043225576104141),(995,3440734),(996,3473502),(997,34760417766588171598618703),(998,1094493471136735379),(1002,614091105900292577526392905928),(1003,1044962121573064870),(1019,684627416971264024),(1030,873794544776331398),(1036,614091105900292577526392914120),(1037,3039575),(1051,70125741286452355211386919),(1052,101167352135833),(1054,819735405792378934),(1056,837749804301860922),(1058,4685771473528129201817479980081286),(1059,4464634545524142047326),(1061,927821796849270862),(1063,102816082608267),(1065,981864992377716826),(1069,68915929865480813025755282),(1070,8892384600203911069897),(1072,175925820325917),(1074,2842718),(1076,3948026620722459328591),(1078,16617155289764583561958767352223170594),(1080,20106703344301110340738612848971055138),(1084,1121523315305160857),(1085,1121523315976560841),(1090,133606837706953),(1093,8744783628215627874498),(1133,1035943925054292115),(1141,2629726),(1198,1040450275608019079),(1199,100949475365906288218857546),(1200,196819561537603),(1201,196819561537571),(1202,1026942225639678146),(1203,13893189833),(1204,977399328853983289),(1205,1117019159009239136),(1206,1117019161626460249),(1207,69518842983037269615321177),(1208,25568968760),(1209,1117024659184681049),(1210,968391031765778567),(1211,29058596912),(1212,3449209),(1214,128106997817542),(1215,13577312604388730871887),(1216,36574286124868479958515768),(1217,13872496542763753201752),(1218,3383390),(1219,114363102060679),(1221,544999332895195192),(1222,130306088231117),(1223,53332622901328),(1224,941366128016760879),(1225,3383611),(1226,13356375063347413663786),(1227,8855473062466563088465),(1228,9187573042176412975271),(1229,2028448957264014187371642338213922),(1230,3481959),(1231,1914086473058533414),(1232,544992735825428536),(1233,4464634545523806421080),(1234,1855549574715605048),(1235,75264635363109006095352008),(1236,100615380738099),(1237,74962256293719262832951494),(1239,8412692695292820635842),(1240,113813212455110),(1241,120406926213216),(1242,508966138500857936),(1243,508963938806399024),(1244,129205167055014),(1245,11142297321521979711530),(1246,13892198471),(1247,175929444204591),(1248,8855419025868775497821),(1249,3506270),(1250,423369154989801494),(1251,1080949679992578107),(1252,13960339527),(1253,12987016787982040104977),(1254,12987489730266156245072),(1255,14631485535),(1256,508965588073840688),(1257,3579064714900986707990),(1258,111225640025567413313937456),(1259,124523824041332733221929008),(1260,7637848342013284106256),(1261,62128850198577),(1262,14429905050),(1263,127007486197895),(1265,175925820325936),(1266,136355885252793),(1267,133056142303399),(1268,118211527385238),(1270,72846267160992591470190726),(1271,132502896615594),(1272,132506923163821),(1273,4464621025928227258424),(1274,2629947),(1275,1044962122311065775),(1276,1121523864993988761),(1277,3121505),(1278,963850593868234838),(1279,35063091961364544240410653),(1280,3514721),(1281,2892097),(1282,11812593707),(1283,80273610948704),(1284,175925820301337),(1285,3416379),(1286,837755852756664378),(1287,14362075215),(1288,117659421892654),(1290,15369715807),(1291,3383607),(1292,544998782736498744),(1294,2176963519569899757590),(1295,3449175),(1296,59379802406968),(1297,96768768712843),(1298,8080606261017878511712),(1299,1117010367546572857),(1300,1040432131183337622),(1301,1117010367546597430),(1302,2892119),(1303,3416445),(1304,981864992377716831),(1305,136345884762167),(1306,136351656443961),(1307,1121496924475826326),(1308,3579091739248066789424),(1309,117660227199034),(1310,6899852479376994861102),(1311,986407080079573139),(1312,7932924192900087103622),(1313,102814740168794),(1314,12550586507),(1315,14430003350),(1316,129207314800838),(1317,5608490317826732245016),(1319,9150283194377475915866),(1320,127005875372207),(1321,232760536037201907819716591638),(1322,127008023118031),(1323,118211460325577),(1324,9187528005075795230806),(1325,1085494517078286505),(1326,1053962173465280650),(1327,136905573990457),(1328,1035945575462789254),(1329,1044962120432017583),(1330,127005875364010),(1331,8929260079443331440723),(1332,6308724784),(1333,6308626461),(1334,1040455773166624934),(1336,128653330300989),(1337,15503745190),(1338,13208413754460270542886),(1339,783706608773414958),(1340,1053905541636317280),(1341,102816149790859),(1342,596757225119620152176533700742),(1343,118211795427475),(1344,74962293209726508034556072),(1345,16711983288),(1346,132505715417264),(1347,1080983221473689744),(1348,3481969),(1349,8892357580805304344770),(1350,119857237196893),(1351,131955691233424),(1352,75264635363109004216041640),(1353,3383659),(1354,14698127510),(1355,11585037195888474431514),(1356,517946396499173398),(1357,63777848918072),(1358,8486484158686758821927),(1359,1666398390298755122),(1360,8855486620552901755047),(1361,130307833036972),(1362,102816149790893),(1363,27649343544),(1365,14631419999),(1366,16616688732438838669006218255830958086),(1367,2028404384168011861222355525255174),(1368,3416435),(1369,3088755),(1370,41376602654037237796312228496555786262),(1371,69823804979453883109982342),(1373,136349642858551),(1374,1445688469694529562),(1375,270248416993689626),(1376,32439351459866),(1377,9150422825756194070571),(1378,837769590141820953),(1379,133054732320863),(1380,113261912252470),(1381,599232499111764944048062873734),(1383,8929206034604978520210),(1385,963853888912826423),(1386,14429667475),(1387,1261591),(1388,12282183827),(1389,13208332681418425950255),(1391,14362984543),(1392,129206509420683),(1393,1053944579131490459),(1394,175929981067312),(1395,13577312602189237444625),(1397,136352528539703),(1398,13651108582383788974135),(1401,11745444009),(1402,284758551601656718154589921306),(1403,11585073225236054728730),(1404,2974007),(1405,113260100632671),(1406,8486470663288824971398),(1408,132505044328646),(1409,1950091627960090666),(1410,113262180687930),(1411,119859250454586),(1413,129207314809039),(1414,126458467762271),(1415,128657491050591),(1416,126457662455903),(1418,27649310768),(1419,114856107310675775386812475),(1420,131953073455153),(1421,131951059410991),(1422,1396207697464320022),(1423,1711429987989159996),(1424,101167351906355),(1425,11208441991),(1426,12013715603),(1427,1657386792460615728),(1428,127008023109834),(1429,118211594215559),(1430,8412710712439907877058),(1431,936862535503896711),(1432,1085485721589465289),(1433,96768768565387),(1434,118761685573767),(1435,14698070163),(1436,1080963428250878096),(1437,103367400751576146292432918),(1438,968389382498336903),(1439,100616455241779),(1440,1116994424494465176),(1442,129204361674891),(1443,1914089222441615402),(1444,1695939),(1445,8486326530506415587462),(1446,1121529363693240532),(1447,1094477526070509718),(1448,100617260679225),(1449,128656685744223),(1450,113261375381550),(1451,977398780709625990),(1452,136905573990569),(1453,1558298803491651610),(1454,828762948898046099),(1455,544998783139381304),(1456,53332622934104),(1457,423388948615282714),(1458,101167351906343),(1459,53332421525578),(1460,21475295261),(1461,1630365194696540234),(1462,1121528813870252208),(1463,6510305368),(1464,2028466291749516060052333485178886),(1465,132505111232617),(1466,132505110650929),(1467,113650834045464184061886489),(1469,596757225045783636285458874541),(1470,1040449725517127830),(1472,13960339531),(1473,3579078226249758515226),(1474,103367400751576146292432966),(1475,1085494518957400233),(1476,12986944728738332008521),(1477,3407966),(1478,53332622901277),(1479,3121246),(1480,63778922938460),(1481,53332622925912),(1482,59379802398776),(1483,1585381974309847132),(1484,2580574),(1487,118761685926023),(1488,1121530462130856089),(1489,1085496168627699916),(1490,596757225045801650684908077250),(1491,69521204589670402503540930),(1492,12987016787982040137807),(1493,109413756493959),(1494,1121523865061089449),(1495,8486331036855090659496),(1496,13208413754460270772294),(1497,824256049930616982),(1498,1121523315976634537),(1499,1044962122311065769),(1500,1121523315976364201),(1501,2332724719933924086383570313297926),(1502,70126220951341723301773506),(1503,1040455772629418119),(1504,1121530463808970968),(1505,129206576603275),(1506,13892198475),(1507,72846525446943617089863874),(1508,616566683599825468032359530663),(1509,208923651702844),(1510,74961333870937287085834423),(1511,175929981108249),(1512,132506923425997),(1513,72846451628433328431497410),(1514,1121530461929537689),(1515,1121528813870399686),(1516,616566985978854322080776290498),(1517,73752592536779443454320793),(1518,1228827),(1519,423371354281492506),(1520,53332622934096),(1521,134706416525492),(1522,1121523863249158325),(1523,1040450275608510671),(1524,1121528814205984976),(1525,118761685827719),(1526,544999332492312601),(1528,101167352135815),(1529,15089887045795744907298),(1530,3984920108318981578781),(1531,9187573055923462799573),(1532,21476286524),(1533,175929981100057),(1534,3724368744495445259213762556098501381221564482),(1535,981904030141407383),(1536,127005942538375),(1538,6308692016),(1539,51681006321693),(1540,4464621029226359226415),(1541,8929061902373466046630),(1542,8043618171440365387911),(1543,145657470096019569166547312004427082432546),(1544,133603012305043),(1545,8929206035155875651785),(1546,1044962122311327951),(1547,3579091738698310967344),(1548,63777983397948),(1549,6308724792),(1550,69293514628531661270652851772896010322),(1551,8486466158589753491595),(1552,1589837196633538620),(1553,1121529912375042229),(1554,103366736668787293322403865),(1555,1666466560019808338),(1556,13318999627365622546498),(1557,2271899778577775247328590166507581),(1558,2271889873848535090615370251567138),(1559,2292182186367447838471540521107490),(1560,118761685434451),(1561,136903694680181),(1562,14020647011079904788537),(1564,6308716592),(1565,508963937866678320),(1566,118761684885575),(1567,1441218408795824169),(1568,118761685926041),(1569,104575551798932480008347677),(1570,950366185211486346),(1571,1085481871217631337),(1572,8929206035155875692742),(1573,8929264583050610270409),(1574,14429667463),(1575,972895730904776839),(1577,100066094661648),(1578,11585348008035310067738),(1580,9039931532844889342146),(1581,14351864145614947368966),(1582,11879039036),(1584,14020070482157679116345),(1585,1657386792259289165),(1586,1666447868389384242),(1587,1094477526137757862),(1589,21476352060),(1590,208928684867637),(1591,8560329705972183711912),(1592,8929061901822569136274),(1593,8929264565456209068167),(1594,1121523315238314134),(1595,136905573728345),(1596,136905572950073),(1597,96723253146650683034533948),(1598,21476352048),(1599,1121515068766748853),(1600,14315123789751940145186),(1601,136905574121529),(1602,75264524651118265860980930),(1603,9187505488733838868674),(1604,270248416456818714),(1605,70126220951343373106135234),(1606,9039994583788086026390),(1607,9187568547375831818456),(1608,75264561580636860640370904),(1609,9187568552323634102473),(1610,21475319864),(1611,21475319856),(1612,9187568545176003158217),(1613,2028384577127457100133599765872650),(1614,522480785271013458),(1615,4280162597888548651090),(1616,32438814588954),(1617,842273746773524627),(1618,1612416766616059942),(1619,14905419600110645796898),(1620,221207),(1621,75264524642039040674857019),(1622,1121515067826962569),(1623,13577312603838975057999),(1624,9187564044322335940742),(1625,819754099772031030),(1626,1666398390298886226),(1627,132502896590993),(1628,1085497816351367338),(1629,1085495617328111782),(1630,10336018579),(1631,14698094739),(1633,1035927981598785670),(1634,109413152407687),(1635,1053944579131490442),(1636,132502896558225),(1637,1044962122311000233),(1638,1085496716772638891),(1639,1026938926433222791),(1640,842273196279382070),(1641,1049465169229701254),(1642,927841582420713489),(1643,11585037213481465929757),(1645,11745443879),(1646,968388282987135111),(1647,1085481323207401670),(1648,1103514961828012178),(1649,7969961822627082592394),(1651,74962293209726508034547885),(1652,36574249235862489139453974),(1653,14698602643),(1655,517946396431818774),(1657,69521315270132641979064454),(1659,73148055835488931839885447),(1660,968356942811578464),(1661,873796744135131270),(1662,16616688737389691836617105506075492358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577650,get4 s2577650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11742a887690c21 0x15cc1b684b7088a 0x196c35183650e22 0x1bcc4ce86df0e5a) (w 0x20dc15a86ef1562 0x98c34c85d1016e 0x211458685430196 0x3545188a150bae)) (q (w 0x39425780a701b6 0x1c4605880a513ba 0x9841b68019093d 0x1e342a88b07082e) (w 0x1c44333866f07b6 0x1bcc36f8845161a 0x196c3518837056a 0x2c434c85d10e5a))) (q (q (w 0x2dc05289dd0a86 0x175c1b280cb04c6 0x29c06d80d51462 0x6650a80e5095e) (w 0x2c1c0e48077042d 0x3b432987690cd6 0x285c36f86af0f52 0x5ec15a86f30dea)) (q (w 0xb5c25f80b70526 0x28542eb84dd0d46 0x27742a180cb04c6 0x105c1ed8b0f014a) (w 0x96c06d80d51462 0x6425984150876 0x1de07284af014e 0xad432a8583106d)))) (q (q (q (w 0x1e0c3bf86f712f2 0x19ac58381c90b72 0x2c3455b85450aaa 0xee41ed8b0f00ee) (w 0x12cc351841705ae 0x175c00c84dd097e 0x27742a18a150162 0x3942578293014a)) (q (w 0x3c0658263016e 0x29c06d80d51462 0x148c50e88308033 0x39449f88131182) (w 0x94c33880cb016e 0xe0c1a680a50032 0x1e641804077882e 0x2b0c191854704c2))) (q (q (w 0x2c5a053c95512b6 0x28bc3cb89310c5a 0xad437a86ef1402 0x253a076c50905ae) (w 0x98418040a7814e 0x25244a683230392 0x26745058571110e 0x160c15a86f30dde)) (q (w 0x29c32f865b059a 0x197c1668ab4814f 0x20d42a3826104b7 0x29c4168833105e) (w 0x3b624880b101da 0x1e5c166865f1189 0x1dc437b8a01056a 0x22fc2a385730ee6))))) (q (q (q (q (w 0x3b445b88bd1186 0x14244f685230922 0x3b620c834d06da 0x78c295813300a1) (w 0x4ce058816b06d2 0x151c053862d13fd 0x1ff440a88110fe6 0x2dc03b80ed101e)) (q (w 0x35406d83ef0196 0x19c4058866d13ba 0x12cc1b685090cd2 0xfec1b584910a46) (w 0x105c1a683830826 0x1de052801904a6 0x19c047825d155d 0x2a5c1808229045a))) (q (q (w 0x1dcc37086a1042e 0x151c19187d90ae6 0x22a440e843b0392 0x229c45188a51122) (w 0x20ec449889f10e6 0x35406d83ef00ee 0xdc1b6866913ba 0x104c1fd81330a46)) (q (w 0x2c4072866d0ce2 0xe0c00c80a504a6 0x2aba053c417069a 0x16d4047825d0ba6) (w 0x1a843be8a970602 0xc8c0e487730ed6 0x22ac610879681cb 0x3942b68583191e)))) (q (q (q (w 0x5f40b985470646 0x229444888a9103a 0x227c43988a30ff6 0x1424058889d1126) (w 0x96c44740e5828e 0x22342a3826119d2 0x3b60bd87f91112 0x1e5c1598a5f129d)) (q (w 0x1c143808a010d36 0x72413083230602 0x203c4a4894d105a 0x2c4076892b110e) (w 0x21d40bd88bc81db 0x124405380e501da 0xdc099852306d6 0x36c1f780cb016e))) (q (q (w 0x2c433689dd01aa 0xdb428486690ce2 0x105c2598383069a 0x94c20983fb0832) (w 0x1da053c0a50032 0x20f43c4872502f6 0x36c1f780a714ee 0x2944ee801901aa)) (q (w 0x2be415b40778162 0x5ec2a382610b72 0x1c94420872b0392 0xf6453b883d0ec6) (w 0x19c433480770772 0x35406d83ef0cda 0x29400c89dd016e 0x6605281390162)))))) (q (q (q (q (q (w 0x1de1da83ad0975 0x2963858a170561 0x2d52053c06b0fc9 0x39647a80b100d6) (w 0x202418e82d3157d 0x3e407287e5027e 0x4444158125116e 0x2c45aa83f91556)) (q (w 0x39600c8aab0272 0x19a42818b2b18e1 0x2bec0728ac901db 0x645558139024a) (w 0x4940768afa81cb 0x3b600c8aab0272 0xdb41c88af51621 0x140c5a98ac7097a))) (q (q (w 0x2d54555866d0cd2 0x2b2457d80f90162 0x39429888b101da 0x645558139024a) (w 0x39600c8aab19d6 0x3b640185311011 0x197c5ac829b05e5 0x19a46778ac68267)) (q (w 0x3b45558671160a 0x2dc06e8ac90196 0x194200cc01901ca 0x13b425c40e58c5a) (w 0x5ce4f48a5681db 0x28420bec22f192d 0x27f2058c0190162 0x142114c0d901a6)))) (q (q (q (w 0x2c070422d837e 0x19c44e742538006 0x19b44e7425b8032 0x8a409c42638032) (w 0xfbe306867e8527 0x2a4c51783010b6a 0xc7c385870d1326 0x19a448985cd192e)) (q (w 0x12be0948142893f 0x1adc038810900ea 0x1a2c00080c90d4a 0xe4047889900e3) (w 0xc14180801b02f6 0x1c2c36d8993042e 0x273c2778a0f067a 0x64465884d0162))) (q (q (w 0x243c0e4849e8a57 0x8c412d8a3b04c6 0x2c400c89cf0a5e 0x6433489ce84b7) (w 0x2c9c5e285b684c7 0xc043818a890f26 0x96c4ed801915be 0x173405881c9063e)) (q (w 0x9841318930893f 0x273c336892d093e 0x96c44e825b0032 0x23c038813884c7) (w 0xc1401c801b01f2 0x13bc5078301042e 0x234c0588019139e 0x264c36d826310aa))))) (q (q (q (q (w 0x96c4ed833d0e16 0x36467d4071863e 0x1c2131c2c90586 0x2c400c89cf07f2) (w 0x19c451d407184b6 0x1c600c89cf00e2 0x64488852f125d 0x5ec495407180e2)) (q (w 0x127e1c38b0084b7 0x28ea2a1c43710b9 0x644e78671063e 0x17462cb857c8aa3) (w 0x5c40bd8a331256 0x1c405c82b70566 0x19b446a8555120e 0xc04380869b0cd2))) (q (q (w 0xfe43388a3b0aa2 0x175e00c89cf0162 0x1974331848d09d5 0x6456f859710f6) (w 0x139c646468b80e2 0x1a2c32e86630192 0x273c33480710b2e 0x1e3c09c468b8032)) (q (w 0x4fc06487e5045e 0x644e780b107f2 0x85c4c886e48d33 0xc0438186df133a) (w 0xb14164825702e2 0x19c451d8adf00e2 0x151c2a880b107f2 0x19a4498866d125a)))) (q (q (q (w 0x2982351c019139e 0xf642098417086e 0x1a8c06c80d3140e 0x2b7c038868b1256) (w 0x19a433688d50aaa 0x1f92351c019139e 0x2024385813f02fa 0x98418085d71326)) (q (w 0x2c41fc86711476 0x644e786691262 0x1adc08445d78aa2 0x18c03381290002) (w 0x234c27787e50286 0x175c44e869910aa 0x264c18082651582 0xfe42a8833b0e16))) (q (q (w 0x24c43388a3b0162 0x4a600c89cf0cd2 0x104c06c80d31449 0x3e4094843b0272) (w 0x28ec56f80711582 0x273c05883f90ce2 0x4a62eb889d0032 0xb3417086a31265)) (q (w 0x227434c88090252 0xf6414941298bae 0xfe621d84130a0a 0x50c088852b0271) (w 0xb8448a868b121a 0x19a44668555100a 0xfe43f0822f063e 0x243c0e48adf00e2))))))) (q (q (q (q (q (q (w 0x28ec33681290a5e 0x2c400c89cf0ce2 0x3e406481388a57 0x1f841178ca10a56) (w 0x7240388adf07f2 0x19b4094852f121e 0x273c3388a3b0162 0x1c2c0be452b8032)) (q (w 0xc0409f89930fc2 0x14ac44c826115a6 0x243c0e486691226 0x28ec18f80b10cda) (w 0x273c094852f0ce2 0x5c437e452b8032 0x22641fc82c30fc2 0x264c180825704c2))) (q (q (w 0x14ac19d870b0db6 0x19a4489807115be 0x2c4336890f0392 0x14bc3388a3b063e) (w 0x14ae00c89cf0252 0x1adc06484af0211 0x18c03380010272 0x99444c83f90fc2)) (q (w 0x3e44c9830104c2 0xb3419d8ac10e16 0x13bc56f831f0a56 0x244c465884d00e2) (w 0x14bc48781c90cd2 0x28ec058866d0252 0x600c89cf0ce2 0xc0200cc41916e5)))) (q (q (q (w 0xb12031c2590642 0x1c60698067964a 0x2cfa058ca85178d 0xeb4530412982e2) (w 0xfe61d58a6084b3 0x17fa257c5470c25 0x1ac3f6452b8b42 0x10942fb455191fe)) (q (w 0x96e12d889c8baf 0x314a345c3291055 0x147429e469980d6 0x1a960b28a908d47) (w 0xc7c357cb030d09 0x73434986d68d6f 0x34003872a839b 0x1c42046d79286))) (q (q (w 0x872377c8bb001a 0x340038151029e 0x4437746f382de 0xc54335827c8ddf) (w 0x1bce00886f284fb 0x2a8a37ec1910445 0x1804302870187fa 0x30408e81388e07)) (q (w 0x1cb618982228e23 0x194a3b4c0f51881 0x1ce41c9476b8f56 0x1dce2a785808ee3) (w 0x16023bfc30d0271 0x1214235478386da 0x1e3625d846a8f13 0x1e3e11181d7198d))))) (q (q (q (q (w 0x1e5e0da81af0441 0x1e66211842f11fd 0x22dc090811d140d 0x1fe60c882208f57) (w 0x20de41a84d70fe5 0x211649284d7100d 0x22c242bc0770b51 0x144440f485d80d6)) (q (w 0xf042054873916e 0x22062338afc90eb 0x2902441c11d15a9 0x644165488781ba) (w 0x25ee09a81429113 0x4e24c4ccd50fb1 0x147441449ad99f6 0x108c3f849cf8a1e))) (q (q (w 0x18b448049db9206 0x27a6316895293c3 0x2b3a4f5c62d0fdd 0x26413e49ed8cd6) (w 0x1d0c59d49ff862a 0x283e2a388a28e87 0x2a32508c1950445 0x6541104a13939e)) (q (w 0x197c1da8aa0942b 0xd845e44a1b8cba 0x287650d8643091a 0x69c14583eb10d9) (w 0x19fc33e85f103e6 0xd9422045f18be6 0x21b610c82c28883 0x8c4512c5850be5)))) (q (q (q (w 0x28ce2cb86009463 0x28ee5c5877d0b69 0xdaa526c3c109f1 0x8944bb4a57887e) (w 0x297e3158c1892ef 0x11bc62480050729 0x26d62e689b494df 0x16aa53bc001182d)) (q (w 0x2a1632c81bb076a 0x1ba40c2815704d1 0x6c04786930da2 0x264c10b8301060a) (w 0x72419c870b0db6 0x264c01c830482af 0x72419c81570e16 0x9a62cf857c82af))) (q (q (w 0x62c2be81b70441 0xcc40b483328673 0xcce1698c048663 0x1b462a3899f0f91) (w 0x16aa36dc44d14a5 0x53c13146e98766 0x131c2668808933f 0x205c264893294a7)) (q (w 0x135c4024a8d94a6 0x28413f4a91920e 0x87a30fc2990c3e 0x2a4e1d985a70bfa) (w 0x2a5e08f8123029d 0x2aa65468a911229 0x2aae40184c911e1 0x27f2557c2990585)))))) (q (q (q (q (q (w 0xeb45d34ab59482 0x13244084ab9896e 0x13244984abf925a 0x75c10f4ac1902a) (w 0x2b260f0821e958f 0x1c0c32e848d0161 0x206c30b40b18cc6 0x88240dc44d1676)) (q (w 0x2b3e0db8acd8366 0x2774090811d1569 0x2a4c20a4ad181ba 0xd7c2a14ad384b2) (w 0xd7c1f189668a87 0x2b7e2d1870295bb 0x2ba625b83ad0cc5 0x2bbe25f86631551))) (q (q (w 0x196a578c66f11c5 0x159c1b4856309d6 0x108444b4af586c6 0xd4c2aa4af9914e) (w 0x2bee1a88c448aab 0x179257fc4b117fd 0x158c55045e58aca 0x8a606e82289543)) (q (w 0x216a529ca531521 0x10dc295485b8022 0x14ae2998b3a886f 0x1eca444c0df1111) (w 0xd8c64947b38a6a 0xa4e4ee82929523 0x115a574c4e115d1 0x1463944578692)))) (q (q (q (w 0x1b3e2af86ce9603 0x1f2a1e4c3470791 0xc15c47cb8a6a 0xebe00183ae8573) (w 0x12020e6c1490399 0x2a0c50d448186a2 0x2b7e0b18ade9437 0x30ba582c16b16f5)) (q (w 0x14b435f4b078aba 0x13d629684f48d7f 0xd52438c55b10e1 0x5bc42d43558a5a) (w 0x2c262978c2490b7 0x304a586c5331709 0x19c44f64b0f89c2 0x2c462988ba893db))) (q (q (w 0x339a39ec52d0e79 0x14d44344b1382d6 0x1b6e29986da90d3 0x2b4a1efc3e107bd) (w 0x40404343e195e6 0x1bbe45d86ee810f 0x15ba569c19118e1 0xc6064b178a8e)) (q (w 0xb42bb8cd2964b 0x1f4421188249677 0x2d0e1af8aa2967f 0x1bce11081870de5) (w 0x15c25a9c1e7043d 0x34c5ae4b5586ee 0x2dce0b8822096bb 0x66a5bcca970271))))) (q (q (q (q (w 0x18025bdc27f000a 0x15525bfc5630aca 0xe5425d4b858c46 0x64c0c38a80872b) (w 0x2d0c2d44b9b8442 0x2e760c98a1a9687 0xb2a5d4c10b0271 0x29825e2c0d304f2)) (q (w 0x1a225e3ca5d15ba 0x171c1f14bc9809e 0x2ffe2e2855497df 0x16ae2be87390b55) (w 0x2772601cb5d0021 0x11542c94c0d952e 0x304e2cb865c88ab 0x305e1318191029d))) (q (q (w 0x309606980d91019 0x10963f2842511e9 0x30be32e82990589 0x9c431d8b9d0585) (w 0x25342c2895a986f 0x34008880c988b 0x315e0698b3698a3 0x1c00680110ebd)) (q (w 0x1dc42c04c5f928e 0x33e06980ce8ee3 0x31a600183db0d11 0x2d2460b8c2500cd) (w 0x53c54b8ad880cf 0x140048c1698e7 0x27f41148a46991b 0x14ac4834c938012)))) (q (q (q (w 0x33064988ca1922e 0x104a66ac62d1225 0xf042dc4cd98bfa 0x18f631e862899cb) (w 0x872673c1d313dd 0xedc01a4ce983ae 0x33b606882c499d7 0x552678c44d0c21)) (q (w 0x1584003800d0022 0x33fe136885a99eb 0x190a680c011029d 0x18b44ab4d03890e) (w 0x341e0f78c9a9a0b 0xa92021c1490086 0x22aa684c489090e 0xecc3d14d0b8c5a))) (q (q (w 0x161432847a38b4e 0xcac13683149a1b 0x319c01482c48657 0x33fc1624c6784ee) (w 0x1c8a687c029031a 0xeac5964d118a76 0x291e25c84bd148e 0x2cb61d983b10cc5)) (q (w 0x344e13b826d0c85 0xb1208bc1170655 0xcae13a8315012e 0x1c0a68ac1870441) (w 0x35c1624b439686 0x34660c982c29a2f 0xb14164818f19fd 0x2e3e5c787069a37)))))))) (q (q (q (q (q (q (q (w 0x198a610cc210a79 0x347632e8be397c6 0xaca68fc0dd07fd 0xbac67a4d2184c2) (w 0x121c5cf4d2385ce 0x36c5254c499892 0x3643fb4a4b8932 0x1c3b14d2581a6)) (q (w 0x349e49d8011001a 0x34a6008800702a1 0x34ae47d817b112d 0xb0a696c06b1095) (w 0x165c637426f84de 0x30a661485949a5f 0x247242ec85d0fb5 0xf0448b4d318a8e))) (q (q (w 0x6741104d3391ea 0x22440e488a49a6b 0x34e626b8b609a6f 0x34ee00088b70ffa) (w 0x44988d391029 0x281c28888529a73 0x1c5034d3d8eaa 0x2d4a69fc00d0022)) (q (w 0x24a469f4b538006 0x4400387249a7f 0x1b5a49bc937001a 0x95c5d746d78022) (w 0x4de09b86849a83 0x350e455817b129d 0x33f26a2c43b0c09 0x2bca67ec2170076)))) (q (q (q (w 0x6444dc4d4783be 0x29e05388f49a93 0xcf24f2c48d13c9 0x31c09c4d4b8462) (w 0x353e12f82b69a9b 0xc0a6a8c0d3182d 0x285c4c98d211952 0x98418f833b0e16)) (q (w 0x31de3158c769953 0x34862b385630cb5 0x354e45286671151 0x2d02602c2d51809) (w 0x1a7c27c4b4182d2 0x355628a871e8d3f 0x2fca6abc4191615 0x109c6314bf3864a))) (q (q (w 0x35664e4857098c7 0x1c8a6adc53b0f49 0x18da6aec5190a2a 0x19fa6adc28f1ab6) (w 0x134c5c44d5f97e6 0x355628c8d549713 0x302a6b0c0cd0591 0x6545df4d638c12)) (q (w 0x85c00d81849acb 0x7e00f8182830b 0x60e2be8acf0b55 0x61222bc09108ad) (w 0x16d20c2c68f0d9a 0x143c29f4d678f26 0x35ae28e88269ad3 0x26143da8c6116c1))))) (q (q (q (q (w 0x2e2434b8d5d18c3 0x26143ab83790676 0x26146308aa69adb 0x26143858d6c954f) (w 0x35b61ec8afa98c3 0x27f26b7c3d90825 0x62c1344d71823a 0x176636185d884d3)) (q (w 0x1b0e51982030e05 0x1a1251dc5cd1475 0x90c34846eb8dd6 0x89410f4d73848e) (w 0x35de3d286369aeb 0xc6bcc02d14b9 0x175a6bdc2231986 0x6fc6ba45d7847a))) (q (q (w 0x1f826bec6b71872 0x44c24d7f8846 0x31de63b86809b03 0x289c483850f16de) (w 0x1c2c3da833b059a 0x19a4482831f1b02 0x36166c0870a9b07 0x362618f8d878676)) (q (w 0x16c634185b109f1 0x35f26c1cd831165 0x226448982610002 0x8826bec8b31b06) (w 0x2e6462a4d838316 0x31563508c549733 0x35a210dc1710435 0x109c6884d69885e)))) (q (q (q (w 0x315662a87609b17 0x310a10dc1bf0435 0x1b343474c438a22 0x31963158c648d9b) (w 0x2f7a6c6c42f0be9 0x264c57b4d8f84c2 0x5dc2094d918e16 0x2e5c301417792ce)) (q (w 0x364e2888be0972f 0x2c4331848d1609 0x244452c8a331826 0x2c1648688cd1216) (w 0x20126cac2311871 0xcec3f082d3027e 0x1a1438a831f02fa 0x1a1438a8c7a9b2f))) (q (q (w 0x15cc1cf859498f7 0x160c6a245958ade 0x22cc0008d969a8b 0x35f66be887d1132) (w 0x1aba6cbc54d0add 0x199c48746af8392 0x366e0e082169b33 0x35aa6cecd891165)) (q (w 0x153c3b84d6b8276 0x36866aa8ca69b3f 0x241c0008d6b154d 0xb8440288b3063e) (w 0x180a553c9151b3a 0x108c2e587e10492 0x14fc34189110832 0x28043868a2f1622)))))) (q (q (q (q (q (w 0xbac3484d6b8e26 0x1d2c26c4d9d85ce 0x177c64244d98d8e 0x295a363c6030c0a) (w 0x1b1e363874b887a 0x2e5a52bcac9182d 0x2e545008ac98b96 0x367419d82430e26)) (q (w 0x241c0008d7d059a 0x2e5655388b3063e 0x29dc34884bf1845 0x22cc1128243048e) (w 0x2bfc3144b979afa 0x9c41624c85857e 0x1a444cc863b190a 0x88456f821f03aa))) (q (q (w 0x2e546088c17172e 0x32ac46686670f4e 0x35f433489050a1e 0x22cc5538001120e) (w 0x2e560e483009333 0x1b3c0ac82890f0e 0x1a0c34083ed08f6 0x1c341d08993145e)) (q (w 0xcf435f8a770e16 0x1a0a0acc50f063e 0x1c4c5178a011592 0x9c45d742898e1a) (w 0x18142ee85a30d22 0x31b439447878c06 0x1d642398a2f0d02 0x10f421f853f06d6)))) (q (q (q (w 0x95c581443d8832 0x1a0c5d781c90f7e 0x1e1c2e585a3121e 0x10f416686030c0a) (w 0x89c3f082890676 0x564112822f0456 0x143c655899910fa 0x24244658669120a)) (q (w 0x4466884d1216 0x191c459831f120e 0x17a46be8609154e 0xa260008c3882b3) (w 0xc14180808f0c5d 0x10f609e8826811f 0x1c345178b1f1b31 0x87c0ea8690887f))) (q (q (w 0x30441108c17030e 0x325c1668225186e 0xc7c466843f0676 0x143c0ac89111166) (w 0x35f45538669120a 0x365443e443f920e 0x244400088b3087e 0x462e415982b2)) (q (w 0x22cc317c31f087f 0x1d665e58c7a8e53 0x16541cf8d550eed 0x2dcc2a386d10ade) (w 0x1f1c3da876d0eb2 0xb340d38b05130a 0x1ca46c2833b192e 0x300c52b439f921e))))) (q (q (q (q (w 0x2b1c6ce8221030e 0x2a9c466890b0e52 0xb3460d47299afa 0x22cc18f87878002) (w 0x17a4394839e9333 0x241c00089091196 0x2a9c32388b3063e 0xe7e43e81591226)) (q (w 0x1f0421ec43d0fc1 0x1d345178a011ad2 0x1c2c38687131326 0xc7c00082cd0676) (w 0x241c0ac89131166 0x104c1ed80668e1b 0x1afc6b5841911e2 0x22cc18f8001067a))) (q (q (w 0x35f433689050a1e 0x297c5ce4729920e 0x1c3439482250442 0x433689050a1e) (w 0x2a9c459831f120e 0xe7c488887d1afa 0x1ca614488b28e1b 0x6fc48685471475)) (q (w 0x894110821f0326 0x2444386890f0e52 0x46be887d073e 0x1aba0acc1591226) (w 0x2b7c58285691a82 0x24444cc8289044a 0x35f4553831f0002 0x1d621cfc90f041e)))) (q (q (q (w 0x143c18f89850f6a 0x4483866d120a 0x22cc1cf88b3154e 0x22cc0ac8d9502b2) (w 0xa6450e41598002 0x151c30b439f9436 0x30e06189fc8e1b 0x26da394c1bb176d)) (q (w 0x1df42dc47598b0a 0x16524ccc5471716 0x193a4dbc6970ef2 0x2e6252fc56d073a) (w 0x4ec4024aa7844a 0x2b260c38c0a958f 0x2072058c0b10c01 0x2dbc44d4b0385aa))) (q (q (w 0x2e5e2878924960b 0x1caa5ccc22f15c9 0x1041e44bb78a56 0x131c21189029797) (w 0x1a0a601c53d0a7e 0xb3c653871f07da 0xd141a484ac9837 0x8541108016986f)) (q (w 0xcfa62ec22502e2 0x31ee1688c6d8472 0x1a02642c0470269 0x90410f4d418a1e) (w 0x366619488249ad7 0x82e10582051465 0xdbc262841f13a5 0x14f426387f086df))))))) (q (q (q (q (q (q (w 0x2cfc1e34c039806 0xf1e601851d106a 0x300e4518597114d 0x1fb2019c3b70065) (w 0xede3cc87df0842 0x25623ccc4230fd1 0x14fc29e842f098e 0x368e2cf857e9b3b)) (q (w 0xbda6d2c4911a25 0x23ca6d3c9850e16 0x15042878da98846 0xed42754dab8a7a) (w 0x36b632f865d0916 0x181260cc50f1831 0x36be21d85a3049a 0x7d655d81f50ff5))) (q (q (w 0x34526d8c4230fc5 0x8c45344db3848a 0x5bc0068d289b6b 0x92c126885a9a53) (w 0x36de1b68b0c849b 0x36e60bd83770da1 0x1f6236bc9430dad 0x8bc4a1c7f105aa)) (q (w 0xab26ddc33d0676 0x1f8a156c04f0b86 0xca44184dbd8a1e 0x37061948b8e9b7f) (w 0x370e47981011049 0x6020c7c18f1815 0x156c3274dc58736 0x95c6764dc78abe)))) (q (q (q (w 0x165c3314dc9859a 0x1a041f68c2a9b97 0xd342bd4c2b8cfa 0xf9c27c4dcd86a6) (w 0x14345c58be10e9e 0xcec4df8dbe9b9f 0x374e5f98d5c9ba3 0x10c26eac3170419)) (q (w 0x2552218c71b0e6a 0xf9c5e5471b9586 0xb941388cec8e6b 0x2f2e1d186ce9587) (w 0x30126ebc4bf0a55 0x1ad40834dd98462 0x4da083c0910d1a 0x2eec27b468d82e2))) (q (q (w 0x18ec32f46b589f2 0xddc2b94bbb85de 0x23f42e688fe9bb7 0x2c0e58188349bbb) (w 0x377e44b82d51205 0x378665982d518bd 0x33926f1c5db17d1 0x4439d4de58392)) (q (w 0x185a6f3c00d000e 0x266a6f4c261089a 0x37ae48c8851119e 0x219c49e88e51335) (w 0x37be287891e9bdb 0x1a4a6f8c63b1825 0x1c62082c103020a 0x12fc6db46938892))))) (q (q (q (q (w 0x13a45458de29b6f 0xbb42cb866309ce 0x37ce0fe8d289bc7 0x25526fac17b162d) (w 0x37de4a489511a1a 0x22f44608d0d1189 0x23140e489549a1b 0x20d466b89249bf3)) (q (w 0x254266bc8c512aa 0x20e26fdc8c10392 0x1ed458f483984ae 0x3400388529bfb) (w 0x24fc6f34dff8022 0x38061bb894a9bcf 0x380e40184d71205 0x23126ffc91b1bfd))) (q (q (w 0x135c3e74e0589ae 0x14fc70184230fe2 0x38143fe4e078a7a 0x382628e88349c0b) (w 0x20c2705c51d1049 0x143c7034e0d8a3a 0x3846264880e9c1f 0x384e48a8cd50d01)) (q (w 0x2bf270ac63f09d5 0x385e16484bd005a 0x383c6de88451b55 0x1ebc25d4e0f9c0e) (w 0x386e02a80829c33 0x55270ec36509d9 0x20a70fc0d701be 0x4642834e21804e)))) (q (q (q (w 0x240421187ee8233 0x38965af89569c47 0x38661c583d31c31 0x2f9c6258d6d0d55) (w 0x30543d789ab0dd2 0x16ac2b4838b07a6 0x1ebe2b48e188d57 0x236c638802d1595)) (q (w 0x63e0b2818e9357 0x260a625ce2512b1 0x1fc44cb87ed13d6 0x27ae1c584ba932f) (w 0x340b780071a01 0x12f41d584ec9a03 0x16144d043ab8972 0x26be1a789ae89db))) (q (q (w 0x1c0a439c8731169 0x12cc5ab4d6d8b36 0x1a341614b578056 0x26be4d784168d1b) (w 0x66a573c58515cd 0x2dec6054e19805a 0x34142574b7b975e 0x27a2605c95712a2)) (q (w 0x10bc59349e98b9a 0x389e2e68b909c4b 0x36363f88d8d12b1 0x2442714c51d167d) (w 0x2482715c8130992 0x10541db4e2d963e 0x2afc4874e2f8832 0x1ff426488b29c63)))))) (q (q (q (q (q (w 0x1fcc26488269c67 0x267c0cb82629c6b 0x38e631689a29c6f 0x2cd271dc04d0d11) (w 0x240a59acb2b0902 0x33aa71ec7f100d6 0x32c5254ceb837a 0x34960648d249497)) (q (w 0x2b42649c00f1925 0x14d443a4ad18932 0x310e2968c4290eb 0x2e22617c2e7185d) (w 0x14b46b445318a62 0x2a065bf8a809713 0x115264cc3631931 0x52464d44558ab6))) (q (q (w 0x341e0a48d069937 0x29f22ecc55d0bb1 0x52c5564a7d96fe 0x1b1e0b586c6955b) (w 0x1d0a6b4c52f1b39 0x14dc6dc47438a5a 0x28765418a1c8a6f 0xf1a1cfca83073d)) (q (w 0x2dfc05843c78a5e 0x14be58586e48163 0x2932372c0131925 0xec464c4a4d8a6a) (w 0x14ce299881a8763 0x3062363c24b0d8d 0x14d435a452d8a5a 0x11061b084408a6b)))) (q (q (q (w 0x1ad606c80d302a1 0x302c4a5481b8272 0x10bc4cb4c0b92b2 0x23a458688ca932f) (w 0x80c6944c19868a 0x2e0e0808b829927 0x23fa64cc1710581 0x2b9c4904d9d80d6)) (q (w 0x2b9e48e87e3124a 0x24b26dcc101105d 0x2ac460e4e3f8b9a 0x120c2834c1d8e9e) (w 0x24c45098b8e9c83 0xddc48e4e439266 0x232a722c4ab0a56 0x53c3b84e47986e))) (q (q (w 0x5bc003800d0022 0x16ae0c985aa9c93 0x22ce45984c7116d 0x392e4d08b5f1889) (w 0x312a540cb431501 0x2e3440f4b439c96 0x2b345404c4b916e 0xd745e64acd8e06)) (q (w 0x3741624bcd869a 0x393641b882a9c97 0x2b22727c6691241 0x6cc3554ac982ca) (w 0x1aae60a8a6d0f5e 0xc1a3d7c4bf1861 0x131c69f4e518392 0x24ba69fc69118be))))) (q (q (q (q (w 0x394e4ac8911098e 0x2492459c8b31189 0x18c44384e558a22 0x185c09485729caf) (w 0x12e425d844506da 0x396613a8d168253 0x2f361ac83511799 0x25644aa85cd1b19)) (q (w 0x25e44cb898e9b1b 0x38e446149978f8e 0x345a71cc8c1117a 0x16140724e5b84f2) (w 0x25b44b987a9102a 0x3965a1898509ae 0x302251fc0d7147d 0xb843fb4e5d85c2))) (q (q (w 0xafc19683149cbf 0x29ec579822304aa 0x260a730c12103ba 0x204c40788150c5a) (w 0x3944c282e10f52 0x398e33488b49307 0x204a732c13d1425 0x2d2a733c8c117f6)) (q (w 0x17c2734c27501ae 0x258c40588110b9a 0x133c4b6897312c2 0x1db4326864b09ae) (w 0x3944c1878b0f6a 0x19bc072c9850f8e 0x8242f345f18cd6 0xf6c10f81310826)))) (q (q (q (w 0x18b4296413183c2 0x38144228815063e 0x394336898309ae 0x201c17084ec81cb) (w 0x399c334850f123a 0x3944c28b610e16 0xde429d40e58be2 0x1c2c63187231872)) (q (w 0x1ffc3e489851512 0x25cc4b7880b0fea 0x135c26784d31c0a 0x265a072c5f101ca) (w 0x24822f8c0e5027e 0x17c62f88b6f0ce2 0x29a24b7c04f0825 0x35746aa8bf3194e))) (q (q (w 0x2384583498396c2 0x34455a499790c6 0x25346888a24956b 0x27a4631886b11d2) (w 0x133c2af86490c5a 0x173442349e989a6 0x24344878585108f 0x31144238952944b)) (q (w 0x14ec6ae8380908f 0x33b4166833f1bee 0x5341a5855904ae 0x111442386110c2a) (w 0x27a451280d10972 0x134c26384bf06f2 0x1ed43d4878b0e16 0xe065c58ab1130a))))))))) (q (q (q (q (q (q (q (q (w 0x111464f48478cde 0x19bc06884b912a2 0x252c68289571ca6 0x3942f884bf108e) (w 0x162c4c145f18cd6 0x18b42f6867e908f 0x27a64a6831f1872 0x56c29d831b14d1)) (q (w 0x268c23f871f0e46 0x27a42c2896112c6 0xb6c213842b1b8e 0x1ea43da876d05be) (w 0x1f1c5a1898f16c2 0x268e2f88e39130a 0x19fc43881f714d1 0xb6c28c85150c9e))) (q (q (w 0x2d0c5c787a90f6a 0x252c4728867130a 0xb6e18f89571a0a 0x1ede28787b71a81) (w 0x17c471c89a305b5 0xcec18f88c285b7 0x27a6325862d1347 0x230c6868dc90c29)) (q (w 0x1a0428c8dea944b 0x30fc18f82370a5a 0x19b44f48a251872 0x134c267838106f2) (w 0x34425f84b9088a 0x1ea438584c702b2 0x2e2c55889850f6a 0xb2c0508c708703)))) (q (q (q (w 0xb6c1c080e493d3 0x14b449043818be2 0xc7c36889510cda 0x252c4608d0512ae) (w 0xdb44f481710702 0x56406884b90976 0x39416d84bf098e 0x2dbc73142db8be2)) (q (w 0xde43348dea8703 0x1454215823b046e 0x2dbc61c870b0a32 0xe044c28b61131e) (w 0x393a1c0c5f105b6 0xe0616d838116de 0x1c8c164853b18f9 0x29d4631855902e2))) (q (q (w 0x16144b089630ada 0x143c58f496186f2 0x22f448e8949063e 0x1e2c3da876d12c2) (w 0x133c4c287c70e16 0x12fc25d836d09a6 0x199c263815901a2 0x56406884b908c6)) (q (w 0xb6c1c084bf098e 0x15b24b0c0e50be2 0x1db432486830b5e 0x26143e3852d0f6a) (w 0x143c333895116ce 0x252c4608921063e 0x1114231836d12c2 0x56406884b90976))))) (q (q (q (q (w 0xb6c1c084bf098e 0x2032072c0e50be2 0x34406142db9692 0x47408787548187) (w 0x47439d43818242 0x182456545af8242 0x131c25c81588be3 0x8a45204961897e)) (q (w 0x30c3fb4963823e 0x4fc4094097812e 0x289655a87f68187 0x5740b080e305f1) (w 0x12645e68a25133e 0x28961128c5481c7 0x2dac2da83b90459 0x255402985cd0a8e))) (q (q (w 0x1df441a866f1b1a 0x26145c58a6b0f16 0x8c44a7866b12b6 0x1a32029c88f12b2) (w 0x26fc18a82cd037e 0x26146da870b062e 0x8c4029875f04ea 0x1fc2029c959111e)) (q (w 0x3654447422d827a 0x39402988c512b2 0x29ec1128a6a80a7 0x4f4730468d80a6) (w 0x3943468835148a 0x2b643af405380a6 0x14e07280530d1b 0x10ac23a82851a21)))) (q (q (q (w 0xcec5b08dcf17be 0x301c0808d931886 0x2614385831d0a22 0x272a142c9c30ea2) (w 0x4f409d87f11552 0xa1441a89850eae 0x23b44a288c5124a 0x14c4ac89dd10de)) (q (w 0x8f4116447581ca 0x4a425a8506845b 0x2f842a384bf0a12 0x10644ad8955131e) (w 0x104c20b86690cda 0x2e2c55883d90d12 0x3944a787c70eda 0x27740ac412988ea))) (q (q (w 0x38241168c3888eb 0x1d5c09489031622 0x14c4628959130a 0x14e072868d01ca) (w 0x1d445b087af09ed 0x3cc17c41299386 0xb2c0518187053a 0x9e42338e5b0f9a)) (q (w 0x48402940a381ae 0xa14086883481e7 0x2514476886f124a 0x14c0798123118a) (w 0x1d7a079c0e512b2 0x14c07280f3023a 0xa140858834845b 0x23144a288ed10de)))))) (q (q (q (q (q (w 0x279431447af924a 0x1d7c3d78958911f 0x394116805301e6 0x394079875f023e) (w 0x4843af405380a6 0x2ddc40240f3823a 0x1cfc4bc836d0956 0x1d5c3ad84150e2a)) (q (w 0x50c29e843b0ec2 0x4e405b80c91552 0x23c409f8d7e845b 0x2f845b084c71552) (w 0x3240a1422d845a 0x20944e48b0c8eb7 0x263c3e587450832 0x209c41984c71386))) (q (q (w 0x201a3d7c511105a 0x10645bb81390192 0x131c4c7870b0f52 0x8b43d78905130a) (w 0x143c3a1422d8cd6 0x1ebe24a81348e87 0x8b409d8aa91725 0x90c6ff49e580a6)) (q (w 0x77453d8af3022e 0x45c6d3887e822f 0x279440387e305c2 0x14c116813d0276) (w 0xd842418394822f 0x277408b422d88de 0x52c0a68616822f 0x114c1f68266872b)))) (q (q (q (w 0xc9460e8b910c26 0x1e6c5c58e1319aa 0x232c4c287b50f8e 0x182133c9131212) (w 0x284c6e040618866 0x39a407143ed9052 0x151c1338be088a7 0x2434489890f0a1e)) (q (w 0x2dbc26384cf09a6 0x1c324f2c2a704cf 0xbec4f2470d889a 0x114e337811708a6) (w 0xa9c17d866f04cd 0xcfc1128a7c93cb 0x12e425d845f11d6 0xb3406b8b6f097e))) (q (q (w 0x328c0c388571cb2 0x114c4f280e301ae 0x114e335811700a6 0xde432782df108d) (w 0x1f1c4bc862d16be 0x214a423c9850e16 0x45e229811715b2 0x2b2a229c13b1029)) (q (w 0x2bf242bc00b01ba 0xb7c636422d845a 0x104c65c85c891d7 0x20fa4f2c1e107b6) (w 0x29060a4814b060e 0x13c4520801d16e1 0x56425584a90736 0x25e46e3850d15ae))))) (q (q (q (q (w 0x1d145b0898f0f8e 0xdc0ac84c71386 0x3452278c11713ba 0x34c5db4a41848e) (w 0x2ddc05f4a75816e 0x841cd86e70d5a 0x10646e3852b161a 0x2ddc22940219832)) (q (w 0x2b2c04280211066 0x1ea438582a714ea 0x144428589c30e8a 0x150420c853d0a1a) (w 0x13c40ac89850eae 0xa4a010c11700a6 0x8627880210932 0x37425d89ab12c1))) (q (q (w 0x8425f84c702b2 0x223c3e64021822e 0x38c72d827911b6 0x2dbc2638159017f) (w 0x8408b87a709e2 0x26ae2638b6e8d5b 0x1ede316831f0f6d 0x8635686670041)) (q (w 0x1f2c58689c91095 0x270c3a287250e56 0x2b64263898f0832 0x1ab608b84f102b2) (w 0x1ede42087b70e55 0x13c43568ad901c5 0x28e05180e28d5b 0x1ab405189ab02b1)))) (q (q (q (w 0x8608b84f10042 0x193c33f81f710e1 0x18b418f8c3906f2 0x1ed43d4870b0a2a) (w 0x263c5b083eb130a 0x247442888cf0147 0x5642638923116a 0x91c0c3821c89e3)) (q (w 0x2e3c2698da0830f 0xc7c4238c3906f2 0x37aa356c9850e16 0x133c269851905be) (w 0x2e3c19d867f03ee 0xc7c61c80a306f2 0x1c2c42888cf0c5a 0x248c48e89850f6a))) (q (q (w 0x272608b8021116a 0x329c4c1871d1b89 0x30e428a83790456 0x1c2c263898f16c2) (w 0x233c4e18745130a 0x182445a88511232 0x37ac1cd85708e3b 0x29d642888cf10e2)) (q (w 0x29d411a81410fc5 0x201c112822102e2 0xde419d8bcf05be 0x1db450985190a2a) (w 0x2d844c78c390e16 0x5c18f89850f8e 0x24740ac84c70e3a 0x84453a471d916a))))))) (q (q (q (q (q (q (w 0xcec113822b011e 0xc7c61c83790a2a 0x1db44c2870b1232 0xfac34286a10f8e) (w 0x18241538b61131e 0x35543404a75923a 0xde419d8ca70c96 0x1ed4385831f1872)) (q (w 0x5c53a84d3130a 0x22d44288919119e 0x27244ee871c94eb 0x244a010c1170042) (w 0x391c486884d108e 0x21ac63041178952 0x211e31689e111d2 0x260e474886b1305))) (q (q (w 0x27263278c470cfd 0x1ab24f0c6710041 0x1ab640a87ff0fea 0x2b2c05b80dd022d) (w 0x5c283844511b6 0x1ea46e389c30e8a 0x45e5b08509130a 0xb7c31683991305)) (q (w 0x158c4d0864f0faa 0x45c1bc87270b06 0x14c4c78dc70832 0x19b44c287a90e16) (w 0x45e4f080170042 0x38144b6880b0d59 0x56451f8acb01a2 0x45c25f84c709ae)))) (q (q (q (w 0x45e4f08021002e 0x17fc6ae85cb1abd 0x52c2c183a30696 0x2a7c3278c9d05be) (w 0x1e6c3da862d16be 0x1ea46e384190f8e 0x103c42346ad930a 0x27240f582210f5a)) (q (w 0x89416f8acd0c0a 0x230c18f8c390676 0x1c2c28384450d5a 0x10645b085090f6a) (w 0x26143d48dc7131e 0x16dc0e286968d5b 0x23a443589531aba 0x19d431683991186))) (q (q (w 0x268432787d505be 0xee439385830ac6 0x10641bc8dc70d5a 0x263c38587a90efa) (w 0x19b44c28b8b16c2 0x14c01089e1022e 0x27842638474822f 0x2a2c20a4117822e)) (q (w 0x1ab606e84b888eb 0x860108669022d 0x8208bca8b081d 0x44c1f647ad8242) (w 0x99e17d82671246 0x1eb4133811d01c5 0x99e3398021054e 0x214a1f6c0dd0459))))) (q (q (q (q (w 0x2e3441747ad8f6e 0x312c18f86eb0392 0x1c940a280a28f6f 0x28e420872b0e12) (w 0x312c18f8aa714d1 0x28c08a87b7002e 0x28e09280f90246 0x56408ac12312c5)) (q (w 0x99c09280a3098e 0x99e33780a38042 0x99c0ac89ab09e1 0x13c4133885689e3) (w 0x1edc4f283ec8f6f 0x28c029800b09e2 0x42c50943ed8aa6 0x99c1f687ad16c2))) (q (q (w 0x27c07144f18042 0x135c0ac809712c2 0x841f684f1098e 0x25e051866d04ce) (w 0x1d82051cda90fc5 0x126408a426792ee 0xfb63358096822b 0x4344398e51105d)) (q (w 0x2dbc38e44f184ae 0xfb404b8159098e 0x2fc2788b4a8aa7 0x5c3d380f901ba) (w 0x3e406e81290a22 0x25c53a85530042 0x143c09440bf87da 0x4a461c88b48253)))) (q (q (q (w 0x12c10f822501ba 0x154c01080f901c6 0x345a05fc3ed017e 0x27c3e680e3911e) (w 0x842a980bf013a 0x25c33487a7012e 0x3392010c0970cce 0x2aa45b740978a8e)) (q (w 0x24944ee81390192 0xb3464c40bf8042 0xfb622886928253 0x12ac254837b06e6) (w 0x263c5b0874507d6 0x23b4437895b1386 0x245401b894f128a 0x4e40648aa9016e))) (q (q (w 0x843af866913ba 0x35ba05fcad9017e 0x26a418144518876 0x13c638987050676) (w 0x9522a9c0d90271 0x65c5df4693836a 0x2cac28189dc8e3b 0xc7c194881e8f5b)) (q (w 0x211e2aa85808f6f 0xb1a42bc00519ed 0x29b4313857f150a 0x15fe0918138858f) (w 0x4d2313c2710c79 0xd3c207463d816a 0xd3425b434f869a 0x45409c440f86a2)))))) (q (q (q (q (q (w 0xbe24b1c0dd111f 0x54c4cf82cb0192 0x25de0b0815d029e 0x27c4ee498398ae) (w 0x1f542b18726930b 0x2e8c2b188188fab 0x27263ea84129033 0x17fa4f0c24b1c35)) (q (w 0x33ca4f2c5630aca 0x5545364a3f81ae 0x1bb61c586ed19c6 0x63a53ac2310be5) (w 0xaf409c418f8e52 0x25c64b8867e8e53 0x265a53ecd2d0029 0xca458f49978b9a))) (q (q (w 0xb343158a9a950b 0x2faa553c6630cb6 0x175c4534ab5871a 0x322a565c8970fb2) (w 0x6b456f4b078b2e 0x2d0e69785970afa 0x105a5c9c1dd1985 0x8f43ed4bb787c6)) (q (w 0x24fc473836a977f 0x2fae05c8cee979b 0x22943ec87911121 0x15261a585488f23) (w 0x247a432c8651499 0x4f43ed4c1d9c5a 0x89438a8c969873 0x404191869e987f)))) (q (q (q (w 0x31161e0869f8002 0x31125dfc13d177d 0x18ec5e04c458392 0x23d4432892c988f) (w 0x168c5d648658002 0x312e1768cec975b 0x2f824d3cd21134d 0x38fc4974be18002)) (q (w 0x2d860008b6098ab 0x23a630c0011b29 0x10844904c6385a6 0x8945bf4c6d91e6) (w 0x23cc621882498fb 0x327e0fa833e9933 0x29a229ec0010a79 0x1bc46a54a698002))) (q (q (w 0x1fa40bd87d88de3 0x33960b18d6c9973 0x293401c8069020d 0x14fc3ab874d09e6) (w 0x41e00083c10846 0x3142676c13f0fb5 0x62c6d14c51800e 0xe440ca858099df)) (q (w 0x1bc63788b1e99e7 0x229a67bc1dd02a1 0x201a682c94b02f6 0x43e34d0d8276) (w 0x30160008c048f8f 0xcfa688c13f1c79 0x45b14d159aea 0x345e57f82c496c7))))) (q (q (q (q (w 0x5423b5c0010ed5 0x34b6165888901ae 0x1502252c0010949 0x44e545418002) (w 0x13e600084f89397 0x13ca27bc00109ed 0x429f44f38002 0x12ae00084aa8a7f)) (q (w 0x12a2256c0010959 0x427d44a98002 0x129e00084a689f7 0x102a4ebc00113ad) (w 0x4535440b8002 0x28e60008a3894d7 0x27125afc00116bd 0x408d49c58002))) (q (q (w 0x262e000898a8237 0x2e2a342c0010d09 0x44e14b8b8002 0x1f2600087c89387) (w 0xe9a01ec0010079 0x418343a78002 0x6060008180860f 0x2fd23e0c0010f81)) (q (w 0x40d24bf58002 0x32ae0008caa834b 0x1b523aec0010eb9 0x45fe46d58002) (w 0x21e000808697fb 0xdfa00bc001002d 0x44c7437f8002 0x1ade00086b6931f)))) (q (q (q (w 0x1b424dac0011369 0x464e46d18002 0x26060008980993b 0x2e42199c0010665) (w 0x45c74b918002 0x2f7e0008bde971f 0x16c251dc0011475 0x435745b18002)) (q (w 0x274600089d08d5f 0x26626afc0011b25 0x409b49998002 0x35b60008daa826f) (w 0x373a62ec00118b9 0x43754d758002 0x30de0008c368dd7 0x301a6bfc0011c0d))) (q (q (w 0x46ec4c078002 0x364e0008db49b1b 0x13b26c7c0011b1d 0x471344ed8002) (w 0x36860008e429b2b 0x1a8a6d1c0011c89 0x470746a38002 0x268600089a09b53)) (q (w 0x391a5c6c0011719 0x42944dab8002 0x30860008c208a53 0x369a010c0010041) (w 0x40294da78002 0x39600080e480a7 0x27ca2c8c0010b21 0x43ac49f38002)))))))) (q (q (q (q (q (q (q (w 0xa1600082848eb3 0x2f8a000c001017d 0x2dc205fcc130b2e 0x1ecc20e806500d2) (w 0x2f8e10f8016883b 0x1d142554db580d6 0x345e68b86289b83 0x2c1e5eb834d160d)) (q (w 0x26ea6e2cbab0829 0x1c9c2094dc98392 0x376611080169b9f 0x2f046e5829f1a05) (w 0x37de28789229bd7 0x381e26884d50e45 0x5a707c29f05e5 0xcf46a5822514a2))) (q (q (w 0xb9c557865e9c27 0xe3c33788469c37 0xfc42fa4847832e 0x109c3ab878b0a7e) (w 0x313e06f8c4e9c4f 0x3162716c6ff0be5 0x3166331865f0b42 0x38e620d850d0a7d)) (q (w 0x299203ec07d04a9 0x1dc2d34e3f83c2 0x390e0da8ac880ef 0x304a722ca010a81) (w 0x1c62557c2e7155e 0x85a38cc4770122 0x8245b64e478346 0x236c57e4e4f97d2)))) (q (q (q (w 0x177451948db800a 0x11560d584549ca3 0xb220c2ce470309 0x12ec33183ad1542) (w 0x1caa723c4e505da 0x12aa72cc0c70182 0x36043da4e6186da 0xc1a733c6831cc7)) (q (w 0xca46a54e698392 0x39b609e88329cd7 0x14fa737c50f09e5 0x1840284e718846) (w 0x1cfc25540618826 0x39d633785549ce7 0x39de3a0874f09e5 0x4e273cc1930b01))) (q (q (w 0x2042214e7b8e5a 0x39f62268b628887 0x2f8a73fc44d09f5 0x305c00b4e81837e) (w 0x3a164f88c509d07 0x2f22743c3af002d 0x13da5e4c1e70006 0xbbc6944e8981f2)) (q (w 0x10dc5e942f185e2 0x3a2e4b7805097a7 0x36e2746c2d31139 0x29325cac91f172a) (w 0x165c6e64db98ea2 0xcde4fa83369d1f 0x2ef2234ca6f08d1 0x29be2cb89f59b9a))))) (q (q (q (q (w 0x3a4600780130029 0xb3458acd811629 0x3a5636e81389d27 0x20aa74bc44d0959) (w 0x361a74cc8b710c2 0xc5db4e9b862e 0x31c25dbccb1005a 0x1e2a74ec00501b2)) (q (w 0x200a74fc5f71b02 0xea42bd4ea185c2 0x31742b74bbd977a 0x2c5454489d49d47) (w 0x75c6b549d58f92 0x35ae3a284ac83af 0x2c52731ce630cfd 0x4bc5c54ea58462))) (q (q (w 0x3a9e21d8602825f 0x1f22754c22f14d1 0x143c29e4b47968e 0x2f9614d8be49d57) (w 0x383e32d8e0f0cc5 0x398a756c7930f91 0x19c44824eaf8b9a 0x3ace2878b109d63)) (q (w 0x2c5441382d3158d 0xe12563c89914d6 0x10d42098415079a 0x3ad6217853e870b) (w 0x3452135c08b04d5 0x10842a04d1583be 0x3ae63378d7c9d6f 0x18ac33f83351c59)))) (q (q (q (w 0x3ae448785cd0cbe 0x1ed43c58a27059a 0x3aac7584e2d9b02 0x35f471684bf120e) (w 0x13e2716cd810eae 0x8f421e4eb18a22 0x36043858b1516d2 0x8f4712443d9c5a)) (q (w 0x1a446b98d829c4b 0x8842fc857c8d23 0x30b60d48c2c9b07 0x86418a81211ae1) (w 0x5a45f282950e06 0x35cc552869097cb 0xb432e8be50d23 0x24542cb857d0af6))) (q (q (w 0x1a4614f8690954b 0x322c2468a8b1b9d 0x35f455286911b96 0x24542cb890b119a) (w 0x35f4337843d1222 0x242e1128c048d23 0x2f9610f8aa59132 0x289c4d2cd811349)) (q (w 0x1c0c2c18a278c8e 0x2f940e98aa51ae3 0x35f43488cd51d72 0x35c2348c43d1222) (w 0x24446be81df03a6 0x2264485821f087a 0x1de415485949217 0x1e6c1688bf30c26)))))) (q (q (q (q (q (w 0x1f1c58a8a69133a 0x242448785470f92 0x19bc552c90d109a 0x1ccc4e14be5844a) (w 0x160c4ce8ea29ae3 0x1c0c55285470f92 0x87c0ef81d3121e 0x35f4489889917ca)) (q (w 0x1a44486843d1222 0x2f84483490b9216 0x172c33a86030832 0x151c3e487930b6a) (w 0x87c0df81df121e 0x243421e89111afa 0x16cc02185b4954b 0x29a43c982d10cee))) (q (q (w 0x243c2a387c9162a 0x18cc55282250cde 0x2424348890d1216 0x244c6be82fb1132) (w 0x10e6be8e75041e 0x361a348c2d71315 0x10644c7490b85aa 0x2f965f9833a954b)) (q (w 0x4ec40282d31c0e 0x242428c851d104e 0x8ac44c88cb109a 0x1c2c563890710fa) (w 0x241c4c78be11b02 0x289a426c0430832 0x296448a4a2799aa 0x22642c18a271bea)))) (q (q (q (w 0x267443e8913087a 0x2b1a021c0430f92 0x243c0218605044a 0x213421e89111d72) (w 0x2d1a021cd7d0cd6 0x10fc10f443d8782 0x22662878be0909b 0x1134513c3c109f5)) (q (w 0x2b1e44d8897114a 0x2d1e26084c50e45 0x2dda3d9cd710f65 0x2f825bbc70b0f52) (w 0x4047584cd58a3a 0x40418e86ea9ae7 0x37d611e8a689afb 0x270a08dc62d0235))) (q (q (w 0x38b61bb8dc19b82 0x399a73ac23d0511 0x18b45c84e67863e 0x3ac65b884a49d47) (w 0x16ba27bcc3109ed 0x88c618c1390322 0x1dfe3bf82ca9d73 0x88a618cc311d72)) (q (w 0xaf4473884f0d6a 0x16bc18a4eb99862 0x30c437e8223057e 0x64c010892e9d77) (w 0x1bf475d83090586 0x1ad2184c9591d72 0x30c4473830903ba 0x30c44738d508613))))) (q (q (q (q (w 0xa845ce46fd9d72 0x30c415f8315143a 0x16bc33583091d72 0x1bf40ee8a650006) (w 0xa8637e81dd0446 0xc26586844d1ced 0x16e237ec513105d 0xb544624b9d9d5a)) (q (w 0x35461f885d89863 0x17f473bc04f043d 0x3741d78c151652 0x1ef63de8684875f) (w 0x2af674c831d1579 0x85a183c261060d 0x12c5494ead8462 0x7745e44eb98dba))) (q (q (w 0x3ae44ee8c6907c2 0x59417380670006 0x334c65d4eb982d2 0x39ea65dc00312de) (w 0x171c12c81e701aa 0x8842fe8413082a 0x32ec5a48cd302a2 0x2cec73d81e699a7)) (q (w 0x104c20a89870b8e 0x105c2828bee9d77 0x17f41108b3b1646 0x32ec6698ebb0866) (w 0x32ee59d841497df 0x3ae45f782231526 0x2a4e0b481650b2e 0xd1c1a585b311c1)))) (q (q (q (w 0xed61da85a697df 0x18da5e9c5db17a5 0xc7c733867f08fe 0x12a2669cd810f6a) (w 0x2c2c4584eb9945a 0x3aee121885a9617 0x344c4298dd70cbd 0x2dc3e38a1f0ce2)) (q (w 0x1cac0a9835d0576 0x9d6114827704ea 0x88a6ebc42113a1 0x1c344784ebd861e) (w 0x23cc48088fd11f6 0x29e653c892a9d7f 0x245a6d6cda51b59 0x14ce49889070a66))) (q (q (w 0x2c9a760c4c90f9d 0xddc74b4ec38462 0x9d606c82749d2f 0x12be49184af123d) (w 0x344a762c43b0105 0x4d23d7cda50f5e 0x1642758dad091e 0x48406480dd065a)) (q (w 0x168c42d85a104ea 0xaec54182771a3a 0x10ec1ee448f84da 0x50c028824d0106) (w 0x484064826d0ce2 0xc0648ceb06ca 0x216c13a81d90cde 0x9b45418d1d0b46))))))) (q (q (q (q (q (q (w 0x369624782770576 0x36b63f48e2d0fc1 0x3b1e7168a670951 0x3b26413822f14d5) (w 0x3694765c0550285 0x1684064848f09d6 0x168c42d827501ba 0xaec1368a831a3a)) (q (w 0x1643d7448f84ee 0x19c41ee47af865a 0x15404180510876 0x3246758121049a) (w 0x9b442d81d90006 0x344c1b287af0eb6 0x216c337848f0cbe 0x9b413b8d1d0b46))) (q (q (w 0x9d409082bb1506 0x33044e78b6080ab 0x2a1c3e38a1f027a 0x29e429943dd897e) (w 0x2dc1ee448f9262 0xc1fc827700aa 0x198a1eec0dd04ea 0x263c660425984b2)) (q (w 0x287c12c84150832 0xf7400182bb0f8e 0x9dc05b827501ba 0x24bc62a8a7484b3) (w 0x26d46ca853907bb 0x38c4299cd810f16 0x38ac497475b8b06 0x12fc331875b0f5f)))) (q (q (q (w 0x32415d84bf1866 0x5c12c80dd00aa 0x96615f8275109e 0x243c41383290de1) (w 0x21fa378cdc114b2 0x1bc4446887d0612 0x5c31585328613 0x12fc71887af0cbe)) (q (w 0x94409e8a130612 0x178410682518b06 0x7641dc804907a2 0x16602c8eca841b) (w 0x33ac0a182510105 0x48402883b90006 0x144196820c84a3 0x9440ec812100b2))) (q (q (w 0x76402c8051081a 0x2ee41b6856310b6 0x9642b485810afa 0xaec05b826d109e) (w 0x32406e8055057e 0x9dc2aa82750242 0x3b1c2c8891080b3 0x1f1c3a2879b1d7e)) (q (w 0xf72106c48f1386 0x160c3d78e31195e 0x1e6c3c58ebf15de 0x83400b87c71b02) (w 0xc05b85550ee2 0x15402c80c901ba 0x9dc15d82bf04ea 0x9d415f884f04ae))))) (q (q (q (q (w 0x185422684ae80ab 0x8366d188f280b3 0x152128cab11715 0x11ba02ac6710cde) (w 0x36fc19e4259890e 0x116412c865e84eb 0xedc212892e8613 0x123e1128b14884b)) (q (w 0x12be54182ed15e9 0x14ce3d784211555 0x24b447a8c451055 0x178650988b7122e) (w 0xbca378c34f1191 0x18e45fb8c1309ce 0x1b1e0b181690d8e 0x2daa3adc3a308a9))) (q (q (w 0xb9c6f8485b8772 0x18ec68b8c2290fb 0x239a43fc2e704e2 0x19c452e4a599d1e) (w 0x2bd6185821e95df 0x10a5dccb2f0591 0x38fc6344c2381aa 0x30ce5a480dd184a)) (q (w 0x38ea622c0031c75 0x1b72660c04b14ca 0xfe2675cb330102 0x26c420b43f98966) (w 0xf8a689c36b1363 0x1e8e55087a306be 0x2a8268bce190829 0x1541644d958aee)))) (q (q (q (w 0x119c06b84bc9b47 0x4942a94da58716 0x38ae263853c9be3 0x18126d1cda30585) (w 0x37c6674e3b8b46 0x6341758da29c7f 0x324e2b28c929d7f 0x27ba51fc005147d)) (q (w 0x103c67149ef83aa 0x2e9e2078ba699c7 0x323a645cdcd1915 0x103c55c4c8f9a42) (w 0x378e7478de29573 0x31425decdcd1779 0x5240e7416f82de 0x28605084b8839f))) (q (q (w 0x30b2628c35118b1 0x3a3c3634c2d8ab6 0x1c661a487188d8f 0x2df21f6c34907d9) (w 0xcd460d42c7858e 0xfe601583f896fb 0x2fa010c6470041 0x26405040bf82d2)) (q (w 0x2860018cc08133 0x39206bc0d711b5 0xe2c16340e58c8e 0x236e0688e46858f) (w 0x28cc5b686c70e01 0x1c061128be28d8f 0x1daa60dc33f137e 0x222c209476b85ae)))))) (q (q (q (q (q (w 0x187425b488b92ce 0x3166080882a8c3b 0x3652660c1711b45 0x2ffc2c043ad875a) (w 0xed61da865c9b2b 0x1d7621085cd0eb9 0x38d250dc61f1435 0x1d5271ac98f19aa)) (q (w 0x38a45b046a38d46 0x1645334e29931e 0x201a02cc12f1562 0x150429f84c90a1e) (w 0x391e1698d8694cf 0x3b1e3fe82e11189 0x33960cc81ad19c9 0x3b2e3ed86bf0fc5))) (q (q (w 0x10f20d6c1ad1765 0x245c47a892d18aa 0x30c661888909767 0x3b3645382d512b1) (w 0x3252767c59112b1 0xedc7654ed185aa 0x380c72e43b78fca 0x23ec47f88031206)) (q (w 0x3b4e28788f29d97 0x3aea76ac8711859 0xb7419f4ebb848e 0x1c7c391815b0a76) (w 0x10846ee4ed789b2 0x1ee276cc5f70be6 0xf9c1e447b9863e 0x20c0a080268793)))) (q (q (q (w 0x50620c83be804f 0x23fa1f3c0f10271 0x25945d24e019c02 0x1084460448b8916) (w 0x38ee1238e3a974b 0x102c1f4834717f9 0x3b6e58c8a6897fb 0x14f42a0841f1ab9)) (q (w 0xfc0f681ce9dbb 0x392a0f6c3030602 0xe840544e4b859a 0x3b7e1c184748153) (w 0x18a25b2cb650ae1 0x1f3413c8e5b0cae 0x119c6d287a701c6 0x3242071c7cd04f2))) (q (q (w 0x2552233c5970916 0x2402245c8a515ca 0xc744124657882a 0x2b960e488fc8f9b) (w 0x201a6d2c1c90dd5 0x352c7664e5b85a6 0x1c344a54ee18676 0x24444ab892112a2)) (q (w 0x3b9611885f49dc7 0x3b3e4818ecf1265 0x28a440c0051101 0x2d844c78b3f0a22) (w 0x3b9e17087f28147 0x1a3a548c6091521 0xb3c1688c811b36 0x353e05d8d4e9b37))))) (q (q (q (q (w 0x68e0d581a30add 0x3ba651983fd16d9 0xcea5e9c36517a5 0x151c45e4eeb9576) (w 0x283c4524eed917e 0x3bbe263898e941f 0x3582019c1bd0065 0x108c4c741bd85da)) (q (w 0x3bc625f8b0c9ac3 0xc40dc826d05f1 0xc601782cb0592 0x6e64978e53131d) (w 0x24bc4968a7916d5 0x3bd6194882c9de7 0x20cc498851d1509 0xac5dc4a8592a6))) (q (q (w 0x18b43094bb98822 0x211e33588469def 0x169c4bec38712f9 0x3be633783e28b4f) (w 0xc1af838719be 0x180c2ef83e2870f 0x1f822efc0030826 0x369c500899114ce)) (q (w 0x337e20c89c3162a 0x337c3fcc7f9002d 0x19bc003848f0bbe 0xe1c2d482ed05ce) (w 0x6ec16685631be2 0x211c0dd85a7108e 0x368c33787a28377 0x16921c3c0031d7e)))) (q (q (w 0x2eda1c3c38712fa 0x19bc0c8802d1362 0xc13145a59b46 0x33c448442638012) (w 0x157c2ac89191282 0x16a40d982628b4f 0x211c1c385a515ba 0x6ee6f881bb0006)) (q (w 0x20a2131cec90fc1 0x6ea1c3ce7f14d6 0x2c6c58a41bb8cde 0x1a4a3d1c2cd0b4b) (w 0x644111822103a6 0x349c7a3002e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150620989089882620001),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1425454),(12,132502963167313),(15,10847144907794660253719),(16,1035928528602734689),(19,62871485216827957417484428),(24,614078108213526074062827298951),(25,128102769434758),(30,827043686533867342118183862342),(33,14362787926),(41,9150666050926625734753),(42,1121499123834839191),(44,8458364038432407622417266235858994),(48,4888573282713417055802934101672075),(49,1414162722278776874),(51,932346290217803914),(56,12349530259),(59,8855486620552029077654),(62,8855378505021028368525),(67,874015894275579625869024706589),(70,931039717331005828323848421448),(71,52174511276858908223245567086349860904),(73,916177787583101432530488442964),(75,109412029908202684592807978),(76,118761685672083),(80,7896138809287613046923),(81,8043708243432174264408),(82,1445686270402904102),(83,113259362123823),(84,3166841946426044148030950735741819418986127386),(88,75264524646595972656660652),(95,9187568552323835166893),(97,131951127035928),(98,1044962121035997319),(103,101167351947411),(107,8486470661088258408595),(113,8966171580347039801491),(114,1080990366688026721),(115,819741454247182390),(118,74961333870937287085457558),(121,1116995522328051832),(130,122407096840672632358789126),(131,17780392065163277217908578819422519313),(137,707150362641645626),(138,986406528176316550),(139,72846193301955953345216706),(140,8117553796212875042955),(141,4464630029828141572125),(148,824256598410469415),(151,63779392602162),(152,8855495627750747005067),(153,9187577545776375971992),(155,26391433527334),(160,127007485648977),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,155186539809360768382819225098628385595426),(172,14362820694),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(183,1026919682832433320),(185,118211393167510),(187,1080985420496978064),(190,175925820252177),(192,846853145309220565352855535686),(193,9150666051479267565734),(194,411078048925822023393198867443441444667426),(195,1085468127255675049),(199,8929264587446643253417),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(207,1035927981531652230),(209,1612345298024603689),(210,1504253408134668358),(214,100617193595030),(216,109962371203209),(220,1117024663345430608),(221,70427825131363636599718023),(222,1121496923670519943),(229,13355924648406880313355),(230,163425616307353245215308726278),(231,262473513392659557448776220682),(232,10994736881380184383498),(235,129204361732241),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(246,52174349017582079009859655311515041832),(250,136351656902713),(253,247614002861602096447494873094),(255,12685009069),(256,981902926401323098),(261,1121528813870096557),(262,6937153602761000305435512970862614),(269,96768767647783),(276,100615448510550),(278,599232500292500697545736077446),(281,4169428061659701911574),(287,2271877479334687806636249575604240),(294,8892357563211104788625),(295,833263249520951440),(296,371),(297,963870386017198219),(300,1103514964244193426),(301,1035927976296177703),(305,963856091828633647),(307,23690879032),(308,1121523315976298665),(309,2312442300355490579888528234397719),(311,828762948898177171),(314,1441283832623792176),(317,837769598330101906),(318,56826413423925238221193362),(319,1089973376486105234),(320,1089973376620322962),(322,279804675603064522010156875805),(324,483376),(326,122105972384090723415695394),(329,100615649837142),(331,8523413684433464967302),(336,1080966727188471920),(342,130305953980587),(348,64987400589598832329089163),(355,4929219814729685833611690047226006),(365,932341339932147846),(376,9187505471138766872729),(378,136351858475160),(379,175925618925585),(387,517946396431958042),(388,9187568539678109270162),(405,6936818046012461760659),(408,12685099164),(409,3691380761),(411,173177108365360),(412,127008761045161),(423,13960339651),(426,156547503123621811077211596800599509188642),(427,1630361895557636173),(439,436896997912944662),(444,21475827765),(446,11437499272096421175334),(447,846849518089030855946956030024),(448,102814740168732),(450,69823878784447326914625681),(451,856720399398554260308465418266),(457,963883583378350214),(458,203417369329699),(459,64685206127272410331078795),(463,75264561576132708304052391),(467,8296332496021207130562548075782162),(469,9150553451042148909206),(470,131957033328807),(471,596756922740532746384017907851),(472,136905439715529),(474,75264635363109005356892328),(475,72543592885137675330650128),(477,2028466290842674116885172300431366),(479,127007553347719),(481,127007620407462),(483,106394622638975222121504855),(484,262473514573408822846990909450),(485,208914994790459),(489,125908511481958),(490,8633913996643820191879),(494,13577884630810639466543),(495,113263389532298),(496,70428415458710187276583046),(497,1053962173263995018),(499,14563885209),(502,2332724718724998253256490438705158),(503,14020043469356679004211),(506,1040456872678252694),(508,126458401448087),(511,1040432681274695830),(517,1504246261309063238),(519,14497276099),(526,454635022720153215127120197213664087130129),(530,131955220938833),(536,2271877489007275099306782794203152),(538,8412670175645416308881),(539,1121528814205788361),(540,68916594069877852527411339),(542,486447589735653418),(543,1450044),(544,117112015798416),(545,1080978823225868465),(547,9187573052624927908041),(551,9187564043226314367183),(552,1085487920612253835),(553,133051443986456),(554,297137347494716231541116469282),(555,282280555275775397087943393307),(556,1089990971155439762),(563,616567288468577162365918314690),(564,599232500292505204447992463560),(565,981902380739747986),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(570,8892357580805170053314),(574,9150404798711757217846),(576,1026940026482221263),(581,11807033228536776048688),(583,1450040),(589,125358755668103),(590,1085495067505270953),(591,132505044328583),(593,824250001340702771),(594,1540279456911474758),(595,12617969311018801217558),(596,1540279456911474710),(597,1540279456911376406),(598,1540278906820018198),(599,136904567341239),(609,122408203798455938494070850),(613,114363101438023),(620,2434136767347830231678982132613144),(625,1441214006856900633),(628,9187505488733100589209),(630,544997684231733304),(632,15791237168294584082458),(633,1558296054712647754),(634,29319845736436971480891418),(635,104580053358461655569883162),(636,1558296054712582170),(637,1558295504352788506),(638,752131377562066966),(657,8412710713539151020189),(659,14832844956),(660,4169432588351825379376),(661,12618090910408166268950),(662,63778184716348),(663,108207753172555520635887714),(664,1585333595798102089),(665,72543445311166390802784337),(666,57491443542417847953778846112267059206),(667,34760565381070958293868591),(669,15089945614031377539106),(670,193520556802136),(671,193520556802128),(672,193520556769360),(673,132506856317129),(676,32040297801453765893636102),(677,194621209362531),(678,194621209395299),(680,1080977169931173935),(681,12282183815),(682,16242262243),(703,14698070155),(707,13577312604388663763017),(710,13208413748962376736809),(712,62128917250127),(713,13282196222757367775272),(714,891425031574052344718489354278),(716,1085496168560664777),(722,131951059468335),(723,1666464917665529957),(724,1117020816129196200),(725,74962256293718160435437736),(727,1080966725309087856),(728,940939005888303287318314573850),(743,12064621030353373036610),(744,1121528813870399654),(747,1657386792259280913),(748,277331515939561726010775109666),(751,596757829139718026979221807239),(752,70730204155715732374290479),(753,131957302050988),(754,130307833176236),(755,131957301846188),(760,569508639874179046496250413171),(781,1711431637256331309),(782,9039999095636198351046),(783,134704335896755),(786,1396146123604959254),(787,8966135550450710536373),(791,1450043),(794,129206509478033),(795,13724918087124272185396),(798,4462655056206179551408873255616652),(800,136355885498580),(801,134706416484532),(802,136355885252788),(811,1089985472321437774),(818,1121523865061097589),(834,432),(835,14351864145614343323654),(836,1035945575932575878),(837,10469769277),(838,9150409303963403862136),(839,14315123789751604543522),(840,544999332492271641),(841,8855279430228010729607),(842,15089733908562725388294),(843,15089887040847405711394),(844,819741449146253359),(845,3449143),(846,986402681496641734),(847,3394610777814538207261),(848,3547451),(849,106391228167839785646039128),(850,75264635363109004216041653),(851,3350799),(852,3514641),(853,74962330121229603585056975),(854,118761685926071),(855,481918149437308975),(856,3547417),(857,3186971),(858,873798944500670602),(859,3959832618),(860,3318043),(862,3514653),(863,436899197003194416),(864,14499591230488700059682),(865,75264524655624065786445995),(866,14794739135668052885538),(867,616567590700045578468744102033),(868,3187043),(869,1711427238203187229),(870,10884029392041627942946),(871,297140974714950986839901093940),(872,517972787932479526),(873,2150183023526277184971203076702218),(874,9187564043217656315964),(875,1089970077414260850),(876,3350827),(877,34760011924705551143452694),(878,114363102093451),(879,3481903),(880,3547439),(881,1121523865060548665),(882,13087727702),(883,14315123807345938333762),(884,1117024664621293736),(885,32989308600346),(886,69823436044572409723961478),(887,837768498281513018),(888,13960241230),(889,8412539555311223431340),(891,3547447),(892,614054529363309102598229131288),(893,3350841),(894,1053928081825964123),(895,136903694680169),(896,11408908334),(897,1085496168627437740),(899,1711434386572542012),(900,80273610948675),(902,111829881547431942942285874),(903,3088705),(904,12550611091),(906,3547457),(907,3187015),(908,2028471242300489109506482273075206),(909,9150639005139001606187),(910,1040455772629557383),(911,14942313105852063088706),(912,80273610948709),(913,15052993570294320398402),(914,1035908187906162790),(915,1085496168627699915),(916,101717107859610),(917,1089951383434608754),(918,102816082608283),(920,3481935),(921,3514703),(922,262473514573408822846990909467),(923,3187027),(924,127008761258150),(925,1080944184179867760),(926,3579078226248215167005),(927,3383639),(929,4243188036150737166358),(930,3514711),(933,8892357580805304238225),(934,3383643),(935,3416411),(936,3514715),(938,702641815480746012),(940,544997684231667760),(941,297137347494756763937762803746),(942,4169446099150103339037),(943,1116972981198831736),(945,1053922586415644778),(948,118211594363033),(949,36574286124867380446683161),(950,3449191),(951,63140763971218915807341201539184787522),(952,8523413693231168536710),(953,1094503917571063974),(957,2974017),(958,3416427),(959,842273747109200022),(960,136903694032953),(961,127008760971335),(962,1085494518957662409),(963,1515580),(964,995415378779332754),(966,65894427117316265315844242),(967,837765749569536138),(968,70729023455985531276099638),(969,3481963),(970,1094495120471548054),(971,12416573609),(972,8486150848334338334799),(973,3449203),(979,15705358563),(981,85221144526906),(982,986406528176414855),(983,1080981568514555993),(984,1117010367814959162),(985,3948067152569081397327),(987,12483526717),(988,59379802398768),(990,30239925518358),(992,114860719424482289627127837),(993,3383667),(994,9187564043225576104141),(995,420),(996,424),(997,4243215057748501389391),(998,927827290380279867),(1002,74962293200719307437859016),(1003,1044962121573064870),(1019,684627416971264024),(1020,100617126207534),(1030,873794544776331398),(1036,74962293200719307437867208),(1037,873798944500695178),(1051,9150287705671201398812),(1052,101167351930931),(1054,819735405792378934),(1056,837749804301860922),(1058,9150566928848098377817),(1059,1040445325926916231),(1061,927821796849270862),(1062,11745443900),(1063,102816082608267),(1065,981864992377716826),(1067,8929206034605582499975),(1069,1630414673122517090),(1070,927843787483856943),(1072,175925820325917),(1074,8634004020802041372698),(1076,481935743771099215),(1078,6789226075725338370219),(1080,2454431560583041301546289728946210),(1081,981886983817895994),(1082,12322906976431257542726),(1084,1121523315305160857),(1085,1121523315976560841),(1086,9187573055923462529205),(1087,9187573047676252905653),(1088,8966153565948462940307),(1089,14429937811),(1090,133606837706953),(1091,968374534997622918),(1092,968374537145409671),(1093,8744783628215493673154),(1095,986406528176275590),(1100,6510305360),(1113,1117010367815032890),(1133,9187559539076192723097),(1141,175929980952593),(1157,8120664119),(1179,1035926881885814886),(1185,1116992772810154000),(1198,1040450275608019079),(1199,100949475365906288218857546),(1200,7748470262960195641433),(1201,120410953146502),(1202,1026942225639678146),(1203,13893189833),(1204,977399328853983289),(1205,1117019159009239136),(1206,1117019161626460249),(1207,114363102224523),(1208,63778922659896),(1209,1117024659184681049),(1210,968391031765778567),(1211,9150458859502760444038),(1212,3449209),(1213,66497856748214234832306316),(1215,13577312604388730871887),(1216,4464634536726706651192),(1217,9150571455543241687174),(1218,118211661455507),(1219,114363102060679),(1220,927841588460568623),(1221,66528238829624),(1222,130306088231117),(1223,6510280784),(1224,941366128016760879),(1225,3383611),(1226,13356375063347413663786),(1227,70726329902555008782991400),(1228,517972787932512298),(1229,2028448957264014187371642338213922),(1230,3481959),(1231,7158165463545855164550),(1232,66527433523256),(1233,1441284934148702264),(1234,66528238960696),(1235,9187577558973267247304),(1236,100615380738099),(1237,66526963785815),(1238,873796744336457862),(1239,1026940026280861894),(1240,13893214406),(1241,120406926213216),(1242,62129588469840),(1243,487304290122605574901487157182466651111458),(1244,129205167055014),(1245,11142297321521979711530),(1246,13892198471),(1247,175929444204591),(1248,8855419025868775497821),(1249,428),(1250,30790016974870),(1251,1080949679992578107),(1252,74962293200719307437891784),(1253,1585329197751664657),(1254,12987489730266156245072),(1255,119857237205085),(1256,62129588273200),(1257,3579064714900986707990),(1258,544997683292143664),(1259,15200662114420499546160),(1260,7637848342013284106256),(1261,9150512881256066981969),(1262,14429905050),(1263,127007486197895),(1264,8892267487367984668808),(1265,175925820325936),(1266,16175112400),(1267,133056142303399),(1268,8929174493463661822102),(1269,1040450275608486038),(1270,968382784086392978),(1271,132502896615563),(1272,132506923163821),(1273,544997683829080120),(1274,8560329705974331457736),(1275,1044962122311065775),(1276,1121523864993988761),(1277,3121505),(1278,963850593868234838),(1279,56826413423925238221193367),(1280,3514721),(1281,2892097),(1282,11812593707),(1283,80273610948704),(1284,175925820301337),(1285,3416379),(1286,837755852756664378),(1287,8634112154473641828406),(1288,127005338452103),(1289,14631010397),(1290,127005405601927),(1291,3383607),(1292,544998782736498744),(1293,616566683599748890344946032807),(1294,75264561576132708304060583),(1295,3449175),(1296,59379802406968),(1297,96768768712843),(1298,13024189478963041935386),(1299,12765628834200420999194),(1300,1040432131183337622),(1301,1117010367546597430),(1302,2892119),(1303,3416445),(1304,13577348635934797389871),(1305,1121528814205984944),(1306,136351656443961),(1307,1121496924475826326),(1308,436899747295887408),(1309,62129588420650),(1310,6899852479376994861102),(1311,8486488680436113793171),(1312,132503433502889),(1313,102814740168794),(1314,12550586507),(1315,8412710711340798935190),(1316,129207314800838),(1317,118207634554904),(1318,12765628834750780792858),(1319,9150283194377475915866),(1320,127005875372207),(1321,117657945710681),(1322,127008023118031),(1323,71031550067823011882721426),(1324,136904701403248),(1325,1085494517078286505),(1326,1053962173465280650),(1327,931039112868096016611281748041),(1328,1035945575462789254),(1329,1044962120432017583),(1330,127005875364010),(1331,12987489696179685089360),(1332,491568),(1333,393245),(1334,1040455773166624934),(1335,75264524642109967228846280),(1336,128653330300989),(1337,15503745190),(1338,1657386792527921199),(1339,436899197540065328),(1340,1053968764360220768),(1341,102816149790859),(1342,7600716163088030679087),(1343,118211795427475),(1344,74962293200719305290121384),(1345,16711983288),(1346,14020615495782413254769),(1347,1080983221473689744),(1348,3481969),(1349,8892357580805304344770),(1350,136349643120727),(1351,131955691233424),(1352,1121528812863561843),(1353,9187564044324550647983),(1354,14698127510),(1355,986394982230483078),(1356,517946396499173398),(1357,63777848918072),(1358,8486484158686758821927),(1359,1666398390298755122),(1360,1080992019110232231),(1361,130307833036972),(1362,14026547288),(1363,1121523865060343868),(1364,136353804386393),(1365,7896134288640320413774),(1366,2028404386284037923462673126735878),(1367,9187564043223428407462),(1368,3416435),(1369,3088755),(1370,118761685901447),(1371,69823804979453883109982342),(1372,8597218685024632193230),(1373,136349642858551),(1374,460560846263167038119680909338),(1375,1053925882802675799),(1376,1089954680358510679),(1377,1094492919233421465),(1378,837769590141820953),(1379,7018293144695921571928420030791706),(1380,8929061902373466005673),(1381,111230030769542853118722102),(1382,74962293200719305290145964),(1383,15637799081),(1384,118210050842758),(1385,73146875099735434166681735),(1386,14429667475),(1387,1261591),(1388,12282183827),(1389,13208332681418425950255),(1390,1053962173465305226),(1391,1121528814071316649),(1392,129206509420683),(1393,1053944579131490459),(1394,8634004010904221769771),(1395,7464540824947335925644485429248047),(1396,1121514518809747640),(1397,136352528539703),(1398,13651108582383788974135),(1399,1053956125547257994),(1400,13087760490),(1401,11745444009),(1402,103916399624367),(1403,11585073225236054728730),(1404,8855364996965891448886),(1405,116009685147786),(1406,8486470663288824971398),(1407,119861331779735),(1408,1089998115900416135),(1409,1116992773615460380),(1410,981884780835176502),(1411,75264524642109967430238414),(1412,12618009843415447429145),(1413,8670956117323575574586),(1414,12618090910408166268998),(1415,9187568539678377894089),(1416,1585329197751697487),(1417,9150670557827942441133),(1418,458800),(1419,13208386729564038815782),(1420,131953073455153),(1421,131951059410991),(1422,1396207697464320022),(1423,1711429987989159996),(1424,101167351906355),(1425,11208441991),(1426,981886983818403975),(1427,1657386792460615728),(1428,127008023109834),(1429,118211594215559),(1430,136903225057464),(1431,936862535503896711),(1432,1085485721589465289),(1433,96768768565387),(1434,1026938926433362055),(1435,14698070163),(1436,1080963428250878096),(1437,128106460790951),(1438,968389382498336903),(1439,7600761199081552486428),(1440,136351858401432),(1441,75264524655623515695136942),(1442,129204361674891),(1443,123314123386405015691821122),(1444,1695939),(1445,8486326530506415587462),(1446,1121529363693240532),(1447,1094477526070509718),(1448,100617260679225),(1449,8633913992795529773191),(1450,13208337187767973437478),(1451,119310837670039),(1452,136905573990569),(1453,1558298803491651610),(1454,101167352160403),(1455,66528171720760),(1456,6510313560),(1457,50583642456090),(1458,108205650081569638412247110),(1459,53332421525578),(1460,21475295261),(1461,1630365194696540234),(1462,1121528813870252208),(1463,6510305368),(1464,2028466291749516060052333485178886),(1465,11812593703),(1466,132505110650929),(1467,15201202598604197003289),(1468,986394982230442118),(1469,599232499111769452597506064552),(1470,4237277715955412646778460564567175162835099682),(1471,16175112368),(1472,13960339531),(1473,3579078226249758760989),(1474,15705333939),(1475,1085494518957400233),(1476,1585329197751689233),(1477,416),(1478,6510280733),(1479,66528171753532),(1480,7785513052),(1481,8486344547104015343750),(1482,52176945458194211648724393209652174875),(1483,1117012562409168989),(1484,1441218404903411729),(1485,74962293209725405503029423),(1486,58830449360938),(1487,118761685926023),(1488,1121530462130856089),(1489,1085496168627699916),(1490,8855274878243026100282),(1491,8486475169637500305608),(1492,10537320595),(1493,109413756493959),(1494,1121528812863414441),(1495,8486331036855090659496),(1496,13208413754460270772294),(1497,8855491117553982111786),(1498,1121523315976634537),(1500,7674777890849063100551),(1501,1121529912375025817),(1502,8560329705974331482318),(1503,837755849937469489),(1504,1121530463808970968),(1505,129206576603275),(1506,133602945056915),(1507,70730646931632093517660294),(1508,70730646913613845308473515),(1509,2434178864865653283477311055216692),(1510,1080980472493310064),(1511,175929981108249),(1512,132506923425997),(1513,75264524660125464780185794),(1514,1121530461929537689),(1515,1121528813870399686),(1516,616566985978854322080776290498),(1517,73752592536779443454320793),(1518,1228827),(1519,32989308665882),(1520,6510313552),(1521,11812552750),(1522,15090877859154511593506),(1523,1040450275608510671),(1524,1121528814205984976),(1525,517961789863288857),(1526,544999332492312601),(1527,199027308986435),(1528,101167352135815),(1529,1842027227269890082),(1530,486438792501616669),(1531,9187573055923462799573),(1532,21476286524),(1533,175929981100057),(1534,55497419007054343473973257905663180870),(1535,16242204843),(1536,127005942538375),(1537,9187527987483609186358),(1538,8120623152),(1539,3959816221),(1540,4464621029226359226415),(1541,916150591401302634678472015922),(1542,8080642284869578449030),(1543,145657470096019569166547312004427082432546),(1544,133603012305043),(1545,1121530463808970936),(1546,1044962122311327951),(1547,7158165463547801387146),(1548,12618662935181008764995),(1549,175933269876792),(1550,114856808354507317928738876),(1551,8486466158589753491595),(1552,4464630033127347781692),(1553,100065692770390),(1554,873798944769106058),(1555,1666466560019808338),(1556,2434166482744992868098160277864488),(1557,63140682836628136580608174587552268354),(1558,277330306866150144393750085666),(1559,1121523862846480534),(1560,1116994974383554617),(1561,1058459724167897239),(1562,14020647011079904788537),(1563,188022327369750),(1564,102265117949968),(1565,508963937866678320),(1566,118761684885575),(1567,29059588155),(1568,118761685926041),(1569,12765583798204147130397),(1570,1035945575932190859),(1571,9187573055923462799541),(1572,74055635657431192826331271),(1573,1121514516997619865),(1574,14429667463),(1575,972895730905047175),(1576,75264524628593670587252920),(1577,100066094661648),(1578,131957099700320),(1579,14698340499),(1580,702614324535320603),(1581,14351864145614947368966),(1582,401447),(1583,1116991675178483832),(1584,7583785007),(1585,52174511276858908223245561588657487897),(1586,1666466566462398514),(1587,1094477526137757831),(1588,1058472370632253579),(1589,21476352060),(1590,8855419053355559501905),(1591,8560329705972183711912),(1592,8929061901822569136274),(1593,8080547703229015736454),(1594,1121523315238314134),(1595,14020646993487718981692),(1596,136905572950073),(1597,175925551767569),(1598,16175112241),(1599,1121515068766748853),(1600,14315123789751940145186),(1601,136905574121529),(1602,66497856824778177679360139),(1603,9187505488733838868674),(1604,270248416456818714),(1605,8560329705974532849870),(1606,828762948495294599),(1607,1121529363693281496),(1608,75264561580636860640370904),(1609,130304208887976),(1610,21475319864),(1611,21475319856),(1612,856720401243413320762238025787),(1613,247605539200129040543652315146),(1614,63779392733266),(1615,1441288232415461424),(1616,103371201321300480420937750),(1617,842273746773524627),(1618,1612416766616059942),(1619,14905419600110645796898),(1620,63225878478903),(1621,9187564043217656315963),(1622,1121515067826962569),(1623,13577312603838975057999),(1624,9187564044322335940742),(1625,819754099772031030),(1626,1666398390298886226),(1627,132502896590993),(1628,8486322008206566809616),(1629,1049453076279640231),(1630,10336018579),(1631,14698094739),(1632,1121499123901980711),(1633,1035927981598785670),(1634,109413152407687),(1635,1053944579131490442),(1636,132502896558225),(1637,1044962122311000233),(1638,1085496716772638891),(1639,1026938926433222791),(1640,842273196279382070),(1641,13724918085474601885748),(1642,6510215197),(1643,777501306706093033125370069039),(1644,1085495617194115249),(1645,11745443879),(1646,968388282987135111),(1647,539806542371446534022871056431),(1648,1103514961828012178),(1649,972895730300936330),(1650,72846414748439485005226118),(1651,132503701938349),(1652,1058442681200779430),(1653,932341340536184971),(1654,102264849514512),(1655,1121523314097250473),(1657,1040455773166362759),(1658,124806650757288),(1659,7158178969948368552070),(1660,968356942811578464),(1661,873796744135131270),(1662,3367548648892260790728930442054176270729756678),(1663,8412557571359201657000),(1664,1026919682631073959),(1665,134706416476340),(1666,8855473083357954695207),(1667,247606446115881703097323814922),(1668,7859263338288086687922),(1669,1116992770998689846),(1670,119857304256536),(1671,68915671629080378624761991),(1672,1117005967554183215),(1673,8412670174545434951874),(1674,1441281085925613624),(1675,8486439136440018600103),(1676,1040432681274720431),(1677,69823878640316744065187990),(1678,1121529363692978356),(1679,1040449723772100783),(1680,16711983320),(1681,1121521114201645228),(1682,100615448510488),(1683,1053941280395296874),(1684,1026919682631098536),(1685,8486430115490425069607),(1686,532372856547274895651708911754),(1687,75264524642109965081100456),(1688,8486484121854260568154),(1689,981897975645864011),(1690,8486322025807343845510),(1691,8633913996085943459883),(1692,1089954680828477532),(1693,837753101695549498),(1694,8043483057952845250653),(1695,9150548929847785488473),(1696,1711431636585504828),(1697,9150620988537844391975),(1698,1085481321462112361),(1699,129205167055017),(1700,1058448729051619463),(1701,175929444237359),(1702,10336018567),(1703,11437373171306787553299),(1704,277331515939638287204440408098),(1705,100063209406518),(1706,14942313113000029519938),(1707,129207314800721),(1708,13208805619304965660710),(1709,2434178864865948503441732438204450),(1710,15052993577442286829634),(1711,53332421509149),(1712,53332220174353),(1713,6863017558368784269427),(1714,1040455772629491847),(1715,1914089222441812010),(1716,106394622792065170369339409),(1717,1932092074401251350),(1718,12987489725866499047441),(1719,120410483581067),(1720,335),(1721,12765583798203610259485),(1722,53332421484570),(1723,15053083660431359901748),(1724,8634058125025498710151),(1725,70730646931628243549544618),(1726,50031738830877),(1727,106394622638973023098249308),(1728,413),(1729,8892398123648451731622),(1730,321),(1731,491576),(1732,483384),(1733,18777373921608059924081185396179214370),(1734,66528037232687),(1735,517946946456313882),(1736,11843327642267988451354),(1737,7583793199),(1738,1089998116705624230),(1739,108211921663782136115421222),(1740,113260167282749),(1741,7870322672225898957079418149060642),(1742,1080977167783157777),(1743,73450914551752541345202310),(1744,9150675051526998458428),(1745,1121499123901980838),(1746,481918149437284378),(1747,3758481425),(1748,106394622693045905977901153),(1749,188030850195478),(1750,69521130482871455388450832),(1751,1121528812259319953),(1752,8043428987816060264527),(1753,100617059377297),(1754,96768432398353),(1755,12618550336945597931607),(1756,15827788350986566361114),(1757,11807033199946923212847),(1758,981863890114289680),(1759,131951865233469),(1760,48384350666774),(1761,8043708243427744768027),(1762,936862534296068231),(1763,206716307021912),(1764,91277847448039477437923375),(1765,1121528813870317752),(1766,15571148995),(1767,1085496168627699919),(1768,1441283832623333423),(1769,247617327739620402908436430882),(1770,8707655931444491026493),(1771,508965588275159088),(1772,11812519982),(1773,13208332681419566997542),(1774,1080992567254687822),(1775,1117005969499996217),(1776,9150404814659709632569),(1777,616566986015761329823170355353),(1778,109411734719758510718410799),(1779,1080962878159519856),(1780,111829881506892948957519927),(1781,9187568552323835429075),(1782,594245071879327059109264850984),(1783,1053962166686457949),(1784,120409074098311),(1785,1026919682966642856),(1786,7583793169),(1787,1089990964242292829),(1788,9150639005135377129515),(1789,8855491099955487432747),(1790,1855545176065015868),(1791,981883686357368922),(1792,8855473096552094556231),(1793,9150512885652569923662),(1794,9150422813660022513722),(1795,123314123386405014953541657),(1796,1116978477548707933),(1797,927827291655610446),(1798,1080949679992873053),(1799,9187523502580377649304),(1800,8486186877131357364311),(1801,1441278886633414716),(1802,75264672153005564112576664),(1803,69521167673662056447795350),(1804,1035937327380496551),(1805,1121515066753458342),(1806,1117012018358452376),(1807,1022435325195247754),(1808,62871485216827957081940108),(1809,8929151952371149709393),(1810,1657386792460754961),(1811,1855545175393804336),(1812,927827294809759832),(1813,1585333595798208599),(1814,463919145969901590),(1815,1080972771884539985),(1816,1053959970750283865),(1817,7896044216647773003834),(1818,963856092365594704),(1819,8523269561548874596490),(1820,1585320401255915597),(1821,1121528812326477993),(1822,1117005966950203439),(1823,1026938926433493127),(1824,8117553800061904306330),(1825,8929061901823307538601),(1826,235851754438736),(1827,4026982425),(1828,571997215260455925765106925736),(1829,118209782366265),(1830,1116978479696125980),(1831,1121528813870252205),(1832,9187564045425672847533),(1833,1117024663345430617),(1834,9150566911255912357917),(1835,20106946762928426961919654196513439778),(1836,1089955232597753970),(1837,981868287690743863),(1838,4464621029226359152665),(1839,5608467799828595679289),(1840,1540340479873966102),(1841,7785513020),(1842,14630920285),(1843,7248511035),(1844,481917599077490714),(1845,175929444130845),(1846,133050638680092),(1847,1558298803491717194),(1848,1585320401323024401),(1849,1860035030454681622),(1850,7583784977),(1851,111612242813067),(1852,1040455772025577647),(1853,102816082608278),(1854,517964540790104090),(1855,12765664862997775466522),(1856,11811536939),(1857,7158165463545855164462),(1858,72846451628423431014703272),(1859,7933036814229268684846),(1860,1558330689396105298),(1861,7674777890847049482379),(1862,100062001045529),(1863,136905372786883),(1864,107212048482320),(1865,1515568),(1866,114363102052491),(1867,103367400792108542871592982),(1868,1441254145809711160),(1869,1548344),(1870,1089973376687325319),(1871,62129386946608),(1872,927825094242844729),(1873,66528171884636),(1874,7583760431),(1875,1085497266461343889),(1876,4026916881),(1877,193520556793944),(1878,1360149213027319846),(1879,63779258589244),(1880,465522895143708307142464802077541291606022),(1881,1585329197751689295),(1882,1585329197751697425),(1883,1585329197751664719),(1884,1589819052812550166),(1885,8892357563211104788655),(1886,102816351117478),(1887,1121499123834757255),(1888,5608458770086332391440),(1889,1657386792460615727),(1890,8892262985417624748168),(1891,1116994972370288697),(1893,614090803521155593099473961007),(1894,1117024661197946937),(1895,1117024662808625240),(1896,175929981100087),(1897,981897974974750798),(1898,164715276911536210420766502787198669389858),(1899,29231370945154217205021091533280833882686824480802),(1900,911196413097220790224933363760),(1901,131953073455164),(1902,123323420558933362301591618),(1903,72846193315469501341966530),(1904,11807033231835310555183),(1905,7505090788874315469965556129333298),(1906,1657386792527724591),(1907,702645112874147868),(1908,1121528813870227632),(1909,1441288230401441847),(1910,8634112156672665083962),(1911,66526963753040),(1912,12618550290764498919494),(1913,109416642166248085255880778),(1914,126454307012669),(1915,1666398390298886194),(1916,981896882577432714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297202cc0591715 0x37c40018d491756 0x43c13147a38d26 0x98e3d180170aa6) (w 0x2ee420c86770be9 0x3e46c983870772 0x98c02c8553021e 0x1d4458c80170d26)) (q (w 0x3b8c6c0878b1386 0x211c3d18b8b1562 0x20ca02cc66b1be2 0x1642a9810f1cd6) (w 0x1a1438a80171dc6 0x211c3d18b8b1562 0x2fc202ccdf10cd6 0x19bc349805904ae))) (q (q (w 0x98e77c841680b3 0x37c4001802b1362 0x2c341b682628cef 0xc4c789171262) (w 0x270c3a284330832 0x98e6f8866b00b2 0x192c1668b21025d 0x24c44998da7089a)) (q (w 0x154a349c7e5122e 0x24942888835021e 0x98c3498be1098e 0x37c433584190cee) (w 0x24544e6890684c7 0x37c44e18a0104c6 0xbb466f42638832 0x98c6178d1d059a)))) (q (q (q (w 0x19dc0dd8df10cd6 0x17fc1fb8ef884c7 0xc00b82630826 0x16602c81bb1be2) (w 0x29740158ebd0595 0xc02c81911a92 0x2c6458a40599be2 0x24cc604892e8377)) (q (w 0x19de72e880884c7 0x263c0dc892b1266 0x16420c843b1552 0xb8413141b9802e) (w 0x395a131c9331012 0x239443381f308fe 0x2f3c58a865312ae 0x1c5417086551cba))) (q (q (w 0xfac6c087a90d0a 0x20d2349c98f16c2 0x1f8628887a3827a 0x2d8402c8693124a) (w 0x1c7c14646939be2 0x364c51889f30856 0x1fd43ff88130a16 0xfac3498807102e)) (q (w 0x1e2c131898f16c2 0x2e2c55885a71b02 0x27ca131caa91be2 0x252c495880f05c2) (w 0x5c5548263129e 0x142c21842638cd6 0x263c5b0837307d6 0x1d145548809161a))))) (q (q (q (q (w 0x203c3ff88151386 0x100c40388051016 0x17a46f8805900ea 0x2aa46c08b76851b) (w 0x1f845b0428d851a 0x2aa414689251266 0x37c402c81b904c6 0x6e602c813f0cd6)) (q (w 0x65c1c780d90061 0x305a018c0590372 0x140048b15059a 0x64411082250006) (w 0xb9416040318062 0x177a0dccdf319fe 0x93621d866f049a 0x2ebc687826d073e))) (q (q (w 0x1646f88c671b46 0x3b8a131c0311d7e 0x1c5412b89bf0cde 0x9dc5c58ab10d0a) (w 0x1646f8824d002e 0x98c1738007059a 0x177a126c0311d7e 0x10ec1258ea70bba)) (q (w 0x5c406c82ca84db 0x151c34b87790b2a 0x361c7718951050e 0x169c11587c9133a) (w 0x255c4a58b8b1562 0x19bc58a823110ce 0x7ac126826d0cd6 0x98c16682e7000e)))) (q (q (q (w 0x5c75f86471be2 0x16642380590062 0x16602c84af0061 0x8846d182251d25) (w 0xc601880590322 0xc43c784af000d 0x305a02cc1910006 0x140048059036a)) (q (w 0x1660c882210006 0xc02c82e71919 0x197c24a836a80b3 0x12bc27480f7165a) (w 0x3340048d171362 0x6340cb805905da 0x960de8025005a 0x63645b8c61125d))) (q (q (w 0x8c4460813d138d 0x5c0dd8d87162a 0x10646e241bb859a 0x9445b8e33131e) (w 0xc7c18141bd8062 0x154c16280f904ae 0x6f434286a101b2 0x6ee01880590376)) (q (w 0x12a20dec5970189 0x29242aa424d8e8a 0x98e38e838f0cd2 0x387c4ae82c710ad) (w 0x65e38e81970006 0x9449787af131d 0x9b60de8263032e 0x160c60082cd1875)))))) (q (q (q (q (q (w 0x16400b8231018a 0x5040de8263032e 0x3140a0826c818b 0x5060028ad2818b) (w 0x65e20985050aa5 0x199c003848f0bbd 0x3a7416682e705d6 0x279420a802d1756)) (q (w 0x1ada0cbc1970062 0x38fc0cb41bd8426 0xb34133419793ca 0x24a45418b7f0a82) (w 0x2462784bf190e 0x98e0cb84330832 0x1d5a133cda70fc9 0xc7c754426d9b02))) (q (q (w 0x38cc26487cf04ef 0x2644144428d82b2 0xa34163c8b70583 0x263c16343738876) (w 0x164012801706e6 0x65c20c82630062 0x313c1c68a87004b 0x98e01281bb032f)) (q (w 0x8c420c869d1799 0x12fc2708b15131e 0x37c1c6897510ae 0x940dd8025189e) (w 0xdce01281ba858f 0xe7e38984191c89 0x24fc1f189bf19ba 0x37521b3c00306ce)))) (q (q (q (w 0x10c619f833b044a 0x1c4c5008e650a79 0x17466e83f70862 0xd9c0038c87086a) (w 0x12fc231866703d2 0x37c59e89750cd6 0xbac1638373189e 0x2400182cd05ce)) (q (w 0x1e131820f004a 0x2cf41648a1b0589 0x17601280c501be 0x37c4f640c58376) (w 0x31400280311756 0x1052003c025000e 0xe34543802f00fe 0x88402c8c4f01be))) (q (q (w 0x16da017c0250322 0xb340e48c950ef6 0x19ac02e88b718aa 0x24b41dc83cd08b2) (w 0x1421a863519ba 0x37c4ba8b3d004a 0x1c4948c4f190e 0x65c004802f002e)) (q (w 0xf52003c0250376 0x8c429440258006 0x16606f8b3c805f 0x2e4a02eca5317d9) (w 0xf4408b407f8006 0x2a0c25b8c51090e 0x90c10e40c5801e 0x3a2a0cbc19103a6))))) (q (q (q (q (w 0x15e36e83d100ae 0xa245f085ed1ccd 0x8760b28b388377 0x98e11889d5131d) (w 0x361c5b0864b0a59 0xd9e3db8d86858f 0xdce06980d90ea9 0x1d7a066c0cd0281)) (q (w 0x1e121eac10d0216 0x2e8c1b583a90c3a 0x2fdc5e0836b088e 0x3a3c5bf8ee9190e) (w 0x33d42e843a98b2e 0x2cd455b43f79a02 0x1274331444794da 0x43409c44638b46))) (q (q (w 0x12be630873a893b 0xf4e1c583d31a25 0x14015877f18e1 0x14165ff8d950ee2) (w 0x2c02294ce111255 0x39e43b8802b1cf6 0xa546f945df8326 0x86460b82cb035a)) (q (w 0x22dc73887da835b 0x1e94669461d827e 0x1adc29d860d0c97 0x1e4c2e680630b6a) (w 0x3abc34286a10f92 0x14ec3254693863e 0x18345e585f28c97 0x18c2da86b70d26)))) (q (q (q (w 0x1a843e487931512 0xc7c757847f0d0a 0x18362e68e6707d6 0xfac30683a3181d) (w 0x278c4e885f305a2 0x1a1438a87c91512 0x399c18f8eaf08fe 0x3a0434943eb8b9a)) (q (w 0x21bc1f582250462 0x23144aa894511da 0xfac1678c9487d7 0xfae46286850e2a) (w 0x231417f843f1409 0x19c449142ff8e36 0x1a4e4de8dc08c1b 0x11fc1d1841b1da9))) (q (q (w 0x26844c7829103e6 0x361c69c8b151316 0x135c17088e910d6 0x19c446141f3902a) (w 0x1c6e19a808e8d3b 0x8ac18f8c631929 0x25040e48289044e 0x1a14350871512a6)) (q (w 0x19b440a869d111a 0x5ec14382b08e3b 0x2db4391894d0d2e 0x106c11282270456) (w 0x134426a869b0832 0x2f841998d8712b6 0x21ac0f98b610f8e 0x3a944ab894111d2))))))) (q (q (q (q (q (q (w 0x1de640a888d05a6 0x2fcc5c883251aed 0x8941158ea70b96 0x2d841998d8709a2) (w 0x255c4a0886b1a72 0x240444682d31d4a 0x2054491850f0ef2 0x144473647798e3a)) (q (w 0x1e164918b610eff 0x7bc4618cc11d59 0x1c2c7138ed70636 0x360416682d90dbe) (w 0x8c47528d930f92 0x22344a088e910d6 0x135c4ad84d509a2 0xa646d1827e8f4b))) (q (q (w 0x2ebc32f819b0132 0x16c04140999b96 0xcfc5b482251066 0xb3417386d71b0a) (w 0x10ec23180350132 0x2c3c62787a512ae 0x2b0426b891312b6 0x1c7440a8785097e)) (q (w 0x381a02dc7791152 0xcec1158eab17e6 0x23a443582cd067e 0x270c500888d1282) (w 0x85a3c2cd810e16 0xc6c0f788c31982 0x107c3914217911a 0x381c5b0898f0a16)))) (q (q (q (w 0x1f864e18a011c72 0x2234113821714d1 0x2f9210bc7c90dbe 0x1c2c435869705b2) (w 0x23a44a087e11b02 0x280471c8785042e 0x7cc4ad89231386 0x22a402d89010bd2)) (q (w 0x7ce40a871d0ef2 0x1c7611582dd1629 0x255c2c88ac10f49 0x16c480871d03e6) (w 0x205444687791152 0x381c1f9807880b7 0x1aa45f0898f01d2 0x14545b040799386))) (q (q (w 0x10a42168e070e3e 0x85c34b815b00f2 0xb8416c88a912b6 0x21ac6d38333059a) (w 0x1fbc117894111d2 0x1e602d8815111a 0x1e416e8da70fdd 0x24c4446881500b6)) (q (w 0x1e609d883280b7 0x1e2074c13f00b5 0x1fba02dc05b0652 0x16c44680e91d52) (w 0x361c35e80a880b7 0x14744e18b8d19aa 0xe943268c2880f3 0x33243f740e98356))))) (q (q (q (q (w 0x24042c88d6112ae 0x2a944c341f380b6 0xa44898ac103e6 0x263a0f9ce5901b6) (w 0x244c56080b70d26 0x39640f9872b01aa 0x248c3bf87ee842f 0x24043388b611ac2)) (q (w 0x3544898ac1042e 0x7ce72c81f30e56 0x1b5c54985770b51 0x10544f785430e4e) (w 0x2a1210bc05b0826 0x255c21787ef027a 0x2f843da8419042e 0x19c4491850f1b02))) (q (q (w 0x7744278af30cde 0x274210bc1f300b6 0x108402d8a7b044a 0x85c48081f312ae) (w 0x19c46fb8be085bb 0x254c16e8cb71c46 0x85c02d81f303ba 0x86438141f38cde)) (q (w 0xb7618b8a68842f 0x22a20f9c1f31261 0x361c11282d514a2 0x230c18f805b0512) (w 0x1936336892287e7 0x1baa349cd811bf9 0x18fc24b46a9863e 0x393c2cb8bbc892f)))) (q (q (q (w 0x1de614a8a288e57 0x29723bfc0c907fd 0x2b723c2c417009e 0x1e965308689009e) (w 0x2fcc757828f1b0d 0xe946ae828f8a76 0x6a44748be1131e 0x36043c58b27136a)) (q (w 0x6a6435894112a6 0x114e4ad84d708a5 0x2264491866d0351 0x16c68a89a28353) (w 0x2f84287864c900b 0x1b0e2cb86c28c9b 0x244c353837700e5 0xe7400e8ce31aba))) (q (q (w 0x18042c1857106da 0x2504474820303aa 0x8840b884bf041e 0x87c0df86a90072) (w 0x248c02d86711186 0x69c38d40738a1e 0x1b3c64a82890c36 0x6742b882a7073a)) (q (w 0x1b5c5a985830506 0x1b0c4a680730e06 0x87c11081bf02e2 0x1c2c3b6894111d2) (w 0x2e2c5058d810f6a 0x19c4461864712a6 0x11e428c864d15be 0x255c02d87c7131e)))))) (q (q (q (q (q (w 0x2f8428789230352 0x6a65f9890a80e7 0x3354419807308a5 0xb40104073931e) (w 0x114e25d83ff0592 0x143c64b869d1245 0x1c2c5f08073044a 0xe3462440739b02)) (q (w 0x3dc5a380331226 0xccc168881517e6 0xa6415182c51152 0x197c33186710852) (w 0x91c3f78e230dae 0x23a443582490486 0x29a4039805b1282 0x230c0f98b15059a))) (q (q (w 0x12fc6c0870b192e 0x173433789528067 0x23a44ab8e270ede 0x325c46187b51282) (w 0x14e41d08d810e16 0x172c5c840f780e6 0xcc32f86030c56 0x12fc58a82cd0832)) (q (w 0x191c07b80730a72 0x244c22988a88067 0xcc4ad84c7180a 0x2c54166805b097e) (w 0x1c2c64b88c303e6 0x2dbc30640339b02 0x1c2c64b88c30066 0x108432b40339b02)))) (q (q (q (w 0x31742b840f78832 0x8945b9805a83e7 0x1f1c3b68d590066 0x18142c18b6d129a) (w 0xcc11280730832 0xa8c20389008547 0x25342c181f300e6 0x1f1c3b68b6d0c0a)) (q (w 0xcc11280730832 0xa8e0c98ca283e7 0x355438f84cf16c1 0x8d4216842902b6) (w 0x3604385837911d6 0x6440c98020871b 0xb545b48e6c88a7 0x89411084531152))) (q (q (w 0x1fbc6c0870b00b6 0xcc0f9895b071a 0x21ac474894100e6 0x230c1f9864a83e7) (w 0x201433788a9059e 0x16dc4a689530326 0xee40b881bf0ae2 0xdb42098221043e)) (q (w 0x17b42f780f71202 0x8940f989570842 0x16c4a0886b0066 0x360438587c70eda) (w 0x1cc20c87c90f26 0x181465d82208067 0x1ce065813880b7 0x172410485fb0bcd))))) (q (q (q (q (w 0x3de20b841313ce 0x21d20f9c0810439 0xcc49842099ae2 0x29441388eba8067) (w 0x19a4019438d9a32 0x180c38a8bf887e7 0x40427c85cb0ea6 0x179e18f851317ea)) (q (w 0x3aba2fdc323171d 0x19ac01946058c5a 0x186e1b08ede8c1b 0x19fa326c6670065) (w 0x30d464a45d98bb2 0x86c1804657863e 0x98437b86a106fa 0x199e3b980328437))) (q (q (w 0x19a6086810b02a1 0x1436285850d0dcd 0x9841be82110601 0x1a9e13086b68d3b) (w 0x113440384cd1249 0xada255c4ab095a 0x182433946a995ae 0x1b3e55683008ce7)) (q (w 0x297236bca1101e5 0xc5c426471b824a 0x68c68389948ea7 0x2554368854706da) (w 0xcac3af80370cde 0xb34145899d0f26 0x253c58a8a690f92 0x299411281710322)))) (q (q (q (w 0xbec4a2821f0446 0x1d4c3358033041e 0x19ae0b887bc8657 0x95c19588ab0446) (w 0x88a3a9c753062a 0x1bdc34247739af2 0xc337871a8fdf 0x1b5c6618753005a)) (q (w 0xcae11187530656 0x1b5e08e8139016e 0x1ba238dc7730ebd 0x1ba62bd84150bfa) (w 0x1c6c19580b71489 0xcae338866f0dae 0x16cc43486751939 0x16ce1e087c90f26))) (q (q (w 0xfda33ac8810065 0x7b236bce4f188e 0x7b60d38261059e 0x46238dc24319d1) (w 0x34aa3a9c3d90a46 0x198a3b9ccb900d6 0x182413f4805994a 0x9c6138803284ff)) (q (w 0xca31dc63b0065 0x153c01946298c52 0x190630486408a9f 0x1552321c6090c85) (w 0x188401945558c12 0x188e31180328c43 0x11ba30cc6190065 0x1174019446f8c12)))))))) (q (q (q (q (q (q (q (w 0x1186230803288bb 0x11c2236c60908d9 0x182414044718c12 0x18e631c80328503) (w 0x2d3213cc2790065 0x2d3c01948158c12 0x211e5fb80329067 0x3242426cc110065)) (q (w 0x1824580486b8c12 0xec630483b09103 0xca446c609161d 0x18246384885910a) (w 0x230e3048c8e9153 0xca474c6091439 0x182435549019586 0x24263048b7a8d57))) (q (q (w 0x302a485c6091b41 0x182460c49138c12 0x248e3048ac8922b 0x215a498c60913d1) (w 0x182411648578c12 0x63e304818e845b 0x37aa313c6270065 0x182474e49418c12)) (q (w 0x2fe30480be929b 0x11a24a9c6091c85 0x182467044698c12 0x256e3048d0292af) (w 0xca43ec87d0065 0x182468e46c78d8e 0xc26304830892bb 0x96222cc60908b1)))) (q (q (q (w 0x21fc01942598c12 0x38e071803290ff 0x169a233c60908cd 0x18240a045a78c12) (w 0x177e30485de8283 0x262066c6090199 0x1e5401940998c12 0xea61d480328f2b)) (q (w 0xca282c6090a09 0x182407b497d978a 0xe361c6803281ef 0xca304cd9f0065) (w 0x2eec01946d78dae 0x164c0f889ba8067 0xe9438f877702b6 0x1b7c77285f707e2))) (q (q (w 0x2514476886f1512 0x271c46043f18462 0x175e4b585d68b27 0x34c09c8e93019d) (w 0xb3455e882a8dbf 0x33c3d5810b037e 0x4e410f80f9023a 0x34c00286df044a)) (q (w 0x265618e8d868dbf 0x1473d802d13d9 0x395449949a381b6 0xda46848d00937b) (w 0x34cc779436988de 0x144c6dc89c2939b 0x1d8c521838101f2 0x48416d884b0cde))))) (q (q (q (q (w 0x2e2a4e8c11d1346 0x2d6c50349d58e9e 0x12fc6b649e58782 0x4f42078a07002a) (w 0x103e4d182db101a 0x73416881750561 0x182c3078b9d1936 0x21a434085d30c66)) (q (w 0x144c07f80fb0d06 0x279420787550652 0x1c8438482fb041e 0x1d446c087b50eae) (w 0x13bc3e3869b1386 0x268c16d884b0782 0x3fc338885281ff 0x1d8a07fc60d1346))) (q (q (w 0x2b544d180ff0cde 0x221c41e40ff93a2 0x268c07f8ad502eb 0x12fc5c640ff93a2) (w 0x3fc21f8a7a839b 0xebc0838896881f 0x207409e821d0fb2 0x226c44e83290a1e)) (q (w 0xbec449883b114a 0x330c53d8671148a 0x183433785551346 0x2774207831704fa) (w 0x3fc0ee800b13a2 0xc5c18a82570f7a 0x2dc1118171081e 0x274407f81dd148a)))) (q (q (q (w 0xc8c2d8830481ff 0x32083c1010a26 0x330a120c2450482 0x14fa122c00303c2) (w 0x25a46e543af8832 0x14f2207c2cd146a 0xb6a2d8ca39144a 0xad2305cb291cee)) (q (w 0x4e405b89a38fde 0x5c458a82251666 0x2744247822093a3 0x27460fa8b14891f) (w 0x2b2c603813d1039 0x27964ee80ff1122 0x204c40484211d3d 0x2c543c589e505a6))) (q (q (w 0x200c09c80cb1b02 0x32c2c1848f05a6 0x9843de49e58272 0x1ef605b80cb0ffa) (w 0x279e3fe8c070fe5 0xc740e782091051 0x18724f4c3070f9a 0x156c4f488b110e6)) (q (w 0x28043c585930bee 0x7ac4e18d8114d2 0x279c09f842504aa 0x7ae11280ff041e) (w 0xc5c25f83690971 0x32dc2078a690146 0x2ccc11281eb13de 0x127407c81230096)))))) (q (q (q (q (q (w 0xdb40b887bd0272 0xb3416982cf05a2 0x15ec665857d182a 0xa9c1408037091e) (w 0x27920f5c0ff0016 0x88c53682250096 0x1fbc15b81710442 0x1ff40f582610b2e)) (q (w 0x33cc16981f50fee 0x37406580d5016e 0x2a6442041eb81fe 0x2dc67981eb091e) (w 0x32120f5c0ff01aa 0x10f444b43698096 0x123e0c98504881f 0x14163e485471acd))) (q (q (w 0x16d230ec8fb11fa 0x1f243c9843d1a62 0x245c26389248f7b 0x6fc2e587bc8fdf) (w 0x1adc18f83ee8f7b 0x1ed43c985b51dda 0x1ef43388d810f92 0x18742e081bf0b96)) (q (w 0xfbe2e581bf0b82 0x2dbc25f8469174d 0x24b23dec91f125a 0x1ef24f2cea30a1e) (w 0x279448f47bd8ce2 0xfbc3de49e58ce2 0x80c551836506be 0xbc432f47bd8b82)))) (q (q (q (w 0x131c5c889550c56 0x12fc718892d1bde 0x247c3de890f0f96 0x187410185650ce2) (w 0xfbc4a485cb037e 0x2b5c74b42f18b82 0xd9423647bd923e 0x17042f28aa30a0e)) (q (w 0x279e025800b0406 0x79c02581590f7a 0x17044e187450406 0x9844ee88a48f7b) (w 0x80c0f3804b0d6e 0x252417887bd117e 0xab42e581bf0c3a 0x16aa178c5c107de))) (q (q (w 0x12cc64985f91c36 0x39e40c782211152 0x2c2aa819313ee 0xfbe2e0820303c6) (w 0x15545a189e512a9 0x155456887708c3b 0x329c261864e8f7b 0x1f1c09b862d12f2)) (q (w 0x29bc4fa89550b06 0x1ef40b88ad1121e 0x18745c38c930506 0x7741af83e5002e) (w 0xc3398aa30bc6 0x155410181bf0b96 0x218c470893905e2 0x34b4247461d8b82))))) (q (q (q (q (w 0x2ac09a448f8326 0x178c2aa8d828157 0xbc430e820303ca 0xb5432847bd8b82) (w 0x1bf433e87bb12f2 0x25542c1862d0156 0x53c36187031926 0x1ef410c818b032a)) (q (w 0x178c200848f114a 0xc2c18785e51546 0x18740f381e50626 0xbc410185cb123e) (w 0x2292055c5c111c6 0x22fc4f383ef0d4e 0x6fc055867103ce 0xbc415682030b82))) (q (q (w 0x174410c86c28157 0x231435388aa8803 0x30c418f8e628c3b 0x85e10b857c8f7b) (w 0x187431687bd1349 0xfbc20082170b06 0x172c33985e313ce 0xbc42aa82ad037e)) (q (w 0xab62e0820303c6 0xfbe458843d1169 0x34ca30ecb570271 0x2b401387bd9b52) (w 0x38840a14027826a 0x9c237861d1882 0x16dc4e18a010ce2 0x17e464987c90f26)))) (q (q (q (w 0xa5c2be87710b36 0x6fc2e58b4319ca 0xc05582f10aaa 0xc2c023804b0016) (w 0xff41b285e503ba 0x170415685e31546 0x32468d40278406 0x2e1c649856505ca)) (q (w 0x178c1788555004e 0xb9610185c1055a 0x2b442aa87290ee1 0x30ba237c641054a) (w 0x29bc173809916ae 0x2665c3859717ae 0x12c17280b308dd 0x2c1b2830f0616))) (q (q (w 0x9c5c38c930132 0x80c2f18aa306be 0xbc400182ad03ba 0x16da059c5c10aaa) (w 0x8943c980830f7a 0x270c50081370f92 0xb0c338801702e2 0x4d4056829d006a)) (q (w 0x2e1c64980990166 0x178c1af83fd004e 0xc3c0ee85e51546 0x12c02382ad0616) (w 0x80c0df85cb0006 0x2ac17885c10aaa 0xa9404a8138804f 0xc4c185830f05ea))))))) (q (q (q (q (q (q (w 0x10041b286410e22 0x28540a8830f091e 0x166c649835b0bf2 0xbc42aa81e5042e) (w 0x9c0f38aa30bc6 0x2492013c2030b82 0xfbc45f4035887a 0x1bf421e88248133)) (q (w 0xda43db8a210a26 0x324c14d85e5053a 0x80c0f381e30f2e 0x6fc2e080270c1a) (w 0x284c34140ab8b96 0x20a41918d810f6a 0xa741b480ab116a 0x172c3cb8c930536))) (q (q (w 0x17040f385e503c6 0x9c30683f30406 0x2a04138886c8157 0x1594520838d1926) (w 0x17042f1860d03c6 0x89456640ad8406 0xab645a89e30167 0x12fc05b84bb02b1)) (q (w 0x1d9432a82b50986 0x152c2c181711676 0xab42b482171b06 0x1bdc3c985b50a8a) (w 0x1a143e4870b0f52 0x246448f889b1b02 0x78c0df85cb119e 0x80c55183e50bc6)))) (q (q (q (w 0x2b430683f30b82 0x2292156c0270156 0x1e3431442e5881e 0xac415a8257016e) (w 0x1bdc31584bf05ca 0xfcc34286510caa 0x5c459d85750016 0x172c2c185f90442)) (q (w 0x79c2f181e3037e 0x80c55183650c1a 0x9c05580ad0b82 0x262055c7a9055a) (w 0x1c0c112809993c6 0x6fc2e5870b0156 0x17042f1860d07e6 0x2ae6c080270406))) (q (q (w 0x1a1438a80b30131 0x78c0df85cb0156 0xfcc10185c10bc6 0xb92055c0270c1a) (w 0x17040df85cb05aa 0x9c05582cd015a 0x2cc16a889a8167 0xfcc05582cd015a)) (q (w 0xd44aa40ab804e 0x6fc2e580ab1206 0xd601383f30b82 0x2ae43e87a710fd) (w 0x8941668d850131 0x324c31d86c31826 0x2a8c1fe81e31c76 0xfcc10185e3006a))))) (q (q (q (q (w 0x6fc2e080270c1a 0x320c04c40ad8b96 0x88438a82250bf2 0x172c056819d0d0a) (w 0x18ec0f38003037e 0x78c71d8c930156 0xd455183fd0c1a 0x9c1f982030bc6)) (q (w 0x10cc4c640278b82 0x9c10185c11546 0x20bc368882c806b 0x80c01a85e28133) (w 0x310c41a40358b82 0x161458b40ad9266 0x17d43ad85f28167 0x80e09f87e283c7))) (q (q (w 0x270a156c2251bb1 0x10ac6c542e58e8a 0x22dc4398b6085e3 0x22dc2c888b08617) (w 0x73440e430f9182 0xd7c70e41cd913a 0xda62c888a68627 0x14aa1f7c51d0bf5)) (q (w 0x7d45af43fd85ca 0x2072200c4bf1156 0x1502207c8a71cd6 0x36141a0446f8eae) (w 0x816102832e891f 0x2b2a197cd891121 0xcf2261c5830b2e 0x1e2c2f94513862e)))) (q (q (q (w 0x15d645285cd1b02 0xc022e0c1ab1ba5 0x26743e442ff85fe 0x17963578b948bc7) (w 0x58c51982431a5d 0x1876226812e8bf3 0x249231dc5e30add 0x26f441a46c3815a)) (q (w 0x22c2394cbe11dde 0x26da3adc825132a 0x89451947658456 0x1e5e51a8e988f1b) (w 0x24923decc59122d 0x2f82436c8350202 0x280429f48738832 0x24cc19f887d8e26))) (q (q (w 0xacc00f82b0934b 0x279606a8cf8803f 0x2a92046c7770119 0x314a3bbc89d097e) (w 0x22740e6898f085e 0x283c29749e7897e 0x229c5d185971806 0x1ddc44b866d13ce)) (q (w 0x2dbc44d87c70eda 0x732297c4bf113a 0x263c21187d9027a 0x14be297889d097e) (w 0x1126224847f1939 0x2321bfc44d06fd 0x224c44f8d551a16 0x4ec0e6408d9156)))))) (q (q (q (q (q (w 0x1f62200c52f0802 0x126c44b813d1ac2 0x73444e88a1097e 0x4e425984148a5f) (w 0x263c6b08419112e 0x227425f813d0fb2 0x12ce0e6852f01ce 0x734259813b09d5)) (q (w 0x736200836506be 0x2eca1afcacf02dd 0x1006509842517c2 0xd8e1b1856313e9) (w 0x12ce5f0853316c1 0xda644b83691139 0xff449282d716bd 0xaac097452f8172))) (q (q (w 0x11341fe862d16be 0xaae3fd8807102e 0x2d7a3bbc2ef0ddd 0x77c2aa49e7898e) (w 0x584575883c93d3 0x286e4dc855493db 0x23d21b1c56106c5 0x3b043f24a1d9556)) (q (w 0x28961178c069443 0x369a518c2e11b4d 0x202444e87e505a6 0x169c2e7837e9493) (w 0x10b4214850b122a 0x2d843a2879b0846 0x142e4e187c7131e 0xfda203c4071619)))) (q (q (q (w 0x90c6e58bc1053e 0x12cc5d9429f848e 0x2e5c49944b39426 0xb9c6918e488b9f) (w 0x212a48ac36305d6 0x290c73f87630782 0x29464ea80f9023a 0x2972540c2d50675)) (q (w 0x2a0e09280f3071e 0x1c443a38715193d 0xe3c2268cf7095a 0x2d2452e892506da) (w 0x2a0e5418139016e 0x29741b682e50955 0x1b6c72d8574950b 0x36fc3388a13162a))) (q (q (w 0x20420983b914d2 0x15d61128255027a 0x15d42cb86711505 0x4743888139016e) (w 0x8942c181b706da 0x8842be8581101a 0x35945a4884f0446 0x19c425541b78aaa)) (q (w 0x7d415a86f50e8a 0x33dc09c8711016e 0x2d24455832b01e6 0x383c25f8dc081e7) (w 0x35ac4e144ab8316 0x4e405b84aa8aeb 0x15dc1b6811d0e22 0xf9c07786628957))))) (q (q (q (q (w 0xb6c522812104a6 0xdb42bb80f30956 0x6dc0b885551aca 0x29ec2fe81f281e7) (w 0x158c1af8aef082a 0x19bc2aa80f30af6 0x1ad41518cf681e7 0x64c0188a65109e)) (q (w 0x19c454241b79692 0x19bc05b86470e22 0x3cc08e81390016 0x35920f9c1b70086) (w 0x2e8a151ca1113d2 0x1ba41e8840d0aee 0x4ec2aa825500c2 0x2bcc129866f027e))) (q (q (w 0x213c53d8a450242 0x7cc15182db19ee 0x10c5a480f30c8e 0x294409c40f3836e) (w 0x7ce09d8400836f 0xa8e0fa871113d9 0x100618b843f15e9 0x62c56785550af9)) (q (w 0x31f46f344ab9a8e 0x19bc6938605091e 0x12ac62f816f1bc2 0x6541518d86891f) (w 0x29a4112822114f6 0x268c41e448f891e 0xad445544ab82e2 0x1f1c4bc869b0ca2)))) (q (q (q (w 0x19041b089f50b06 0x25417a82a50c56 0x2dc255871104e6 0x155402181b70546) (w 0x2560ca81710cde 0x1d5c15b83c71139 0x95c3e38d810d36 0xc5405b813b027e)) (q (w 0x774522812104a6 0x2560218171012a 0x1d7c4f689e71479 0x3702151c711018e) (w 0x10c1518aa90f06 0x88c0ee866f0aaa 0x36641e089248547 0x2b1c2458c05070e))) (q (q (w 0x4e407c8125021e 0x1a1438a8b8b0e9e 0xbd405b82a285eb 0x884112866f0086) (w 0x34fc5af4095812a 0xce46598c5f05aa 0x19bc2aa848f012a 0x12ca04ac0f30802)) (q (w 0x4fc09e8139024a 0x16040df82550056 0x88c11085d10ee2 0xa8e2aa826901e6) (w 0x6de0ca8a45036d 0xbd621e867b10d1 0xce644d8e5b0569 0xff450e82f5157d))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c34d8339089a 0xbd605b81710086 0x7ce17a813f03e5 0x7cc17780f11b95) (w 0x10c0db867105ea 0x9cc15b883c83e7 0x7cc0df831504ae 0x5c43e3869b14a2)) (q (w 0x10c0db80b7032a 0x3c46e5825483e7 0x29ec12982ef027e 0x29bc5838a9084e7) (w 0xe740a5899a85eb 0x12b430a81f708f2 0x11341fe867f0d02 0xdac38883e50672))) (q (q (w 0x1e6c50f869b029e 0x5c45c58a2f0f8e 0x2bc47578a58870f 0x197c315863f070e) (w 0x29a46c382cd034e 0xff419c42838506 0x1f1c34d84bf01e2 0xc5c0f94387816e)) (q (w 0xd842ce881483e7 0x169c1c381f30506 0x2dc6d582730ce2 0xa8c0b88195036e) (w 0x9a450f879b02de 0xd8c02185550f8e 0x25604a866f01e6 0x2540c98a1b0bbd)))) (q (q (q (w 0x141204ac01701e6 0x7c40e840f38b9a 0x74612b8bde836f 0x17fc0f8c4191131) (w 0x246c49485650ac6 0x280c19f41f38ce2 0x22ec3178b7e84e7 0x37c0a041f383e6)) (q (w 0x215a141c0530283 0x161c6ae42a381be 0x21642ab85cd051e 0x24fc11d892911ae) (w 0x19b449d436383e6 0x325c287891b06c6 0x24fc45d89290376 0x3604385878b03e6))) (q (q (w 0x5b40b58167126e 0x24fc630801686c7 0x37821c3c8bb03e6 0x1bdc15882cd0cba) (w 0x5ac0b385670d0a 0x158c2be817102da 0x228413088a10ac2 0x158c2b0838713ee)) (q (w 0x246a1b1c3631176 0x24a4349850f07e6 0x22ec18f81f3127e 0x193449d438786c6) (w 0x27e21b1c363070e 0x3fc1b1438785da 0x251c0728de08803 0x12fc47c8661182a))))) (q (q (q (q (w 0x159c2b08b611622 0x3a9416689290ac6 0x1d5c0b5816d02ce 0x24fc20080171b02) (w 0x10ac2e040e583e6 0x155c33d8ee50be6 0x8c449488d710b2 0x36043c58ea51b26)) (q (w 0x7cc49f8401002e 0x19c448d40e581ca 0x7ce1b189290a1e 0x5b425f8d211a7d) (w 0x2d84072816b02ce 0x11c2072c1f31252 0x45a0b3c60d0ce2 0x45e072861b0872))) (q (q (w 0x26ba0b5cea51181 0xb34752416d8906 0x36043858dba83e7 0x36f429f4363802e) (w 0x1e1411144018fca 0x11b623683f28873 0x37404d816702b1 0x288c0c98bc88917)) (q (w 0x11aa247c21f0442 0x110c1cb446d88da 0x123c236836106ca 0xd444068c3302ce) (w 0x12ae06e80d90136 0x12ac00b8e350319 0x26c06e81670832 0x11ba259c0c9027a)))) (q (q (q (w 0x2a3c236446f8e7e 0x12ce06e809b0966 0x155e2a08a2d094d 0x15863d78c611c65) (w 0x4f409a8b1b0a25 0x1c543ab853d1426 0x158425387470e7e 0x11ac3c480490912)) (q (w 0x35bc36e841306da 0x32422280b7082a 0x3740b380170916 0x144e25584b30136) (w 0x31542db877b192d 0x24bc11884130772 0x3740b388b70392 0x24b425580170136))) (q (q (w 0x12ce2598bc30a26 0x12cc39d81f3133d 0x26c1a884ab002e 0x4f41b944ab81b2) (w 0xbdc0758015025a 0x1ac43ab853d0676 0x129c3a3873f0e2a 0x5c22280b706da)) (q (w 0x2d4424584c905b6 0x2bec692835119f6 0x3ae20a809b01b2 0x543b0871505ed) (w 0x3ac20c843b0a82 0x33ec00b84c916a2 0xd4416d8afb1a4a 0x12ac24580d90136)))))) (q (q (q (q (q (w 0x1064146854081d7 0x14e4655412d80ea 0x299c60f8aa91c66 0x11ac1b68361094e) (w 0x28040968d6f082a 0x111438587130e7e 0x12244bd428d82ce 0x104c23587890092)) (q (w 0x4b21b9cd6f0dba 0xcf418b837304da 0x59c03a822f051a 0x288475c854080eb) (w 0x4b622284190876 0x284c146c13d1b79 0x1cfc3ab853d06e7 0x307c5e08a8d094e))) (q (q (w 0x11ac1b68361090e 0x4b46b7841515fe 0x32404d8445016e 0x3ac255848b01ba) (w 0x4238887e825b 0x105c53183d90f4e 0x2f0455440a18142 0x2841b68a610aae)) (q (w 0x121c1cb84190bfa 0x5bc23683610906 0x30cc52089ef091e 0x111405b8075002e) (w 0x12ac24580d90192 0x26c06e80eb02ce 0x15d203ac0e5025a 0x122c050c445016e)))) (q (q (q (w 0x99c00b40eb86da 0x2f0432d82cd07c2 0x3252096c0e518a2 0x12a417087470e2a) (w 0x121c0968a8d1266 0x10ec545804f0906 0x3ac20a84171362 0x20245038167116e)) (q (w 0x37424584ab00ea 0xd4405b80c901b2 0x1d6072809b088a 0x11ac1b2864d07c5) (w 0x126412984ff08e2 0x306a075c0750136 0xae400b412d9b0a 0x314432d85fd1b4e))) (q (q (w 0x59e072843b0fca 0xbf431882391a0d 0x32744e88d87138a 0x249c53c8da7173a) (w 0x2274496880905a6 0x7ac14b42b99266 0x15543f281670572 0x1054243845d0876)) (q (w 0x13c096892f022e 0x279401b83db07a2 0x10c06d84b1096a 0x227440482d301d6) (w 0x1d42228351016e 0x106423740eb8772 0x38455489870952 0x26c22280b70086))))) (q (q (q (q (w 0x4d441b411780ea 0x14fc18b88450a22 0x1c2c3ab833b0a82 0xf8c02680491b02) (w 0x10cc244848508b6 0x3941a884191516 0x4b608b84b5082a 0xa6c09a8a1317c1)) (q (w 0xf8c179804d0092 0x121422d8c5116b2 0x2a2c2198489090e 0x12c425a84150832) (w 0x3ac096807506a2 0x13fc1f1412d81ca 0x94c01589b102cf 0x26c09681eb81c2))) (q (q (w 0x26c0f5412d80ea 0xb4c3fb41eb80ea 0x12d432f80c5107a 0x7d40f580db0962) (w 0x1d404d812d059a 0x26c238864c818b 0x7ae062812d87ae 0xf6c0f58b670401)) (q (w 0xee422280c507ae 0x8cc00b40c581d6 0x292c16d883d0e4a 0xd4405b873b0dda) (w 0x12c406d80750136 0x2dc5b3833883d7 0x138c4074233888a 0x8ce119817b1a0a)))) (q (q (q (w 0x11141198b671135 0x360438587c70d36 0xa6e66180168467 0x8ce06d80750466) (w 0x2adc1d984430c15 0x155431042b9982a 0x26c1198a550572 0xf4402780db00ea)) (q (w 0xee40f583d907b6 0x5b20f5c0c501d6 0x94c0b3416d81ca 0x11aa0b3c07503d6) (w 0x45a119c365079a 0x199c1b08487134e 0xf5c0b6847108d6 0xa4015823302ce))) (q (q (w 0x3ac06281eb01c2 0x2312062c0750136 0x144475a40eb8d86 0x229c3ec889b103a) (w 0x32c0964117913a 0x4ac27d412d818a 0x8bc3a88a6909e6 0x245c3f2882b1386)) (q (w 0x13cc32f89248257 0x1d4425484c71426 0x5c09589c30e8a 0x13c02183b91986) (w 0x284c439416787c6 0x15d4095836d082a 0x17f4310857a8257 0x5c20a821f151e))))))) (q (q (q (q (q (q (w 0x11142ba812b06da 0x4fc09d80ef02ce 0x31c1dc8445016e 0x11c457f80750086) (w 0xf8c027846b090e 0x26c06280cb0466 0x289400a412b825a 0x5c3388841027e)) (q (w 0x31c09583d905b6 0x1d52096c0c50136 0x4ac1ec812d0276 0x26e04d80c5018e) (w 0x12d4021836d0141 0x1d604d841700ea 0x1c943b1817b0da1 0x1e9c314409b907a))) (q (q (w 0x1dcc09b40a18c9a 0x4ae582889c818b 0xdaa096c2ab0a5e 0x3944d7416781ca) (w 0x46072801082db 0x2f62006c0e50019 0x39443541eb81ca 0x8ce0728c86843f)) (q (w 0x148a155c0e512c9 0x39427442b981ca 0xd86072849a8673 0xfd21b5c0e5199d) (w 0x39424043b381ca 0xf5e0728a8a879b 0x291a1f1c0e51a1d 0x39469443f581ca)))) (q (q (q (w 0x11ae0728de28887 0x1d2a237c0e51d09 0x3940b7447181ca 0x12060728df282df) (w 0x1bca21ac0e50869 0x394680448381ca 0x121e072888a890b 0xe12244c0e51d75)) (q (w 0x3945e9438581ca 0x119e07284668917 0xfda223c0e5088d 0x39423a43f781ca) (w 0x123e0728b9a88eb 0x6e20d6c0e50359 0x3941c641b981ca 0x126e07286d6871b))) (q (q (w 0x902253c0e50ea5 0x3941af424181ca 0x396072829e86bf 0x361c534847f1ab5) (w 0x368a14fceaf0d26 0xf8e0b482e707c6 0x11fe1a4834b1969 0xd1c00b81c91739)) (q (w 0x2e72255c8ad0696 0x12c61a58347140a 0x12ce5f3807513d5 0x138e1d980d50c15) (w 0x172c6028be911d9 0x102c5f784e98832 0x270c5c587330efa 0x8942d68347068a))))) (q (q (q (q (w 0x84c27444b18962 0x1ccc3be840b17de 0xd144e18b8b173a 0x5c2d6834b068e) (w 0x12ca109c8c70962 0x13a63e284b18466 0x183424c8ce70129 0x2acc32a44ff841e)) (q (w 0x160c47682d508fe 0x12cc60a844f097e 0x155410984ff1196 0x234a227c5ad0c1a) (w 0x12fc5e088ed098e 0x18ac22388cb094a 0x113c4e18c9d0e8a 0xd2c1a2860d0aaa))) (q (q (w 0x84c2d682a70692 0x2bdc18e8820888f 0x1ffc09c80f90276 0x1d1461b80b70172) (w 0x185c3cf879d0d42 0x113e1a4834b04c2 0x12fc47684190935 0x2e0c28884c709ea)) (q (w 0x2a5c41088d3119e 0x2b8c09d81950316 0x2e409c87ff01f2 0xd241a18347016e) (w 0x12ac456844f0b5a 0x2a5c467418b888e 0x3e457184fb032a 0xd0e1a48343068e)))) (q (q (q (w 0x4ec16a88611041 0xf9c0778dcb11da 0x2c721f3c139115a 0x94c3ff8cc705a6) (w 0x1d3c1a1813907ce 0x1d1c3a087150dee 0x16b4153818b186e 0x62e24c84470956)) (q (w 0x32c3eb84fd0ffd 0x105411285fd016e 0xe2c1b084e30766 0x111c255818b1196) (w 0x7b464b418b8426 0x2bb20f6c31f192a 0x2382109c3490696 0x84a1a1c18b0c9a))) (q (q (w 0xd0e1a1821384a2 0xd0c1f3c66f1159 0x39ba0c5c18b11c2 0x19321a1c349068e) (w 0x15ca109c3e70426 0x15ca1f3c17b0bc6 0x2e743b681bf19b6 0xd2c1a383450f8e)) (q (w 0x62c46e821311c2 0x111c1f38876888f 0xd2c1a2818b11ba 0x1f243c98b6a8317) (w 0x111e0f786d287cf 0xe2c227c9b10465 0xf9c470447f8966 0x946128861687cf)))))) (q (q (q (q (q (w 0xd2c1a3821307cd 0x12920c5c18b11ca 0x84e1a4834505ca 0xd0a172c4bf0cad) (w 0x234c1f988cf13aa 0xd1e32680e28687 0x2cac01684590975 0x43408588a90e12)) (q (w 0x3741a18111021e 0x224c4ee818b1126 0x132425243e78316 0x4ec4e187ff0e8a) (w 0xf9c4658349068a 0xd2c128434591a6 0x94612b83430692 0x23b43ff80c9146e))) (q (q (w 0x224c10984c70992 0x3741d942138316 0xb341948d868687 0x232c06e8251058a) (w 0x224c1a288210426 0x110a0c5c8d30316 0x31e2109c3e31d7e 0x19bc2aa42518c56)) (q (w 0xbac4ae43458c1a 0x18c461643498b3e 0x59a1a5c6550ca6 0x135c5b043b38c7e) (w 0xf9e31c84ea87c7 0x299c3d7842f1441 0x126e6c0875716de 0x29dc19f8ac50ff9)))) (q (q (q (w 0x129675587610e2a 0x12ae4ac8c05114d 0x2ea2139c2731d69 0xa1c34b44e381a6) (w 0x27146c3871d044e 0x62c16983330fc2 0x256476888c089eb 0x1c2c77044fd914e)) (q (w 0x377c75244ff9b02 0x108444e451391fe 0x8c445588a30eb2 0x2c4423c83f08a47) (w 0xb4451a8ecf0842 0x3a9414585231b1a 0x13fc4e18a010f92 0x1b434343f18a26))) (q (q (w 0x3204291c18b00de 0xac4602808b050e 0x34144ac8ecd056a 0xfc449e8867114e) (w 0x13fc3e3869b0a26 0x1f8438e86968117 0x219c49e83f18316 0x1832297c92f1026)) (q (w 0xa1c14888c10c3a 0x2444193852f0632 0xa462c58a5e850f 0x102e27985390815) (w 0x1d22297c13b078d 0xeec26d84fb18b6 0x376c42f44db8316 0x243227dc147029a))))) (q (q (q (q (w 0x108c51045578a52 0x15022b0ce351c52 0x3bbc4814563898e 0x2db422088148acb) (w 0x15de26485408acf 0x30822c5c2e11d31 0x358a2e0c51d0646 0x164c6c3426f84de)) (q (w 0x182e1078b4a8c0b 0xcf419d81a7011d 0x14f2047c7150d42 0x12b230ac92f0f5e) (w 0x229a157c6d1055e 0x5c6fd8c570d4e 0x186e460866d07e6 0x4e405b866b198d))) (q (q (w 0x186c08f866d0016 0x47e1f988c104c2 0x19c408f8c57114d 0x186e35d80a8823f) (w 0x42c08f89c1125d 0x186c6af4621997a 0x2d846c08605180e 0x20c4310892f0b26)) (q (w 0x3e42d7810b1182 0x24f44338005197a 0x186e0c5811f1242 0x14f2310c19312f9) (w 0xb4c17b46319382 0x143c43e8c948c7f 0x21844d48bde8c83 0x20c42c986678202)))) (q (q (q (w 0x2ea46c0870b05f6 0x21822c9c11f1242 0x1c2c418866b85a6 0x204c2c988a71b02) (w 0xcfa2c9cba90c36 0x4f43f6863f055a 0x19ac15a883102e2 0x18c2156c81305a6)) (q (w 0xab231fc92f0f5e 0x360438580b70c36 0x34c45386850dee 0x220c46042ad8b26) (w 0x2dbc49042ad855a 0xab43d7892f023e 0x62c34a411f8c36 0x164e0c5871e855b))) (q (q (w 0x1c8a30dc18b0dcd 0x62c343466b8316 0xe9e0c583a68d0f 0xd52349c18b0edd) (w 0x62c43843558316 0x55e0c581568d2b 0x33f2358c18b1aa9 0x62c6ae46b58316)) (q (w 0x1b0e0c58b7c8d77 0x412369c18b1855 0x62c14241058316 0x1b5e0c58e06850b) (w 0x2d1a26cc18b09b1 0x62c17846dd8316 0x2a60c580a885e3 0x1f82373c18b1db9)))))))) (q (q (q (q (q (q (w 0x62c07446e98316 0x1e60c5807881d3 0x1b3a376c18b1ba5 0x62c28646cf8316) (w 0x5c68289a28317 0x4f4418450d914e 0x1bd609e84248de7 0x67a074c55b01d1)) (q (w 0x15dc497419f99ca 0x35bc06484191026 0x24446c087570afe 0x259c03a84a68e13) (w 0x29ac40f871f8afe 0xf640078017045e 0x27dc66c82208e47 0x1c8c3ed47418326))) (q (q (w 0xfcc2aa874108a2 0x9dc00b472387b2 0xfcc2aa83d90e82 0x131435847478e46) (w 0xcf45f0898f194e 0x104c4ec87e50832 0x1abc385825d082e 0x1f9c3f5831f1b02)) (q (w 0x15a422887470fa6 0xfcc2aa8741002e 0x1c8e338872307b2 0xf6400184990d11) (w 0x24cc2c588088e83 0x12fc11984df0a82 0x1a1450087150d5a 0x129c22d800f1386)))) (q (q (q (w 0x10641eb843308b6 0x564598800f0826 0x19c41ec87230e82 0x254c12a44df8cda) (w 0x2ca46c987088b17 0x137c00b87b707b2 0xf64001868889bf 0x137c384c9dd0d5b)) (q (w 0x10fc11044df8246 0x48c26f87090326 0x1d42bf44df8f6e 0xf64007871e8e13) (w 0x67226fc67109be 0x12c661416382c6 0x137c1ec8b290006 0xb345c789a48097))) (q (q (w 0x124424988c3054a 0x1edc19885090556 0x116c22184a70a0e 0x259c1eb82470bfa) (w 0x2c14084130832 0x330c0ea807f07e6 0x2ca426f800f0096 0xa06112800307b2)) (q (w 0xf64209808102ed 0xcc603a8138854b 0xa0415284918a0e 0x1e5a140c3d90096) (w 0x129c283850917c2 0x104c20c896708b6 0x6740b281af11d2 0x2cec38186850e2a))))) (q (q (q (q (w 0x330c0ea84170442 0x3c33682810006 0x2ca403f804b07e6 0x250a0cec4df07b2) (w 0x1c54534833b047a 0xfec24841af8d0a 0x3c025819d02ce 0x12e1ec841312ce)) (q (w 0x2a6a0cec791114d 0x11b428342818a3a 0x104c0058a8f02ee 0xa96091804b07b2) (w 0xfee1108b3b0e05 0x85c0308331094d 0x137c20b83fb0bfa 0x104c33683f30aaa))) (q (q (w 0xc4b3804b0d12 0x3c1ec812308a2 0x81c028406193de 0x2bcc03e421783aa) (w 0x3902028c21700a2 0x20412a407d8556 0x8642be81830b3e 0x1a24209821700a2)) (q (w 0xfcc2aa804b0006 0x184091866d07b2 0x198c09f81f48097 0x4f43db8d87059a) (w 0x19c4209843500fa 0x88420b84df1676 0x3c1ec81230096 0x141a025c061054a)))) (q (q (q (w 0x3ad43ec40518e12 0x141a030c8a7113a 0xf642bf807502ee 0x1ab46e583628307) (w 0x15fc0a180cb01de 0xf5c03e804b09be 0x259c15c87b70826 0x3c1ec81830ce2)) (q (w 0x22fc768895480fb 0x1f402840ef914a 0x21cc0c6405187b2 0x19c428385090826) (w 0x5c1ec857f00ea 0x12e025805108a2 0x315441586cb116d 0x32e436887e880a3))) (q (q (w 0x48c025407d8fd6 0x60e66380168097 0x2c5a10bc193155d 0x69436e42198bc6) (w 0xa9605d84a1074e 0x27144e1860f0499 0x93616b80b90d22 0xb54329860f0565)) (q (w 0x48408687b68557 0x165c07285668567 0x34c1a386748573 0xcec251830285af) (w 0xb240da816e8663 0x37c1b543638442 0x72e1e281ca86d7 0xfe180803f0605)))))) (q (q (q (q (w 0x10f21d3cd910679 0x18a43228a590b9a 0x5a45a4827b1096 0xfcc0f3876310a6) (w 0xd440aa81bf0c9a 0x1aa213dc15106ba 0xc1c3e380f90d36 0x5c44208261037e)) (q (w 0x5540a8834d0b02 0x4ec02e87f686a3 0x23bc316811b0eaa 0x12642268c6114b2) (w 0x19b4429831f0dca 0x225473c801703d2 0x5441a6815506a2 0x19340f443519082))) (q (q (w 0x5541a8827b1cf2 0x142a13dc151069a 0x1fdc50387dd0992 0xd46429813b027a) (w 0x357c43484190de1 0xd443aa8a071a7a 0x113415381750ad2 0x1d8c372867110a6)) (q (w 0x54413d860d03b6 0x794337827a83b7 0x5440aa834d1cf2 0x6cc24241db83b6) (w 0xa5c6e6858103a6 0x3fc04a41b3869a 0x6cc14b8169041e 0x5441a681550c1a)))) (q (q (q (w 0x214a0d9c1db04f6 0x19bc3388763012e 0x17c405b8e9683b7 0x1a9c41e41e58dca) (w 0x214c420872503ca 0x212c0ed81e90cda 0x1f243a287931692 0x1c940a881bf1386)) (q (w 0x18340f441db8366 0x23220edc1db0c9a 0xeea0f2c1511692 0x58c66341e98982) (w 0xa9c326816383ce 0x23a0f3c1b303b6 0xc7c1448e6703ee 0x1c840df81e70a1e))) (q (q (w 0x183442986851082 0x22620f3c15111aa 0x1134503840b080a 0x221c4fe83770f96) (w 0xd464e187510e66 0x4ec15686e90fed 0x281c56b82b702fe 0xe408181010eaa)) (q (w 0x20f4183826101f2 0x238c0ef884106a2 0x1f1c3c9869b012e 0x5140df81e70f92) (w 0x6cc39281e50e42 0x40e0a881db10a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150620989089882620001),(3,136903090692231),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1425454),(12,132502963167313),(15,767611684168065468537604784168),(16,1035928528602734689),(18,1053944579668435079),(19,15906488491),(23,4169432588351825379375),(24,963884132261617799),(25,1121515066619011186),(26,1941675),(30,827043686533867342118183862342),(31,1414163272303001611),(33,14362787926),(37,14698537099),(40,114856808354489730037710940),(41,9150666050926625734753),(42,1121499123834839191),(43,936862535705043083),(44,968389382498607239),(45,8892267506062165672111),(46,7895891077219287007257),(48,12987588791867315814454),(49,1414162722278776874),(51,932346290217803914),(56,12349530259),(57,14429667481),(58,14161666199),(59,8855486620552029077654),(60,30226724428958946979717146),(62,579425458335449234233570484240),(63,1035930730847658123),(67,874015894275579625869024706589),(69,9150666050928169631791),(70,511825889608644089368301604118825305440310),(71,1072090532096617398152890515498),(73,916177787583101432530488442964),(74,8523359635189950996526),(75,109412029908202684592807978),(76,70730646652354481600380956),(77,4746653354684074017435684610555951),(80,1099004767009914994),(81,8043708243432174264408),(82,1445686270402904102),(83,113259362123823),(84,386577386038335467288713041540026365878298),(85,75264524655616365983866994),(86,104581233684353502224728123),(88,75264524646595972656660652),(89,108203325485551235583762470),(95,9187564043223495450739),(97,131951127035928),(98,69520835506133846121111594),(102,6863013050369298194547),(103,101167351947411),(107,8486470661088258408595),(113,8634044614227690414194),(114,9187564043225642967215),(115,819741454247182390),(116,4132543599405718667321),(117,104581233963612967367802962),(118,74961333870937287085457558),(119,11807033228537045106794),(121,517976086736068650),(123,71032029764230422686130291),(127,14429937839),(129,981878736809967750),(130,14942272559708702466054),(131,114860719424477891580616733),(137,707150362641645626),(138,986406528176316550),(139,106394327545127532753977398),(140,8117553796212875042955),(141,4464630029828141572125),(143,16107331696),(148,824256598410469415),(149,119858981961782),(150,74961444416261848979669079),(151,63779392602162),(152,8855495627750747005067),(153,9187577545776375971992),(155,26391433527334),(160,7932937721842857205875),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,18943669410320545996094440448819847202),(172,14362820694),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(177,579425458483194356601214550150),(179,116561924391106),(181,1080966169043075119),(182,119311240388806),(183,98967791960232),(185,118211393167510),(186,968354193495605302),(187,1080985420496978064),(190,175925820252177),(192,846853145309220565352855535686),(193,1053944578527281198),(194,411078048925822023393198867443441444667426),(195,1085468127255675049),(197,14315123814493904920648),(198,131953878368303),(199,8523413677836462268531),(203,8892172917275381571719),(204,819750800968704134),(205,1035923583082487942),(206,72544183090873842465898550),(207,8892384585908045013126),(209,1612345298024603689),(210,1504253408134668358),(212,15089981642828597755938),(214,480376050129910541991885815946),(215,1116992772810612796),(216,109962371203209),(217,1040425531965784198),(219,10994750418568285085706),(220,3793263735438554786575352534868118),(221,62128917282875),(222,32438948864047),(229,13355924648407215857675),(230,119309226369078),(231,262473513392659557448776220682),(232,98410317701146),(235,129204361732241),(237,783720353205665926),(241,61146921975065661993044060364001869858),(242,770195809891303502),(244,136129065503743931046655107892832507150342),(245,75264524655613069059784898),(246,792376530062711697818893344814),(248,14026547291),(249,12416065583),(250,136351656902713),(253,247614002861602096447494873094),(255,12685009069),(256,981902926401323098),(257,119857035821072),(258,103916332548273),(260,481935193277063238),(261,1121528813870096557),(262,6937153602761000305435512970862614),(265,9187320822454533054599),(267,9187564043223428407471),(268,517972787999858726),(269,1072109273214080734491128037431),(270,131953543487632),(271,9187564043225978830963),(276,100615448510550),(278,569518312461471699435135221875),(281,1121515618656944322),(287,2271877479334687806636249575604240),(288,810745251450986635),(290,1058472368484507787),(294,4464630028179209642009),(295,833263249520951440),(296,136897050124345),(297,963870386017198219),(300,1103501769634365555),(301,1035927976296177703),(305,544997683829014575),(307,79171280109615),(308,1121523315976298665),(309,2312442300355490579888528234397719),(310,353),(311,6863017558367844589683),(312,100617462112370),(313,4169401060403506970641),(314,1441283832623792176),(315,3959808017),(316,100617327632498),(317,8523233525602546958470),(318,56826413423925238221193362),(319,837768498751094899),(320,522470887115915293),(321,5030631862445638813233890301206625),(322,34155844189827211689476125),(323,594275901996646566211476758575),(324,483376),(326,981871036939870224),(327,123616834501696630471065634),(328,113652235457531251960594505),(329,100615649837142),(331,8523413684433464967302),(333,1035927981262946350),(335,36271980955053269495283746),(336,1080966727188471920),(337,8043748803868984664179),(338,454633859523945113938808465196839636058135),(341,931024605758256128664122351638),(342,1841990940500246534),(343,6936868843000473018281953585455155),(345,10403012669),(348,616566985868119811142307676275),(352,941366128016842799),(355,544988887400538172),(363,1035946124077326450),(365,932341339932147846),(366,1548336),(370,14020966784795390189627),(376,279804675603033005058632851490),(378,75264524642109967228846195),(379,175925618925585),(383,6369290704535133238451958136061979),(387,517946396431958042),(388,9187460449436949430387),(389,981886983817855034),(391,1080977172749549626),(393,136354006147224),(405,9150517408498885935224),(407,102266795655222),(408,792376532571739135308892430362),(409,3691380761),(411,173177108365360),(412,1121515617918664857),(417,127008023109815),(418,1859771),(419,968387731620257906),(420,9187518980838674210931),(421,511804786755282129721090455014657052999714),(423,13960339651),(426,19109802627395240610011181250073182242),(427,1630361895557636173),(431,128105185665196),(432,14430101639),(433,6752319075129434095766),(435,12483526712),(436,1080977172481114166),(437,118211393020039),(439,436896997912944662),(441,119853277749264),(444,21475827765),(446,11437499272096421175334),(447,6937391256114866212516770131591240),(448,102814740168732),(450,8523382166934332653713),(451,1121523864993980569),(454,8892371076209278574706),(457,963883583378350214),(458,203417369329699),(459,64685206127272410331078795),(463,176485642805336),(467,4243021385370123501594),(468,9187564043225575850098),(469,9150553451042148909206),(470,131957033328807),(471,193528073035868),(472,136903225057395),(473,9187582042779671871669),(474,75264635363109005356892328),(475,72543592885137675330650128),(479,127007553347719),(481,127007620407462),(483,106394622638975222121504855),(484,262473514573408822846990909450),(485,208914994790459),(486,119311441748175),(489,69823399137573463825858662),(490,1116979029653635192),(491,1085484072456282306),(494,13577884630810639466543),(495,113263389532298),(496,70428415458710187276583046),(497,66526963793945),(499,75264672153005564112339058),(501,9150639005135377670199),(502,2332724718724998253256490438705158),(503,544998783340470301),(504,2028481148238765622177537492008985),(505,1794162),(506,995413729243398294),(507,9187564043223227007144),(508,126458401448087),(509,72846414604324297063653548),(510,517963990832963606),(511,1040432681274695830),(512,1585386925266173968),(515,103367400738063698075721807),(519,11806997171150709506095),(526,454635022720153215127120197213664087130129),(530,131955220938833),(536,11806979151805337927736),(538,954878033860771985),(539,1121528814205788361),(540,8634058125027579388070),(543,1450044),(544,117112015798416),(545,98967590625448),(547,2150183024433192946639856491315210),(548,517967839459205205),(551,9187455948037889245378),(553,824254950284402785),(554,297137347494716231541116469282),(555,282280555275775397087943393307),(556,981904029939548275),(558,118211795902578),(560,120410819158130),(561,1121528812863619241),(563,75264524642107217510154355),(564,569518312498392242719450267763),(565,75264524660127114047447193),(567,8892389096105144869032),(568,1085484072456175761),(570,1085484072321990850),(574,9150404798711757217846),(575,1121523315238363330),(576,98967926169768),(577,824257699667894444),(579,1067469673812541634),(580,1085466478256726191),(581,9187564045424062472386),(583,9150670557824788332719),(587,75263749811297729922900116),(589,594277113210042619103997026391),(590,10537320587),(591,132505044328583),(594,56221765911523562682515504),(596,1540279456911474710),(597,1117024661197946928),(598,1540278906820018198),(599,8855094756801476255791),(600,9187518998432672481474),(601,127008090284239),(609,911199133143534076116367179830),(613,114363101438023),(620,297135835857889432578000748568),(621,258918900433892039014708295075211738206771265415561222),(625,12282208403),(628,9187564043225576104130),(630,544997684231733304),(632,15791237168294584082458),(633,1558296054712647754),(634,2028481148238765635688335702958102),(635,104580053358461655569883162),(636,1558296054712582170),(637,1612415116274950179),(638,11807033231835579990128),(639,1117024661197520943),(642,517973337956999210),(646,72544035498902454085812246),(649,9150666037732418633775),(657,1751943688910815250),(659,14832844956),(660,1035911484024758359),(661,12618090910408166268950),(662,63778184716348),(663,106394622638973572854063191),(664,1585333595798102089),(665,72543445311166390802784337),(666,57491443542417847953778846112267059206),(667,34760565381070958293868591),(669,15089945614031377539106),(670,193520556802136),(671,193520556802128),(672,193520556769360),(673,132506856317129),(676,32040297801453765893636102),(677,194621209362531),(678,194621209395299),(679,129208120270962),(680,1080977169931173935),(681,12282183815),(682,15705333875),(683,1035945572240769113),(688,529900602249921688371410427983),(689,1585333595798167632),(690,9150512855415328997454),(698,47834259308566),(699,1585320400987488281),(703,14698070155),(707,13577312604388663763017),(709,594267440659900176538755268723),(710,13208413748962376736809),(712,62128917250127),(713,1824012830304206920),(714,891425031574052344718489354278),(716,1085496168560664777),(722,131951059468335),(723,1666451723256750181),(724,1117020816129196200),(725,74962256293718160435437736),(727,1080966725309087856),(728,52894083690869874303131674),(729,4243233075995502854223),(736,4464630033127079108637),(743,136354072559709),(744,1121528813870399654),(747,111230326025496487155851281),(748,63140682836628135695020326266748600354),(751,69823804974949733793914995),(752,70730204155715732374290479),(754,6369256037377222894484793686614043),(755,8892267442283242545181),(760,569508639874179046496250413171),(764,75264524664630714949877933),(765,544998783004925981),(770,1080966175620202552),(772,71032915262005098922950770),(773,8486326530504804843567),(774,1532018),(778,12987588809460038893660),(780,16443531378),(781,1747451636638908488),(782,522480784801194034),(783,134704335896755),(784,1040432130981781618),(785,15235178610),(786,1396146123604959254),(787,8338887703498350567538),(791,1450043),(792,106394327545113236149641304),(794,129206509478033),(795,13724918087124272185396),(796,136905641074802),(797,57181517660198),(798,4462655056206179551408873255616652),(799,106394327545145124940087408),(800,436899197003194424),(801,134704402956403),(805,2434171436923296868801944423374882),(806,1925234),(811,14020966784803711713339),(818,1121523865061097589),(819,96720817753091287584038941),(820,873792346491412614),(821,1837523629186318408),(825,128657491705971),(827,45943645766385135535194159),(834,432),(835,1751918947952836614),(836,1035945575932575878),(837,10469769277),(838,9150409303963403862136),(839,14315123789751604543522),(841,7707612789455434058513330266013768),(842,299613227610234533879222730786),(843,15089887040847405711394),(844,819741449146253359),(845,3449143),(846,6369444173129812637842476311650351),(847,3394610777814538207261),(848,3547451),(849,106391228167839785646039128),(850,75264635363109004216041653),(853,74962256293718162583183475),(855,481918149437308975),(856,1824012831176761416),(857,3186971),(858,411077715827796721407849408258558233034758),(859,3959832618),(860,3318043),(861,1837523630058872904),(862,3514653),(863,436899197003194416),(864,14499591230488700059682),(865,517245814935963457858698758852144938737698),(866,14794739135668052885538),(867,616566985978867816384903127154),(868,3187043),(869,1711427238203187229),(870,10884029392041627942946),(871,52174227224088951577941800193437548550),(872,517972787932479526),(873,7707602885330583078687521311957064),(874,9187564043217656315964),(875,15052993577442018426905),(876,3350827),(877,34760011924705551143452694),(878,15052993577442018517068),(879,100617059197024),(880,3547439),(881,1121523865060548665),(882,13087727702),(883,15054128486197920202831),(884,15052993577442152669209),(885,32989308600346),(886,30226724577590380878692386),(887,837768498281513018),(889,131951127035932),(890,131955221045329),(891,3547447),(892,614054529363309102598229131288),(893,3350841),(894,1053928081825964123),(895,136903694680169),(896,11408908334),(899,1711434386572542012),(902,111829881547431942942285874),(903,3088705),(904,12550611091),(906,3547457),(907,3187015),(908,2028471242300489109506482273075206),(909,1085496714558021798),(910,3154452505),(912,80273610948709),(914,1035908187906162790),(915,1085496168627699915),(916,9150566931047121608784),(917,75264524642109967228846253),(918,102816082608283),(920,3481935),(921,3514703),(922,262473514573408822846990909467),(923,3187027),(924,127008761258150),(925,1080944184179867760),(926,3579078226248215167005),(927,3383639),(929,4243188036150737166358),(930,3514711),(934,3383643),(936,3514715),(938,702641815480746012),(940,544997684231667760),(941,927843788289327160),(942,4169446099150103339037),(943,1116972981198831736),(945,1053922586415644778),(946,3991996744684384869592982791661288652735299618),(948,118211594363033),(949,36574286124867380446683161),(950,3449191),(952,8523413693231168536710),(955,75262495293066586417733690),(956,8523229028602338467990),(957,2974017),(958,3416427),(959,1040432681274695833),(960,136903694032953),(962,1053962173465280683),(963,1515580),(966,1121528814205984817),(967,837765749569536138),(969,3481963),(970,986407080079573106),(972,8486150848334338334799),(973,3449203),(977,136349173612572),(978,579425459663930110100767072390),(979,15705358563),(981,85221144526906),(982,986406528176414855),(983,1080981568514555993),(984,1117010367814959162),(985,3948067152569081397327),(987,12483526717),(988,59379802398768),(990,981870487116668955),(992,114860719424482289627127837),(993,3383667),(995,420),(996,424),(997,4243215057748501389391),(998,927827290380279867),(1002,74962293200719307437859016),(1015,1117012560395837527),(1019,684627416971264024),(1020,100617126207534),(1026,108208048306936699987476518),(1030,873794544776331398),(1034,1121523865061326963),(1036,74962293200719307437867208),(1037,873798944500695178),(1049,842273746773524594),(1052,101167351930931),(1054,819735405792378934),(1056,837749804301860922),(1058,9150566928848098377817),(1059,9187564043225643262066),(1061,927821796849270862),(1062,101167351881842),(1065,981864992377716826),(1067,8043748803866770071667),(1069,1630414673122517090),(1070,927843787483856943),(1072,175925820325917),(1074,8634004020802041372698),(1076,481935743771099215),(1078,9150566931048664883227),(1081,14026547292),(1082,12322906976431257542726),(1084,1121523315305160857),(1085,1121523315976560841),(1087,9187496482082192269426),(1088,1040433780785995891),(1090,132505044328562),(1091,968374534997622918),(1092,968374537145409671),(1094,9187460451637516640371),(1095,986406528176275590),(1100,6510305360),(1108,6863013045421294633075),(1113,1117010367815032890),(1133,9187559539076192723097),(1140,75264487744095128156168307),(1141,175929980952593),(1152,968374537346556018),(1156,569508639911113083534869594227),(1157,9150566931048329642044),(1161,916150591327488634579128811570),(1162,75264155630656302309892268),(1169,6863017558368448749683),(1176,7785363769252576936051),(1184,9187564043225643245683),(1185,1116992772810154000),(1190,837770147146031219),(1195,1103481976277581939),(1197,134704335847539),(1198,1121523862913581171),(1199,100949475365906288218857546),(1200,7748470262960195641433),(1201,120410953146502),(1204,977399328853983289),(1205,1117019159009239136),(1206,1117019161626460249),(1207,114363102224523),(1208,63778922659896),(1209,1117024659184681049),(1210,968391031765778567),(1211,9150458859502760444038),(1212,3449209),(1215,13577312604388730871887),(1216,4464634536726706651192),(1217,9150571455543241687174),(1218,118211661455507),(1219,114363102060679),(1220,927841588460568623),(1221,66528238829624),(1222,130306088231117),(1223,6510280784),(1224,941366128016760879),(1225,3383611),(1226,3959881757),(1227,70726329902555008782991400),(1228,517972787932512298),(1230,3481959),(1231,7158165463545855164550),(1232,66527433523256),(1235,9187577558973267247304),(1236,100615380738099),(1237,66526963785815),(1238,873796744336457862),(1241,120406926213216),(1242,62129588469840),(1243,487304290122605574901487157182466651111458),(1244,129205167055014),(1245,11142297321521979711530),(1246,1117012562409136157),(1247,175929444204591),(1248,8855419025868775497821),(1249,428),(1251,1080949679992578107),(1252,74962293200719307437891784),(1253,1585329197751664657),(1254,7342826558471408607628545842045024),(1255,119857237205085),(1256,136351656902704),(1257,3579064714900986707990),(1259,15200662114420499546160),(1261,9150512881256066981969),(1262,14429905050),(1263,127007486197895),(1264,8892267487367984668808),(1265,175925820325936),(1266,118207634554976),(1271,132502896615563),(1272,132506923163821),(1273,544997683829080120),(1274,8560329705974331457736),(1275,1044962122311065775),(1277,3121505),(1278,963850593868234838),(1279,56826413423925238221193367),(1280,3514721),(1283,80273610948704),(1284,175925820301337),(1285,3416379),(1286,837755852756664378),(1287,8634112154473641828406),(1288,127005338452103),(1289,14631010397),(1290,127005405601927),(1291,3383607),(1292,544998782736498744),(1294,963883580156223566),(1295,3449175),(1296,684626314170916880),(1297,96768768712843),(1298,32438747373585),(1299,12765628834200420999194),(1300,1040432131183337622),(1301,1117010367546597430),(1304,66523607801873),(1305,1121528814205984944),(1306,136351656443961),(1307,1121496924475826326),(1308,436899747295887408),(1309,62129588420650),(1311,8486488680436113793171),(1312,132503433502889),(1313,102814740168794),(1314,12550586507),(1316,819738704729604143),(1318,12765628834750780792858),(1319,9150283194377475915866),(1321,117657945710681),(1322,127008023118031),(1323,71031550067823011882721426),(1324,136904701403248),(1325,1085494517078286505),(1326,1053962173465280650),(1328,1035945575462789254),(1330,127005875364010),(1331,12987489696179685089360),(1332,491568),(1333,393245),(1334,1040455773166624934),(1336,128653330300989),(1337,15503745190),(1338,1657386792527921199),(1340,1053968764360220768),(1341,102816149790859),(1342,7600716163088030679087),(1343,118211795427475),(1344,175929981108279),(1348,3481969),(1350,136349643120727),(1351,131955691233424),(1352,1121528812863561843),(1353,9187564044324550647983),(1354,14698127510),(1356,517946396499173398),(1358,8486484158686758821927),(1359,1666398390298755122),(1360,1080992019110232231),(1363,1121523865060343868),(1364,136353804386393),(1365,7896134288640320413774),(1370,118761685901447),(1371,69823804979453883109982342),(1372,8597218685024632193230),(1373,136349642858551),(1379,7018293144695921571928420030791706),(1386,14429667475),(1388,12282183827),(1389,13208332681418425950255),(1391,1121528814071316649),(1392,129206509420683),(1393,1053944579131490459),(1394,8634004010904221769771),(1395,7464540824947335925644485429248047),(1396,1121514518809747640),(1403,11585073225236054728730),(1404,8855364996965891448886),(1406,8486470663288824971398),(1409,1116992773615460380),(1410,981884780835176502),(1411,75264524642109967430238414),(1412,12618009843415447429145),(1413,8670956117323575574586),(1414,12618090910408166268998),(1416,1585329197751697487),(1417,9150670557827942441133),(1418,458800),(1421,131951059410991),(1422,1396207697464320022),(1423,1711429987989159996),(1425,11208441991),(1426,981886983818403975),(1428,127008023109834),(1431,936862535503896711),(1435,14698070163),(1437,128106460790951),(1439,7600761199081552486428),(1440,136351858401432),(1441,75264524655623515695136942),(1442,129204361674891),(1444,1695939),(1450,13208337187767973437478),(1451,119310837670039),(1453,1558298803491651610),(1454,101167352160403),(1455,66528171720760),(1456,6510313560),(1457,50583642456090),(1458,108205650081569638412247110),(1459,53332421525578),(1460,21475295261),(1461,1630365194696540234),(1462,1121528813870252208),(1463,6510305368),(1464,2028466291749516060052333485178886),(1466,132505110650929),(1467,15201202598604197003289),(1468,986394982230442118),(1472,13960339531),(1473,3579078226249758760989),(1474,15705333939),(1475,1085494518957400233),(1476,1585329197751689233),(1477,416),(1478,6510280733),(1479,66528171753532),(1480,7785513052),(1483,1117012562409168989),(1484,1441218404903411729),(1486,58830449360938),(1487,118761685926023),(1488,1121530462130856089),(1490,8855274878243026100282),(1491,8486475169637500305608),(1492,10537320595),(1494,1121528812863414441),(1495,8486331036855090659496),(1496,13208413754460270772294),(1498,1121523315976634537),(1502,8560329705974331482318),(1503,837755849937469489),(1504,1121530463808970968),(1505,129206576603275),(1507,70730646931632093517660294),(1511,175929981108249),(1512,132506923425997),(1514,1121530461929537689),(1517,73752592536779443454320793),(1518,1228827),(1519,32989308665882),(1520,6510313552),(1521,11812552750),(1524,1121528814205984976),(1525,517961789863288857),(1529,1842027227269890082),(1533,175929981100057),(1534,55497419007054343473973257905663180870),(1538,8120623152),(1539,3959816221),(1542,8080642284869578449030),(1545,1121530463808970936),(1550,114856808354507317928738876),(1551,8486466158589753491595),(1552,4464630033127347781692),(1553,100065692770390),(1554,873798944769106058),(1555,1666466560019808338),(1558,277330306866150144393750085666),(1559,1121523862846480534),(1560,1116994974383554617),(1561,1058459724167897239),(1564,102265117949968),(1566,118761684885575),(1567,29059588155),(1570,1035945575932190859),(1573,1121514516997619865),(1574,14429667463),(1575,972895730905047175),(1578,131957099700320),(1579,14698340499),(1582,401447),(1584,7583785007),(1586,1666466566462398514),(1588,1058472370632253579),(1589,21476352060),(1590,8855419053355559501905),(1591,8560329705972183711912),(1593,8080547703229015736454),(1594,1121523315238314134),(1595,14020646993487718981692),(1597,175925551767569),(1599,1121515068766748853),(1600,14315123789751940145186),(1604,270248416456818714),(1605,8560329705974532849870),(1610,21475319864),(1611,21475319856),(1612,856720401243413320762238025787),(1614,63779392733266),(1616,103371201321300480420937750),(1618,1612416766616059942),(1619,14905419600110645796898),(1620,63225878478903),(1621,9187564043217656315963),(1622,1121515067826962569),(1623,13577312603838975057999),(1624,9187564044322335940742),(1627,132502896590993),(1628,8486322008206566809616),(1631,14698094739),(1633,1035927981598785670),(1634,109413152407687),(1635,1053944579131490442),(1636,132502896558225),(1638,1085496716772638891),(1640,842273196279382070),(1642,6510215197),(1643,777501306706093033125370069039),(1653,932341340536184971),(1654,102264849514512),(1655,1121523314097250473),(1657,1040455773166362759),(1658,124806650757288),(1659,7158178969948368552070),(1666,8855473083357954695207),(1669,1116992770998689846),(1670,119857304256536),(1672,1117005967554183215),(1676,1040432681274720431),(1679,1040449723772100783),(1681,1121521114201645228),(1682,100615448510488),(1683,1053941280395296874),(1685,8486430115490425069607),(1686,532372856547274895651708911754),(1689,981897975645864011),(1690,8486322025807343845510),(1691,8633913996085943459883),(1693,837753101695549498),(1694,8043483057952845250653),(1696,1711431636585504828),(1697,9150620988537844391975),(1698,1085481321462112361),(1701,175929444237359),(1702,10336018567),(1703,11437373171306787553299),(1704,277331515939638287204440408098),(1705,100063209406518),(1707,129207314800721),(1711,53332421509149),(1712,53332220174353),(1714,1040455772629491847),(1716,106394622792065170369339409),(1721,12765583798203610259485),(1722,53332421484570),(1725,70730646931628243549544618),(1726,50031738830877),(1727,106394622638973023098249308),(1728,413),(1731,491576),(1732,483384),(1734,66528037232687),(1735,517946946456313882),(1737,7583793199),(1739,108211921663782136115421222),(1740,113260167282749),(1741,7870322672225898957079418149060642),(1742,1080977167783157777),(1745,1121499123901980838),(1746,481918149437284378),(1747,3758481425),(1748,106394622693045905977901153),(1750,69521130482871455388450832),(1751,1121528812259319953),(1752,8043428987816060264527),(1753,100617059377297),(1754,96768432398353),(1755,12618550336945597931607),(1757,11807033199946923212847),(1758,981863890114289680),(1761,8043708243427744768027),(1763,206716307021912),(1764,91277847448039477437923375),(1765,1121528813870317752),(1767,1085496168627699919),(1768,1441283832623333423),(1771,508965588275159088),(1772,11812519982),(1773,13208332681419566997542),(1774,1080992567254687822),(1778,109411734719758510718410799),(1780,111829881506892948957519927),(1782,594245071879327059109264850984),(1783,1053962166686457949),(1786,7583793169),(1788,9150639005135377129515),(1789,8855491099955487432747),(1791,981883686357368922),(1792,8855473096552094556231),(1793,9150512885652569923662),(1794,9150422813660022513722),(1796,1116978477548707933),(1797,927827291655610446),(1798,1080949679992873053),(1801,1441278886633414716),(1802,75264672153005564112576664),(1803,69521167673662056447795350),(1804,1035937327380496551),(1810,1657386792460754961),(1811,1855545175393804336),(1813,1585333595798208599),(1814,463919145969901590),(1815,1080972771884539985),(1817,7896044216647773003834),(1818,963856092365594704),(1819,8523269561548874596490),(1820,1585320401255915597),(1821,1121528812326477993),(1822,1117005966950203439),(1827,4026982425),(1829,118209782366265),(1830,1116978479696125980),(1831,1121528813870252205),(1832,9187564045425672847533),(1833,1117024663345430617),(1837,981868287690743863),(1839,5608467799828595679289),(1840,1540340479873966102),(1842,14630920285),(1843,7248511035),(1844,481917599077490714),(1845,175929444130845),(1849,1860035030454681622),(1850,7583784977),(1852,1040455772025577647),(1854,517964540790104090),(1855,12765664862997775466522),(1857,7158165463545855164462),(1859,7933036814229268684846),(1860,1558330689396105298),(1862,100062001045529),(1863,136905372786883),(1864,107212048482320),(1865,1515568),(1866,114363102052491),(1867,103367400792108542871592982),(1868,1441254145809711160),(1869,1548344),(1871,62129386946608),(1872,927825094242844729),(1874,7583760431),(1875,1085497266461343889),(1877,193520556793944),(1878,1360149213027319846),(1879,63779258589244),(1880,465522895143708307142464802077541291606022),(1881,1585329197751689295),(1882,1585329197751697425),(1883,1585329197751664719),(1889,1657386792460615727),(1890,8892262985417624748168),(1891,1116994972370288697),(1893,614090803521155593099473961007),(1894,1117024661197946937),(1895,1117024662808625240),(1896,175929981100087),(1897,981897974974750798),(1900,911196413097220790224933363760),(1901,131953073455164),(1907,702645112874147868),(1908,1121528813870227632),(1909,1441288230401441847),(1910,8634112156672665083962),(1911,66526963753040),(1912,12618550290764498919494),(1913,109416642166248085255880778),(1914,126454307012669),(1915,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6194807914d1 0x1b920efc1710da1 0x26742a381711bb6 0x1f243b18cc702c6) (w 0x1c940f283f30cda 0x6cc0ed81030ce2 0x546009810382a2 0x5a0d9cd2d1112)) (q (w 0x12fc4c741db93e2 0xd461d2845483cf 0xcf419f8eb70516 0x184a1aec70b0eae) (w 0x27ec29f43a58ad6 0x3ba41198bc08777 0x165c05f80b08817 0x1de41ff40b19d1e))) (q (q (w 0x38143b587fc817f 0x30b4328443d918a 0x17d40fc835c88a3 0x2dc15a41f98bee) (w 0x11b60b882b688ab 0x56a1c4c38902cd 0x116425e44858d62 0x6d424044598976)) (q (w 0x363a0dac2210446 0x12fc25942218f6e 0x8943018b1a8923 0x128665b80168927) (w 0x282251ccc9002d 0xf2a253c45d0c72 0x1a5c33543cb8c5a 0x926124801689bf)))) (q (q (q (w 0xf3625d83cd0979 0x12f623280d50971 0x664c780191341 0x12dc166836d1009) (w 0x142e05b8075056a 0x1b422b3c73516cd 0x5a00dc01b003a 0x74c00b401d8486)) (q (w 0x65e0cb801683a7 0x391a121ccef002d 0x1f2c495456b863e 0x14ae29589248afb) (w 0x225c44d87cb1145 0x183e18f8a188bc7 0xcf2314c31b0309 0x19e46c346458636))) (q (q (w 0x194e1708b611316 0x274c39f841916ed 0x287c15584a88ceb 0x384a155c9790d36) (w 0x1d0c45a4691863e 0x304c70a8dca8d4f 0xdfc38b818a8d53 0x263c3a28b0d0736)) (q (w 0x2db20c5c9c316c2 0x5a1bfc419044a 0x1cdc30d439b94ae 0x69428a841f0302) (w 0x2d844c78a1f0e62 0x8320c0c7c70f92 0x2e450f820d87fa 0x22da2f1c5e30f8e))))) (q (q (q (q (w 0x38ec00b46a78d4e 0xffc05f81b48d5b 0xaac29543ff8326 0x63c2d542ab943e) (w 0x22d44598b6e831f 0x15f62be89168a57 0x252a2d5c7cb1b61 0x16ca378c8fb0b22)) (q (w 0x1c2c0f645b3889a 0x7b65c58a0b1b02 0x113408d470398c2 0xfb61f685748237) (w 0xa7a028ca1300a1 0x24bc496829f863e 0x1dfa384c855124e 0x1d74453471785da))) (q (q (w 0x225c448881d114a 0x2c4471589028e3f 0x7e366801e8e47 0x1a14366c227011d) (w 0x1cd618f82890392 0x251239fc31f1b49 0x101427c47419b8e 0xb84430440597c2)) (q (w 0xd9e16683668e87 0xc9c2284747871a 0x22ac18f8af688a3 0x1d2e49889608e93) (w 0xb8450c474f81a2 0x1d4e4928807108a 0x225a248c49102b1 0x1d7645889031da2)))) (q (q (q (w 0x1dae4628c3116bd 0x1d3e481874f1c05 0x29923b7c50f06a9 0x22cc75547738f0a) (w 0x1c3c3274779916e 0x17fc1128583192e 0x193a2ffc62d0c06 0x1c544bc8c9716ea)) (q (w 0x172c33f87bf0f76 0x17fe316831f0bfe 0x1d2a387c38b0ee5 0x5c0ac80d10326) (w 0x16441318eef108a 0x249449089170842 0x10bc4eb474b91e6 0x12cc0ac4773847a))) (q (q (w 0x5a3bfc4bf098e 0xd742fb43ff87fe 0x30f443a435d8842 0x156c2ae85f28bef) (w 0x227451589f28be7 0x106c28c853e8f07 0x1a5c36b86e68f13 0x2e3a16cc78905b2)) (q (w 0x1b5e40f87b70a3a 0x1ea4269832508a1 0x20fc6c0876b1b0e 0x1146462862d1862) (w 0x200a1aec78b06b9 0xb84137899f019a 0x1d3c0ac40cd859a 0x3323a7c903098e)))))) (q (q (q (q (q (w 0x64c3a789f3168a 0x5a066c90311fe 0x8ec00f418f831e 0xd723a7c31b0632) (w 0x5a322c70b0c8a 0x1c8c4ac47919cf2 0x12d449847239c56 0x29940278cc68f2f)) (q (w 0x22442288c048f3b 0x15744bf4451916e 0x1d3c54047bb8ab6 0x19ac26786e68e9f) (w 0x193a3e2c7890a62 0x267a046c08d0746 0x23a137c19304de 0x219a1d1c2270392))) (q (q (w 0x5a327c1471d5a 0xc7c366448f891e 0x24f46fd86cd8512 0xfaa3e9c6851182) (w 0x245a3ebcecd05aa 0x34cc73f47dd90ca 0x27c11647e1922e 0x24b23f3cafd0002)) (q (w 0x31742b947ff8fc2 0x1a7e288869e900b 0x82057c0af0269 0x8f4139482186d6) (w 0x10e621c801684e7 0x301416a8d8d0e9d 0x24d442f88a304c2 0x1a6c6c0870b1296)))) (q (q (q (w 0xd5c0fd469b8f8e 0x3bbc5f0847309a6 0x100c20c8435131e 0x133c26986d283f7) (w 0x1ed4287889916de 0x174c2da44cf9b02 0x161c35d46d3838a 0x7140fb85b48e9f)) (q (w 0x7de2e58970838b 0x222416482710369 0x1d442888404906f 0x64441b44059386) (w 0x289c44b40df81be 0x5a41bc89b114a 0x355c2b14025804a 0x157c2ae867e8ac7))) (q (q (w 0xae41278dca8cff 0x2db45f485db0466 0x93a2edce8f1c9e 0x2c1c5b68dcb01ca) (w 0x93e2cb8bbd0e56 0x22d2395c23b067d 0x2e94458484f9132 0x1cae168872a90b3)) (q (w 0x3abc64a85830dc5 0x5ba371c31f136a 0x180a0b7c1d71b66 0x138410f41d7806a) (w 0x256c25c486588ce 0x102e774840b0466 0x325411282cd0161 0x1e5c2c0486b992e))))) (q (q (q (q (w 0x8662c1821890e3 0x248a270c4e11521 0x7dc519487585d6 0x39418f82cd0c56) (w 0x7de0e68dcb1782 0x29a243bc93903d9 0x7e66c0878b03f2 0x2e9c4d38445184d)) (q (w 0x53451d886290fb 0xa3c3a748838292 0x15047558c6c8e9f 0x12ec22d83889113) (w 0x13741e943898972 0xf4e5a485690966 0xf4a22dc63917a9 0x3a3c27443d3911a))) (q (q (w 0xfa61f4871889d3 0x22944538d371475 0x33146614719941e 0x109c349488b882e) (w 0x97419086ae884f 0x22d474b88b08643 0x15246f44693917a 0x38ac2484549817a)) (q (w 0x12464e18a0116c2 0x213c20c8b8116b5 0x18b42674893916a 0x22862268b66899f) (w 0x22b665c8b891a09 0x394c2638b890fe1 0x270c5008ae716de 0x22d245dcd810f16)))) (q (q (q (w 0x2e2446047798ef2 0x1ec2461c8b50fb6 0x1ec63ed88c1085e 0x1092463c0b713a5) (w 0x1eec5fe48cb827e 0x13042108b1106ee 0x216442748cf898a 0x2f405d81e891a7)) (q (w 0x1a4c20f8b6f16ce 0x270c3a288b1109e 0x1f1c3cd844d072a 0x173c26388888d27) (w 0x3e427b45cf8e46 0x196c2c189b489ef 0x32742fb80928cb7 0x186c39b865b0c56))) (q (q (w 0x11e41ab887d0732 0xc3c42c8b11097e 0x1ccc45c88c11dda 0x1f1c3cd89c31402) (w 0x24e24c8b8b0efa 0x6941e2801b07d9 0x257c58884c5054a 0x2304187885906ee)) (q (w 0x280439988b9117a 0x1f1c3b684fb1386 0x240c7698e2a8037 0x31b40838830834b) (w 0x273c5f08b1110b2 0x1a844e18a010ea2 0xa966c087b50d0a 0x226a187ce050615))))))) (q (q (q (q (q (q (w 0x2dbc0c043999132 0x12fc259896c8303 0xfb628e86ca878b 0x1f6c40f842f19a9) (w 0x31dc5c645f79182 0x36043da851d0646 0x207c7028b8c8647 0x22c47028d608c37)) (q (w 0x3584412465b8fb6 0x3352365c7d11c9a 0x1f6c40f88b10846 0x1b2c28e8d7e8e47) (w 0xf161e28aa88d97 0x18b41be83a50ca1 0x133412643a584c2 0x107620e87f0849b))) (q (q (w 0x133646287c11249 0x662328c4450a0d 0x78400b4199841e 0x6460c8801683c3) (w 0x5a0cac195002d 0x91c00b41898312 0x88e1118016848f 0x5a0eec1dd002d)) (q (w 0x75400b41938326 0x66e107819a83ab 0x5a1cbc397002d 0x2d1400b41ff83fe) (w 0x21f61078c6e8e6f 0x17c246bca5b002d 0x203400b45f1841e 0x23765898016901b)))) (q (q (q (w 0x2ada14bc20f052d 0x1cb400b48e1841e 0x1e3e3c780168e5b 0x5a472c9b9002d) (w 0x19c00b48ed984a 0x23e61078cb080cf 0x5a486ca7b002d 0xf8400b491b94ca)) (q (w 0x248e4fb801687c3 0x2eba494cd1f002d 0x83c4844937841e 0x61e0c380169213) (w 0x5a098c131002d 0x83c5a149399482 0x9a613480169277 0x5a49fccf3002d))) (q (q (w 0x6cc00b4947942a 0x11be23780168367 0x38624a9cd35002d 0x83c06b495b841e) (w 0x257e4f7801681af 0x5a4b0ca29002d 0x2a4c00b42a18542 0x259e675801692cb)) (q (w 0x5a241c483002d 0x30cc00b496d9a32 0x25e61078eda92e3 0x5a0cfc20f033d) (w 0x35ec00b44898912 0x6b60d6801692f7 0x5a2efc5df002d 0xcac00b407f80fe))))) (q (q (q (q (w 0x86e10d80168657 0x5a1c6c38d002d 0x1c6c00b405b80b6 0x114e22980168e37) (w 0x5a4beccf7002d 0x16c400b435f86be 0x39607280168b63 0x5a4bfcd65002d)) (q (w 0x288c00b42418482 0x91612280169337 0x5a4cfca11002d 0xb6c00b46df8dbe) (w 0x3fe07f801685b7 0x5a4d1cae3002d 0x162c00b46218c42 0x83e107850c8b17))) (q (q (w 0x5a1fdc3fb002d 0x85c00b42b98572 0x143638b8016842f 0x5a1b1c363002d) (w 0x58c00b41b5836a 0x2fe05f801682c7 0x5a141c283002d 0x5bc00b47178e8e)) (q (w 0x1d1e43a801682df 0x5a3cec79d002d 0x222c00b426f84de 0x1c3e387801690eb) (w 0x5a066c0cd002d 0x7dc00b41418282 0x5e06f801683ef 0x37e004800f02a1)))) (q (q (q (w 0x153a0a8c5a102cd 0x10a2a7c5451bd2 0x168625f84c90966 0x56a445c2251b69) (w 0x25cc2a0415b820a 0xb409d813d1c5e 0x1d5c19f82251bb2 0x33b470249a58e16)) (q (w 0x22dc6c084ed0ee6 0x30c446288c1117a 0x4f430249a7854e 0x6be09f81ae935f) (w 0x24bc6c089a50c09 0x26c60df8700934b 0x26d616a8d89134d 0xc7c4ac82a7035d))) (q (q (w 0x360418f870b1dd6 0x18020d7c9b5118a 0x62420b85a90b86 0x4e4334849f005a) (w 0x37640b882b5016e 0x89437b87b717c6 0x6bc60286851b0e 0x1eda0c4cb4905aa)) (q (w 0x1f6c6c385a9827a 0xb540c48d891b4e 0x6a411c8c388313 0x361c3ab87b70f8a) (w 0x22e44588c051b02 0xb546c482d5107e 0x362445b41898312 0x31320c4c2d50312)))))) (q (q (q (q (q (w 0x7b432641a9964a 0x62446289450b5a 0x180609d88348b87 0x9840de4669971a) (w 0x1b043ba85950a9a 0xb3c6cd82270d92 0x21bc6c3828905a2 0x1a14370831f128a)) (q (w 0x170c6a187c70eda 0x17a40c488c5129e 0x6262d682a7035e 0x198c32f8c651571) (w 0x52405e86b4835f 0x5ec4dd82b71a9e 0xec22341bd85fa 0xee41f88bd1376))) (q (q (w 0xbf62af85590c25 0x18ea0d7c4e5035d 0x5c46ec444782f6 0x1cac167803a8a9b) (w 0x23040b582311b26 0x1b846c0870b1172 0x160c332403b8d0a 0xdb42228571025e)) (q (w 0xadc05b84bb0972 0x1f1c3b686850dee 0x11ce23984d8825f 0x2da458a8bbf103d) (w 0x17da2accd810e16 0xb4c3fe813b027e 0x156645b88c10ab2 0x7b22cac13b0f6d)))) (q (q (q (w 0x1f1c3cd82fd0b5a 0x17de2ac85c384c2 0x25e231dc4e5025d 0x318418f856b0186) (w 0x17dc2d6803b0ccb 0x1e6c17e81ec8077 0x1e20f6c2610f8e 0x1ac14646c181f2)) (q (w 0xee01d864c851b 0x261c0b086db1845 0x11bc1b683b9016e 0x1ab420a84130272) (w 0x224c287841901f2 0x91433688b5109e 0x1b6e45789c30ea2 0x117c2b885831029))) (q (q (w 0x12ec25c884106da 0x1a1437b8ab50a16 0x159a22fc7c70eda 0x10c2268e7d0982) (w 0xe8425f8bc308be 0x213c2878b6f0832 0x1b6c336817b116a 0xa9c45c88b7117a)) (q (w 0x62401d84030b5a 0x245c191810888bf 0x143c1728b6e8213 0xb966c087b50e16) (w 0xb944958969025d 0x1a1c05e80430212 0x1a3c15b86b30112 0x363c01f81490422))))) (q (q (q (q (w 0x89c11582cd059e 0xa2464a831f0d6e 0x98417e81ed0cda 0x1c2c2d682a708be) (w 0x1a1435086f71b02 0x19340c487c70f36 0xa2c16881bc825f 0x1b845348b151376)) (q (w 0x1a9a0dec6850dee 0x10c3fe8e330172 0x198a22fc8b7054e 0x54619c845b02a2) (w 0x142e45b88a11169 0x159e09d813f0e45 0x1f6c1248ccd0941 0x22c442784190846))) (q (q (w 0x4bc01d866d116e 0x1a9e32685ad03da 0x1edc2348e4708e5 0x1f6c270813d174e) (w 0x108c20f8043097e 0x213c3c4869316de 0xa9c45c88b1116a 0x11a66c087570c8e)) (q (w 0x22435c82e50211 0x8446c78ca7056e 0xb341678149038e 0x325435b831f0512) (w 0x1c2c234826105fa 0x1e6c34286f71b02 0x2f402140898f8e 0x363c65381af020a)))) (q (q (q (w 0xadc40482cd059e 0x15ac64a831f0512 0x249c48b825b04c2 0x19b404488b710aa) (w 0x1bdc6c0870b054e 0x4bc3e3879b0d0a 0x1934353803b0312 0x226263818a8077)) (q (w 0x7a082c2530939 0xc6c18c81a1028e 0x1bdc6c38b1506fa 0x1f1c3cd82fd0d0a) (w 0xcdc180401f84c2 0x88c6ec81bf044a 0x1cdc07b8be2825f 0x22d2026c04d03c2))) (q (q (w 0x143c20c84231616 0x4ec702843d1302 0x231445b813d0fb6 0x207a07bc2a71862) (w 0x18b407b87b70502 0xa9c45b88c51862 0xd0207bc5ad03da 0x62638a821b044a)) (q (w 0x3dc4628d8d1181 0x26bc58d84aa8343 0x3dc6c682d5054e 0x6bc6308958835f) (w 0x278a0d0c1a101ee 0x1c5437b86a10d3a 0x114446241af863e 0x17a401d8569054e)))))))) (q (q (q (q (q (q (q (w 0x36043858ed0838f 0x21b2108c1c703db 0x5f43f8813d0cda 0x1c2c35082110e92) (w 0xa9c0e38d810d0a 0x105207bc1a101ee 0xfc2a441a18876 0x1c2c05d879f1326)) (q (w 0x98464a8a99035e 0x1b0c29f41c7863e 0x2f40bc82b68423 0x3de07b864c82f3) (w 0x86e09c813f04a5 0x1d5c3da82110679 0x7040ad42118e16 0x264c0bc83010606))) (q (q (w 0x36dc43c415b942e 0x322c5da41798486 0x8c40fc41c18b3e 0x20fc46088b110b2) (w 0xa0663088fe8487 0x198c32f859d0765 0xce40bc86ef05de 0x10c2268b090ffa)) (q (w 0x22bc45b88b50962 0x19b401d80f7054e 0x1cdc2bc85c882f3 0xc0e0f083db15c2) (w 0x270c2e1874502f1 0x170c46988b682f3 0x5e60bc866d066f 0x1c543fe85950679)))) (q (q (q (w 0x9cc11e876105a6 0x22d43ed850f1186 0x2f72139c8c1116e 0x8f472d83a70182) (w 0xd063f18ca9063e 0x1c1440a87451de1 0x6fc6ec83011676 0xdb413485c904aa)) (q (w 0x17142bc822284ab 0x47c1a0831f04aa 0x121c021830305b6 0x9cc130841707a6) (w 0xd9433680f7054e 0xf3c4ef863506b6 0x2920bcc03b02f2 0xb4c097833b02e2))) (q (q (w 0x4be07c8bde814b 0x5e63368179066d 0x22643db842f1871 0x95646088b51b26) (w 0x1e6c17e87031241 0x16b417282610f8e 0xb440ad821084d3 0x13040e384c5059e)) (q (w 0x143c18f826106aa 0x634134825482b7 0x19b40bc81c781ee 0x372c43c877682f3) (w 0x122c336845f0672 0x3dc0bc8e8f09d2 0x9562e182118076 0x2db424a807b0269))))) (q (q (q (q (w 0x59c0728bc10572 0x138474788650466 0x12fc27284a480f7 0xd947748815044a) (w 0x1edc18b859700f6 0x2db203dc50f0daa 0x2dbc20c84bf01ca 0x267a072c8b5109e)) (q (w 0x1ec506893f0b8a 0x22dc28786d50f6e 0x4fc25f82b880f7 0x22d403d845f16de) (w 0x5e433682a7116e 0x1ee12a803b01ee 0x1d82134c50f1955 0x13942a08e5b0312))) (q (q (w 0x176c15c8419097e 0x2fac6864189827a 0x9a450981890086 0x62618f82a71956) (w 0x9ce09f84e50571 0x98413980a51011 0x30fc3cf40a5863e 0xbd42dd854f1466)) (q (w 0x62448b80a50086 0x19b401d82a700f6 0x1ee12a80f702f2 0x372c43c82ef07ed) (w 0x56a052ce8f0672 0x201c404880b0fea 0x84402180a517d6 0xa9c20184e90916)))) (q (q (q (w 0x3a3c33685690b5a 0x1ec01d80f702f2 0x372c3bb87fc814b 0x106425f83f108c6) (w 0x2f845b08325064e 0x22d4458850f0daa 0x56e41f88b9116e 0x6266c0870b10d5)) (q (w 0x3dc01d80a502b6 0x1ee03d81790cda 0x2962fb866d038d 0x1d8416687150861) (w 0x143c19c853f1b96 0x19b445b88b508be 0x3a3c274848b0bba 0x7f41038e4f0832))) (q (q (w 0xec07b80a51ca2 0x2bc509415b80f6 0x2be6558269100e 0x1f0c0578de9122d) (w 0x325c1d3870b01f2 0x15140ad831f17d6 0x894103804308ce 0x13a41d883d70bf2)) (q (w 0x393c2ee8e510416 0xa9c0528e8f0cda 0x2be03d803b01ee 0x1cbc335839d0079) (w 0x190c7498c12807b 0x3944112824b0882 0x3dc05780a51c9e 0x193403d81690076)))))) (q (q (q (q (q (w 0x1ee2c384848077 0x22c400d80930085 0x22dc01d88bf054e 0x2dac0df83b910ea) (w 0x22fc4d388c101e6 0x1df415388bd1dda 0x253a00dc03b1716 0x44411040938d36)) (q (w 0x2dc23640a581f2 0xec02581390306 0xee42848650815f 0xe941f540f38c2e) (w 0xa9c48987d70126 0x1a1437b8d810f52 0x98401d87c70f36 0x6ec319807a8127))) (q (q (w 0x151c30986d30b9a 0xbf45c5877d0f16 0x1cac3e3879b04c2 0xd4203dcd810e16) (w 0x19141678caf046e 0x1ec00f86f111f6 0x21dc6c0878b1106 0x1a4343407b8c8e)) (q (w 0xb443478091047e 0x185c0e58d8f059e 0x151c18f8c95038a 0x219c4a5828911fe) (w 0x3604385809300f6 0x1e6c17e8b8b0efa 0x1bdc05788770f8e 0xec13080a50d0a)))) (q (q (q (w 0x3cc733407b8036 0x1ec62a8a791de6 0x1df43e3879b014a 0x6c130803b1716) (w 0x4d410e80b480f7 0x11c6ec8a8f02ee 0x5c406a8e87009e 0xac15b87a502c6)) (q (w 0x4e409d813d016e 0xc0407c83170f6e 0x25ec0df8785060e 0x1a1435086f7054e) (w 0x1ec00d82610076 0x38941b981ba8123 0x1ec43b8d810f16 0x2262049c01b0076))) (q (q (w 0x23fc49082a50dea 0x1ec04888770126 0x21dc4e6801b0076 0x1df400d807b0122) (w 0x363a00dc03b1716 0x36043858a8105fe 0x98401d86850d42 0x372419a837c80f7)) (q (w 0x24613086af02f6 0x102420c84111161 0x2dac761836d0772 0x3bb445f88c115b6) (w 0x1db46c0878b117a 0xec5c5877d0f8e 0x31844a840938036 0x24c00d803b014b))))) (q (q (q (q (w 0x3ce0e486b6815f 0x24c05780f784c2 0xc74300401b8036 0x7c16a807b1576) (w 0x4fc3f2401f8ad2 0x4ec08240939012 0xa244d886b6815f 0x56e2ac810584c2)) (q (w 0x78a0a4c1490c9d 0xb3c0b1c5cd064e 0x8c44df8d931b1a 0x15a441f88bf1182) (w 0x36043c5870b0036 0x2c6a00dc03b02b6 0x1c0c4a84179827a 0x1f1c3cd826105fa))) (q (q (w 0x56c00d826101e6 0x11ec31b401b8076 0xe2c26e816c81e7 0x135c4f9415b8966) (w 0x4ec09e87e50f9e 0x376405b8b1c82db 0x1bdc112873b093a 0x1a146028605134a)) (q (w 0x47c1538ecd12b2 0x8f40b687b6838b 0x1f5c1f58b151b0e 0x5b601d82a7038a) (w 0x1c2c27e87d71d49 0xec153816d1b02 0x139c2308bda82db 0x7161c286390a42)))) (q (q (q (w 0x25240bf83750ae1 0x73c36789970bd6 0x8dc325829f0a2a 0x1a1435088830376) (w 0x19fc14487c70eda 0xb4416787b5063e 0x5fe6c0870b192a 0x1d9c4a482a91b2d)) (q (w 0x14ec14f803f0bd6 0x1a84441817f0c96 0xa243e3876d0d0a 0xb3c3da831f0cfe) (w 0x5fe6c0870b192a 0xe84214847b1bd9 0x2e3466a8681046a 0x4fc4188e0d0fda))) (q (q (w 0xa2418f87b50276 0x1c2c64a82d1059e 0x5fc2b588131b02 0x6c2ac816d0c8e) (w 0xf46ee417f8076 0x20443f5898f038a 0x17b44718def105e 0x147428a850f0a32)) (q (w 0x37d4325853b053e 0xa2432388830376 0x1ed433f89c30e66 0x307201ec31f1b02) (w 0x20c4706804b020e 0x2f8c09d894704f6 0x1a846c087b5023e 0x8944e187510d0a))))))) (q (q (q (q (q (q (w 0xf440989510512 0x5fc18f8d87059e 0x15642b5801b02da 0x226449041078076) (w 0x41c09f842507e6 0x361c167803d1026 0x5b401d801b0ad6 0x1c242ac831f02fe)) (q (w 0x191c01d85590036 0x19942ac401b82da 0x268c09c401b8036 0x32fc4bf82da807b) (w 0x97c29141078096 0xb3c53486af1902 0x70c11389ba82db 0x263c1bf8b1482ff))) (q (q (w 0x1a1c19a803e8387 0x10c05e8d4f037a 0x218c4088d9b0c76 0xa9c0bd8091056e) (w 0x1a1435086f70dc2 0x1f1c3cd826105fa 0x16a01fc2d3059a 0x1b5a02dc419044a)) (q (w 0x1dac45b8e050276 0x1ea048c2a7118a 0x180a03dc091063e 0x14142e5867b075e) (w 0x2c541128be3037e 0x36043ab870b0676 0x29a402d8cd48123 0x4ec3db8723103e)))) (q (q (q (w 0x24416987fd027e 0xa9c45f88b7117a 0x16e082801b0076 0xcec58a83250ec9) (w 0x1f1c3b68d810e16 0xb3c16889b68123 0x22f40bd817f0122 0x20fc45c88bf1dda)) (q (w 0x1a14370801b0bd2 0x24601d87c70eda 0x3dc4a4803f035d 0x1ec323805b0122) (w 0x1f6a01fc03b0d0a 0x16e5cc8a810b52 0x381469d86791315 0x30c454087b70276))) (q (q (w 0x360438582a7118a 0x75c5f14091916e 0x1bbc01987fc81ef 0x3dc112801d0666) (w 0x2dbc20c84bf0d5a 0x2441f988b51132 0x6c01f8033916e 0x16e02d88c481ef)) (q (w 0xad4192822b04d5 0x1c2c19d8b150562 0x41634286f71b02 0x22d20d7c98d1d4d) (w 0x197c31583f30a5a 0x6bc45886e7097e 0x89411787db08e2 0xb4434b875714d2))))) (q (q (q (q (w 0x1ff40a8845b059e 0x41416688af05a6 0x22fc34286e102fe 0x20fc45c88bd02f6) (w 0x22dc02d801b007e 0xec6c0870b01ee 0xdb46528726835f 0x6f61eb84750826)) (q (w 0x6f4458806b1871 0x16c22d81af0f6e 0x1db46c0870b0036 0x1ff416688af0f8e) (w 0x22e40bd810505a6 0x1b8407b817f007e 0xec45f88bd0d0a 0x2634301405b907e))) (q (q (w 0x249207bc1510866 0x1e84079852d07e6 0x19a43f882350d8a 0x3bac16782d1027e) (w 0xa2464a886f1266 0x3ce18f867f1da2 0x36043da870b007e 0x35344a9410580b6)) (q (w 0x2f8c0df86eb01f2 0x89400d810515be 0xc7c01d82a70512 0xb94403415180b6) (w 0xfcc2b581511012 0x54602d803f020a 0x20420bfc03f07e5 0x20220d7c8e301ee)))) (q (q (q (w 0x2d2408480f705ca 0x97c64086b30072 0x6bc6d286af0296 0x15ac3da831f0cfe) (w 0xb3c1668289044a 0xe66c0870b192a 0x3de49682e5123d 0x5b447a82e511e5)) (q (w 0xe407b86af0296 0xc7c33f8c9502fe 0x1c2c01f801b020a 0x16c01d8d810f6a) (w 0x1c2c079403982a2 0x24400f8d810f6a 0xee45ce401f8072 0x1b2421d854b0826))) (q (q (w 0x36ec0b68c810eba 0xc7c1448c9500c6 0x1ec0f6894510de 0xe42b480910392) (w 0x1c2c07786850d42 0xa9c01d801b1b02 0x10345de401f803e 0x2db477483890a0e)) (q (w 0x2dc4a0821f0226 0xad425f87b7044a 0x29640e18d87162a 0x1bdc2cb857b0bd2) (w 0x15542e881710d0a 0x7c01c801b0076 0x10b4376403f89de 0x263c5b08a690fb6)))))) (q (q (q (q (q (w 0x2c425f82250492 0xfc16682d11b96 0x20fc45c88b701ca 0xec2aa85d1032a) (w 0x62401c801f0036 0xfe00f80390036 0x19f42628c7b0dd9 0x18ac02187db0b96)) (q (w 0x2f041d486c71466 0x361c58a84bf044a 0xe400d82a70386 0x36043da870b003e) (w 0x16e45c883f0076 0xce01f80330035 0x18bc77440639b12 0x304c2cc863902ce))) (q (q (w 0x18c03dc2cd1b96 0x7c52c803b0066 0xfc01c801b0bd2 0xb3430c8c128067) (w 0x24ec2aa88b700b6 0xa9c01c801b0066 0x362201fc03b003e 0x17a452c803f00f6)) (q (w 0x6c019893b0aaa 0xec00f82a70072 0x299c27388468037 0x17a452c841907ae) (w 0x5540a785d0803f 0x226c28781ba8067 0x6c44888a7113a 0x1e3c10e83628073)))) (q (q (q (w 0x42c16d81910ff2 0x242a01dc139027a 0xec3db8b2500a6 0x4c401c89710272) (w 0x7ec20a403f8cda 0x15b43ec802306da 0x283c3b980b30b0a 0x227445588a3114a)) (q (w 0x360400d889f114e 0x2e2c3be87c70eda 0x10e202dc03f1692 0x18e0c1841707b2) (w 0x2cc2b6817106da 0x24cc53c892d12d6 0x94029892f1256 0xfc3e3876d00b6))) (q (q (w 0x88a02dc64d007f 0x140c887f9035a 0x127401d407b8006 0x2461f980388077) (w 0x3741708a531341 0x2c609d803b1012 0x1ed405883f300a1 0x24bc499896b1b02)) (q (w 0x16c048802500a6 0x26ac44d403f807e 0x734259866d0086 0x14600d889d1156) (w 0x14402dc97107fd 0x41c44d4051807e 0x28ac3c1818b03ea 0x229c44e88ab0086))))) (q (q (q (q (w 0x15540c786ab113e 0x15a4201801b00a2 0xfcc0954051807e 0x14444e88ab0efe) (w 0x22da048c01b007e 0x264c50083010a82 0xc5c19e870b0e26 0x2d44b6813504ae)) (q (w 0x5dc10e8a8f036a 0x2aa420c80810286 0x6fc023896f044a 0x1e746ec80dd0192) (w 0xffc48d81831346 0x193404881930c42 0xe201fc03f00a2 0x5bc0a140398cda))) (q (q (w 0x4c403382ed05ce 0xfc01c89710076 0x6ec0d1874e80a3 0x1db419785cd0512) (w 0x283c6c087c70f16 0x229c44e88a3114a 0x6c448883b113e 0x2cdc406409180a2)) (q (w 0x2c65a4804b11da 0x24400380b38ce6 0x109a028c03f00a2 0x143c44c8b6f0b0e) (w 0x22f445b88b50b9a 0x1e2c45c88bf1182 0x120a048cd810f6a 0x187c33040e59336)))) (q (q (q (w 0x139416484b91542 0x34662582ed01a2 0x1a0c11b808f0f7d 0xc7c2e6850f0f72) (w 0x226c4bd8d53037e 0x229c44e83f30c9a 0x14400d8891113e 0x259c068814281df)) (q (w 0x277416d803b02e6 0xee003834701ba 0x50c31c85250c79 0x1d406482bf0142) (w 0x4e410282410446 0x394027804907a2 0x1a245e3800b188a 0x19343d3887f0076))) (q (q (w 0x14407780070162 0xb9c137403b807e 0x246c6ec81e10902 0x1260c98a730e8e) (w 0x20742d0813b0ff5 0x286172889a80a3 0x1440c540d18cda 0x20ec2b48403050a)) (q (w 0x14541784051913e 0x6ec14486e31412 0x14444d81070ff6 0x15544528d810e16) (w 0x229c44e81cd01a2 0x6c448883b113e 0xec01f815b02b2 0x25bc040858a80a3))))))))) (q (q (q (q (q (q (q (q (w 0x1246ec818303aa 0x14400381931236 0x672028c03f0076 0x6c45387d9085e) (w 0x2f8c0df808e81a3 0x1ee43df8225046e 0xc7c2e6850f163e 0x193445283f31136)) (q (w 0x224444f88a7113a 0x4d2077c0510036 0x5dc0a180b5040a 0x11c0408a8f043a) (w 0x37640c1879d12de 0x143431089a30446 0x14407781930c9a 0x25b201dc03f0076))) (q (q (w 0x13dc09c403f8c46 0x10c3da847d0e9a 0x22ac4d587071842 0x6c448831f039a) (w 0x25941af40478a1e 0xec2878047154e 0x6c448831f039a 0x193444d81db113a)) (q (w 0x11e01d801b0cda 0xfbc0fa813b1039 0x6c4558891065e 0x862028c01b113a) (w 0xb340c1866302e2 0x144339832f0096 0x11c45188a5039a 0x8941fd40518036)))) (q (q (q (w 0x6c44888dd0512 0x20405088908103 0xfcc4bd8785006a 0xec023801b00a2) (w 0x12b2028c01b113a 0x4e41b680b70cea 0x2bc07387fb14ba 0x11345c1881d0276)) (q (w 0x7d430740819136 0x22745158081020e 0x22ac0e684b302b2 0xec44881f712fe) (w 0x11c2aa80510036 0x22743bf8b6e808f 0x2274134801b1156 0x14402383f31136))) (q (q (w 0x11e01d801b1122 0x13841198c7f02cd 0x198c246816680a3 0x16fc1f084370cba) (w 0xb9c02886890b8e 0x2f440038b4908de 0x17c1248ec48103 0xb2c0d88b410286)) (q (w 0xb6c04e8a7f0216 0xe0c0b3813900ce 0xa8c5a48971079a 0x17e4b88139009a) (w 0x20d2050c52b116d 0x25144378925010e 0x21e01085b10a7e 0x24cc48b811b1055))))) (q (q (q (q (w 0x20d420c85e6815f 0x2bc0108087124a 0x42c1dc87b71426 0x3e401d82db0d12) (w 0x5644b88139009a 0x1ec023866d0142 0x1ee02389711692 0x27c1b2876901d9)) (q (w 0x5d402f80670706 0x6c03d82a3079a 0x4e4026866d0076 0x2ca026c04712e2) (w 0x136023804d004a 0x1d1c05880810ce5 0x11c01d804d000e 0x3400e80e4809b))) (q (q (w 0x203200ec03b1272 0x17e5a48bc701c6 0x240424e89670285 0x59a033c0dd13ba) (w 0xf4444280750c4e 0x19c62286890272 0x1e9c058805f003a 0x2d2401d864d004a)) (q (w 0x11a00ec047009a 0xe5a012c01d00b6 0x1ce40c18dd90bfa 0x942aa892314da) (w 0x11c00e81930076 0xcfc739870a804b 0x324112836d1552 0xf46ec8063016e)))) (q (q (q (w 0x19341f9870f02b2 0x941c682cd0326 0xf6023803b003a 0xe3401e82170369) (w 0x11c00e8193004a 0x3184453401d8076 0x9600e801b1122 0x36409c813d1649)) (q (w 0x56409e88ba8077 0x36409c81271042 0x63402980050006 0xf6012801d0cda) (w 0x1fc409d8aa91395 0x14c41a82a3027a 0x25644928933050a 0x52401e88c5128a))) (q (q (w 0x1b844e18a010cda 0xf6012801d0d0a 0x2774305809d0be1 0x12bc420404781ba) (w 0x34c13c860a809b 0xf601e864c80b7 0x7244cc84190995 0x24b411887591762)) (q (w 0x24bc499892b14f2 0x1f1c3b6803d116e 0x29445f405f803a 0x94029805e80c7) (w 0x22dc603882a80cf 0x106421a898f1636 0x44425f8501165e 0x313c02c8975129a)))))) (q (q (q (q (q (w 0x4e4004801d0546 0x4fc3d8405981b2 0x3ab203dc16b1d8e 0xc12040cea50252) (w 0x17c03d81c9063e 0x1a8401e806300b2 0x4e407c801d0d0a 0x166033802501b2)) (q (w 0x182c07c82571cd1 0x19e06e89dd00bf 0x19da02fc05f0271 0x19c497892b1552) (w 0x14c45b805f0192 0x9400e803d00c6 0x1ee01280531266 0x3a943b98ced1d8d))) (q (q (w 0x360446088c5116e 0x95c04087d2810f 0x1b8404381c91cd2 0x364031801b0d0a) (w 0x1ec06c813901f2 0x9401e801d00b2 0x1f640fa8da6807b 0x16600d813d0276)) (q (w 0x4046af80a90a79 0xc7460388610a22 0x1c2c4e18a010d7a 0x4fc3fd40639b02) (w 0xc743a18dbb00f7 0x22ac4488059103a 0x746c0870b0036 0x231401088b680b3)))) (q (q (q (w 0x18c41a408180b2 0x21bc49283d5010f 0x27e0108001128a 0x2e3c16f82271aa1) (w 0x325464b83790796 0x24cc2d685e9063e 0x7432680a990aa 0x27c6c087b50e16)) (q (w 0x164040803d0cda 0x2ce527868c8163 0x8404f84ef0096 0xc7c2e9808e816b) (w 0x1a241dc85b71332 0x24ac49381c900ce 0x2e2c3be8685125a 0x20405a808f8036))) (q (q (w 0x20600e80590162 0x56445b85630ef1 0x2804462808106d6 0x1802058c0591386) (w 0x1fc440b822f180e 0x106421d8eef0aee 0xcc205ac9c31402 0x3e420a802d063e)) (q (w 0x20406c81390162 0x1a143508d810e16 0x2d416040e380b2 0xdac0ac801d01c6) (w 0xf404080590162 0x3bbc20c89c88163 0x231445b882102b2 0x2c4040803d093e))))) (q (q (q (q (w 0x127c3ea40e380b2 0x2c40ac80b50826 0xf41b580e3003a 0x24b201ec08100b2) (w 0x3e4071803d0e7e 0x7405880d90272 0x18a201ec08100b2 0x364c75286e10632)) (q (w 0x2c12040c2310d0a 0x22ac01e877f0cda 0x2c600d889d0036 0x20a205ac3430079) (w 0x17044d587530276 0x2d40508159063e 0x2c401e877f0cda 0x4ec02e880881c7))) (q (q (w 0x38c057831f0c5a 0x19b405a80a102b2 0x1d4427840af8162 0x4ec056886d01c7) (w 0xc7c1aa83c50192 0x21bc4998b97089a 0x56405080af124a 0x15a4201866d016a)) (q (w 0x193401e80b10b5a 0x10641a789828143 0xf4440877f131e 0x12c059804b00b2) (w 0x16401e888109de 0x2b40508672815b 0x26cc56c8a06815b 0x8946a240af8096)))) (q (q (q (w 0x369c58a89a10fca 0x4ec1e2880905c2 0x2bc48b8d7d1056 0x24b40e48081125e) (w 0x22dc499892710aa 0x15a400e801b015a 0x16401e88810142 0x202057c3f3015b)) (q (w 0x2154496892f0392 0x3982040c01b124e 0x2c674a8415016e 0x4f41668da71b79) (w 0x5640588977109a 0x10641a783bf14aa 0x12444c787451426 0xf400e877f1386))) (q (q (w 0xf605780ad00b2 0x22dc49387351259 0x1b3434240598036 0x23144a28df9015f) (w 0x7400d8059007a 0x2d7a01ec0ad0142 0x166316861d1352 0x24601e86470121)) (q (w 0x52050c28b02c5 0x172c753401582fa 0x541448505044a 0x7246c0870b0e4a) (w 0x117415d84b8802b 0x8cc31c865f094e 0x10cc6e740ad83d6 0x24641d140b38b2e))))))) (q (q (q (q (q (q (w 0x1edc09e88c2816b 0x389461c40e58cda 0x1e2c07288bf0f6e 0x270c6c08a691402) (w 0x7446088b70462 0x1cec0238c6881cb 0x740728c61023e 0x3b601e8039000e)) (q (w 0x3be00e801b0e31 0x318449087af16dd 0x34c06484af0096 0x634052806700be) (w 0x3b40778007003a 0x193402fc03d01ca 0x244025884080cf 0x9402f803d000e))) (q (q (w 0x6c3e98c6100ce 0x213402f8067003a 0x6c3e98ea5059a 0x17c0338025003a) (w 0x12c20c884e80bf 0x1cea033c8411786 0x1eba048ce3703e6 0x1afc1aa8b1b027e)) (q (w 0x318443389210a1e 0x12c594841902b2 0x19c04883db1786 0x2d242d685690806) (w 0xe400e818d000e 0x1c202fc05f007a 0x47c033cea5059a 0x193401c801d00be)))) (q (q (q (w 0x17e04088b68073 0x1edc09e8c611185 0x1c026804b1b26 0x63401e89c31402) (w 0x20c2040c025003a 0x37ec6be828902f2 0x12c04088c11242 0xf40128007009a)) (q (w 0x7201cc01d0072 0xe408f802500ce 0x4f41f6881c804b 0x8bc3ec8ea70b96) (w 0x360414487b5044a 0x7400d8891113a 0x13041e44039804a 0x13a4023404d898a))) (q (q (w 0xf43268007003a 0x2264020804c808f 0x142c2878e7d16de 0x16b420188b9116a) (w 0x193402381590cda 0x2b62020c0250072 0x36bc484404d813a 0x8bc16687e316ba)) (q (w 0xb941448d8710a6 0x11c634831f000e 0x9401c866d0c9a 0x106020801d007a) (w 0x20fc45a8e330edd 0xdb4463408182b2 0x43420b84190272 0x29642983db1786))))) (q (q (q (q (w 0x37fc0be839f1c9d 0x4f461787e30692 0x201c26480a501a6 0x20465582691426) (w 0x1042b4859708d6 0x16b4003801d0806 0x193402381590cda 0x10601e80250072)) (q (w 0x11e3f2813d1055 0x1a843a8822f0f82 0x1a144e182890f6a 0x10445b89171b02) (w 0x10600e866d0c9a 0x1c3b180151081 0xf4339801d0096 0x315c01280390082))) (q (q (w 0x5602080390ce6 0x547478c730ba1 0x1c2aa86730096 0x10401e80250072) (w 0x2b42198e94802b 0x3741a386e502ea 0x307a040c0070932 0x1c45a884103e2)) (q (w 0x54040888507e6 0xf401280390082 0x2d414440818036 0x20407b82e5063e) (w 0x10400e801b0d0a 0x16c01e801507e6 0xf401c8007003a 0xf9c609405b802a)))) (q (q (q (w 0x1c5417b82cd1b96 0x1f6c719853d0ec2 0x1b543db813d0276 0xfcc00e88b50a1e) (w 0x16c2748015110a 0xca040c03d004a 0x1c5463540339d1e 0x18e43b0831f1826)) (q (w 0x2046e783d7003e 0x165c00a83f30082 0x16c27481591d1e 0x23a00ac03d004a) (w 0x22dc01e8039000e 0x7e020801d002a 0xe6112899116d9 0x15542e88171026d))) (q (q (w 0xb3431c8c1280b7 0xc7c059815703d6 0x7c2b4803900b6 0x235442a892d0392) (w 0x940208015116e 0x5601e801d0036 0x1f6200ec8ed0271 0xda43b984d700f6)) (q (w 0x6c45388ab1b02 0x3741ff401f802a 0x4fc75040258506 0x131c47d842509da) (w 0x240c46480cd0aca 0x7c0128159002a 0x4fc73a87f08073 0x16447778aa91166)))))) (q (q (q (q (q (w 0x940ac80390842 0x3644544039803e 0x14c01ec0050322 0x10600a85550bbe) (w 0x269421282e10185 0x114c39b873b1dde 0x10401c8959023e 0x5400f802502b2)) (q (w 0x6c3368398803f 0x360438586e2804b 0x22940e68891003e 0x229c00a8af9004a) (w 0x4f438f40258036 0xe600a801b01a2 0x8f409e89630801 0xb346c38b150f6e))) (q (q (w 0x263c3ab84bf0cc6 0x7c3a380771b02 0x12401280dd0282 0x1060128141003e) (w 0x4f44ee86c11049 0x1084212884911ee 0x10601280150082 0x126555813b1c15)) (q (w 0x233c416813b0a51 0x2f84024889919aa 0x36043c58757131e 0x382a02dc9c30e66) (w 0x216421281bb027a 0x38ca03bc0150842 0x263c02d850d0d22 0x546c0870b00ee)))) (q (q (q (w 0x7c2d6804102b2 0x26141164041804a 0x50400a8afd12c6 0x206012807b81ba) (w 0x248c43886590971 0x37404081931252 0x1042aa801f004a 0x263c0248be0803f)) (q (w 0x12600f8077002a 0x375c35d823b051d 0x2c443dd84c500b6 0x12421084fb0b22) (w 0x1f1c3ab878b0eda 0x7c0ac85df1b02 0x9400a80410aaa 0x64c4b1822c803f))) (q (q (w 0x540a080dd1152 0x894166839a8083 0x239c024c289192a 0x1ebc7164081823e) (w 0x22a4047c0b70192 0x2044a886d102e2 0x252c7008d810e16 0x56400a88ff1182)) (q (w 0x9400f811f0082 0x1cec39b85548103 0x2040c988810bbe 0x9400f811f0082) (w 0x1b7c020401f802a 0x1952012c01b113a 0x4fc546880905c2 0x24cc2eb896b0fca))))) (q (q (q (q (w 0x22dc00d889d0d22 0x1ea43c5870b11ea 0x24bc01281591b02 0x122040c01f002a) (w 0x1b8a024c6df11aa 0x38b425f82890bde 0x15b40b888a9016e 0x24ac1bb8a790da2)) (q (w 0x1c2c00a88f5116e 0x22743e3876d1b02 0x177a052c92d0036 0x1b7c02480a50aaa) (w 0x5646c0870b0102 0x227445b892f004a 0x7e00a801b003e 0x8c475287811d3d))) (q (q (w 0x2be413188ab039a 0x6c4538015003e 0x12fc54f8ece804b 0x385c4ad84450976) (w 0x392c12b87c70f36 0x37475282cd0592 0x2041598e368103 0x2774067827f02ca)) (q (w 0x3a946c982cd1c96 0x9424c86e5002a 0x4443db4081803e 0x59406e895b08b2) (w 0xd7408687cc814b 0x2942b48e370486 0x274756827f03de 0xb2416289dd02e2)))) (q (q (q (w 0x3a946c98149059a 0x360434286e10462 0x1b9406e8015003e 0x20432380250932) (w 0x5457288b08103 0x2743e68c88813b 0x27600a88b11b86 0x2c442228c991161)) (q (w 0x12fc3a68a010972 0x352c51c870b0e26 0x8c400a8a130f6e 0x15944658eca814b) (w 0x2040ac8015003e 0x132418d86f8815b 0x3a7c0d5828b1166 0x3a946c9859104c6))) (q (q (w 0x56400d80ad0842 0x2b600f82310102 0x2ce00a8c611161 0x8c4131886f03f1) (w 0x15a405980b58842 0x22c2056c01f015a 0x7c059c0150502 0x162437d82e2819b)) (q (w 0x3a7c2bb81f90dba 0xa2c71384210b22 0x1e2c2f98ea51b26 0x334067c2311b02) (w 0x1a1450086e10292 0x56405686471386 0x20600f801b0102 0x271c2128bcf0185)))))))) (q (q (q (q (q (q (w 0x116425f8111131e 0x14c01689dd0976 0x546c0870b12b2 0x20408f88a91182) (w 0x20c2056c02501ba 0x454086874b00c6 0x2b4440873b13ba 0x230449e8867004a)) (q (w 0x2b600a8081023e 0x4fc4e38bcf1025 0x3bbc21280c3827a 0x360438580ad02b2) (w 0x20400a88c112b2 0x145c1138dec815b 0x271c418841f14d2 0x4444c78b6107ca))) (q (q (w 0x12ec22c84bf0466 0x2774385871d1412 0x17c46c08813005a 0x2304473801f11b6) (w 0x374454801511fe 0x940568081023e 0x20c50083ae819b 0x270407c804509e2)) (q (w 0x2c6c09e89dd138e 0x14d2022c0dd044a 0x1cf4037875109aa 0x20c44e080f909e2) (w 0x154409e89dd138e 0xe1c40981b1008a 0x258c4908459075a 0x3344408c750e76)))) (q (q (q (w 0x219c00f80dd1152 0x23fc08f88c1127a 0x940568081002a 0x25443368b24808b) (w 0x5c409e81390da2 0x1fb404788a90be2 0x47c4a58e011b3a 0x20e00a815911fe)) (q (w 0x97428d85171bd9 0x69c30a836f044e 0x4fc05b8a690d5e 0x4e44e388310c0a) (w 0x254403587ed027a 0x1d5c47f866d0246 0x540ac88c11b02 0x11404188810e76))) (q (q (w 0x20408f8025003e 0x4ec1438978804b 0x24840318831027a 0x230447f8045004a) (w 0x7c0408867127a 0x1ac0234025802a 0x632022cd93063a 0xe200fc01f004a)) (q (w 0x14a012c01f0c9a 0xe606e83ff002e 0x3743ca807703cd 0x221a023c01f004a) (w 0x2f84509849d002e 0xb5c06e804700ee 0x277200bc01f004a 0x37457e84451d12))))) (q (q (q (q (w 0x3741ff8016808f 0x20ec14f4017804a 0x19344528eef113e 0x5400d889115f2) (w 0x9600b8159003e 0x3a0c16582710369 0x14004819101b2 0x7c01280530006)) (q (w 0x3b3c2c88ea08103 0x2a346ec8225162a 0x2040c983ff0192 0x9400b8159002a) (w 0x20e00f864c8103 0x12fc37185670ff9 0x1d5c4c7805b0aee 0x5646c080770e16))) (q (q (w 0x16e00b8081002a 0x246c0ea8d23007d 0xffc06c87710306 0x20402d81930c9a) (w 0x7c00a8017004a 0x8c435f889a802f 0x6c4488af907e6 0x1afc4794025802a)) (q (w 0xedc03580151162 0xfcc052813d084a 0x7c01280dd0462 0xba012c015002e) (w 0x131c2c2813f084a 0xbe4818ecb11f6 0x263c2638d111551 0x5400b802f0842)))) (q (q (q (w 0x33a017c02502b2 0x1a1450086e10292 0x191c059801b1386 0x940ac802f007f) (w 0xfcc04e402f802e 0x240c1318425027a 0x5c3268231002a 0x15a400b80b5003e)) (q (w 0x940ac803f005e 0x1c540614017802e 0x5647778685084a 0x7c00a89590072) (w 0x6c00b88a71182 0x1d340018046804b 0x14fc16687571d06 0x35ca017c50f0c82))) (q (q (w 0x277441880f901c6 0xc7c0178425027a 0x3741f989210782 0xbe47f811f11ce) (w 0x1e2417680e916c9 0x1d5c3d784c1192a 0x36040c0899d0e2a 0x380404787c90d0a)) (q (w 0x24f44a5802f02b2 0x6c45388ff1182 0x254400a8025003e 0x25b2017c0170106) (w 0x246c0ea8915170a 0x36406e873b0ee2 0x20c017819307fe 0x229c08f8015004a)))))) (q (q (w 0x1542012c01b002e 0xbe00b8025002a 0x1bca01cc01f07e5 0x25446fd83c10d3e) (w 0xbc01c89210c9a 0x5447f88c1003e 0x202200bc025002e 0x4f409f882b0e86)) (q (w 0x2a2438a85d70fca 0x22dc49987c90d0a 0x24b2012c01511ea 0x1a1414f87150092) (w 0x191c42a8927116e 0x6c44e801f004a 0x12c017125e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150620989089882620001),(3,136903090692231),(6,98967590600843),(8,98967590600851),(10,1695930),(11,16107651169),(12,8892123343589384847416),(13,1523767),(14,873798943359713326),(15,16107651187),(16,1035928528602734689),(18,131956831895598),(19,15906488491),(24,963884132261617799),(25,9187564043220945027206),(26,1941675),(29,981886985630261383),(30,837770145065492526),(32,7932937721840910884910),(33,14362787926),(34,508959539753082927),(37,14698537099),(38,12282388627),(40,616566985277769950991608094835),(41,9150666050926625734753),(42,1121499123834839191),(43,936862535705043083),(44,55313890815590180546347095),(46,7895891077219287007257),(47,8855491099954816745519),(48,12987588791867315814454),(49,3689785713937504026653),(51,100615179870255),(56,12349530259),(57,14429667481),(58,14161666199),(60,450413291332935706),(61,8486470650093141647406),(62,579425458335449234233570484240),(63,1035930730847363118),(67,614065412020182577873229930530),(68,299616249887962151446268010574),(69,9150666050928169631791),(70,34348054017426506419979866338128772192913794408502),(72,594281041481226216391144685615),(73,6442647568),(74,8523359635189950996526),(75,109412029908202684592807978),(76,70730646652354481600380956),(77,4746653354684074017435684610555951),(79,74961887300266248299618363),(80,7464223873909345674024313214599202),(81,8043708243432174264408),(83,113259362123823),(84,7708108005975070609635568557449263),(85,75264524655616365983866994),(87,4206308041207732101162),(88,12618509808948608696407),(90,9150094023399433691183),(95,1040432131384459310),(98,69520835506133846121111594),(107,8486470661088258187311),(111,1597611),(115,819741454247182390),(117,104581233963612967367802962),(123,1121524964706304059),(127,14429937710),(129,94018043199622),(138,986406528176316550),(139,106394327545127532753977398),(140,8117553796212875042955),(143,16107331696),(150,74961444416261848979669079),(151,85216178167858),(153,9187577545776375971992),(155,26391433527334),(160,7932937721840172687406),(162,80273610948643),(164,166042362306595),(167,873790146729820294),(169,873796743799586950),(172,14362820694),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(179,116561924391106),(186,968354193495605302),(190,175925820252177),(194,411078048925822023393198867443441444667426),(195,1085468126920122414),(200,100616522227758),(201,127005875298350),(203,8892172917275247042606),(204,819747502366441519),(205,1035920284480225327),(207,8892384585907574980655),(208,132505044304017),(210,106394622693045902286446670),(212,981902928750280839),(217,64986515114352048893673518),(219,10994750418568285085706),(220,3793263735438554786575352534868118),(224,9187519004480456212649),(230,119309226369078),(232,98410317701146),(233,102815948431406),(238,102815813951534),(239,752164366870962246),(240,129204093018158),(241,61146921975065661993044060364001869858),(242,770195809891303502),(244,136129065503743931046655107892832507150342),(250,136351656902713),(251,616566985867966638719412650030),(252,297139765346468063436345835554),(255,12684992558),(256,981902926401323098),(257,119857035821072),(260,481935193277063238),(262,846820508149536170096974290966),(263,72544035498868365467181078),(265,9187320822454533054599),(267,9187564043223428407342),(269,963870386151366795),(273,11409866798),(276,100615448510550),(278,569518312461471699435135221875),(290,1058472368484212782),(291,132503030800430),(292,132503030603822),(294,544998782669348889),(295,75264524642109967228846224),(296,136897050124345),(297,963870386017198219),(300,1103501769634365555),(301,1035927976296177703),(305,544997683829014575),(307,79171280109615),(310,353),(311,4685716995400618433612464750747694),(314,1441283832623792176),(315,3959808017),(318,56826413423925238221193362),(324,483376),(326,8043487534611417391151),(328,113652235457531251960594505),(329,100615649837142),(331,8523413684433464639535),(333,1035927981262946350),(336,1080966727187955758),(337,8043748803868984664179),(341,1042420474522404676952757035030),(342,1841990940500246534),(343,6936868843000473018281953585455155),(355,544988887400538172),(364,7139655797812611033232186573864985),(365,932325396476641326),(366,1548336),(370,136895707963451),(378,75264524642109967228846195),(382,203417369485362),(388,9187460449436949430387),(389,981886983817855034),(391,74961444434278448995508282),(393,136354006147224),(400,517972784979550255),(401,1121497468795052061),(405,9150517408498549981230),(407,102266795655222),(409,3691380761),(418,1859771),(421,511804786755282129721090455014657052999714),(427,1630361895557636173),(432,14430101639),(435,12483764380),(437,118211393020039),(444,21475827765),(448,102814740168732),(457,963883583378350214),(458,203417369329699),(460,981884780835110966),(469,9150553451042148909206),(472,136903225057395),(474,75264635363109005356892328),(477,209463475404880),(481,127007620407462),(483,106394622638975222121504855),(494,13577884630810639466543),(495,113263389532298),(497,66526963793945),(500,2028471242300452216018334853971974),(503,544998783340470301),(505,1794162),(506,995413729243398294),(508,126458401448087),(510,517963990832963606),(511,127005875159086),(512,1585386925266173968),(514,436899196935839770),(515,103367400738063698075721807),(517,5050916748231600545349192463335539),(519,11806997171150709506095),(526,30511612167709800151641673470340260763679257591842),(530,131955220938833),(543,1450044),(544,117112015798416),(545,98967590625448),(547,468430992672481327),(548,517967839459205205),(551,9187455948037889245378),(554,1396198901371297830),(555,282280555275775397087943393307),(556,8043748798918967836787),(561,1121528812863619241),(574,9150404798711757217846),(575,1121523315238363330),(577,824257699667869742),(580,1085466478256726062),(583,9150670557824788332590),(585,1062963870932803631),(587,75263749811297729922900116),(589,594277113210042619103997026391),(590,10537320587),(592,132502560841774),(593,132502292406318),(596,1540279456911474710),(598,1540278906820018198),(606,120411020517523),(609,911199133143534076116367179830),(614,7708172398804647650946117236842525),(615,36574249298940924825182299),(620,297135835857889432578000748568),(621,258918900433892039014708295075211738206771265415561222),(623,247613398103517349159771635746),(624,1121528812796452979),(625,12282208403),(633,1558296054712647754),(634,2028481148238765635688335702958102),(636,1558296054712582170),(637,1612415116274950179),(639,1117024661197520943),(649,9150666037732418633775),(659,14832844956),(662,63778184716348),(663,106394622638973572854063191),(664,1585333595798102089),(665,72543445311166390802784337),(667,34760565381070958293868591),(670,193520556802136),(671,193520556802128),(673,132506856317129),(678,11811536935),(680,1080977169931173935),(681,12282183815),(682,15705333875),(683,1035945572240769113),(688,529900602249921688371410427983),(698,47834259308566),(699,1585320400987488281),(702,69521277926224054522142799),(703,14698070155),(710,13208413748962376736809),(712,62128917250127),(713,1824012830304206920),(722,131951059468335),(723,1666451723256750181),(725,4421921855087796122036992874258511),(727,1080966725309087856),(728,29319845722914076561358874),(729,4243233075995502895183),(743,106394622792131698473312343),(744,1121528813870399654),(748,63140682836628135695020326266748600354),(751,69823804974949733793423406),(752,70730204155715732374290479),(753,569518312129322200471960215577),(754,6369256037377222894484793686614043),(760,569508639874070957905364803631),(761,202317723639856),(765,544998783004925981),(767,8892267458778668662843),(772,71032915262005098922950770),(774,1532018),(781,9150422815862736822330),(786,1396146123604959254),(792,106394327545113236149641304),(799,106394327545145124940087408),(806,1925234),(809,66526963761177),(811,14020966784803711713339),(813,74961001712418480406143034),(819,96720817753091287584038941),(821,1837523629186318408),(825,128657491705971),(831,25502195772),(834,432),(836,1035945575932575878),(837,10469769277),(842,299613227610234533879222730786),(844,819741449146253359),(848,3547451),(849,106391228167839785646039128),(850,75264635363109004216041653),(852,616566985868110800645122334872),(856,1824012831176761416),(858,411077715827796721407849408258558233034758),(859,3959832618),(869,106394622638975222658760801),(872,517972787932479526),(873,1630361895557357613),(875,6862891423489994793018),(876,3350827),(878,15052993577442018517068),(879,100615179730990),(880,3547439),(884,15052993577442152669209),(885,32989308600346),(886,30226724577590380878692386),(891,3547447),(894,1053928081825964123),(895,136903694680169),(896,11408908334),(899,1711434386572542012),(902,111829881547431942942285874),(904,12550611091),(906,3547457),(907,72846303865313608063664174),(909,1085496714423746606),(910,3154452505),(912,80273610948709),(914,1035908187906162790),(915,1085496168627699915),(916,9150566931047121608784),(917,175929444196393),(918,102815478538286),(920,3481935),(922,4206339588945447665711),(923,129203757473838),(925,1080944184179867760),(928,206724829847640),(929,1441218405171699737),(930,3514711),(931,9187316318854703898670),(936,3514715),(938,702641815480746012),(941,927843788289327160),(943,1116972981198831736),(950,3449191),(952,8523413693231168536710),(956,12987624840460242468922),(957,2974017),(958,3416427),(963,1515580),(966,1121528814205984817),(968,1040455772025577518),(969,3481963),(971,64987548226604016281632883),(972,8486150848334338334799),(973,3449203),(977,136349173612572),(981,85221144526906),(982,986406528176414855),(983,1080981568514555993),(985,3948067152569081397327),(987,12483526717),(990,981870487116668955),(994,15054128497742993694799),(995,420),(996,424),(997,4243215057748501389391),(1006,8634058124470977789978),(1008,856720401243228678676013572122),(1011,41210733363348076436328412483154763873),(1015,1117012560395837527),(1019,684627416971264024),(1023,856725237389638826925878861850),(1026,1612345298024710193),(1034,1121523865061326963),(1036,74962293200719307437867208),(1037,873798944500695178),(1049,842273746773524594),(1051,856725237389638863758578597914),(1052,101167351930931),(1054,819735405792378934),(1058,9150566928848098377817),(1061,927821796849270862),(1062,101167351881842),(1065,981864992377716826),(1067,8043748803866770071667),(1069,1630414673122517090),(1070,927843787483856943),(1072,175925820325917),(1076,481935743771099215),(1081,14026547292),(1085,1121523315976560841),(1086,8560329705972183662639),(1088,1040433780785995891),(1091,968374534997622918),(1092,12987588811662685904984),(1093,93463790362641),(1094,9187460451637516640371),(1095,986406528176275590),(1100,6510305360),(1108,6863013045421294633075),(1110,7140002461224194863017070617288743),(1131,1085494517078237230),(1136,69823804979453883109654575),(1138,129205166981166),(1140,75264487744095128156168307),(1141,175929980952593),(1142,873798943158386734),(1148,9187564044321865908271),(1156,569508639911113083534466506799),(1157,9150566931048329642044),(1158,102816149495854),(1165,127005875322926),(1169,1044962122311065646),(1172,1040449723772100654),(1176,7785363769252576936051),(1179,8486331036855090610223),(1181,75264524655623515695136815),(1185,1116992772810154000),(1195,1103481976277581939),(1198,1121523862913581171),(1199,132502762119214),(1200,1040432131183132718),(1204,977399328853983289),(1207,114363102224523),(1209,1117024659184681049),(1211,9150458859502760444038),(1212,131951059501103),(1214,7158178967747667476526),(1220,927841588460568623),(1223,6510280784),(1224,941366128016760879),(1226,3959881757),(1230,3481959),(1231,127005002620974),(1232,66527433523256),(1236,100615380738099),(1238,873796744336457862),(1246,1117012562409136157),(1247,175929444204591),(1248,8855419025868775497821),(1249,428),(1255,119857237205085),(1256,136351656902704),(1261,9150512881256066981969),(1262,14429905050),(1264,8892267487367984668808),(1266,118207634554976),(1274,8560329705974331457736),(1278,963850593868234838),(1279,56826413423925238221193367),(1280,3514721),(1283,80273610948704),(1287,8634112154473641828406),(1289,14631010397),(1294,963883580156223566),(1295,3449175),(1296,684626314170916880),(1298,32438747373585),(1301,1117010367546597430),(1304,66523607801873),(1306,136351656443961),(1307,1121496924475826326),(1311,8486488680436113793171),(1313,102814740168794),(1314,12550586507),(1316,819738704729604143),(1318,12765628834750780792858),(1326,1053962173465280650),(1328,1035945575462789254),(1331,12987489696179685089360),(1332,491568),(1333,393245),(1336,128653330300989),(1338,1657386792527921199),(1340,1053968764360220768),(1342,7600716163088030679087),(1344,175929981108279),(1354,14698127510),(1358,8486484158686758821927),(1364,136353804386393),(1379,7018293144695921571928420030791706),(1386,14429667475),(1396,1121514518809747640),(1404,8855364996965891448886),(1409,1116992773615460380),(1416,1585329197751697487),(1418,458800),(1421,131951059410991),(1425,11208441991),(1439,7600761199081552486428),(1450,13208337187767973437478),(1451,119310837670039),(1455,66528171720760),(1456,6510313560),(1457,50583642456090),(1459,53332421525578),(1460,21475295261),(1463,6510305368),(1464,2028466291749516060052333485178886),(1467,15201202598604197003289),(1468,986394982230442118),(1475,1085494518957400233),(1477,416),(1478,6510280733),(1480,7785513052),(1487,118761685926023),(1488,1121530462130856089),(1491,8486475169637500305608),(1492,10537320595),(1494,1121528812863414441),(1507,70730646931632093517660294),(1519,32989308665882),(1520,6510313552),(1521,11812552750),(1524,1121528814205984976),(1529,1842027227269890082),(1533,175929981100057),(1538,8120623152),(1542,8080642284869578449030),(1551,8486466158589753491595),(1559,1121523862846480534),(1574,14429667463),(1578,131957099700320),(1610,21475319864),(1611,21475319856),(1614,63779392733266),(1616,103371201321300480420937750),(1619,14905419600110645796898),(1622,1121515067826962569),(1640,842273196279382070),(1643,777501306706093033125370069039),(1658,124806650757288),(1669,1116992770998689846),(1682,100615448510488),(1683,1053941280395296874),(1685,8486430115490425069607),(1694,8043483057952845250653),(1696,1711431636585504828),(1702,10336018567),(1711,53332421509149),(1716,106394622792065170369339409),(1722,53332421484570),(1726,50031738830877),(1728,413),(1731,491576),(1734,66528037232687),(1737,7583793199),(1740,113260167282749),(1742,1080977167783157777),(1745,1121499123901980838),(1746,481918149437284378),(1747,3758481425),(1748,106394622693045905977901153),(1750,69521130482871455388450832),(1751,1121528812259319953),(1757,11807033199946923212847),(1758,981863890114289680),(1763,206716307021912),(1765,1121528813870317752),(1768,1441283832623333423),(1772,11812519982),(1773,13208332681419566997542),(1774,1080992567254687822),(1778,109411734719758510718410799),(1796,1116978477548707933),(1813,1585333595798208599),(1814,463919145969901590),(1818,963856092365594704),(1820,1585320401255915597),(1822,1117005966950203439),(1827,4026982425),(1829,118209782366265),(1830,1116978479696125980),(1833,1117024663345430617),(1837,981868287690743863),(1839,5608467799828595679289),(1842,14630920285),(1845,175929444130845),(1854,517964540790104090),(1855,12765664862997775466522),(1857,7158165463545855164462),(1862,100062001045529),(1863,136905372786883),(1864,107212048482320),(1867,103367400792108542871592982),(1868,1441254145809711160),(1869,1548344),(1874,7583760431),(1877,193520556793944),(1878,1360149213027319846),(1880,465522895143708307142464802077541291606022),(1881,1585329197751689295),(1882,1585329197751697425),(1889,1657386792460615727),(1894,1117024661197946937),(1897,981897974974750798),(1900,911196413097220790224933363760),(1907,702645112874147868),(1911,66526963753040),(1914,126454307012669),(1915,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5447a8045116d 0x9600b892f004a 0x315464b877b0b69 0x151448d8225037e) (w 0x18243b88dd9125a 0x64c1ff80d901ba 0x5c44e8015116e 0xbe012801f0036)) (q (w 0x942b4801700bd 0x5e00f864d005e 0x7e00a8a3f0081 0x964298e971095) (w 0x1f8c3e8831d0ccd 0xe600a885c805f 0x1164116802d1151 0xfe00a80dd01ae))) (q (q (w 0x11600a801b1311 0xc7c38386b1194d 0x22f2023c28906f2 0x12600a88b116aa) (w 0xa2464a822705b1 0x155438d8cf480b7 0x248c10b81930e8e 0x6c0fb889080bf)) (q (w 0x5c2cb805f002e 0x1fec26b801880bf 0x6c44e88ab03ea 0xd42474019802e) (w 0x5c2508249002e 0x5c09f82490032 0x226c2d684ce8033 0x3e42228503106e)))) (q (q (q (w 0x56423e81390972 0x108c3a88eef131e 0x22ac0e687d91386 0x6c44f889d112e) (w 0xd600b85e9002a 0xde416f82350bb1 0xcf42fd851f0c5a 0x24cc4158e990fca)) (q (w 0x1ed41e388b710aa 0x546c0870b0eae 0x1de3db80170bd2 0xd400f813b02b2) (w 0x20e0108a068103 0x564047c1410fcd 0x1edc00a80771216 0xd406480810276))) (q (q (w 0xc7c316805c80ef 0x17645b89331012 0x22dc4998bfb1011 0x5438587571b52) (w 0x1dc3368d810103 0x3bba03bc0190b5a 0x255447e87eb0846 0x23e00a808e813b)) (q (w 0x240c4a7841d01d5 0x131c26287ef10de 0x23c0ac85a7013a 0x1d443e487310146) (w 0x543e3879b1386 0x10642ff89da811f 0x4ec554865b131e 0x36043ab8017078e))))) (q (q (q (q (w 0xd400f8159002a 0x112434a856c813b 0xddc38386d306ae 0x29e4496831f06f2) (w 0x215447a89331256 0x7c0ac809d116e 0x36043da870b006a 0x543e48793133a)) (q (w 0x1edc047890a813b 0x27404080c90276 0x6401a80771b02 0x1ed429880468033) (w 0xd66c0870b0eae 0x227c44e88971156 0x5400d88911076 0x205c38e805a808f))) (q (q (w 0x23144a2886f1206 0x20bc3a1881080b7 0x186c07c8da5117e 0x36409e81390f6e) (w 0x16c6c0870b0042 0x1c2c4e18a01027e 0x164a02dc0151b02 0x18441488ca708ee)) (q (w 0x18b4144831f0d02 0x7242dc83bd0642 0x24cc4958a79125a 0x22dc493885511ea) (w 0x26746c087b50f52 0x1f1c3cd87c90f26 0x28944174077802a 0x2894412408f8fd6)))) (q (q (q (w 0x26a4180409d8fbe 0x1ac3e8831d10c2 0x1c2c04781c9013a 0x5434286a11b02) (w 0x29600a8e3c811f 0x5436b813b0cb5 0x2b454a808e815b 0x16c052802101b2)) (q (w 0x64023866d00ee 0x1de7328e2a80b7 0x56403b84cd0f45 0x1a143508d810f6a) (w 0x270c5008751007e 0x37944964077808e 0x23d448b80a914f2 0x1ed43858017116e))) (q (q (w 0x543e487931b02 0x200c51887de811f 0x2b62d587988153 0x28c056813b0151) (w 0x1dc05284c71dde 0x16c01f8159011e 0x6600a8019008e 0x207444881f51329)) (q (w 0x4fc251813d0326 0x137a023c0170036 0x14641bc851509a6 0x2f8438a8239046a) (w 0x108c3428289131e 0x227444b88ab0fb2 0x6c448883b113e 0x3d417c405b802a)))))) (q (q (q (q (q (w 0x24a405f84bd00ef 0x2e1c2ef80dd0082 0x11c02d866d0aaa 0x11e00b8019002a) (w 0xc7428881010b61 0x226c3fd881d09ae 0x64c448889d1156 0x6c09f813d0946)) (q (w 0xeec6a0405b802e 0x108c685831f0a1e 0x227444b87d91136 0x23e00a801b1122) (w 0x11041e183ab0725 0xba45c385bd0c0e 0x12240c388d70b36 0x2fc4b089310022))) (q (q (w 0x1cdc137897701a6 0x220400b80150e36 0x2fc03b40118326 0x37449487970972) (w 0x15545c385810bbe 0x16c04781930022 0x5c00c8015008e 0x5401a88968023)) (q (w 0x20ec44f889d0022 0xd600d88ab1122 0x11e1f78ee71b0d 0xc4c1fa83df0a0d) (w 0x15fc4bb84bd08ca 0x4fc00a80dd022a 0x2d840238e0880b7 0x16c554805d0c36)))) (q (q (q (w 0x220409e87b7027e 0x562023c019006a 0x32409d83c7111e 0x16e6c08757002a) (w 0x3bbc21186530f9d 0x4444ee81591552 0x1d5c02d80a90d96 0x38f402280151b02)) (q (w 0x11c0228881002a 0x1f92022c0190022 0x11c02288b704ee 0x4fc18740458022) (w 0x1fd44058062808f 0x16e26b88451c9a 0x1fd440380630fe5 0x263c6e3841916ee))) (q (q (w 0x1ea400b813f00b6 0x11409e80471b02 0x21bc043892480bb 0x11c02e8077928a) (w 0x242a02ec045027a 0x17445b882b063a 0x1f3a02ec045027a 0x3bbc20c842316ee)) (q (w 0x277405481591552 0x25dc086813b014a 0x4400b801509c6 0x17400c80351102) (w 0x1ac01740199b02 0x3604385805b0192 0x540518039013a 0x64017c03900ee))))) (q (q (q (q (w 0x17401a80450022 0x54008805d014e 0x1f8c6be87d08023 0x99435b401980d6) (w 0x6fc1ab866b055a 0x91414d8a0f114a 0x4e406a883d006e 0x1fec2bb84d502b2)) (q (w 0x2f8403484790276 0x4f43ec8423131e 0x225c44f883b01ce 0x22446c08757002a) (w 0xd63e487930036 0x44418482cd065d 0x15dc0ac8c4d173e 0x1fec09e87d90846))) (q (q (w 0x1d5c01a80050276 0x227444b81cd1b02 0xd602f80150036 0x2012022c14f1151) (w 0x204414483770a8e 0x543fe8803101e 0xa24024405d82b2 0x88c2c1822502e2)) (q (w 0x464027872717c6 0x12a420c8509088a 0x5c264857716c2 0x1f244ce8d810eae) (w 0x127405b89c30e8a 0x8942a685728093 0x24ac53c828906ee 0x17402488b711ea)))) (q (q (q (w 0x5643e4899d003a 0x543368111003e 0x4401a813b00be 0x12740858292803f) (w 0xd424c80dd0082 0x2ea402240418022 0x4401a803d11da 0x201c74b880e806b)) (q (w 0x1d1410640459006 0x3a5c48b40499386 0x12450e85570992 0xd424e80b7008a) (w 0x1040ac89c30e8a 0x17c00a813b003e 0x1a6444b401f8022 0xd600f801b002a))) (q (q (w 0x138c06e849d110d 0x1c942648e2c8083 0x1f7a02ec84b0fee 0x360438588b102fa) (w 0x28846d64077802a 0x56409e807700d6 0x10427185f1016e 0x11042758814810f)) (q (w 0x15542dd8be90762 0x21c2cb813d049e 0x4400b813b0082 0x10600f8015006a) (w 0x1fa451087cb0fc5 0xfc0ac807700d6 0x4f409c813b0222 0xd4020888101b2))))))) (q (q (q (q (q (q (w 0xdc41f4401f803e 0x15b42dc86570046 0x283c452856f0c22 0x1bac44d80fd0cda) (w 0x160c5f181bf1afa 0x1e6c32f86630c56 0x1c2c3da899d0f26 0x1f243e38225059a)) (q (w 0x228c5348d871b02 0x73440e805f063a 0x224441d889f112e 0x22c2011c0150036) (w 0x2de201ac0150646 0xbb406482c9007a 0x106008801f0046 0x18ac50987b70d01))) (q (q (w 0x10405184bf1742 0x4fc00a8d810f6a 0x106008801f0046 0x20ac18e812f0271) (w 0x28dc12b8041116e 0x4400f80230192 0x1d6c16680348083 0x180a01ac015104a)) (q (w 0x10642508249004e 0x5c00a8e350ac2 0x8c03d803502b2 0x9e0208011003e) (w 0x5c40f08a790ae5 0x26741128dd917c6 0xc741bb87c914d2 0x20ac4958159140e)))) (q (q (q (w 0x1ec36f88b711ea 0x7c011803d002a 0x4402f80270022 0x361c16683228047) (w 0x224400f881d063a 0x6c44e801b0022 0x209403188f2804f 0x5445888f51092)) (q (w 0x24dc14c8908806b 0xf600b8bad0cbe 0xf425f8b610af9 0x5646c382cd006a) (w 0x284c3db803f0b4e 0x1063e3879b0cda 0x35c2f887ad1151 0x54011802701ba))) (q (q (w 0x24ac53c8dda80bf 0x23d45c6882480c7 0xbf416c892a80ef 0x32412b8e2d101e) (w 0xb3416482c3016e 0x20b41bb809880f7 0x21c5c68062810f 0x1dc27d807b02e2)) (q (w 0x89c166803d097e 0x1edc5348d870456 0x36043ab805f02b2 0x1f1c3cd87c9133a) (w 0x8c0138041002a 0x12202fc011003e 0xf416484bf016e 0x17945ef4063802a))))) (q (q (q (q (w 0x2dc18e82c504ae 0x5c41858049010e 0x1a8401e8063097e 0xd41b380150d0a) (w 0x17c01f85a702b2 0x7c3e3879b0082 0x8e01380110046 0x207418e87871b95)) (q (w 0x5c00d8891039a 0x174460682f4804f 0x220400a866d0aaa 0xd600b80230022) (w 0x30bc3db843f0815 0x9c00b859701ba 0xf6008801f0046 0xbd453485bb0f19))) (q (q (w 0x5c00a87b70ce6 0x8c0138035007a 0xb1a008c011003e 0xfcc44d850f063e) (w 0x227400d88910022 0xfca00fc01b1156 0x4ec04040238022 0x8c09e8d81004f)) (q (w 0xec04f8046806b 0x3ac0d48020807b 0x28c25f84b9088a 0x270c3a88015007a) (w 0x744725403f81ba 0x20ac74c87bd063a 0x8c01a803f116e 0xfe00f8d810e16)))) (q (q (q (w 0x1de404f803b004d 0x7c6c087570046 0xf41e34027807e 0x36043ab8023004e) (w 0xfc0ac8015003e 0x2f7c41c8808804f 0x1ef418e8743059a 0x22dc01a882b1d32)) (q (w 0x360438580271266 0x1c5a013c023003e 0x7c00b80270022 0x443264027806a) (w 0x11c09f805a8077 0x17840178cd716c2 0x5434286a10076 0x8c00f80351426))) (q (q (w 0x2244172801f804e 0x6c011889b113a 0x132420d8456804f 0x1d4427c84d509a2) (w 0x143c5b7889916ce 0x22fc4e183c10ffa 0x22dc45888b50276 0x8c32680151172)) (q (w 0x257c741402f8022 0x8941668483109a 0x8c0558289192a 0x5c01380110c9a) (w 0x9e00f8d810e16 0x4f401c402f805e 0xc7c33f80ae806b 0x3dc0e48d810f6a)))))) (q (q (q (q (q (w 0x8c326801b006a 0xbe0178011003e 0xc2c6c382510a59 0x8c00f88b7116a) (w 0x9c01ac02f0f6e 0x3dc33f8734804f 0x36043da80350f6e 0x193400d802f004e)) (q (w 0x46011801f0022 0x1284534888b1d21 0x37c0048017063e 0x4400a88c9115e) (w 0x2dc064805c803f 0x4c4438159002a 0x6c44a8009001e 0x17c41f940238022))) (q (q (w 0x235400980090046 0x6c0088895003e 0x1d5c09d86a2803f 0x131c4d08d811cbe) (w 0x3a3c4fa88ef0b06 0x5c4438159003e 0x3c1ac800906a6 0x5400d88950026)) (q (w 0x22ba00fc01111aa 0x23bc00f88d105ca 0x225446a80090042 0x1932011c01b0022) (w 0xb8469288d100b2 0x27d42c1801f1342 0x131c00a835906a6 0x8c74788ef11aa)))) (q (q (q (w 0x244438159002e 0x4444a800f0026 0x4fc00c40278036 0x9c47181c90276) (w 0x160c26389a11cbe 0x3a3c3c889f511de 0x7c44381590046 0x241a9801711aa)) (q (w 0x4c007834d06b2 0x2324457801b112a 0xbec008c0150022 0x5e3378010802b) (w 0x4200cc3110021 0x484008401b824a 0x8e1868010803f 0x42013c10f0021))) (q (q (w 0xc54008402f823a 0xe63388010806b 0x4201dc60d0021 0x774008403d83a6) (w 0x1060ec8010807f 0x42023c32d0021 0x20cc00840499486 0x16e668801080b3)) (q (w 0x4202ec0150f55 0x1c44008405f8e5a 0x1ee4ff801080c7 0x42040c27d0021) (w 0x2434008408791ca 0x2665228010811f 0x4204ec3810021 0xa84008409f8b5e))))) (q (q (q (q (w 0x2966d180108147 0x4202ac0550021 0x6e4008407f80fe 0xc60188010814f) (w 0x42054c1970021 0x25f400840ab8656 0x5600a81b6815b 0x42057c0ff0021)) (q (w 0x84c0084095812a 0x461a280108167 0x24f449780791061 0x164403b40bf90ce) (w 0x30e1b5803080ef 0xe62041c0830ebd 0x25c44b40cd95f2 0x2e42067c8a31136))) (q (q (w 0x2fca068c55f0aba 0x2a042a387c50b1a 0x214448c891d123e 0x1c5444d88f3124a) (w 0x26746c087570d0a 0x8405540d78f92 0xdb40ef40ab8186 0x8c52e8bc70366)) (q (w 0x401f894f12aa 0x8606180ab0042 0x8e01e80b30159 0x4e2055c5111cf9) (w 0x2f1c016802b00be 0xe400b807f14ba 0x133c4aa40b3815e 0x37c1e08b6681bf)))) (q (q (q (w 0x17a406b80df889a 0x1d5c02181a50b9e 0x1f1c3cd85a71b02 0xaba071c0af002e) (w 0x23d41bb870d089a 0x22744958917125a 0x1f1c50f879b01c6 0xe400b80430166)) (q (w 0x2932059c03b015e 0x2aa45b040e38a22 0xec00b802081cb 0x32455483fc8043) (w 0x241c02e8139016e 0x30c01d8021122e 0x154c0004021815e 0x23c407188268003))) (q (q (w 0x2092061c90f120a 0x29a055c8f30156 0x88c6ec8143048e 0x108405180a90946) (w 0x1d4406187290156 0x64402c80871386 0x7c017808301b2 0x2bc00080f9004e)) (q (w 0x192464e40018042 0x267422687cb0ada 0x24b43e4803b0a8e 0x241c4958377122e) (w 0x449988f5002e 0x2cc05780390042 0x29740158bc68003 0x2bc03f8139002e)))))))) (q (q (q (q (q (q (q (w 0x16626485e28043 0xa6a012c0250e49 0x2dc02280c1015a 0x1d1402180590272) (w 0xe401080af1386 0x164022407f8076 0x4e405b803b0107 0x270c03f87451a9a)) (q (w 0xe405780430042 0x2974016805e80ff 0x5c00f802f05b6 0x20a02fc07f0072) (w 0x201a043c0b7018e 0x39f4051c4230406 0x2ac02c8a1317c2 0x9c07c80390086))) (q (q (w 0xec057805f00fe 0x10c5098e7c80bf 0x3e402f8917015e 0xec01c8021004e) (w 0xe8422484da8043 0x1d4405e80b90176 0x29e42ba820910d2 0x11343e5892d1386)) (q (w 0x2154493889d002e 0x24ac47a8377122e 0xe402f80210076 0x2bc02180010c8e) (w 0xfe01f881a8043 0xd202fc0711d05 0x23c02a822505ba 0x8401f801d0132)))) (q (q (q (w 0x1c0458a401d8002 0xbc02f8023059a 0x4010801d003e 0x7606788a48003) (w 0x866cc8e471005 0x39f473f83c10df9 0x20a472d8b688047 0x1d440108023007f)) (q (w 0x17e34287151386 0x2dc06c80250451 0x4e40ff807a804b 0x1ee345890a80e3) (w 0x401e899f02bd 0xf4038802f003e 0x4057809502d2 0xf448d40718076))) (q (q (w 0x403880af012a 0x22b412d40018076 0x2844a4403d953a 0x8c42f986b480e3) (w 0x1e2c3858d930e56 0x1fe34286e11b02 0x2842c786ed1c55 0x26fc6c98a750856)) (q (w 0x270c50082311d86 0x36043c586850e2a 0x234715408f8b9a 0x10c44e8a2b1dde) (w 0x282046cd0b1156 0x36047528d930f16 0x157453a893c812b 0x1b6436e40998ab6))))) (q (q (q (q (w 0x19ec00a8c5516c2 0x243c0f181850baa 0x8c414580a1064e 0x1b843238ea51b26) (w 0x36043c580990d0a 0x59447440158002 0x3a9416680a50336 0x10ec4f040a18002)) (q (w 0x66c0b2895c814f 0x2492054c0a511f2 0x3bda056c9331d56 0x1162059c14b029a) (w 0x357c04e40b98722 0x11205dc05d0092 0x1d1405b80871d1a 0x39ac3aa40459386))) (q (q (w 0x108440940cf8e76 0x3345f0802105a6 0xb34331858307ba 0x284c14b8dd116ae) (w 0x1e2c09c813f0072 0x43428d810e2a 0x5c2aa8c4d027a 0x7040cc40218086)) (q (w 0x155400080cd8ee2 0x860108499002e 0x4e4014802b0b01 0x8600b85550042) (w 0xe44f288990401 0x7e46ee40298272 0x1e2c2a881470bea 0x2c6c6c081371492)))) (q (q (q (w 0x255c01a40d9884a 0x2d5c06c865f037e 0xb3409c86470196 0x2c6c4bc8b15062e) (w 0x15a4014800b052e 0x155401084250002 0x332014cc4d002e 0x400b80290aaa)) (q (w 0xf7476c8812819b 0x160c26182d3018e 0x70443e8b150272 0xa46c0878b019a) (w 0x8458d80170aaa 0x1dc31840218002 0x2ba45d384bf12d2 0x37441668ad50612))) (q (q (w 0x1c544e18a01027a 0x3acc50340298d0a 0x1de429884b0e76 0x280453385331111) (w 0x14dc49640c78086 0x31c47a889d019b 0x8c46c98ea500e2 0x86c03b811f027e)) (q (w 0x191c01c80290086 0x36043c589c31402 0x5c34286e10292 0x112014c0010042) (w 0x10c09e8dd10072 0xa409c813f189a 0x8400086850e2a 0x5941da865e8053)))))) (q (q (q (q (q (w 0x2c022c08112ae 0xc5c1668035135a 0x3144bc85a5037e 0x40148b1b0042) (w 0xb340228034818f 0x25e42d281bf062e 0x2c6c0638005018a 0x1600080210052)) (q (w 0x364c6cc8b110d15 0x284c4e180bf1402 0x3e400d80270043 0x1600080050053) (w 0x18fa022c0910001 0xa9c09e813f002a 0x5601b89c31402 0x15440358ddd03c5))) (q (q (w 0xcfc09b828b03de 0x2c6c212840112f2 0x443b88171002a 0x191c02280170072) (w 0x1c544e18a010ad2 0x1b840a48d810f16 0x400289dd0d0a 0xb141668dd0802b)) (q (w 0xde02680d309c6 0x1c5401b85530029 0x5600280010d0a 0x2944748165126d) (w 0x374409c82cd00aa 0x2846ce4037827a 0xe401b84250802 0x1a1438a89c31402)))) (q (q (q (w 0x154c0008005002a 0x160008029000a 0x51400b808f1a4d 0x281c0b0815d02be) (w 0x5600087210e76 0x113448b8eb50fc5 0x284c1b682750aea 0x4ec14b8a010e2a)) (q (w 0x15544e186851636 0x12c10d80b704a6 0x10c00a8139002e 0x142b4800108fe) (w 0x5c04a8a70802b 0x8c45348569027a 0x396c44d4029823e 0xde03180430936))) (q (q (w 0xe401b80951259 0x8c458a8029002e 0x11fc34286e10292 0x191c0008015023e) (w 0x160200ac0050ad2 0x541c78b230022 0x39ac3f94011800a 0x566e882d31026)) (q (w 0x103a014c03d026d 0x5609e813f002a 0xf60f281530069 0xd404089570d49) (w 0x1140df8028808b 0x25e42d28317059a 0xe444680151636 0x270c3428a010e2a))))) (q (q (q (q (w 0x5600880050002 0xa609e821b019d 0x151c03086ff088d 0x4ec77a8a711426) (w 0x5c025825301e2 0xc5c166803d0272 0x1c5401489790b4a 0x544e186851402)) (q (w 0x4400284030002 0x1a242a3885a802b 0x47c6c9813d14e2 0x1b441bd807e8053) (w 0xdc12d889d125a 0x5c01c80710052 0x364c1188ea50516 0x1b843c5877d0292))) (q (q (w 0x10c3428d811716 0x14323800115aa 0x5408f80850022 0x5c01c8a5c8023) (w 0xc09c802b002b 0x4600280110007 0x2d84225833309b1 0x35d4118842b1cfa)) (q (w 0x2ec3908d3d16c6 0x17402d8049013e 0xbc013801f01f2 0x36c42b40298036) (w 0x364c19488288057 0x10c50980bf1cfa 0x9c07c80050056 0x191c00880290036)))) (q (q (q (w 0x6fc01a40118002 0x4e40b882bf1d5a 0x3a9418b82cd014a 0x1a1437080011b26) (w 0x3aac06487ae8053 0xa449789210272 0xe44ee89c31402 0x39f44fe40298022)) (q (w 0x12469e88870057 0x7c00d8027005e 0x44003802901f2 0x2d451a4005800a) (w 0x22c2b485131d4a 0x4609f8972800f 0x2c5458d82270696 0x24bc76689590a62))) (q (q (w 0x22c2898569000e 0x36043d489c31402 0x1434286e10292 0x3a9410740078002) (w 0x32c2aa81f511c2 0x409c8017016e 0x35a2014c007000a 0x28d44a18d8d137a)) (q (w 0x2c5408b8b031d9a 0x86c1298b1b0276 0x270c50080430272 0x28d409f8036808b) (w 0x47c1188ea513a2 0x13fc18b8045007a 0x1400080290072 0x1c00180070806))))))) (q (q (q (q (q (q (w 0x14fc13189bc800f 0x28047528a351606 0x270429f40299386 0x270c5008029125e) (w 0x4fc21789428053 0x8c475289d1146a 0x16940088b60806f 0xdc4978ecd1382)) (q (w 0x1c00d80270052 0x23c2003c0050002 0x2d448188f30112 0x1e2c04c80530ad2) (w 0x1ac04940119b02 0x4447a893305c2 0x1400089dd1d4a 0x3bba008c039000e))) (q (q (w 0x27744888e53080e 0x256449089c30e8a 0xe400888ff125e 0xf2008c007000a) (w 0x364c18b840300ce 0x143c48240298002 0x263c5b084190162 0x2dc0648aa91942)) (q (w 0x1d144ee80290272 0x4401c80051386 0x15a40444029800e 0x2564490891100a6) (w 0xa44ee893d125e 0x1400884030072 0x460038553000e 0x9c07c80210001)))) (q (q (q (w 0xc2010c0110036 0xbc4bb80210546 0x1c008801f0036 0x24ec0004005800a) (w 0x247427a880e800f 0x200a008c93510be 0x2042010cd2b0c4a 0xad472d82d3012e)) (q (w 0x74010801102f6 0x2e2c3be86850dee 0xbcc14a80348023 0x118c12c83090266) (w 0x2f8425f8419174e 0x273a00ec4e116c2 0x6fc00e8ed3051a 0x1892008c0170022))) (q (q (w 0x4444e880904b6 0x2dc06586850dee 0x5c2aa8007045a 0x4601c80050002) (w 0x1c9400b85371a4d 0x5740af884b107a 0x76000803302c2 0x29ac34185cb0925)) (q (w 0x2f8420c8b3f0652 0x866c087b51426 0x200c3e7842314cd 0x280402c80210276) (w 0x155412780431386 0x24b2010c21b002e 0x23d448b8a790b66 0x86c2aa824f0042))))) (q (q (q (q (w 0x44021801d002e 0x4600280010072 0x113428781e909e5 0x201c05e841f0f96) (w 0x1fd43fd8803101e 0x1d1402c808314ce 0x764e18a010ea2 0x1fec40785371021)) (q (w 0x2274066892a8043 0x1554003801d11ea 0x1f1c3cd85a7002e 0x18c56a80430072) (w 0x140008011010a 0x2d845b48e4c8023 0x7d46d4813d1426 0x1a1438a89c31402))) (q (q (w 0x76008803900e6 0x301410a84550271 0x744998a35113a 0x4434286f70002) (w 0xa60cf8770803b 0x280406b80df0349 0x86c13340339386 0xa40198a35140e)) (q (w 0x155400e80430b4e 0xe43e3879b002e 0x4400285e90002 0x5c2aa8028803b) (w 0x400e800515aa 0x16401088028053 0x10c01480170072 0x400e806315aa)))) (q (q (q (w 0x227412688088043 0x2b5402180211266 0x46008801d00c6 0x270c3a280870271) (w 0x10c554812c803b 0x8409f852e8043 0x1c00e40298086 0x10c01c8555000a)) (q (w 0x760088017189a 0x313400e826d0051 0x8200ec0110072 0x14dc49582f51a9a) (w 0x24b401c8c4d0086 0x23d444e80170aaa 0x140008011003a 0x39200ec9dd0023))) (q (q (w 0x8609e813f1426 0x340208e9b0069 0x1d140698055004a 0xb9c17581391386) (w 0x417a80a9059a 0x4400b80390aaa 0x36a2012c01d000a 0x3245548ca10042)) (q (w 0x270c5008745016e 0xe400e80250272 0x4600885530022 0x34028829d092d) (w 0x20646d78cad014e 0x12c02b852702ce 0xfe425a80d50136 0x68409c836d0706)))))) (q (q (q (q (q (w 0x238409e813f0876 0x14200ec0010aaa 0x1044b784430866 0x198c4ab85a3006a) (w 0x29a416683170cbe 0x26c03e822f1b4e 0x1554470836d07f2 0x12da012c0d50002)) (q (w 0x1400e8025089e 0x960088075002e 0x1f943e78dbd07c5 0x940fa8da70fe2) (w 0x400e80390196 0x4e40088017000a 0x113401f889a803b 0xdb409f85750072))) (q (q (w 0x1a1438a813d0342 0x29aa012c0b70086 0x106429f882b1322 0x4ec5308a13082a) (w 0x3844e18a010a86 0x150c53080148053 0x400380290016 0xe4002801d0aaa)) (q (w 0x20aa005c011002e 0x4ec20a8a1310e6 0xca422684ad06da 0x2341558dbb0fde) (w 0x1c5450085e90002 0x946c087a90d0a 0x1d1400587c7000a 0x10c00880391386)))) (q (q (q (w 0x9600e80e1016e 0x401285690051 0x5c01c8005003a 0x2d7c05640258022) (w 0x940608aa903ea 0x270c50080390016 0x440018139003a 0x214c2648b6e8007)) (q (w 0x34c1148d25140e 0xaf4354895c8017 0x762e8887b0b2e 0x8bc47586ed14d1) (w 0x263c0598dbd085a 0x2b43a0802116c2 0x1c543d4879b1942 0x36043e387451402))) (q (q (w 0x8655489c30d0a 0xd400680470285 0x13c17382eb0876 0x150c34480a9183e) (w 0x2c0108055003a 0x405b80dd0192 0x5c01c8555000a 0x154c09c80030022)) (q (w 0x51403c40018006 0x3e404e805d0e42 0x2e2001c02f003e 0x20a2005c02f0036) (w 0x245c428800d80f2 0x2a008ca131cfa 0x4fc1e3400b81b6 0x10c563805f00f6))))) (q (q (q (q (w 0x270c3a88a010016 0x6c01380f9000e 0x155400280010006 0x2d8c0064005802e) (w 0x3443e3879b072a 0x1c2228b9e800f 0x284c3ee8b61097e 0x3e400d80270006)) (q (w 0x13ec011800c800f 0x10c2d387ff0156 0x1d443b6879b000e 0x5c00289c30f8e) (w 0x400d802701f2 0xb400c82ca800b 0x7c0ba801b08b2 0x406e802f054e))) (q (q (w 0x13240514005800a 0x14f40618e7d0156 0x28043a887dd0a7e 0x1f8448340079386) (w 0x1d4400389cf125a 0x3e400b80051386 0x16000801b004e 0x141b080030001)) (q (w 0x1e6c2d380108007 0x9c07c80430f8e 0x1e00180010036 0xc40248d3d0055) (w 0xbc0028003000e 0x3e400f801b004e 0x24000c03b0002 0x161a680008007)))) (q (q (q (w 0x2003c00f0001 0x210c00040098026 0x3646c80008017 0x1c00180090205) (w 0x270c5008076801f 0x2400180070072 0xe45b788d08023 0x4e00088d5098e)) (q (w 0x1ba420280fb0559 0x4fc09e88011046 0x235401c88d11192 0x66000800d0016) (w 0x2dc4758853910d1 0x237c1bb87b3083e 0x38e400988ef1d1e 0x28043a2803911a2))) (q (q (w 0x4400b88e31386 0x2c00688d51192 0x1bc00c400b8002 0x1c4648a7d00da) (w 0x2600080090006 0x3a4403480650015 0x2405788cd0942 0x3c00088c90022)) (w 0x1c00280150006 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h62 h79 h80 h95 h96 h111 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577650 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3927,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u80 Z399 80),(R Z4025 u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1287,(R u34 Z2137 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z628,Z4111,Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),Z2320,Z3593⟩,⟨Z938,Z1770,(R (R Z2646 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2019,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),Z2179,Z3339⟩,⟨⟨(R u79 Z658 79),Z4129,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u62 Z1507 62),Z2362,Z3639⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),Z2690,Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,(R Z2059 u112 112),(R Z3012 u126 126)⟩,⟨⟨(R u79 Z539 79),Z4061,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1388 u95 95),Z2224,Z3488⟩,⟨⟨(R u80 Z814 80),Z4147,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2460 u16 16) u64 64),Z3718⟩,⟨Z1025,Z1866,(R u125 Z2735 125),Z3880⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4006,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1248,Z2096,(R Z3121 u123 123)⟩,⟨⟨Z562,Z4093,Z562,Z562⟩,(R u32 Z1413 32),Z2257,Z3543⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨Z1065,Z1901,(R Z2800 u126 126),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3931 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),(R u7 Z1971 7),Z2912⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3318⟩,⟨⟨(R Z640 u15 15),Z4116,(R Z640 u15 15),(R Z640 u15 15)⟩,(R u125 Z1480 125),Z2329,Z3613⟩,⟨Z949,Z1780,Z2654,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1185,Z2026,(R Z2962 u123 123)⟩,⟨⟨(R Z483 u2 2),Z4047,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1343,(R Z2193 u59 59),Z3397⟩,⟨⟨Z671,(R Z4134 u112 112),Z671,Z671⟩,(R u62 (R u32 Z1516 32) 62),(R (R Z2379 u112 112) u126 126),Z3651⟩,⟨(R u18 Z983 18),(R u98 Z1826 98),Z2697,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2067,Z3085⟩,⟨⟨(R u79 Z544 79),Z4080,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1392 u95 95) u123 123),Z2230,Z3495⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4153,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),Z2511,Z3725⟩,⟨Z1038,Z1875,(R Z2749 u119 119),Z3884⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4010,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1259,Z2111,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z585,Z4097,Z585,Z585⟩,Z1428,Z2269,Z3560⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2594,Z3784⟩,⟨Z1075,(R u34 Z1910 34),Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1130,(R (R Z2006 u71 71) u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),(R u98 Z2160 98),Z3324⟩,⟨⟨(R u79 Z648 79),Z4120,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u125 Z1492 125),Z2333,Z3617⟩,⟨Z960,Z1792,Z2670,Z3829⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u32 Z1191 32),Z2034,Z2969⟩,⟨⟨Z501,Z4053,Z501,Z501⟩,(R (R Z1363 u31 31) u59 59),Z2200,Z3439⟩,⟨⟨(R Z695 u16 16),(R Z4138 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1549 u96 96) u126 126),(R u63 Z2390 63),Z3684⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),Z2710,Z3866⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3997,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1232 u96 96),Z2080,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,(R u32 Z1399 32),Z2236,Z3505⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4158,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2537,Z3739⟩,⟨Z1048,Z1882,(R u62 Z2761 62),Z3896⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4014,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,Z1265,Z2116,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u80 Z598 80),Z4103,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1440,Z2283,Z3575⟩,⟨Z917,Z1752,(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R u18 Z1083 18),(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1156,Z2011,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2170,Z3331⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,(R u32 Z1501 32),(R u62 Z2343 62),Z3632⟩,⟨Z964,Z1799,Z2679,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1199 32),Z2044,Z2994⟩,⟨⟨Z522,Z4057,Z522,Z522⟩,Z1369,(R (R Z2219 u111 111) u123 123),Z3447⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z4143,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2446,Z3703⟩,⟨(R u82 Z1010 82),Z1852,(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨Z281,Z4002,Z281,Z281⟩,Z1236,Z2089,Z3117⟩,⟨⟨(R u79 Z555 79),Z4089,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1406 32),Z2247,Z3525⟩,⟨⟨(R u18 Z894 18),Z4163,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u98 Z1730 98),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨Z1057,Z1893,Z2776,Z3901⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4021,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1277,(R u34 Z2128 34),(R u62 Z3196 62)⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,(R Z1446 u96 96),(R Z2300 u61 61),Z3582⟩,⟨Z934,Z1765,Z2636,Z3800⟩,⟨(R u18 Z1094 18),(R u98 Z1938 98),Z2898,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3928,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z402 u71 71),Z4026,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1288,(R u98 Z2145 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,(R (R Z1470 u31 31) u61 61),(R u125 Z2321 125),Z3594⟩,⟨Z940,Z1777,Z2647,Z3809⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3948,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2020,(R u125 Z2956 125)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,(R u82 Z1334 82),Z2183,Z3341⟩,⟨⟨(R u79 Z659 79),Z4130,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u62 Z1510 62),Z2364,Z3641⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),Z2691,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3990,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,(R Z2063 u112 112),(R Z3016 u126 126)⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,(R (R Z1389 u95 95) u123 123),Z2226,Z3489⟩,⟨⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z4148,(R (R (R u80 Z829 80) u96 96) u112 112),(R (R (R u80 Z829 80) u96 96) u112 112)⟩,Z1659,(R (R Z2461 u16 16) u64 64),Z3719⟩,⟨Z1027,Z1867,Z2736,Z3881⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4007,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1251,Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,Z1418,Z2258,Z3546⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨Z1071,Z1903,(R Z2801 u126 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R Z1979 u55 55),Z2920⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R u98 Z2154 98),Z3319⟩,⟨⟨(R u79 Z645 79),Z4117,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u125 Z1482 125),Z2330,Z3614⟩,⟨Z950,Z1789,Z2655,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3952 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),Z2028,Z2965⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,Z1344,(R Z2195 u59 59),Z3417⟩,⟨⟨Z681,(R Z4135 u112 112),Z681,Z681⟩,Z1532,(R (R Z2381 u112 112) u126 126),Z3654⟩,⟨(R u18 Z985 18),(R u98 Z1827 98),Z2699,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2070,Z3087⟩,⟨⟨(R u79 Z545 79),Z4081,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1393 u95 95) u123 123),Z2231,Z3496⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4154,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3726⟩,⟨Z1043,Z1877,Z2753,Z3885⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4011,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1260,Z2112,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z588 u16 16),Z4098,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1429,(R Z2271 u112 112),Z3561⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),Z2598,Z3786⟩,⟨Z1076,(R u34 Z1916 34),Z2872,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4036,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1308 18),(R u98 Z2161 98),Z3325⟩,⟨⟨Z650,Z4121,Z650,Z650⟩,(R u125 Z1493 125),(R u62 Z2339 62),Z3618⟩,⟨Z961,Z1794,Z2671,Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,Z2040,(R u62 Z2972 62)⟩,⟨⟨(R Z507 u66 66),Z4054,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2205,Z3441⟩,⟨⟨(R u80 Z712 80),(R Z4139 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,(R (R Z1550 u96 96) u126 126),(R u63 Z2394 63),Z3686⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z275,Z3998,Z275,Z275⟩,(R Z1233 u96 96),Z2083,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z4085 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1400 32),Z2240,Z3517⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4159,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 (R u65 Z1695 65) 98),Z2538,Z3741⟩,⟨Z1051,Z1886,(R u62 Z2762 62),Z3898⟩⟩,⟨⟨⟨(R (R u7 Z326 7) u15 15),Z4017,(R (R u7 Z326 7) u15 15),(R (R u7 Z326 7) u15 15)⟩,Z1267,Z2117,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z607,Z4104,Z607,Z607⟩,(R Z1441 u96 96),(R Z2297 u61 61),Z3577⟩,⟨Z924,Z1754,(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨(R u18 Z1087 18),(R u34 Z1923 34),(R (R Z2881 u55 55) u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2013,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2171,Z3333⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,(R u32 Z1502 32),Z2344,Z3633⟩,⟨Z966,(R u34 Z1800 34),Z2680,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1200 32),Z2047,Z2995⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4144,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z2456 u64 64),Z3704⟩,⟨(R u82 Z1011 82),Z1854,(R u125 Z2731 125),Z3876⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,Z1239,Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4090,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1407 32),Z2249,Z3536⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4165,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z1058,Z1894,Z2782,Z3902⟩⟩,⟨⟨⟨(R u80 Z394 80),Z4022,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1282,(R u34 Z2131 34),(R u62 Z3197 62)⟩,⟨⟨Z625,Z4108,Z625,Z625⟩,Z1447,(R Z2302 u61 61),Z3587⟩,⟨Z935,Z1766,(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨(R u18 Z1095 18),(R u98 Z1942 98),Z2901,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R u7 Z1962 7),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4027,Z406,Z406⟩,(R u18 Z1290 18),(R u98 Z2148 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z638,Z4114,Z638,Z638⟩,(R (R Z1471 u31 31) u61 61),(R u125 Z2322 125),Z3595⟩,⟨Z941,Z1778,Z2652,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2021,(R u125 Z2957 125)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1337,(R Z2191 u59 59),Z3384⟩,⟨⟨(R u79 Z660 79),Z4131,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u62 (R u32 Z1513 32) 62),(R (R Z2376 u112 112) u126 126),Z3642⟩,⟨(R u18 Z973 18),(R u34 Z1813 34),Z2694,Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,Z2064,(R Z3017 u126 126)⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,(R (R Z1390 u95 95) u123 123),Z2228,Z3491⟩,⟨⟨Z830,Z4149,Z830,Z830⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3722⟩,⟨Z1032,Z1868,(R u125 Z2744 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4008,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1254,Z2103,(R Z3123 u128 128)⟩,⟨⟨Z568,Z4095,Z568,Z568⟩,Z1423,Z2259,Z3553⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨Z1072,Z1905,(R Z2804 u126 126),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,Z1985,Z2921⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1302 18),(R u98 Z2157 98),Z3321⟩,⟨⟨(R u79 Z646 79),Z4118,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1490,Z2331,Z3615⟩,⟨Z951,Z1790,Z2656,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2029,(R u62 Z2966 62)⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,Z1349,(R Z2196 u59 59),Z3422⟩,⟨⟨Z690,(R Z4136 u112 112),Z690,Z690⟩,Z1534,(R u63 Z2385 63),Z3661⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2700,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3995,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2076,Z3091⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,Z1394,Z2233,Z3498⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4155,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 (R u65 Z1689 65) 98),Z2513,Z3733⟩,⟨Z1044,Z1880,(R u62 Z2755 62),Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1262,Z2114,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z590 u16 16),Z4099,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1430,(R Z2275 u112 112),Z3572⟩,⟨(R u82 Z914 82),Z1746,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨(R u18 Z1077 18),(R u34 Z1917 34),Z2875,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3937,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u7 Z1135 7),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3327⟩,⟨⟨Z651,Z4122,Z651,Z651⟩,(R Z1494 u95 95),(R u62 Z2341 62),Z3619⟩,⟨Z962,Z1795,Z2673,Z3831⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1196 32),Z2041,(R u62 Z2978 62)⟩,⟨⟨(R Z509 u66 66),Z4055,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3445⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,(R u32 Z1617 32),(R u63 Z2396 63),Z3691⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z276,(R Z3999 u112 112),Z276,Z276⟩,(R Z1234 u96 96),Z2086,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),(R Z4086 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1401 32),Z2241,Z3521⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4160,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 Z1719 34),Z2539,Z3756⟩,⟨Z1052,Z1887,(R u62 Z2767 62),Z3899⟩⟩,⟨⟨⟨Z353,Z4018,Z353,Z353⟩,Z1273,(R u34 Z2119 34),(R u62 Z3194 62)⟩,⟨⟨(R u80 Z610 80),(R Z4105 u112 112),(R u80 Z610 80),(R u80 Z610 80)⟩,(R Z1443 u96 96),Z2298,Z3578⟩,⟨Z925,Z1756,Z2624,Z3794⟩,⟨(R u18 Z1088 18),(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1177 u95 95) u119 119),Z2015,Z2946⟩,⟨⟨(R u65 Z449 65),(R Z4041 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2172,Z3335⟩,⟨⟨(R u79 Z656 79),Z4127,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1503 32),(R u62 Z2345 62),Z3635⟩,⟨Z967,(R u34 Z1801 34),Z2681,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1202 32),Z2053,Z3001⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z4145,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2458 u16 16) u64 64),Z3706⟩,⟨(R u82 Z1012 82),Z1855,Z2733,Z3878⟩⟩,⟨⟨⟨Z289,Z4004,Z289,Z289⟩,Z1242,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4091,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1411 32),Z2252,Z3538⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨Z1063,Z1899,Z2783,Z3905⟩⟩,⟨⟨⟨Z395,Z4023,Z395,Z395⟩,Z1285,(R u34 Z2132 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,Z1452,(R u125 Z2310 125),Z3589⟩,⟨Z936,Z1768,(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),Z2904,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R u7 Z1965 7),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3317⟩,⟨⟨(R Z639 u15 15),(R Z4115 u112 112),(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3596⟩,⟨Z948,Z1779,Z2653,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1184 32),Z2025,Z2958⟩,⟨⟨Z471,Z4046,Z471,Z471⟩,Z1341,Z2192,Z3390⟩,⟨⟨Z669,(R Z4133 u112 112),Z669,Z669⟩,(R u62 (R u32 Z1515 32) 62),(R (R Z2378 u112 112) u126 126),Z3644⟩,⟨(R u18 Z981 18),Z1824,Z2696,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,Z2065,Z3071⟩,⟨⟨(R u79 Z543 79),Z4079,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1391 u123 123),Z2229,Z3493⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4150,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),Z2499,Z3724⟩,⟨Z1037,Z1874,(R u125 Z2746 125),Z3883⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1256,Z2106,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z581,Z4096,Z581,Z581⟩,Z1424,Z2265,Z3559⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨Z1074,(R u34 Z1906 34),(R Z2805 u126 126),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3934,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,(R (R Z2005 u111 111) u119 119),Z2922⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R u98 Z2158 98),Z3323⟩,⟨⟨(R u79 Z647 79),Z4119,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u125 Z1491 125),(R u62 Z2332 62),Z3616⟩,⟨Z952,Z1791,Z2665,Z3828⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3956,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u32 Z1190 32),Z2031,Z2968⟩,⟨⟨Z498,Z4052,Z498,Z498⟩,Z1355,Z2198,Z3437⟩,⟨⟨(R Z694 u16 16),(R Z4137 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1548 u96 96) u126 126),(R u63 Z2388 63),Z3670⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),Z2706,Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),Z2077,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,(R u32 Z1395 32),Z2235,Z3503⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4156,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2525,Z3735⟩,⟨Z1046,Z1881,Z2757,Z3895⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4013,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1264,Z2115,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u80 Z597 80),Z4100,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1436,Z2276,Z3574⟩,⟨(R u82 (R Z916 u66 66) 82),Z1751,(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u18 Z1081 18),(R u34 Z1918 34),Z2878,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2166,Z3328⟩,⟨⟨Z652,(R Z4124 u112 112),Z652,Z652⟩,Z1500,Z2342,Z3620⟩,⟨Z963,Z1796,Z2678,Z3833⟩⟩,⟨⟨⟨Z194,Z3981,Z194,Z194⟩,(R u32 Z1197 32),Z2043,Z2989⟩,⟨⟨Z512,(R Z4056 u112 112),Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3446⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4142,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 Z2399 63),Z3697⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z277,(R Z4000 u112 112),Z277,Z277⟩,Z1235,Z2088,Z3113⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1404,Z2242,Z3524⟩,⟨⟨(R u18 Z891 18),Z4162,(R u18 Z891 18),(R u18 Z891 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2541,Z3758⟩,⟨Z1053,Z1892,(R u62 Z2768 62),Z3900⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4020,(R u7 Z359 7),(R u7 Z359 7)⟩,Z1274,(R u34 Z2122 34),(R u62 Z3195 62)⟩,⟨⟨Z615,Z4106,Z615,Z615⟩,(R Z1445 u96 96),(R Z2299 u61 61),Z3579⟩,⟨Z926,Z1763,Z2630,Z3799⟩,⟨(R u18 Z1089 18),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2016,Z2948⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2177,Z3337⟩,⟨⟨(R u79 Z657 79),Z4128,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u62 (R u32 Z1504 32) 62),(R u62 Z2349 62),Z3637⟩,⟨Z969,(R u34 Z1802 34),Z2682,Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1205,Z2056,Z3007⟩,⟨⟨(R Z533 u15 15),Z4060,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1381,Z2223,Z3458⟩,⟨⟨(R u80 (R u79 Z808 79) 80),Z4146,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨Z1023,Z1860,(R u125 Z2734 125),Z3879⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4005,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u32 Z1412 32),Z2253,Z3540⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z1064,Z1900,Z2795,Z3906⟩⟩,⟨⟨⟨Z398,Z4024,Z398,Z398⟩,Z1286,(R u34 Z2134 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z627,Z4110,Z627,Z627⟩,Z1455,(R u125 Z2319 125),Z3591⟩,⟨Z937,Z1769,(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
