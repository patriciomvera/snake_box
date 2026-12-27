import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 90119) (lf 7583703057) (lf 66526963769417) (lf 1490998)) (node (lf 7674638256168252833928) (lf 8120639541) (lf 123709890896033) (lf 7674638256168252833928)) (node (lf 6107389979) (lf 1646665) (lf 1085497268139327664) (lf 6107389979)) (node (lf 127005875364007) (lf 1728595) (lf 3244331) (lf 127005875364007))) (node (node (lf 13355901063) (lf 11289920813158069854226) (lf 136904298930377) (lf 126458467762266)) (node (lf 14161436819) (lf 270248416591036442) (lf 128108608413863) (lf 14161436819)) (node (lf 8117288054694580748428) (lf 1663051) (lf 8121131061) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 1089990970954121427) (lf 3309923) (lf 11879653513))) (node (node (lf 10403045515) (lf 12148170901) (lf 1810525) (lf 133057014022256)) (node (lf 3691175943) (lf 499765) (lf 136904835915977) (lf 3691175943)) (node (lf 2214797329) (lf 14027432077) (lf 136904835801273) (lf 2214797329)) (node (lf 7315267629) (lf 14564368533) (lf 119856431841296) (lf 7315267629))) (node (node (lf 3154255887) (lf 101717107957927) (lf 121510733389981) (lf 3154255887)) (node (lf 101715631349911) (lf 178126521466952) (lf 1974385) (lf 101715631349911)) (node (lf 160532187676712) (lf 7583965257) (lf 3187075) (lf 160532187676712)) (node (lf 25841342136334) (lf 118761685926086) (lf 133051108442136) (lf 25841342136334)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 123709622509781) (lf 119859250413626)) (node (lf 5570224147) (lf 136901614297269) (lf 123709823778976) (lf 5570224147)) (node (lf 102814874558603) (lf 5973352521) (lf 63779392733234) (lf 102814874558603)) (node (lf 1035923583082487942) (lf 63228026216531) (lf 3350935) (lf 1035923583082487942))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 8265118743802991411352) (lf 136354072559706)) (node (lf 99516339626131) (lf 12685107379) (lf 127008761233574) (lf 99516339626131)) (node (lf 8117414157133615890572) (lf 120410282221707) (lf 136905641074869) (lf 8117414157133615890572)) (node (lf 1400875) (lf 1089990970954113170) (lf 3342697) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 53332555816989) (lf 7453250302387237781643)) (node (lf 100615582834835) (lf 103916399599773) (lf 132506789159081) (lf 100615582834835)) (node (lf 794657) (lf 8707854109071898132620) (lf 136904768684216) (lf 794657)) (node (lf 15906218155) (lf 1761367) (lf 131951059927056) (lf 15906218155))) (node (node (lf 122887) (lf 828762948696850582) (lf 1008927827197329564) (lf 122887)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 62129655578704) (lf 7969714099905612644488)) (node (lf 12081004712) (lf 62128917192781) (lf 3326211) (lf 12081004712)) (node (lf 96768768688294) (lf 118211594469526) (lf 117658213859356) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 136904298930391) (lf 131953878499386)) (node (lf 10403094675) (lf 136901614280857) (lf 23757471843) (lf 10403094675)) (node (lf 120409073868939) (lf 14564270279) (lf 134706483716307) (lf 120409073868939)) (node (lf 3825541159) (lf 12470404365078758055954) (lf 3342661) (lf 3825541159))) (node (node (lf 1138699) (lf 1089971177462849682) (lf 50033349713947) (lf 136354475212896)) (node (lf 954862087250813074) (lf 12550758555) (lf 66527500754985) (lf 954862087250813074)) (node (lf 1812127759) (lf 5436448843) (lf 2039929) (lf 1812127759)) (node (lf 102816082649227) (lf 6241853525) (lf 3252619) (lf 102816082649227))) (node (node (lf 112711552835723) (lf 9002857885867424759956) (lf 6510321749) (lf 112711552835723)) (node (lf 118209782161559) (lf 4094107681) (lf 1117024664621220008) (lf 118209782161559)) (node (lf 123705863938201) (lf 5369315398) (lf 1794235) (lf 123705863938201)) (node (lf 15906349229) (lf 48384350765126) (lf 100065759117336) (lf 15906349229))) (node (node (lf 79174434898054) (lf 100617260679318) (lf 53332555800657) (lf 79174434898054)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 132507057856721) (lf 7969822190145161560200)) (node (lf 56628003266567) (lf 132505178579089) (lf 3326235) (lf 56628003266567)) (node (lf 1450033) (lf 53332287348809) (lf 1277980) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 136903762043033) (lf 123159664394326)) (node (lf 12013723795) (lf 1116994424494424216) (lf 57731273482279) (lf 12013723795)) (node (lf 1286173) (lf 14027399305) (lf 2007157) (lf 1286173)) (node (lf 11879653543) (lf 118211795902611) (lf 3293523) (lf 11879653543))) (node (node (lf 2885902347) (lf 4094107701) (lf 50033282596890) (lf 136354877866086)) (node (lf 3691192343) (lf 4094124077) (lf 13282196222757367775272) (lf 3691192343)) (node (lf 1745010702) (lf 14832738507) (lf 66528238960696) (lf 1745010702)) (node (lf 1417261) (lf 16443416787) (lf 85771570872336) (lf 1417261))) (node (node (lf 918828891648401546) (lf 30790016974886) (lf 123709890978005) (lf 918828891648401546)) (node (lf 963853893275631750) (lf 4026990624) (lf 1639371844329504812) (lf 963853893275631750)) (node (lf 123156108116120) (lf 1712209) (lf 7785513020) (lf 123156108116120)) (node (lf 26941189349415) (lf 119311441748167) (lf 123155503644696) (lf 26941189349415))) (node (node (lf 7674566190327676371080) (lf 3825655833) (lf 53332488618016) (lf 7674566190327676371080)) (node (lf 3959644179) (lf 118210990497927) (lf 132506990739632) (lf 3959644179)) (node (lf 127005338443943) (lf 132506252353681) (lf 3309861) (lf 127005338443943)) (node (lf 7583703087) (lf 48934106505241) (lf 102266795671606) (lf 7583703087))))) (node (node (node (node (lf 141838208024582) (lf 91882494582086001678942224) (lf 53332287234073) (lf 131953610063926)) (node (lf 1204243) (lf 8120639529) (lf 123709622460577) (lf 1204243)) (node (lf 85232590957988797898440714) (lf 5436416071) (lf 1990771) (lf 85232590957988797898440714)) (node (lf 127005338427527) (lf 50033618231379) (lf 3309867) (lf 127005338427527))) (node (node (lf 13356032135) (lf 102816619602099) (lf 123709622395033) (lf 1785946)) (node (lf 7748434236364146507923) (lf 32989308665898) (lf 127558852821190) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 6107537483) (lf 13724918087124272185396) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 981902380739747986) (lf 3342691) (lf 15637815465))) (node (node (lf 11476787339) (lf 16443154611) (lf 53332555817045) (lf 136355548954736)) (node (lf 5838659591) (lf 499757) (lf 136904835915945) (lf 5838659591)) (node (lf 270361) (lf 15906611405) (lf 136905574121688) (lf 270361)) (node (lf 7315365933) (lf 16443482325) (lf 123154966773776) (lf 7315365933))) (node (node (lf 3154239499) (lf 101717107957911) (lf 123709890928797) (lf 3154239499)) (node (lf 119307280490633) (lf 1679561) (lf 62129722695729) (lf 119307280490633)) (node (lf 1417385) (lf 7584096337) (lf 3195139) (lf 1417385)) (node (lf 97318524510375) (lf 972895731106496662) (lf 136349643374616) (lf 97318524510375)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 136903762043093) (lf 123157785346106)) (node (lf 3422773267) (lf 101717107875993) (lf 123709555343520) (lf 3422773267)) (node (lf 120407060603019) (lf 7047094345) (lf 63779392602162) (lf 120407060603019)) (node (lf 1035927981128999046) (lf 50033618214931) (lf 3178821) (lf 1035927981128999046))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 1794139) (lf 126458870415456)) (node (lf 117110136283283) (lf 12685107371) (lf 1908841) (lf 117110136283283)) (node (lf 2214813719) (lf 13691871370) (lf 136355885498580) (lf 2214813719)) (node (lf 1342097980676988938) (lf 1744981) (lf 3244397) (lf 1342097980676988938))) (node (node (lf 86321394720907) (lf 12685058197) (lf 6241869909) (lf 86321394720907)) (node (lf 118207768879251) (lf 103916332548268) (lf 136904835670185) (lf 118207768879251)) (node (lf 53328528777241) (lf 5436432399) (lf 1121530463204868280) (lf 53328528777241)) (node (lf 12685025453) (lf 48934106587207) (lf 133050571571216) (lf 12685025453))) (node (node (lf 385039) (lf 101167352135846) (lf 1008927827197264028) (lf 385039)) (node (lf 7969822190145161576596) (lf 1630279) (lf 62129655578672) (lf 7969822190145161576596)) (node (lf 1368103) (lf 62128917192777) (lf 3350935) (lf 1368103)) (node (lf 96768768688270) (lf 1777753) (lf 119857237147676) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 1080961228892078224) (lf 123709622509721) (lf 133053390143546)) (node (lf 12013707411) (lf 136901614182553) (lf 1884387) (lf 12013707411)) (node (lf 981886983818403986) (lf 15638012103) (lf 134706483585203) (lf 981886983818403986)) (node (lf 3825606697) (lf 12470512453668838203410) (lf 3162443) (lf 3825606697))) (node (node (lf 1812045835) (lf 1089973376486105234) (lf 50583642456138) (lf 1884262)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 66528037642313) (lf 954862087519248530)) (node (lf 2147696662) (lf 6241755211) (lf 66528305946681) (lf 2147696662)) (node (lf 102266259734699) (lf 7852466261) (lf 3187075) (lf 102266259734699))) (node (node (lf 95118293082253) (lf 1499191) (lf 6510321741) (lf 95118293082253)) (node (lf 118209782145171) (lf 4094042145) (lf 1941613) (lf 118209782145171)) (node (lf 123705863938193) (lf 5369315342) (lf 16242131130) (lf 123705863938193)) (node (lf 15906218125) (lf 48384350765078) (lf 102264782405656) (lf 15906218125))) (node (node (lf 1187857) (lf 1515577) (lf 53332555800609) (lf 1187857)) (node (lf 1269787) (lf 6912925767) (lf 132507057856689) (lf 1269787)) (node (lf 10847144907794660253702) (lf 132506252353737) (lf 3178789) (lf 10847144907794660253702)) (node (lf 3288719405) (lf 66526963769431) (lf 131951865233436) (lf 3288719405)))) (node (node (node (lf 11208351879) (lf 63225878470707) (lf 136904298930389) (lf 126458199326806)) (node (lf 14161207443) (lf 1531963) (lf 57181517660230) (lf 14161207443)) (node (lf 33537051025421) (lf 15638143177) (lf 8121131123) (lf 33537051025421)) (node (lf 12416524455) (lf 133605361377491) (lf 3342675) (lf 12416524455))) (node (node (lf 5033385995) (lf 7852204085) (lf 14832853203) (lf 1966192)) (node (lf 5838675991) (lf 4094124061) (lf 136905372803303) (lf 5838675991)) (node (lf 1318945) (lf 15906480331) (lf 66528238829624) (lf 1318945)) (node (lf 3288703019) (lf 14295916693) (lf 100065222246416) (lf 3288703019))) (node (node (lf 1171471) (lf 30790016974870) (lf 123709890977997) (lf 1171471)) (node (lf 963870386017198226) (lf 4026925088) (lf 132507057627309) (lf 963870386017198226)) (node (lf 123156108116112) (lf 6510223437) (lf 7785381948) (lf 123156108116112)) (node (lf 26941189316623) (lf 119311441748119) (lf 126454038577176) (lf 26941189316623))) (node (node (lf 7674638247921714299016) (lf 8120639543) (lf 53332220182560) (lf 7674638247921714299016)) (node (lf 6107127827) (lf 127008023044231) (lf 1085497268139327664) (lf 6107127827)) (node (lf 100616656707719) (lf 1080987069898653896) (lf 3326245) (lf 100616656707719)) (node (lf 3288702993) (lf 66526426882073) (lf 117659958689846) (lf 3288702993))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 66526963769369) (lf 136351656640566)) (node (lf 1812127763) (lf 8120639513) (lf 123709823844560) (lf 1812127763)) (node (lf 102814874558611) (lf 5973286983) (lf 64329148424243) (lf 102814874558611)) (node (lf 127005875298439) (lf 63227757764691) (lf 3211569) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 100617462112403) (lf 136904298930329) (lf 131956025983066)) (node (lf 99516071190675) (lf 32989308665882) (lf 127558852821158) (lf 99516071190675)) (node (lf 8117414157133615939724) (lf 6107521035) (lf 136905641320661) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 1089988771796639890) (lf 3211625) (lf 15637881001))) (node (node (lf 11476885643) (lf 12685090997) (lf 53332555817037) (lf 136355683172466)) (node (lf 5838921751) (lf 499741) (lf 136905372803273) (lf 5838921751)) (node (lf 270353) (lf 14832738445) (lf 136905574121656) (lf 270353)) (node (lf 11879686315) (lf 14832803989) (lf 126453501706256) (lf 11879686315))) (node (node (lf 122891) (lf 101717107859607) (lf 123709890863261) (lf 122891)) (node (lf 119309428007061) (lf 1745097) (lf 62129722499121) (lf 119309428007061)) (node (lf 1482921) (lf 6510223377) (lf 3227907) (lf 1482921)) (node (lf 96218744414351) (lf 118761685926038) (lf 100066027552796) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 119311441764505) (lf 126456320278586)) (node (lf 5570256915) (lf 136901614297257) (lf 1013430876934635680) (lf 5570256915)) (node (lf 120409073885339) (lf 7047159881) (lf 16443662563) (lf 120409073885339)) (node (lf 1384489) (lf 63227757748243) (lf 3227973) (lf 1384489))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 51133398278219) (lf 1835104)) (node (lf 99516339658901) (lf 12550824107) (lf 66528037642343) (lf 99516339658901)) (node (lf 2214813711) (lf 14631395466) (lf 134706416484532) (lf 2214813711)) (node (lf 1342104577746755594) (lf 5973385299) (lf 3309933) (lf 1342104577746755594))) (node (node (lf 95118293049483) (lf 16443220149) (lf 6241869901) (lf 95118293049483)) (node (lf 100615582834823) (lf 103915929829532) (lf 1080992019110232232) (lf 100615582834823)) (node (lf 6509830169) (lf 5436399631) (lf 1990875) (lf 6509830169)) (node (lf 11879686285) (lf 48934106587159) (lf 136349106503696) (lf 11879686285))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 995415378645057692) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 5839069255) (lf 62129655382064) (lf 7969822186296669536392)) (node (lf 56628003282983) (lf 132506252353741) (lf 3211543) (lf 56628003282983)) (node (lf 96768768655502) (lf 53332287348821) (lf 123155772080156) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 136903762043081) (lf 136351925076026)) (node (lf 14161191059) (lf 833265998702641304) (lf 1982691) (lf 14161191059)) (node (lf 981886983818403978) (lf 14564335817) (lf 16309182643) (lf 981886983818403978)) (node (lf 7046832169) (lf 120410953392339) (lf 3244363) (lf 7046832169))) (node (node (lf 1812062219) (lf 1482805) (lf 50583642456090) (lf 131956831289446)) (node (lf 1237015) (lf 1548349) (lf 66528037642281) (lf 1237015)) (node (lf 2147696654) (lf 6241787981) (lf 66527500640313) (lf 2147696654)) (node (lf 95669055742090) (lf 14564368595) (lf 3219847) (lf 95669055742090))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 6510321693) (lf 112710479126669)) (node (lf 118209782145159) (lf 3825606689) (lf 7584194637) (lf 118209782145159)) (node (lf 123705863905425) (lf 5369282574) (lf 7852630109) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 48384350666774) (lf 117657945423896) (lf 8707709976289488486540))) (node (node (lf 2951695242168969052172) (lf 3825655861) (lf 53332488683600) (lf 2951695242168969052172)) (node (lf 3959660571) (lf 5839052807) (lf 132506789224625) (lf 3959660571)) (node (lf 10847144912192706764806) (lf 123709085524113) (lf 3195173) (lf 10847144912192706764806)) (node (lf 3288719401) (lf 53332287348761) (lf 136349911810076) (lf 3288719401)))) (node (node (node (lf 13355835527) (lf 63225878437907) (lf 123709622493337) (lf 1753174)) (node (lf 12013756563) (lf 33539064487963) (lf 57181517430822) (lf 12013756563)) (node (lf 121506572181645) (lf 15638012041) (lf 7852679253) (lf 121506572181645)) (node (lf 15637749927) (lf 120410953375891) (lf 3244381) (lf 15637749927))) (node (node (lf 9597722763) (lf 7852236853) (lf 14698569883) (lf 1982578)) (node (lf 3691175955) (lf 499771) (lf 132506789404873) (lf 3691175955)) (node (lf 2214830105) (lf 14832771277) (lf 66527433523256) (lf 2214830105)) (node (lf 4094009387) (lf 14832836821) (lf 102264245534736) (lf 4094009387))) (node (node (lf 3154255887) (lf 30790016876566) (lf 123709890977949) (lf 3154255887)) (node (lf 963870386017198214) (lf 3758489632) (lf 16108069036) (lf 963870386017198214)) (node (lf 123156108083344) (lf 7583965261) (lf 7248511036) (lf 123156108083344)) (node (lf 26391433527310) (lf 119311441649815) (lf 1245208) (lf 26391433527310))) (node (node (lf 7674638256168252850316) (lf 66524279136281) (lf 123709890961617) (lf 7674638256168252850316)) (node (lf 3959644171) (lf 117661167575174) (lf 132506990543024) (lf 3959644171)) (node (lf 127005875314855) (lf 1008921229187940496) (lf 3162407) (lf 127005875314855)) (node (lf 7583703085) (lf 66526963769429) (lf 119858981978166) (lf 7583703085))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 66526426767385) (lf 117660227125306)) (node (lf 3422740499) (lf 101717107974297) (lf 123709823844512) (lf 3422740499)) (node (lf 120407060603027) (lf 7047028807) (lf 63779392733266) (lf 120407060603027)) (node (lf 819750800968704134) (lf 63228026200147) (lf 3162419) (lf 819750800968704134))) (node (node (lf 110511187370119) (lf 133602945179827) (lf 136903761928345) (lf 133055537627226)) (node (lf 117108257235091) (lf 32989308600346) (lf 127558852591782) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 1486237360156401674) (lf 136905641320629) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 1089990970819895442) (lf 3309929) (lf 15637749897))) (node (node (lf 13624500363) (lf 12416622741) (lf 6510321755) (lf 13624500363)) (node (lf 84023517546404981246148614) (lf 103916399665309) (lf 136905372803241) (lf 84023517546404981246148614)) (node (lf 6509830161) (lf 15906480269) (lf 136905573990584) (lf 6509830161)) (node (lf 12684992683) (lf 16443416725) (lf 1179664) (lf 12684992683))) (node (node (lf 3154239495) (lf 100617327796375) (lf 1008927827197329612) (lf 3154239495)) (node (lf 6789122479188201341064) (lf 1745101) (lf 62129454063665) (lf 6789122479188201341064)) (node (lf 1482925) (lf 7583965201) (lf 3293443) (lf 1482925)) (node (lf 792729753094504590) (lf 118761685827734) (lf 102265050841116) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 123709622509769) (lf 1523770)) (node (lf 10134659219) (lf 136901614297241) (lf 23757373539) (lf 10134659219)) (node (lf 120409073868947) (lf 14027399367) (lf 16443662547) (lf 120409073868947)) (node (lf 3288670247) (lf 63228026183699) (lf 3293509) (lf 3288670247))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 51133398212635) (lf 131956428636256)) (node (lf 117108525703317) (lf 12550824091) (lf 66527500755017) (lf 117108525703317)) (node (lf 2214780943) (lf 1679437) (lf 136355885252788) (lf 2214780943)) (node (lf 102816082665643) (lf 6241820755) (lf 3309941) (lf 102816082665643))) (node (node (lf 112710479093899) (lf 16443154581) (lf 6241869853) (lf 112710479093899)) (node (lf 118207768879239) (lf 4094107697) (lf 1117020816129196200) (lf 118207768879239)) (node (lf 88521223381137) (lf 5033746447) (lf 1990843) (lf 88521223381137)) (node (lf 15906250925) (lf 48934106488855) (lf 85772107743256) (lf 15906250925))) (node (node (lf 96216999387271) (lf 101167352037526) (lf 1843297) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 6912811079) (lf 62129386946608) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 123709085556881) (lf 3244315) (lf 56628540203047)) (node (lf 96218677297294) (lf 66526426882133) (lf 126454307012636) (lf 96218677297294)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 119311441666201) (lf 119861129461846)) (node (lf 10403111059) (lf 1116994424628740264) (lf 1892455) (lf 10403111059)) (node (lf 981886983751221386) (lf 15638077641) (lf 1099011914909499570) (lf 981886983751221386)) (node (lf 7046897705) (lf 133605092925651) (lf 3342667) (lf 7046897705))) (node (node (lf 5033287691) (lf 3825639475) (lf 50583642390554) (lf 133056342933606)) (node (lf 1677910023) (lf 4094124085) (lf 13282160193960348811304) (lf 1677910023)) (node (lf 2147663886) (lf 7315628109) (lf 66528238960728) (lf 2147663886)) (node (lf 102266125508746) (lf 14832804051) (lf 83572547584016) (lf 102266125508746))) (node (node (lf 112711552966797) (lf 31339772698647) (lf 105180088500219139439820828) (lf 112711552966797)) (node (lf 819738705199775878) (lf 4026990640) (lf 7584194605) (lf 819738705199775878)) (node (lf 88521156264080) (lf 4966629390) (lf 7785513052) (lf 88521156264080)) (node (lf 1433647) (lf 47834259308566) (lf 119856968712216) (lf 1433647))) (node (node (lf 88520417992841) (lf 3825655849) (lf 53332488683552) (lf 88520417992841)) (node (lf 6107144219) (lf 127008023060679) (lf 132506990739664) (lf 6107144219)) (node (lf 100617059377319) (lf 132505178546321) (lf 3227941) (lf 100617059377319)) (node (lf 3288719377) (lf 66526426882121) (lf 1425454) (lf 3288719377)))) (node (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 136903762026649) (lf 123159932829786)) (node (lf 14161240211) (lf 33539064422427) (lf 128108608643239) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 8121131093) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 133605092909203) (lf 3318163) (lf 12416589993))) (node (node (lf 11476770955) (lf 12416622771) (lf 990912328639266970) (lf 2031736)) (node (lf 5838659603) (lf 4094124061) (lf 132506789404841) (lf 5838659603)) (node (lf 270365) (lf 15906513101) (lf 136905641238745) (lf 270365)) (node (lf 4094042157) (lf 16443449557) (lf 117657408552976) (lf 4094042157))) (node (node (lf 139279) (lf 30239925518358) (lf 121510733455517) (lf 139279)) (node (lf 119307280507029) (lf 696397) (lf 15906472108) (lf 119307280507029)) (node (lf 368681) (lf 6510223433) (lf 3162371) (lf 368681)) (node (lf 26391433494542) (lf 118211661586583) (lf 131951596797976) (lf 26391433494542))) (node (node (lf 7674638256168252850312) (lf 3825639449) (lf 123709890961569) (lf 7674638256168252850312)) (node (lf 6107127819) (lf 126457260597382) (lf 132506722107568) (lf 6107127819)) (node (lf 100617059360903) (lf 1080978823225868432) (lf 3162411) (lf 100617059360903)) (node (lf 7583703081) (lf 53332287332377) (lf 123157516910646) (lf 7583703081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x176a323c31505d1 0x192e2568649880a 0x190c31784050bbd 0x193e08081328c9b) (w 0x192631c86490c55 0xba2328c1010c15 0x52423d4653882e 0x195e25685368cab)) (q (w 0x196631081010c19 0x9b232dc19d09a1 0x17aa32ec0c9045e 0xf9a32fc2d90576) (w 0x40409a4661819e 0x5240a285c28cc7 0x11ec29a84ee8ccb 0x16cc2c3466785ba))) (q (q (w 0x58411085730b0f 0x19a613d82588443 0x19ae18984a1099d 0x14ba336c2bd05ad) (w 0xcfc27c452f8492 0xc541f3466f89fe 0xc3c17f4671861e 0x16742d8858c8ce7)) (q (w 0x129222bc45705c2 0x10642a4459d8302 0x19de21285488ceb 0x2a33cc3730915) (w 0x19ee30481070216 0x19f608281090015 0x15ac2c8467b8cf6 0x194a33fc57b05c2)))) (q (q (q (w 0x24089440d881a 0x6041384113822a 0x194e20c8546822b 0x1a062ff827b0c61) (w 0x15ea341c58b05c1 0xf922b5c1610ad6 0x44c024457b873a 0x129a342c33908b6)) (q (w 0x6040f744a78302 0x1a2616282da8d0f 0x1272345c2c50be1 0x904059468d895a) (w 0x1a4623081208d1f 0x1a4e2f680f70c3d 0x13fa34ac1b103d5 0xe641f246978ce6))) (q (q (w 0x13e418b84ce8d33 0x3d42f7469b89fa 0xc6c27f469d8c1a 0x113c30f469f862a) (w 0x7dc16e46a18bda 0xc7e0d2831e8d47 0x15cc352c5b30abd 0x18fa353c1610006)) (q (w 0x85413446a984f6 0x15842af800284d3 0x158628d850a8abf 0x178a355c1c5036d) (w 0xb72356c27904f6 0x12b429e46af84f6 0x71c0e581ea8d63 0x1ace10d82a4838f))))) (q (q (q (q (w 0xba22c9c5b30b25 0x8c1f446b588b6 0xef417446b7803e 0x1aee0b382128d73) (w 0x13dc27e81a3099d 0x102420782e88d7b 0x1b0621082e88d7f 0x150c2a482490a59)) (q (w 0x1b1622c86b48d87 0x150c2a381a50999 0x9b40cd81888d8f 0x1a942c546c984e2) (w 0x1a9a2c5c2e10006 0xba210bc2170432 0xcf4243421986e6 0x19fc0b046a58916))) (q (q (w 0x1b2e18882fc8cff 0x11a623482e708d5 0x151a235c40d0cc1 0x4ca330c543034a) (w 0x89413646cd8176 0x1b4628d853a8d9f 0x162a369c4470865 0xf9236ac323064a)) (q (w 0xb1416c46d78822 0x121c0a9837e8db3 0x1b6e17382e5090a 0x13fa36ec34309bd) (w 0xe0c2c546df8976 0x107417443838716 0x12ac27f46e18846 0xa1416e853d03e2)))) (q (q (q (w 0x1b0620d86c08dc7 0x1b7210cc36d0431 0xdb627f84f7039e 0x4ca372c05f0269) (w 0x1ac09a46e781ea 0x1bae1b184788dd3 0x122376c05f026d 0x12fc25240498096)) (q (w 0xd7c23d46ef82fa 0x1bce22a84768de3 0x1bd60bd828b04dd 0xb8237bc44708ed) (w 0x9407345918b22 0x1bee0aa848a8df3 0xf9237ec2ff07c1 0x122237fc3e10042))) (q (q (w 0x1bfc37e47018276 0x8c010826e8dfb 0x1c0e20886c68dff 0xf42382c4110909) (w 0x314099470785e6 0xd0c19f84848e13 0x12940cd85488e17 0x5f4252470d8986)) (q (w 0xb82388c4c30e1f 0x8c17e458d8b1a 0x12a2389c4a3094a 0x150a32dc4a30cb6) (w 0x104437e47158976 0x1c6601280788e2f 0x133238dc13b0915 0x1c7e2a4871d833a)))))) (q (q (q (q (q (w 0x11e2170c58f05c1 0x12ec27b458f888e 0x1a3e049868e8e43 0x1b6a37ac0cd0de9) (w 0x119434246db88c6 0x159e2b380028d0b 0xa2b4c5690005 0x159400145638ac6)) (q (w 0x15962b981608007 0x5822b9c57502c1 0x15e40b045758aee 0x15de2d9857c82c3) (w 0x158a2bcc5b30afd 0x16d42b945638b6a 0xe2d880028ae7 0x16322bac5b10ae9))) (q (q (w 0x167c2cc457d8b62 0x159e2cf85668aff 0x15c2170c59f05c1 0x16242b445718b12) (w 0x16260ce866a8ad3 0xb822c6c3450d09 0xd5a2ccc3f707de 0x167e21c83d70262)) (q (w 0x73c0b184cf09fd 0x16ce35e85b189be 0x13ac2ac82cf0a71 0x16d615d82d8859f) (w 0x19fa335c3090cfd 0x1b22258c4af0962 0x137a342c0070136 0x1c8e27b84ff039e)))) (q (q (q (w 0x4dc06180bf0ad1 0x1c9e161856a8e4b 0x1b8a394c5250e29 0x26c1d144838906) (w 0x1cae0a984888dc7 0x166a396c46506de 0xa1416c459b8ad2 0x1cc625d836c8e5f)) (q (w 0x13fc399c1f105b5 0x106c39447358976 0x1ce61c786d48e6f 0x7c42ae84d309f9) (w 0x1416282855a8e77 0x146c22782c50ab5 0x1cfe05a83e68e7b 0x1b523a0c01b0015))) (q (q (w 0x4d2176c2f505da 0x169425b42f581ee 0xdfc24245a58ae6 0x135c26a867e8e87) (w 0x1d1e25d87128e8b 0x151a3a4c38107c9 0x1d2e2ad82730a32 0x2c2342c0a10d09)) (q (w 0x1d3609481250122 0x11d23a7c01d07d1 0x65c25b447586c6 0xe9a3a8c53b0a6e) (w 0x1d4e1f383e10136 0x155c2ad81c309b1 0xd6c2be85ab0a36 0x16ac26c457d88f2))))) (q (q (q (q (w 0x1d5625e84a28b57 0xc3c27b475785ee 0x52423b47598626 0x1d7606883e68eb7) (w 0x1d7e19a833306a1 0xf441ea80890725 0xcae19d832a8ec3 0xd541a88037064d)) (q (w 0x1d8e15e8558806f 0x16a23b2c2eb07cd 0xc4c25247678ad6 0xbec1f347698952) (w 0x1db610c84888ed7 0x14023b7c2bd05b5 0x30c36a450189a6 0x1dce299855a8ee3))) (q (q (w 0x1d1414181ff05ad 0x15742ad85210a3e 0x147e26a84e885af 0x1024243452186ba) (w 0xc3c3a947758eda 0xbdc3a9477785ca 0x12ac280477985ca 0xb8c25e87228a03)) (q (w 0x123e24785068ef7 0x117e230845f05d1 0x1cd4283c35908f1 0x15d42c081aa8e6b) (w 0x128c01181868357 0x8fc1194187894a 0xb722c0c27104de 0x9cc2a2477d84e6)))) (q (q (q (w 0xe3405f83d68eff 0x1e0e26282e88f03 0x1e1620a840b05d1 0x1c4a3b5c0d50ed5) (w 0xba23c3c4a30622 0x1b0a213c427083e 0x12ec38a87898786 0xef419e86468f17)) (q (w 0xb9426286c28c8f 0x1e3e15e82d88f1b 0x1b0a3c8c51d0aad 0x9c23c9c2e5062e) (w 0x1e5e06987958456 0x3ba3ccc2890a8d 0x59429640298052 0xe1c39c479b899a))) (q (q (w 0x1ce61c48706870f 0x1dea3ccc5270f31 0x2e4099479d862a 0x80c2b985848f3f) (w 0x29e05380a28407 0x15aa2b9c51b0ab5 0x4da2c2c1fd03fe 0x8dc11047a1818a)) (q (w 0xb842d785228f47 0xce619c86b88a47 0x8f611e83b30a45 0xece1cf80d307c9) (w 0x8f62ae823d0aad 0x13fa291c33b09ed 0xcec2d845af833e 0x148e29187228677))))))) (q (q (q (q (q (q (w 0xe9a19dc33b0d79 0x139c16e45b1876a 0xf4a273c47b0a7a 0xe241e843d38712) (w 0xba41a184f687a3 0x1af625d84a28d73 0x15123d2c3bf0a59 0xd8c27747a7849a)) (q (w 0x7c04d800a8f53 0x181614286048137 0x12d625984b50e89 0x1eae07c80fd0ad1) (w 0x1eb614082c105b1 0xb0416c823b0ab5 0x7cc0fa85648477 0x3ec07f85668f5f))) (q (q (w 0x119423182e88f63 0xadc13f82d88f67 0x7cc0fa81608f6b 0x1ee603781ec8f6f) (w 0x7aa3ddc20d03d5 0xef435a47bd840e 0x7b435581ee8d6b 0x1efe10681ec8d57)) (q (w 0x1b8a3e0c1790949 0x41409146e3876a 0x24409447c38152 0x6740c54091824a) (w 0x1f1e0bc81e88f8b 0x9e434084190bb1 0x1f2e0b581de8f93 0x1b1a3c4c7890a85)))) (q (q (q (w 0xf9a3cdc6c30f36 0xf9a04dc3e10136 0x26400547cd8b62 0xf9418882fe8f9f) (w 0xe761ce831187d2 0x1dba0dec1bd0d4d 0x60413747d18402 0x1f263e485fe8fa7)) (q (w 0x9b23eac2fb0951 0x6240b2819b0466 0x1f341f447d78b02 0x5c40b686a68fb3) (w 0x5c610d825882db 0x1f6e18d831307cd 0x12a23eec3eb0ec9 0x14e23efc01b003a))) (q (q (w 0x12ec25247e18a36 0x1f960ea81688fc7 0xd523f3c3c30a8d 0xd9c27747e985e6) (w 0x1fb603581368fd7 0x170a3f7c16f03bd 0xd8c23d47f186ce 0x1fd615e82a28fe7)) (q (w 0x7ac0f480410e81 0xacc2a782308e83 0x1fe619f84de8fef 0xbf23fdc4f909fe) (w 0x66c0f447fd8ed2 0xedc1d147ff833e 0x9e01380e89003 0xdf2401c3e70745))))) (q (q (q (q (w 0x10142e7437d85ce 0x10142eb48058bea 0x1f6c26748078c52 0x202e10c84fe9013) (w 0x11ea406c17f04e1 0x11542f5480f86ca 0x146c31e4811888e 0x1f662a787d89027)) (q (w 0x11b624386a508d9 0x205615980990fed 0xc8e19283230705 0x1ffa40bc2b103dd) (w 0xd1402c48198556 0x1a8640886a09037 0x20762a784950949 0xdbe1b7837505d1))) (q (q (w 0x207e00c801f03d9 0x15142a3831b0e39 0xefc172871e9043 0x19aa38fc8210a5a) (w 0x6fc0c98239066a 0x13ac2ac855709d2 0xdf6172837c89d3 0x6da335c1e304d5)) (q (w 0x58c3ff81ed0086 0x13aa0cdc19f0336 0x8643bd47ff895a 0x12ec27c482385ca) (w 0x209e10c8484904b 0xbfa414c37705d1 0x20ae1d38753000e 0x694416c31b09a1)))) (q (q (q (w 0x130c252482f8a82 0xbf400383a28987 0x20c6011809a8747 0x8ca419c1d10d35) (w 0x144e12185130142 0xdfa41ac2f30939 0x121441bc2e505ce 0xe9c17282fe9073)) (q (w 0x20f6121826a9077 0x20fe1f083130df9 0xfd631683f50bb9 0x8ca420c04303d1) (w 0x266137826b0132 0x7b2119c2ff07cd 0x1b8433c48419082 0xaa4135484385c6))) (q (q (w 0x6740f648458132 0x131c3fd48478346 0x1e7e09e879e9093 0x122a425c3630c05) (w 0x18c2b4484d8d7e 0x103c35a484f8b22 0xb8c17384288d6b 0xf6e1ed86e28853)) (q (w 0x2032371c2c70f85 0xc543bb47c381aa 0x203620a87788eef 0x372424c1631091) (w 0x1f6206dc0db000e 0x53439740dd8aa2 0x1d3e00c874e8e5f 0x1f123ecc17f0b01)))))) (q (q (q (q (q (w 0x16e2428c0230942 0x7240db485386ca 0x137a42ac1e91082 0x168c248485785c6) (w 0x168e25587fa8923 0x21660c081770d35 0x216e420807103d9 0x133a42ec01904dd)) (q (w 0x1da426844cf90ae 0x11242e044d1894a 0xb9c1db874290af 0x1d9c25c474385ca) (w 0x217e25d85448ecf 0x21862a2824304d9 0x18de31b84ad0c89 0x191631984ad0c7d))) (q (q (w 0x129a3fec7fd0951 0xd1c39144a785fa 0xc74017486389ee 0x219e068826c90cb) (w 0x5a2434c4650d7d 0xee4296486b8446 0x21be28d864090db 0x14e23cdc3c30f35)) (q (w 0x88c1594871895a 0x21ac1364873858e 0x164200fc01f02f6 0x6c42e48758b0a) (w 0xc5c18a854890bb 0x8b4111852c862f 0x21de0bf81ee8a5b 0x1fea439c10910e5)))) (q (q (q (w 0x34c13644cf899e 0x21ee0c0826a90f3 0x151443ec7a50a91 0x12d41fb853690ff) (w 0x86c12d44b58e8a 0x220e07a85ea9103 0x61a442c1350cc6 0x40444141878976)) (q (w 0x31405c85d49107 0x222605a83e4910f 0x179a418c0051061 0x2ec303488b81ee) (w 0x2ec2fd488d8ba6 0x9722fdc8870ba2 0x3d43cf4887818a 0xefe1df852e8f3f))) (q (q (w 0x77a297c1f905b5 0x33c005488f80d6 0x15423340cb8196 0x1f92448c123023e) (w 0x18ca01ec043007a 0x18ca3f2c35505e6 0x224e0ef860102de 0xb8244ac1430bb5)) (q (w 0xb0439342e188a2 0x147e1b4851e8e4f 0x225e22984510b21 0x1bc244cc7270ab1) (w 0x114c17046f18802 0x128c187871285c3 0x5ce00981729137 0x211e252884709a1))))) (q (q (q (q (w 0x11da34ac06d0d29 0x1bc42b588970ee6 0x157a44ec7ad05b2 0x10942a3489f81fa) (w 0x228e0a4878e9143 0x16aa261c1790985 0x7243fd45758aea 0xde427e45ab904a)) (q (w 0x229e0a482d8914b 0x122c243846306dd 0x17a4454c72d0dc2 0x51409f86190b7e) (w 0x4ca30cc13b0292 0x1752455c2a504aa 0x1faa2eac1430c32 0xd9423c46198402))) (q (q (w 0x22b60b5825e8fd7 0x7b2457c7370431 0xdbc24548b180b6 0x22d6060855e9167) (w 0xc7618e831909fd 0x1f121b4c36910e9 0xa7412d47c58036 0x21d62bb8564853b)) (q (w 0x123245bc4c51015 0x106c24348b986de 0xdba45dc76d0837 0x22f62438489083a) (w 0x1dba45fc0c1026d 0xd0c17448c183f2 0x227a461c4fd0d3e 0x23162b2889f81f2)))) (q (q (q (w 0x19e245ac0bd1169 0x119436046798d82 0x159a463c4890916 0x12e2464c06700c6) (w 0x70c27684eb0616 0xde439541bf837e 0x13ae1de88c28973 0x1e0a395c2e10f6d)) (q (w 0x1e0e27e84ff09b6 0x1e0c1b8c3711051 0x84410781689053 0xa8c04587a29187) (w 0xaf439947a3854e 0xbbc1af83508e67 0xbbe2cb8591064e 0x165e15e827305b1))) (q (q (w 0x9ac420881f0f9d 0x1baa3e7c1810fa6 0x90c38f48cb888e 0x6dc0f448cd9042) (w 0x69438748cf9082 0x23460b5849c8e1f 0x1ba2469c14f0249 0x5dc04c48d58202)) (q (w 0x2366360848691af 0x22f246dc0b504dd 0x86446348bd82aa 0x9ec2f248dd88c6) (w 0x23861c4856091bf 0x5a2471c4470c51 0x190a472c2c70592 0x15bc08148e78dd6)))))))) (q (q (q (q (q (q (q (w 0x7b42fb456f8006 0x16c0b581db11d3 0xfc09341db83e2 0x23ae13a8564807f) (w 0x23b603280690add 0x23be0e881cb1049 0x17da478c03903c1 0xd8c2e448f38fda)) (q (w 0xf3c1aa48f586ca 0x23de1e1852c879f 0x181635686050ba1 0x1bdc23d83650b81) (w 0x23ee05d87ec91f3 0x213a47ec3cd0869 0xe3c1d6833100ce 0xc2421a843705ea))) (q (q (w 0x3dc224847908ee 0x4ca184c63d0be2 0x16ea1c7c47711fa 0xcaa224c5cd04f6) (w 0x2d43f6432b808e 0x23f622385c0909f 0x189247fc3c70d1d 0x9ba480c5f301ee)) (q (w 0xb142b947cb8f96 0xe3e080838e9207 0x1f2e09b80b50f95 0x4d2482c2150549) (w 0x5f404c490781ea 0x1d8618187608133 0x24260b5827304dd 0xb7214fc29f03b9)))) (q (q (q (w 0x1522484c1df1212 0x3142fe490b8976 0x1c9c44b46178c2e 0x243e47f80f0921b) (w 0x24460028007022d 0xe3a073c0ad01cd 0x131c33a438f888e 0xa614580288ceb)) (q (w 0x1aba063c56d018d 0x14b42a3428b83f2 0x10dc1c384348adb 0xa442938546870f) (w 0x245614881689227 0x1fea46fc8df0be9 0x188a27cc4f903a2 0x149c42f4917888e))) (q (q (w 0xe161c2858a9233 0x170248dc1c502d1 0x21c431f491d8fd6 0x185248fc6330c76) (w 0x2486306861110e2 0x248e23d86f310a5 0x16da492c4050c29 0x11e41b285cd080a)) (q (w 0x215c429492788ee 0x1a8423b485386ca 0x24942e9485788de 0x24a62238926924b) (w 0x11dc23c83630c99 0x52c2f9492b88de 0x2c20a5c4750bbe 0x11d608f8125078a))))) (q (q (q (q (w 0x24a447e8807101d 0xcf4233480f924e 0x24a63688640924f 0x190a04cc1650131) (w 0xf7436549299252 0x3dc30446cb8042 0x4d4442892d8bce 0x32606486ce925f)) (q (w 0x344433851507c9 0x3ac1dd868e8d9f 0x1a3e068886707ca 0x17aa0c4c0230311) (w 0x1f2a498c6e70c9e 0x68c25247cb80ba 0xfd430e417d82fa 0x24ce28d865687eb))) (q (q (w 0x21920a5c14b08ed 0xa244304865834e 0x1d0e1da874290c3 0x22a245bc2e5116d) (w 0x57c0df48a9829e 0x6fe18a879282bf 0x1f3218ac20f1051 0x5a23c9c74f003a)) (q (w 0x2ec37347cd8392 0x17040a085d68dcf 0xdbc370848a8283 0x1b8645e845908b6) (w 0x1076243841d0ed9 0xf541e982f30c41 0x24d61b387e89053 0x134249bc22b0015)))) (q (q (q (w 0xfcc30549398302 0x1b4431b46078c0e 0xfec2ed46378a7a 0x24e42fb493b8c36) (w 0x24fe3e785f6927b 0xb2267c4cf0d35 0x18dc494402d863a 0x176c37385ee863b)) (q (w 0x179a30dc61b0c1a 0x189231bc60b0de6 0x133a373c6f70a9a 0x67446748339066) (w 0x1cfa467c7fb099e 0x20142f6473f85d6 0x235e0b288d6900b 0x1d22274c74509d1))) (q (q (w 0x20c4138474587d6 0x116c41182e88e93 0x1441a4445988b2 0x181e303861480a3) (w 0x184a494c22b10f1 0x2506308860d1266 0x21e24a1c1771081 0x12b43f04945845e)) (q (w 0x1014324864d0bc2 0x34c2bd4947863a 0x1ec02581588af7 0x1ac0f0407b80fe) (w 0x176c49985e080ff 0x174a0acc2850bbe 0xaf4397414d829a 0x1fcc30885df1267)))))) (q (q (q (q (q (w 0x11bc0ac89469293 0x8ac06986c882b3 0x252e20285dc928f 0x25220acc54f02b2) (w 0x16124a4c1590292 0x1644239876f0f5a 0x192c15e851f05ae 0xff420089250c9a)) (q (w 0x56623781591292 0x1fca239c04b11a5 0x1544312464b8292 0x193632581490dee) (w 0xb8439387b705b5 0x247a469c477112e 0x142c10a886704e6 0x3441f283810c7a))) (q (q (w 0xfcc1f588130c3a 0x153c0ac864d1027 0x7040a482da8c9b 0x114429b85590962) (w 0xc742b9828108a6 0xaf4320886f0c6a 0xc7632689410c96 0x146c16c82bd0c25)) (q (w 0x2842c046418a66 0x204c0ac464d84e2 0x524373431d863a 0x1b4025807c8dcf) (w 0x192c3734813829e 0x16143be431d863a 0x147c0b5859104de 0x5243d684ad0d1a)))) (q (q (q (w 0xbac20083fd0c66 0x187406883eb07ce 0x18ec0ac831d07e6 0xc760fc866682b3) (w 0xfac1f983e50c39 0x192e04b800a8a3f 0x344492864f100d 0x53c08f4667816a)) (q (w 0x5660ac863e8dcf 0x1d1623b87450869 0x5dc12380e50531 0x25141d982710146) (w 0x396069822f073e 0x8be09980b50e89 0x49a14cc3bf0a2d 0xed411943bf878e))) (q (q (w 0x1872119c3a705ca 0xf1e37b83b587e6 0xc242fb48078c46 0x3de07b85f08613) (w 0x21be4038811045e 0x7dc35182730f95 0x138448b857c8d47 0x49a2bec40107fa)) (q (w 0xe9c1dd82c9076e 0x1b241f2802910d6 0x178402580d1029e 0x1a8c2be80090b96) (w 0x17dc37b83eb080a 0xa6437880702b2 0x5a21ddc06d0f75 0x7ac0bb857d840e))))) (q (q (q (q (w 0x2d409b805b03de 0xf9441d83e68b97 0x56437b83eb0b96 0x6c443988070012) (w 0x188c2a7886f0052 0x17ac35089028053 0x1a841da84768b97 0x251c00543b588de)) (q (w 0x1b2601483c70d47 0xf9c16e81f10d2d 0x9cc06986f707d6 0x1e540bb88091252) (w 0x1b241e3800b01a6 0x234a014c02902b2 0x1eb429b8283095e 0x188a257c51b0da2))) (q (q (w 0x2d447940298052 0x8ce11983108d2f 0xfcc37b43118cce 0x199c08087448d93) (w 0x1b2430e86f7088e 0x250a364c0290c1e 0x23542fb47cb8416 0x20ee072800a900f)) (q (w 0x14dc2ac81c10961 0x146c15e876f0f5a 0x11ec23b833508a2 0x189c304862110df) (w 0x240e30e83f310e7 0x247e105817703d1 0x1eb42b984010e55 0x250615e84af0ede)))) (q (q (q (w 0x100422982830cfd 0xb642ac81c107fa 0x1dbc43787ad0ae6 0x1824310851b057a) (w 0x21be01486c90c4e 0x1edc469857f0ec1 0x1dbc22887ad03ea 0x18241f9847b08ee)) (q (w 0xc0c24e47618a06 0x1702181c4b10cfe 0x5ac18181fb1026 0x7ee0f883591082) (w 0x175c0fd865d0015 0xb6439782730506 0x1a8422984510f5a 0x11bc23b847b0ede))) (q (q (w 0x1d842fb81fb857a 0x1824310861d07e6 0x1e8c0ec83028cbb 0x114416c81f303ea) (w 0xcd415e876f0f5a 0x140c129847708f6 0xb842ad41d98c42 0x1eb416c87b70a66)) (q (w 0xc0e20082bd0ede 0x76630485f703b2 0x2024269867309f5 0x14cc333855907ce) (w 0x1dbc45383eb03e2 0x20ec3e582bd03f6 0x1824437865d03b2 0x56401486c90c42))))))) (q (q (q (q (q (q (w 0x14dc28085588053 0xcd62a8802883f7 0x1caa27dc9410bc1 0x1406306876f0f5a) (w 0x156c339c2bd0c1d 0x2504307455b8c82 0xc0e18186128c83 0x156c18186410a01)) (q (w 0x213c3eb43038802 0x11042fb843f0d0a 0xc04469450188ee 0x12ac29e833b0506) (w 0xd6428087ad0a46 0x17dc014815908f6 0x13ec3244301866a 0x15ec3eb80d1124a))) (q (q (w 0xfac1f984050c3a 0xa423785f70602 0x134c44c4301866a 0x12ac18584f7112e) (w 0x146c36885370506 0x6e444e433b86b2 0xb640f88283119e 0xcec30982bd0ede)) (q (w 0xcd4180847b08ee 0x3443b2430182b2 0x1a0c2c985dd006e 0x10ac2ad847108a6) (w 0xfac20083fd080a 0xcd418083f30c3a 0xa6014854d0052 0xde005810510ad)))) (q (q (q (w 0xa4351867d0769 0xcd62e586268603 0x11bc18081090612 0x199c30e43018052) (w 0x189a184c3f30a3e 0xcee37b8621095e 0xc2430e809f0621 0xc042fb833b07e6)) (q (w 0xeec49143018052 0xc0401480450212 0x19ec2e5430982b2 0xa6c23783c70c4e) (w 0xa418480368677 0xfcc34485e8806f 0x178439e88048613 0xc241f280d10bae))) (q (q (w 0x114084874103e2 0xc04014846f0012 0xc2601b840507d6 0xc2419d864b07c9) (w 0xde01b83eb0052 0x2044237822f0669 0x27c1d4800b0212 0xde01480f3006e)) (q (w 0xc2601b86f71205 0xc2411980d1101d 0x11418083bb0012 0x1872180c1590052) (w 0x2418083f30622 0x1bdc4394301806e 0x27c28f4037806e 0xc0401b800b0c96))))) (q (q (q (q (w 0x11542b940378052 0x43c088800a8603 0x42c37985f08613 0x88428d81fa8623) (w 0x8dc0f881930376 0xa9416d82a705b2 0x18dc23d8359057a 0x2c041810708de)) (q (w 0xc2407982530622 0x7c43be868e820f 0x17dc1dd874102b6 0x18741f5894b0606) (w 0x42c022846f07e6 0xfac1f9861d0af6 0xfcc30e857b0016 0xdc184810707d6))) (q (q (w 0x153c01bc02902b2 0xfcc37b865c820f 0x56e08380370c3a 0xdc08386f703b1) (w 0x886223874483f7 0x56c01480f30cce 0x7ec083803703b2 0x8843b7860883b3)) (q (w 0x7ac0f888f90cce 0x2c02080450776 0x7640ad802901e6 0x21e2083c10702b2) (w 0x27404f83b30532 0xdc014815b020e 0xa601b854d0926 0xa201bc3bd0df9)))) (q (q (q (w 0xe341c240298292 0x27e0038792813b 0xdfa083c0d30739 0x11421f4159837e) (w 0x1c3c04c415b8d56 0x76607080d68133 0x17e20fdc79b0d8d 0x88630185bb0fa2)) (q (w 0x1e1a14cc2f907c5 0x66442443038976 0x61c25d84a50333 0xc262098486830f) (w 0x12ec29482950a91 0x121a188c7150e1a 0xc3c1f043358f66 0xe1604a80b08677))) (q (q (w 0xb721c6c1f90c75 0x10d4311439d83e2 0xed642a84fc8753 0xf9a1e3c06b1125) (w 0x151a1f1c01d0032 0xbfc28783e703b2 0xea20ecc7310dfa 0x24c405a83e50702)) (q (w 0x183c220813b1106 0x162413843a98a9e 0x10161f283e70a2a 0x1d2222ac0d50015) (w 0x11541f2800b0a2a 0x4fc2dc43b38766 0x4f42ee4455828a 0x11be09f85f0827b)))))) (q (q (q (q (q (w 0xedc1f280b51262 0x153c30783a908da 0x6435588f28753 0xe7c06b80051062) (w 0xc4c3ed83e1016a 0x12040a8836d0f66 0x11b62a783a90276 0x118c23682190915)) (q (w 0x17c2e0446d8752 0x2d4238c64f026e 0x4ec1d48153095f 0x88435682d889ef) (w 0xc4c3d94221857a 0xf9c28782210a86 0x5440a984f707ca 0x11b42a783a90276))) (q (q (w 0x11b608084348443 0xc3c1f083810c46 0x1104110848b0f66 0x8862a7860f0752) (w 0xdb43d984af0fb5 0x122c09d848102a6 0x11b2240c4630432 0x193c05a83e50702)) (q (w 0x17043e8862489ef 0x4ec0a984f789ee 0x13ee1d484810882 0xe0427b846d0281) (w 0xc3c33883e101a2 0x13ec245836f06fe 0x88423284630882 0x153c30783a90902)))) (q (q (q (w 0x18fc49985dc8283 0xdf449342218c5a 0xaf439d866c86fb 0x1b3c14784048753) (w 0x1a041d4446381a2 0x1196080822e8753 0x247430f446d8752 0x1ccc27e448188da)) (q (w 0x20fc1db84670686 0xdb422084810e62 0x1012240c66506fa 0x1a5a202c665095e) (w 0xedc1f38783040e 0x1e6441f82ff02d2 0x101439884c7098a 0x199424083b3000a))) (q (q (w 0xdf60a0837d06da 0xea415e8605114d 0x17dc0f883c68753 0xd0c0db87bb09fa) (w 0x119c18a800507c6 0x20fc1cf83b703b2 0x53c1d48731098a 0xdf4234854f0882)) (q (w 0x1e20ecc36d0282 0x244408b804110ca 0xa5412382451122 0x143c2338547068a) (w 0x131c41f839f076e 0x153c22083a90e62 0xdb40a0837d08d2 0x9ec45141d983b2))))) (q (q (q (q (w 0x11b430f85fd0c52 0xc5448a8546873f 0x131c41f83b70a1e 0xdb40ec839f0e62) (w 0x7660a0837d0882 0x2d432784790c3d 0xcf423383b707ca 0x50422081d906b2)) (q (w 0xe7e0a4862c83b3 0x7621d4c1490c3d 0xc520ecc141073e 0x118c11043b3876e) (w 0x20fc1d98168878f 0xf1c39884c70f32 0x5041be81d906da 0x5240a185d886db))) (q (q (w 0x34438a82208767 0xedc1e183e50dfa 0xdb419e837708ce 0x7661be814103b2) (w 0x18b423286eb0c49 0x764220862d0292 0x5062a7860f0282 0x163407280170015)) (q (w 0x6a430081ef00f2 0xa9c3cf85f70b8e 0x17c402d806b00be 0xaf444283450226) (w 0x177435f87b31106 0x1044209840f08fe 0x18b40a0854f08fa 0x39609f85ea802f)))) (q (q (q (w 0x18b420787b308dd 0x4f40a185ce8227 0x5040898016827b 0x11041f5875a802f) (w 0x153c30780170282 0x44e2938714802f 0x229a0a0c3810da5 0x7820ecc4770ee6)) (q (w 0xa3c433422182de 0xd161f18718867b 0x1bea1b6c3630c49 0xbe4235437d86ea) (w 0x52409f85ec878f 0x118e30282dc880b 0x1ee2232c2850bad 0xe0421944678306))) (q (q (w 0x524305446987ca 0x11b61b1863a88d7 0xbee17d81830951 0x2a236c46d06a9) (w 0xedc01b447d8362 0xede02f85bc806f 0x9b223fc1490c61 0xdc41543db87b6)) (q (w 0x2a01bc0170dfa 0x120613887c301a6 0x12be42f84bb10f9 0xda27bc01910ed) (w 0x106c10c40378d8a 0x7ac2fb441b8f66 0xf6e1ed851689f7 0x216a00dc01b0315))))))))) (q (q (q (q (q (q (q (q (w 0x1f140f545018316 0x1f9430e450f83d2 0x4cc327888a8a2b 0x13b40e187668a47) (w 0x6404f41c389de 0x27e0d781d48033 0x21b20eac73f06a9 0x13b638a890b0492)) (q (w 0xffe1ff84030b21 0x20722adc2490529 0x24fa0ccc4bb0332 0x14bc16c827303e2) (w 0x20f42a3452f85b6 0x12543fe45898512 0x1f4c3e781c509ee 0x13ac24541c58302))) (q (q (w 0x896112887889d7 0xd5227bc0d30d31 0x136c028458d80d6 0xd6c222847880a3) (w 0xb24029809e8b27 0x172e1ee8548813f 0x6f22ecc7db0999 0x21401c80130322)) (q (w 0x4dc09a81df03ba 0x73c36f41918472 0x65c3b341bd8e42 0xb740c882da83bb) (w 0x178607981388323 0x24da16bc2bd05ad 0x17a6137826d02fe 0x10d22f6c1810951)))) (q (q (q (w 0x82c2fb46138712 0x18de14989148c4f 0x152a320c21b0c21 0x7bc2fb454b8522) (w 0x192e0a188fa8c93 0xf5a32ec82b0741 0x148c30446678712 0x9ec44345239262)) (q (w 0xbc6178849a8cf7 0xf5a24dc1430d99 0xd3e21c8139069e 0x107642187b30839) (w 0x13fa33ec0b5026d 0x1ac0c844bf897e 0x2ce1e280b28cff 0x15221e2c2450f4d))) (q (q (w 0x7a22adc5430ab6 0x8c200dc1eb0036 0x108c1be40a18142 0x6560ca85a483d7) (w 0x14ea1bec1510839 0x9ec16c427d84fa 0xce019856e883b 0x40a030c0610321)) (q (w 0xfc42c841038116 0xd742c8442387da 0xbcc1ea435d86c2 0x169615e855c8adf) (w 0xda342c51b0aad 0x16d201bc7050822 0x4fc2f945b5827e 0x1a3e0a282dc8be7))))) (q (q (q (q (w 0x1a2234bc7df0d0d 0x113c2f84699827e 0x1ab613d86148d47 0x197e30480e50cbd) (w 0x1b1e31281010c21 0x4d2364c3370ae9 0x9d413b82b9118a 0x4dc16e82db0182)) (q (w 0xa9415b85648d9b 0x23aa367c131116a 0x4cc12d86d3913e 0x19403482170d9e) (w 0x1b3415c8277042f 0xdea366c2db05ba 0x1dc075437b8db6 0x228406c407781da))) (q (q (w 0x68c42040ed8822 0x98c111822d10fe 0x16c33e46cf84ce 0x1bee03686650de7) (w 0x1334172831b0ad9 0xc6e111822d10fe 0x88c48f857d03d1 0x23dc41c852c899b)) (q (w 0xc6c0e284110a8e 0x1334111822d02d2 0x1b3c13381b104c6 0x7ba0e2c06d0df6) (w 0xecc3f646cf855a 0x1bee05a8937019a 0x99c37d86cf0bed 0x1bee49b826310ba)))) (q (q (q (w 0x1ecc396815311b1 0x199e17986668e1b 0x231c386834100b1 0x132c09d813d08ea) (w 0x17dc18d87ed02c6 0x1b3c25482af108a 0x2d4111822b10fe 0x84066885d04ce)) (q (w 0x125449b82630df6 0x106c4634059845a 0x17dc3f6813b027a 0x8b443f84c50d9e) (w 0x217413380b50446 0x16449b8263019a 0x6c426640598df6 0x1e1421380d88683))) (q (q (w 0x3c41bc802c81b3 0x4ec09e8405091a 0x17434c85b8805b 0x13d42428405026e) (w 0x188a02ec1f1041e 0x174016813301ee 0x2d42a388f711fe 0x21fc2638169000a)) (q (w 0xd0411682230bee 0x1544133805904c6 0x3b420287ec805b 0x2d4115802d0f4a) (w 0x1641a085f7000a 0x88c1338263045a 0xc5433287ec805b 0x151c07680d905ce)))))) (q (q (q (q (q (w 0x14b202ec005016a 0x13402e88f7077e 0x17dc1578845005a 0x8b443f84c702d2) (w 0x98c1a082230456 0x7ba016c26700b2 0x71402c81b104ce 0x1232026c5f700b2)) (q (w 0x13c02580d902b2 0x1408487b3024a 0x2284212890e80bb 0x132c0d3805d027a) (w 0x23dc24340d98276 0x17409e88a1084a 0x21fc06c831b0982 0x164111822b045a))) (q (q (w 0xb6131813b005a 0x47c05780df0ad9 0x101433281090096 0x16409d802d0766) (w 0x213c026402d84c6 0x18ba016c2a9005a 0x9b2026c8f50fe2 0x17da02cc0b5120a)) (q (w 0x107c14a405d840a 0xc54292872910be 0x6f206cc16302ce 0xd9c1aa40df915e) (w 0x3c6144891881db 0x89c29383db0f31 0xa3c33b40f78512 0x16602c813282b3)))) (q (q (q (w 0x9ba0d3c4a10e39 0x1a7c41341c5805a 0xfcc23b426385d2 0x30c08d8032852b) (w 0x17c3768075010a 0x71413540338dca 0x46e26384fe80eb 0x5ee0bd828d00e9)) (q (w 0x41a064c2870191 0xb8c1e34107800e 0x51e0a387ea838b 0xa218ac2e506f5) (w 0x59c25740298a62 0xc5617383148637 0x209436f80d90ff1 0xd060f888b081b3))) (q (q (w 0x175a1bdc51107c1 0x1ef42fb43bf8176 0xf6e0bb85f6878f 0x12a20d3c313034d) (w 0x53430543e1892a 0x106e13c82d8829b 0x48e09d81230279 0x107e2eb80b90bf9)) (q (w 0x109e2e982850c29 0x68e3e081a30f8d 0x1c2257c4a10a91 0x17e2265c0070012) (w 0x9ec32145118d5a 0x9ec3c7452d8c06 0x19de05b81368adb 0xb1615e82c50bcd))))) (q (q (q (q (w 0x1ae22bec20b0af9 0xd5a323c3bd0c8e 0x1b042a4469f80b6 0x1ae61b186108d5b) (w 0x234208dc20b0235 0xd7c44b46cf8956 0x159237dc47708f6 0x64c2ae823b0382)) (q (w 0x6aa11dc2db05b2 0xa9415180390376 0x1c6619b84568e1f 0xdd646383750e19) (w 0x1afc1b783790629 0x1e2a18ac72d109a 0x22821b7c4bb0c8e 0x1abc31f4647851e))) (q (q (w 0xcc16d471d8c02 0x3bc12380e88067 0x1cae441892c8e43 0x175a396c7c70bed) (w 0x5142dd472f84f2 0x1cce0a285c08b77 0x1cee23b885308f5 0x1b7a39ec5030f19)) (q (w 0x53239fc825067e 0x11ea0a6c2dd0cda 0x160c0d6474587e6 0x7ae0f586c48b07) (w 0x16da2e4c1450b91 0x1d260a1814506fa 0x4923adc85903d9 0x2402580b10496)))) (q (q (q (w 0x1860fb80608097 0x2c630e849b0bb9 0x126e2e088e10b99 0x9bc13881a510d5) (w 0x1d960a185e28ec3 0x1d9e30588c10c5d 0x39a3b9c0070fb1 0x6241f340e7850e)) (q (w 0x6bc10381e88313 0x804019428782fe 0x1aee0b286ba8067 0x1e2e3ef8183108d) (w 0x69625281a509a1 0xa04141853509d1 0x14d610085c689d3 0xba4187837b0ead))) (q (q (w 0x1e1439487150e46 0x122a187c4bb0e7e 0x16bc2a4437b8822 0xe5c37e44c7898e) (w 0x104410c83730b5f 0xb9420585ae86e7 0xcee19d86fc8b5f 0x842c082ad04e1)) (q (w 0x12541f087fd000e 0x168428e848e87c3 0x123e19285670daa 0xc522d0c6cb0ab5) (w 0x7a42fb431582a6 0x1e363da88c483d3 0x22ec22d86790d89 0x13ae275848888b7))))))) (q (q (q (q (q (q (w 0x9b233cc1f90cfd 0x2fc1a7467f851e 0xd8c1e740bf8716 0x8fc08a434f8fe6) (w 0x16ae25d85aa8d8b 0xa23c9c1810f29 0x20b23cac17f0302 0xaf4297479b8822)) (q (w 0x1e8e0b588868f3f 0x1e9625d889b0dbd 0xa76099829d05b1 0x15f2233c467094d) (w 0x129e43d87cf044e 0x14da3d3c8ef0595 0x153431e47b98a36 0x153e2a7863c8a9b))) (q (q (w 0xcea3dec1f70b6d 0xe5e2428827072e 0x1f0610081450edd 0x1e3a3e2c1811081) (w 0x1bb23a5c2bd0e96 0x1a0a0eac05f03aa 0x1fd2221c443088a 0xfec31444458436)) (q (w 0xf541eb83890bae 0x1f1e05c85dc87f7 0x1872289c51307c9 0xf4e1f5841107a6) (w 0x1b8a3e8c05f1269 0xb1c054811f1036 0x1b82371c167020a 0x1b8609e84550276)))) (q (q (q (w 0x141615285050869 0x44e0de811302d1 0xd8427782d50a79 0x14a445044b38966) (w 0x1b42fb47d98522 0x1f960a285c48fb7 0x15d2280c5010bed 0x50c2db47eb8382)) (q (w 0x1f0430447f1828a 0x1fe62f685f68f83 0x2fa322c6450c75 0xbb41a940bf81f6) (w 0x126036804885db 0x18f2036c39b0c79 0x149c31e4227844e 0x145e28b863c8737))) (q (q (w 0x1252293c5030a55 0x143431e44958a06 0x8c628182308a1b 0xe821d3c503074d) (w 0x140c1d243a18a06 0x14ae2818552874b 0x18f2116c22d0c79 0x140c36145258a4a)) (q (w 0x1b0e28187528aa7 0x18f2394c7290c79 0x140c3bc47378e6e 0x6fe28181be8ea7) (w 0x18f23bbc5030eed 0x140c40647798f32 0x1f5e28187d68f33 0x1e222c0c5030b01))))) (q (q (q (q (w 0x140c38f47898a06 0x201628188cc8e3f 0x62404c50311ad 0x140c32640198a06) (w 0x8ce28182328c9b 0x18f204cc5030131 0x140c0fd4017802e 0x13b628184ec83f7)) (q (w 0x197218dc5030635 0x140c436465d8a06 0x3c6078863c901b 0x21fa06cc0d90c79) (w 0x37c31e480f8a06 0x16c628185b081bf 0xdba07bc0f70c79 0xdcc31e436f8a06))) (q (q (w 0x1dce281877286e7 0x18f2050c5030141 0x16bc31e430f861e 0xf8628183e08b5f) (w 0x18f2253c4a70c79 0x44c31e4397872e 0x140e489863c8227 0xb6a0f5c1eb1179)) (q (w 0x159415c82a10376 0x95613b827504aa 0x144a0a7c14f0d21 0x194c19e80d10832) (w 0x1d0c1d342a1851e 0x168e2d185388a27 0xfa31ec3990aa5 0x6041f0403f808a)))) (q (q (q (w 0x1a4632e86fc87c3 0x18b41d986f707d6 0x1d0e311833d006e 0x12c42ee82850a71) (w 0xb0c160862d06fa 0x156422386a30896 0x1d0c31f851b0d0a 0x1544311863309a6)) (q (w 0x12141f5827c8963 0x1a8c316837d0bba 0x188c28d8685088e 0x10641d9427d8aa2) (w 0x18b434883eb0dee 0x180413e863f006e 0x1b7415684d30962 0xb8c2a8862309ba))) (q (q (w 0x137c19f832f05ce 0x18dc2a344b18392 0xfcc2ab863f0a32 0x1c2c1fa862d122e) (w 0x12c430e873907d6 0x7242a884df0c46 0xe921fac63309a6 0x1b7426f843f05ce)) (q (w 0xe9602280090392 0x12c60e481b70a56 0x183c269851b0ec5 0x1a433b474387ea) (w 0xcf42b485dd0766 0x874228860105de 0x1fd42d282150436 0xcbc19f80370c5a)))))) (q (q (q (q (q (w 0xc421584df05c6 0x12c430781c9036e 0x134c0d4863307ea 0x14ac3a1863f0656) (w 0x162449c421d87ea 0x16041ee87cd09e6 0x16742f6809903da 0x10c00484950302)) (q (w 0x18fa021c1c90366 0x1254300818704fa 0x91c09187ec84fb 0x9c413580b501a2) (w 0x1fa091c4950ffa 0x1bbc3e6812302d6 0x6c419f85f704fa 0x137c26e82ab055a))) (q (q (w 0x14022852b0dba 0x12540e481a909a6 0x12041f04045843a 0x2a4093407f8302) (w 0x146c13d85388247 0x1f8c255863f04fb 0x180426e8495094a 0x6d40db82ad00fe)) (q (w 0x1fe10e80450392 0x146c09186a30aad 0x2c2d587cd0c7e 0x1fc0f181790306) (w 0x1b7426f84dd068e 0x6dc0da82b10556 0x7242698623008a 0x11143004045843a)))) (q (q (q (w 0x6dc30783a50086 0x7240d480450aa2 0x16aa021c21d0656 0x97a022c7e303c6) (w 0x1a8c2ae407f818a 0x1b74123803f058a 0x6cc0cd87cd048a 0x10c2a781c9036e)) (q (w 0x220c153412389a6 0x48c30485eb057e 0x1f341228247007e 0x1b740d981a90336) (w 0x153c2a681c9036e 0x89c335403f8086 0x1f2c25387cd099e 0x13742a781b3036e))) (q (q (w 0x7c446741238392 0x2d440185168337 0x180412c825d042a 0x14e429e851907d6) (w 0x214424f80090a9a 0x12ac279884102d6 0x153c0db84dd0366 0x48c0e484df05ce)) (q (w 0x183a01fc043007e 0x1fec0f881a98cda 0x72426e854f007e 0x66c0d4403f8086) (w 0x72426e81b3007e 0x180201fc0430a9e 0xfc139812304f6 0x3da01fc63f0086))))) (q (q (q (q (w 0x6a207bc0f10926 0x16ac42f81f104e6 0x6cc08d87cd0736 0x137401f84df067e) (w 0x48e021854f0392 0x7c4279877f0351 0x14091818b10aa 0x1f3407b839b036e)) (q (w 0xcfc2a781b30236 0x72426e803f09be 0x49201fc0430a9a 0xda2021c091022e) (w 0x1c642ac409186d6 0x17fa08bc51b0ae6 0x4fc2f241238292 0x62c45481228317))) (q (q (w 0x62e0e582ca8247 0x22e20cdc245052d 0xac3d980af01c6 0x38e09185ba8057) (w 0x38e07181430ba1 0x1a42091c45d002d 0x1d643aa41a98eee 0x58c0d7801a8367)) (q (w 0x96c0b9825882c7 0x83c029808082e7 0x6de0f8877c836b 0x1320e4c30b05e1) (w 0x2422026c3590dbe 0x9240b4420f816a 0x82c103890b0e2a 0x87647186308417)))) (q (q (q (w 0x89e3a383030e79 0x121a12fc44f0c25 0x9cc02c4297802e 0xb2e06a8772857f) (w 0x1782048c09108f1 0x11e2177c05b016a 0x5a178c5c311fa 0xb9c2308303874e)) (q (w 0x1a6c26d84ce8617 0xb8c3d9876c8657 0x166c1c942e385ce 0x15bc1eb83ad011a) (w 0x4cc01a806905e6 0x81404f432f826e 0x8161768354813f 0x59c144801f00e9))) (q (q (w 0x95e12b82dc803f 0x4da00bc017072d 0x5a2176c2dd0682 0xe8a00fc01f02f6) (w 0x3fc09a417b87b2 0x12542a7433d80ca 0xd061b884fc867f 0x1fc21a3c2010d1d)) (q (w 0xe4e09e8369862a 0xe6405343978766 0xbb617685f6814f 0x1e0a048c2d30121) (w 0x1d7c2c542d3840e 0xd5c2198439006a 0xe241fb83ef0daa 0xd3e1a781368747)))))))) (q (q (q (q (q (q (q (w 0x110a15fc2bf05b1 0xd7c1d2c33d116a 0x17da1d3c47b08ee 0x16a425b4115822a) (w 0xf7602a86e6875b 0xd361ea834d08f5 0x184a102c3590409 0x2437143d58882)) (q (w 0xc0e181880087c3 0x16e21fac8dd1175 0xa7c16d444580c2 0x1152227c135053f) (w 0x118633284518e92 0x124e43082890b95 0x18fa153c0f5054d 0x127e300860f0ada))) (q (q (w 0x1a32258c7dd06a9 0x1ba225bc6b10fba 0xadc0e144df81e6 0x13bc16e82db032e) (w 0x70e1a68136832f 0xb7416182830ac9 0x174a1a6c7ad05b6 0x1bc3df44f38c96)) (q (w 0x145e05d85b680df 0x1824306888d0ccd 0xbcc3c088ec8a33 0xe4152455d8cce) (w 0x22a42ef42a38546 0x17240a481430c5e 0xfb436a45898be6 0xe2405f859f07e2)))) (q (q (q (w 0xd5a1f6c2f30e72 0x190430143f185e6 0x8e418681dc8b17 0x77616d82dd0fe6) (w 0x8e639f87850e29 0xc6e25d831b0ff5 0x166e39f87851215 0x9262cd82490471)) (q (w 0x4d22cdc6c50fa5 0xccc23c459f80b6 0x12fa199c35b06a6 0x1a41c344bf8422) (w 0x1edc49f4387826a 0xe941c345a583e2 0x157c22143a58266 0xd441a98011060a))) (q (q (w 0x4619e80fb085e 0x1a0a063c563018d 0xcf445a83a707fa 0xd461af83a4860b) (w 0x1c820c2c1850fa9 0x52a1a9c0cf004a 0x1ddc091414b8d42 0x33c37c43a58f66)) (q (w 0x105c0678026874f 0x10140e2845e804f 0x1ad424541c58766 0x1c040e2c13b038a) (w 0x1e421e874e885f 0x4ec202840d00aa 0x10bc33283b3004a 0x2b42a8818a887b))))) (q (q (q (q (w 0x20421e814f024a 0x71409d840d00aa 0xecc3328025080a 0xbe418f414f885e) (w 0x15402982e902d2 0x14c1f1807880a7 0xd4c07480ef015e 0x19940678025029e)) (q (w 0x4ec21783b3080a 0x62e09d8344829f 0x4ec0c5848b0cc9 0x71624583b28317) (w 0x7120c5c13b0316 0x47401341c58276 0x14a013c48d0f66 0xd4c07780e9015e))) (q (q (w 0x33c0138665004a 0x9e09d818b038a 0x4ec013848b0809 0x14e0a4862a804f) (w 0x39c1d3819b0251 0x6d41088169015a 0x940408419019e 0x101420680550276)) (q (w 0x2b601384130cca 0xcb41a481cf09b9 0x143a7830b015a 0x1e4040814f000e) (w 0x103402a813b004a 0x9c2098665080a 0x104c19a4027872e 0x4ec3f8866508aa)))) (q (q (q (w 0x4f2013c0270632 0x9c01283b3062a 0x7bc0cf891a804b 0xc0c14c402783da) (w 0x2bc243845d0f66 0x104c06780e9000e 0x206012813b0726 0x3a404080b3090d)) (q (w 0xe4c06784130e42 0xe7c01280070276 0x117409d8308804b 0x1b841cf8369073e) (w 0x6840174081873e 0x121a03cc07900fa 0x15ca03ec6bf074a 0xbac2c640ad857a))) (q (q (w 0x2ce18a846e815f 0x4ec067c6a506fd 0x2202073c6710826 0x2d414b86b305a2) (w 0x5142de810101ce 0x104c04087330276 0x2cc3f8845506fa 0x3a60a285c681cf)) (q (w 0x38c0688671019d 0x1154209837d01ce 0xe7c09d80b30fe2 0x33e0f385f68167) (w 0x1ffa025c04b0241 0x2b423f40e785aa 0x476209839e815b 0x1602094c0b30e35)))))) (q (q (q (q (q (w 0x1d741478549034e 0x8342fb414f81a2 0x474094839e8317 0x106020804a823b) (w 0xcb41a481d109b9 0xb8c03c80410086 0x1024207886900aa 0x4f43f881290d7e)) (q (w 0x204059811d0766 0x1f2012c0250276 0x122c352846f0aa2 0x9409d83970826) (w 0x5142244025873e 0x10e0fc81908083 0xe0018595064d 0x17da025c2070bed))) (q (q (w 0xa1c2fb4055835e 0x1f615e82be80f3 0x106a040c32f0c41 0xae416d40b3857a) (w 0x4a63c585f6823b 0xc8c2b484910391 0x67e08d85f68337 0x19409a803b07e1)) (q (w 0x1d7c1af8707013a 0x15bc23b847b0186 0x194430f41a185e6 0x6be04c8938834f) (w 0x58a0dac0c30ad1 0xdac23d4163840e 0x7263e085c0838b 0x1eda019c3670065)))) (q (q (q (w 0xf5424641cf8ace 0xf441eb83eb0256 0x14da0e8c3890276 0x1c2430041e78956) (w 0x7be01387d283db 0x77a103c87502e5 0xfac29e4211871a 0x6042cd81ee850f)) (q (w 0x11e41a5843683df 0x2d402d81ee852f 0xc1214cc133026a 0x164c30a85f90de2) (w 0x4d4223829685a3 0x18c42b685fe852f 0xbe61f581d485c7 0x183a168c2d10c15))) (q (q (w 0xb8c16843038202 0xc0c0998299052e 0x17dc18186e885a3 0x1692168c39f05a2) (w 0x1eb413985fd05c2 0x229c20e81d90de2 0x1824314876f057a 0x766168861f0752)) (q (w 0x14e416184070329 0x109c16c82dd0da2 0x65630a851b0ba6 0x127a168c2bd0d65) (w 0x2d402d85f703de 0x183c327866311aa 0x122c3ce87b283df 0x118423783790912))))) (q (q (q (q (w 0x7be0ec81ef0276 0xb8e32f837d083d 0x17f410d827b04b6 0x11943c7425b8c12) (w 0x182414c872b06fa 0xde40a984ea860b 0x2214184c5c103e2 0x17dc03580610322)) (q (w 0x175a182c609060a 0xc2e072814306fa 0x96e185830504b5 0x24ba182c597094d) (w 0x1ac03081910612 0x9ec171829c80c3 0x1842fb83050bfa 0x1824314830b04b6))) (q (q (w 0x17da030c1d903de 0x18420ecc6e90532 0x40414b41ef9196 0xa5e168860284b7) (w 0xb46312879f0c11 0x7761b181dd09dd 0x184168830303b1 0x22a42e64061893e)) (q (w 0x22a42ee42d18eca 0xe7c074c14301d2 0x11e2030c06108de 0x1bea171c35b08a6) (w 0x9fc2b5830387fe 0xb14180427f85c6 0x1b242ac43018bce 0xaf428d87ad0ae6)))) (q (q (q (w 0x1ac14f81f503e6 0xfac2bd8606853f 0xbe617c847a860b 0x225a14fc29f0dd1) (w 0xd8c18e43098ad2 0xc7629984e88633 0xae415b81ff040d 0x5d60ba88f0840f)) (q (w 0x1a43d582e30845 0x70e09b81c30266 0x4dc0fe81ff042d 0x4740ee42178d9a) (w 0x6ac0328906823b 0x11841bc84888357 0x22042de41dd8276 0x182a020c0e30082))) (q (q (w 0x18fa180c6150602 0x110418fc2c50ae6 0x182c37586108647 0x18fc14a862c864f) (w 0xcb624a87570c3a 0x1d9c49584170eb9 0xbde17b85ed0bee 0x18b414ac29511cd)) (q (w 0x127c24a82f70c3a 0x184191845f065a 0x2b423542f78882 0x18fa056c44105ee) (w 0x9cc3e785f7053e 0xb1416d82d903e2 0x2a17bc4e10602 0x16f415a876b08e6))))))) (q (q (q (q (q (q (w 0x51c2b983eb060a 0x764079860b08ee 0x40c2b043018c2a 0x1dac00583810062) (w 0x1d441f583050a3e 0x225c17085710b4e 0x10ac24b80d10602 0x76428d860b0232)) (q (w 0x79c38940318c2a 0x1bc40ca80310c0e 0x1854305851b0f5a 0xc624a84e1092e) (w 0x1aaa081c3df0c99 0x1a7c023c687008e 0xbac081843f0642 0xa642f6818101e6))) (q (q (w 0x138431f829f0bee 0x65603080ad092a 0x4c439284230df5 0x70c17181e781fa) (w 0xb86318829983b2 0x9cc2f686ff05f9 0xb8414f87e10bee 0x65430e87130956)) (q (w 0xbdc018849509c2 0x1dea018c061015a 0xc43ab84bd1136 0xd9417c4031892a) (w 0xc6018849e815b 0x18c432181f90239 0x184208ec5f70c2a 0x113a0cac60b0632)))) (q (q (q (w 0x65414fc06b071a 0x125c0d785f7023a 0x243208ec031092a 0x1bc4357841d03fe) (w 0x182c30885f9064e 0x227c3748172832b 0x3040c785650aee 0xa740b882b9056e)) (q (w 0x14b42c586af083a 0xc743c741718c06 0x1bc437587f30762 0x10720b9c49702e2) (w 0xa2c357821b040e 0x5c40b985ff0d02 0xc408e863f032a 0x1bea018c39f092e))) (q (q (w 0xb8c378859107fa 0x184018854c823b 0xaec45585b48063 0x2dc3f6417181ea) (w 0x1f3c2d285f70ace 0x1dbc3c781f104e6 0x17d41be85e30f6a 0x76407a80fd01f2)) (q (w 0x117418f40b78c2a 0x5ce03080310882 0x12141f283950431 0x17da0c7c41301a2) (w 0x4dc035800b0f8a 0x209c1ca83e5016a 0xfac24141958af6 0xb740f88775032a))))) (q (q (q (q (w 0x6140c785dd050a 0x1d6c2fb4185892a 0x4da0c7c05b00d6 0x13c427a818f079e) (w 0x1ee41f5848506b2 0x61430e87130956 0x125405b882302e6 0x184205bc0610062)) (q (w 0x6bc2fb829f0cf2 0x1842a68495016e 0x5ce22c81dc816f 0x13420c2c06b0421) (w 0x17dc0c2816b0132 0x1840b98495035e 0x1842a680b70062 0x174a05bc49f0133))) (q (q (w 0x1aa4020888103d6 0x3140a2814301c6 0x26407180250baa 0x15340308031016e) (w 0xaec153403180c2 0x186433861c8083 0x2662f7837d0bb5 0x1faa05bc1ab0081)) (q (w 0x64c1408559066e 0x13843b782d90ae6 0x18fc30782bd0a36 0x15840b5826882e7) (w 0xf9417583810d1a 0x166430e80d10eba 0xa0c26a84d702c2 0x1eb41398511084e)))) (q (q (q (w 0x12b41f58539059e 0x146c30686110cae 0x8542cc8060830b 0x138c0b0870f0a6e) (w 0x70415e86351182 0x85425a8060831f 0x230432b870f0762 0x64c300818f0aea)) (q (w 0xb64140827b04e6 0x15640e08573066e 0x1dbc31f851b057a 0xaf416c82850bba) (w 0xc40b9863f030a 0x26604c862a80c3 0x15320b9c79504dd 0x342b4418580c2))) (q (q (w 0x7220c7c029023a 0x3ac07786c70056 0x1cac209837d02a2 0x340e785f68057) (w 0xac0d3802902e6 0xa0414285d701a2 0x18a43b782d904e6 0xaf408080fd01f2)) (q (w 0xc430782bd057e 0xdf40fe86c68057 0x63c06181a7118a 0x1cac3b78193065e) (w 0x1eb431080f901fa 0x4043c782850bae 0xaf415f81010c52 0xc4015861d0c1e)))))) (q (q (q (q (q (w 0x111c117402b80c2 0xae015849e80c3 0x23242af87b70699 0xaa031c7ad00c6) (w 0xec001402b830a 0xe3f483570662 0x2fc33380c30745 0x14c01dc73905e6)) (q (w 0x942ea847f0062 0x3ae01583a90056 0x3be31c86670c51 0x199c30482bd022d) (w 0x3bc1fb83ef0cb2 0x4fc2ea812b1052 0x81208bc0250292 0x1ce40e883b1025e))) (q (q (w 0xbcc3098667017e 0x942ea86390c52 0x616454889482e7 0x3ac09f87e50bde) (w 0x13a20c7c0310056 0x21c41fb819587de 0xc2c312851b0cae 0x942ea818f0076)) (q (w 0xac075811702e6 0xfdc1c140eb8062 0x4bc03480650ade 0x942ea843907e2) (w 0xf5c1fb8770822f 0x112c08b842d0e0e 0x175417980bf089a 0x3c3464117804a)))) (q (q (q (w 0xfdc1e581390706 0x1554073400f879a 0xaa073c6570d62 0xfdc2594139873e) (w 0x1f920c7c0250baa 0xac2378031030a 0x51416841858272 0x6ae015813908de)) (q (w 0xbcc1f8843107ad 0x6142ea812b025a 0x1fa2096c02b004a 0xc9409780c30336) (w 0x942ea838b0ade 0xfac21a84370337 0xde425c848b0882 0x1624237813b08c2))) (q (q (w 0x3ac09c8185025a 0x3c0cd41af8056 0x942ea8521064a 0x4b421b8435095a) (w 0xac07581850356 0x6ac0968117035e 0x39a007c02b030a 0x148416b84570762)) (q (w 0x1894073c4ad031e 0x3c30486290616 0x4e40158149027e 0x65432b400f830a) (w 0x17543088921031e 0x39c2c440eb804a 0x774215814901d6 0x4e409f86e108ba))))) (q (q (q (q (w 0x146c018800f0056 0x3c2a681850356 0xae23b862c801f 0x131c08940318d42) (w 0x1514139814c81cf 0x1d3401840eb8736 0x1cc40ae80eb0f4e 0xb9c36f81f110c6)) (q (w 0x39c1f584bb0e46 0xe6c148854481d7 0x217c28687468227 0x106408981690526) (w 0x6f43bd80e701d6 0xc3a075c00f0976 0x44e4858273073a 0x1c54089850d1135))) (q (q (w 0x3c29580eb0976 0x44c1f586548227 0x14ac07583590c5a 0xe6c3be854481d7) (w 0x1b7c25f81f102d2 0x3c29584bb037a 0x1cd4316411381d6 0x49a08bc6a1058a)) (q (w 0x74c2fb811709be 0x20943fd84f908ce 0xf042a281b701b2 0x1494394840b077a) (w 0x3ac089837106ee 0x36600784bb0a56 0xd8c1b686c706a1 0x7fc16e40eb9096)))) (q (q (q (w 0x45e2c786088227 0x4b636382970c21 0x7fc0fe80c10da5 0x1acc366821705b2) (w 0x45c15e858f0bfa 0x1ae2075c0eb025a 0x44a096c36d04b6 0x1a445f411384ee)) (q (w 0x188c096858e8273 0x1bf206cc62d01b2 0x4dc30e834b0282 0x1bdc1f5858f0cce) (w 0xeac00686d4825b 0xf9c234865d05fe 0x30c1f641418dfa 0x4b405a81410c3a))) (q (q (w 0xfac1c3873d01f6 0x111c2c786f706be 0xa24112412d8c1a 0xaf422385048283) (w 0x536007812d0202 0x1de426988c309f9 0xd7c1f5823d0b7a 0x1bdc0a3835906b6)) (q (w 0x51e29884470b1e 0x3dc08d82d302d1 0x18742d78507100e 0x5340a3838f088e) (w 0x3de311800f01b2 0x188c07b825b03dd 0x46e1c7861c81ef 0x3dc0d3807d0c15)))))))))) (q (q (q (q (q (w 0x51e01f84fc81ef 0x182096c12d0c11 0x1ae408b414d8202 0x20630b8080822f) (w 0x1872096c12d001d 0x4b408081ed00c2 0x3dc06c80eb0c46 0x46c0a6860e81d7)) (q (w 0x6e40b4412d8c1e 0x10642818675118a 0x9cc455827704ea 0xaf4059878f0bae) (w 0x20430e41858272 0x4b430485fd030a 0x2040a681168103 0x188c04081170236))) (q (q (w 0x3dc06c800f01d6 0x22d412a878e8103 0x17fc327866300ca 0x204305861f034e) (w 0x20341f2408181ee 0x36639f82390f0a 0x5a40de83590b19 0x16742fb87110926)) (q (w 0x12ec24a84a305d6 0x3ae0078495044e 0x13ba07bc4410dd5 0xd8c1aa411783f2) (w 0x1a1c023815a8237 0x18ec07b811b00b6 0x6042f682eb0206 0x3ac31d4047892a)))) (q (q (q (w 0x3dc1b1811681ef 0x20425580470bee 0x10c31d404781d6 0x16742fb804380d6) (w 0x11e0758047092a 0x183c02382990c39 0x4d2023c0810a9a 0xfc1a040eb8d3a)) (q (w 0x171400583bb041a 0xfac39e86fc81ef 0x40e220843b08ee 0x45e1ca840b0df9) (w 0x494090824b0709 0xca4085804f087e 0x3dc174807302ba 0x1cf2039c00b022e))) (q (q (w 0x17c075410b882a 0x3c08b807301ee 0x127400a830880e7 0x1440b488610956) (w 0x11ec23b835906be 0x5ac0bb832907d6 0x3e42c0800b07ce 0x4dc09a80b501fa)) (q (w 0x83403d40158596 0x1f2c01785c706e2 0x2b400a805b0016 0xa8408182ff00e6) (w 0xba4083860f0596 0x204023810b022e 0x1e340634015801e 0x7d40f987d7001a))))) (q (q (w 0x113c07e80f9016a 0x17dc03586e90fda 0x94c1e48107002a 0x5604080470c1e) (w 0xccc09b81e70269 0x70c09882be805f 0x108c0d04051857a 0x1874028802e80e7)) (q (w 0x202200ac60f002a 0x12c43f9402f851a 0x4dc05a863b06c6 0x8ec44f82be80f7) (w 0xc7857a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,255042852133778401429643444230),(7,2031802),(8,29319882629928967190347803),(10,72846045610896573378338848),(11,72846267147485091592855666),(12,981902925864427635),(13,8486322025807343861928),(15,1121499123834781831),(18,1761313),(19,833264898855452814),(20,1035928528602734689),(21,123151477047328),(22,1121499123834839191),(23,9187316318855106994291),(24,1008926173768122400),(25,4169369532457470394385),(27,9187514500331140153544),(29,544998783743385687),(30,71333560143779537324466315),(31,1941675),(32,3959767069),(33,16106512416),(34,9187564043226314039467),(35,8523404670637206937632),(36,61057211016662830317445259),(37,132503030833198),(38,9187519003378393940049),(40,6751945227974266322959),(41,126458870415393),(42,102815948431406),(44,6789226010846232313882),(46,97318390079534),(48,968327252305772570),(49,4464323752613592031238),(54,120410953375858),(55,1085463728604979335),(57,123314676815753222789103648),(58,1121499123901980838),(59,65288783350142316842197135),(60,8892172917275247042606),(61,1080982114578726926),(62,100609273626650),(63,47832447205414),(64,123159933567008),(72,34155733486840923138981937),(76,8892366527523834789912),(77,972895730300936330),(78,34759827421229969580310534),(79,8707705472140105195665),(80,950359589014364275),(83,64987621918987124745617555),(86,118204009807889),(87,13355319343),(88,14362542106),(89,32439284269081),(91,17833574507889220919754781),(95,6107619347),(99,824209313303363590),(100,100617461899411),(101,118207768879242),(103,792727004046802990),(108,616566985868115293249096302707),(109,117659959230615),(110,968382784086392978),(111,9187564043226246914162),(113,12214255649),(114,119857237147681),(115,9187564043225643221106),(116,15100780577),(118,62127104729102),(119,74961887300231612408193046),(120,9187564043223428407410),(131,1035948325248360595),(133,1121528812796452979),(137,62126098292768),(138,1040432131183132718),(139,9187514497032605311176),(142,224308493033504),(145,1013431426622922866),(148,9150666051479267237934),(156,3691249671),(158,10470228001),(160,1121514516997644435),(163,132505111232683),(165,72543814300093263236571224),(167,5050914267818050115006633964879987),(172,1121523865665069209),(175,13282196227155414196269),(176,222104838832168),(177,8892366574258851537069),(182,31131758528153741401669642),(184,32439284269085),(185,614087781022193141393991671834),(186,5963280979563838061115823297224710),(189,8043757813818898055367),(190,1040455771018895529),(195,9187564043226314096814),(196,69521204589650608743833750),(197,132503030603822),(200,26391433445390),(203,297139765346391497843291848736),(204,1121528813870080169),(207,1121528812326428718),(209,1040455770481967273),(210,9150666051479267647654),(212,69521278381153046150914163),(217,1085497268072366281),(218,1842020077893992458),(219,12416589856),(222,1121528813870252205),(223,136903225057395),(226,508960090112991264),(227,103915594293390),(228,981886983012753498),(234,972895722380984337),(237,3288653839),(244,96768433111086),(245,123709756219537),(246,100061396860954),(253,75264487744115471537471603),(257,33851841631294956146851856),(261,9187564043225642967215),(263,6751724529600480600078),(268,132506252378321),(270,1117015867520909405),(272,463901001343385614),(275,9187564043226314358899),(278,102816619585650),(280,819754100241612915),(281,69521278376613707965841523),(285,213311430295584),(292,9187564043225575891120),(299,247724370401951767),(303,517963990765379610),(305,8892344074404670046384),(318,66528171851831),(319,3578925079670353559577),(323,119305132638264),(330,9150665977802995195936),(336,1121514517198987417),(337,32989308665867),(351,824191721117319194),(354,12483526717),(357,7932937721842857205875),(369,6510190624),(374,747628327556349974),(375,10403111055),(376,8265123208910852063248),(378,50029926785038),(381,1040455773166362759),(385,1837521979381645337),(392,616566985868164852638689968280),(394,123709487816849),(395,136903225057464),(397,9187564043223495475315),(405,9150670554527729844392),(409,53331481591822),(412,121510599155912),(413,1035946675981140177),(414,6107168779),(415,1859771),(419,7583760401),(423,508960090045546510),(424,34760196392142988428705818),(430,224307956056145),(438,1080983763846643793),(439,9187564043225978699891),(441,75264524637605817912795250),(442,1121520013012082833),(445,1121520016703488160),(446,132506251927705),(454,16106528815),(462,11878727712),(463,1835041),(464,981902380739747955),(468,123159932780577),(470,15053047625036465766440),(473,15033630753),(474,8892267494516890919078),(475,102264245534735),(479,981868287690989591),(482,136904768463029),(483,1085462629361762350),(489,9187491977928244944918),(493,100616656707630),(494,61964384938171274156474513),(496,6899897523071393882256),(506,1121528813467205789),(509,74961444281133517314244630),(514,15033663521),(526,66524480462880),(527,981884784526180375),(532,1008925627905581208),(546,702640709861376028),(551,265738769448304654),(552,132506251821089),(554,10470162465),(557,1121528813467689120),(560,16174415905),(561,1116992773346951200),(566,131947905466382),(567,1277985),(568,981863887563653142),(570,465519862336850895076083253388),(574,842269349062525062),(576,7932924208295196278922),(583,284757040001714394091854381062),(585,9187523502031762809013),(586,1859699),(589,74961444245104720295116816),(599,9187518998981891260583),(603,64985297372506115237412902),(609,1121523315976298665),(613,9866182799),(614,72844680538322124993282214),(615,9150670554525783654568),(616,9150666051479267508390),(627,4464621025927824343072),(629,1085491219214500000),(630,9187564043225643245683),(633,837753099413569583),(635,972895731307700371),(637,96768432914478),(640,69519950035409910881108014),(647,8597218666330316988586),(649,72543851193611646823170163),(650,126458199146510),(651,684626314036174864),(652,569518312424488140392599576634),(657,981886983817396246),(659,136355885252723),(663,1040432126820319264),(666,9664602161),(677,9187577554574280925337),(678,1794162),(679,1532018),(681,1121523865061326963),(685,9187523502580377649304),(686,284757342085487232926871633935),(687,213856219643910),(688,66528171671602),(691,222652312666118),(692,224851335921670),(695,56630755123222),(698,4132561606655254822952),(699,3186983),(700,3186987),(702,132503232192687),(703,3318099),(705,1819486138248028170),(706,224857711607857),(707,3186995),(710,5369282607),(711,53332421509152),(712,224306009833544),(713,53332421484576),(718,1044962122311065775),(719,9596829722),(720,75264192456577260037800087),(721,8892123371628542197816),(728,981904029939548275),(729,9150670554527931400392),(746,14362001441),(748,8855486620552029077654),(756,6899911046515867697290),(765,117659959230487),(770,136351656902713),(777,517964540790104090),(780,7584153617),(781,69521130672060028032958496),(787,132503030800430),(795,136901614207129),(798,75264192533156598530596979),(802,136355549855849),(803,1121530462734835865),(804,93469629595694),(809,1121530462063755417),(813,9150666051479267770566),(816,136905573990569),(817,50031738748942),(818,15033565217),(819,517970588104056854),(820,66524144877606),(823,132506722082992),(825,1523773),(826,9187564034427402395801),(829,66526292402214),(830,10133700622),(831,1121496924475826326),(834,66528171884636),(835,1040432130981970062),(836,3221487645),(837,1278013),(840,69521278381153046150840435),(841,1008926173768187931),(842,842269899086766219),(843,8523413676186657964167),(844,393245),(846,1035930179346415643),(848,123159933321309),(849,10469744731),(850,123709555318944),(851,1918659564040838266886),(852,16643465271),(854,1121523865665241272),(855,66524144861216),(857,517946946456313882),(859,118211594215559),(861,131953543487632),(862,1121528813870399686),(864,136904298930380),(865,8043753311868605218931),(869,14564253847),(870,32439284400160),(871,128104312660038),(875,1121520016703504534),(876,3758358557),(877,1080987620124303517),(880,123709756244001),(882,2147696657),(884,3154378778),(885,62128917282848),(886,2147663889),(887,1085494518957400233),(889,10134609952),(890,100616656593031),(891,53332421574688),(897,75264635363109005894017224),(898,1121520017039089872),(901,130307229155533),(902,1121520015696437393),(905,1044962122311319752),(907,9187514500331140169928),(910,136351656050720),(911,75264487744095128156168307),(915,27448025128),(917,119859250954267),(918,1040428282355720238),(919,981868287690743863),(923,9187564043226247241842),(925,8043483056850581782560),(926,1121528812863561843),(928,792729753094414482),(930,544988887064903712),(931,9187564043226314358984),(933,1121515060645552160),(937,8523377665534265466995),(943,6241755206),(944,8597025012095827361942),(948,127008761258150),(951,3959816224),(955,981902930294153331),(960,63227757641747),(961,9187564032779745624237),(962,136903762043084),(963,1044962122311344342),(964,1121523865396904051),(967,3959881760),(968,63229167108181),(969,8523238035801190350995),(970,824254950284402785),(971,968376736504135827),(972,9187519000082476769395),(973,8855486617803384610984),(976,47832447057934),(977,91815059849271),(978,9187564043226314358960),(980,62129387085872),(981,224854087524358),(982,8120606752),(983,213308745850927),(984,222657211752454),(986,32439150051353),(987,222104838873135),(989,1085463728873414798),(990,684626311486234648),(993,968374537145409671),(995,10200997911),(996,8265118744350733107257),(1000,62129319895057),(1004,1121520016569049241),(1005,79724190720046),(1007,127008760782983),(1008,66528171851832),(1009,1121528813870399654),(1011,1121517817747382456),(1014,3154378774),(1015,463901001410535438),(1016,10201727009),(1017,62128917250080),(1018,3959832618),(1019,56826413423925238221193362),(1020,1040455772025577518),(1021,132506721845420),(1022,1040455773099180166),(1026,75264487744095128089059443),(1029,1085495068646342832),(1031,1121523862913581171),(1034,56826413423925238221193367),(1035,842269348727054478),(1036,851283146326794409),(1038,127558852501670),(1039,96768768532615),(1040,9187577558973266985127),(1041,132506655137993),(1043,1085491220020134100),(1044,8486484121852985401366),(1047,131957033476281),(1049,9150670554526656102568),(1050,57181517570086),(1051,131955691233424),(1055,1049465171511795922),(1059,74962256293718159898493070),(1060,136905372336297),(1061,1080963972637270070),(1068,74962293209700666021634215),(1071,1121530463808970936),(1075,968375087236792473),(1077,842273747646120104),(1089,119857236893723),(1090,981870484633419790),(1091,47832514355238),(1092,118761685925911),(1094,963872585039691799),(1095,3221610534),(1099,224306882388040),(1104,1121530462734844057),(1106,1085497267669303441),(1110,91812912316438),(1113,1013428677642551441),(1115,1121528813467541680),(1117,1121528813467697312),(1118,123709823328401),(1123,1121520016233332893),(1125,62128917274656),(1133,101167352037399),(1135,1116992773615460380),(1138,103916399558813),(1140,96768164479022),(1143,1121528813870096557),(1149,47831910187033),(1152,1080983767806246939),(1155,32437740740622),(1158,436900295977967656),(1163,14630527069),(1167,1085468127255675049),(1172,968376736571383955),(1175,981886983817396238),(1179,842273747645841542),(1181,8486466127797655748697),(1182,74962256293718160435380270),(1183,1040432681274703918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x100c3b78585112d 0xfac0a785dd0f6a 0x1a4063863b0fe6 0x54307810700f6) (w 0x1ee0078081008e 0x14631a8051069d 0x4d406187ab00e5 0x1ca063c333026e)) (q (w 0x1a4032856905c6 0x1441798781018e 0x54307807b0c3a 0x18b4040854d008e) (w 0x3e435340158c02 0xa8c13b82750376 0xaf43c787f50d66 0x183c10d81390d9a))) (q (q (w 0x15340404015802a 0x1bdc1b64015802a 0x15a408e404788f6 0x19620081c480a3) (w 0xe40dd85670b05 0x30409882210fde 0x199c304407b817a 0xfcc02340818c1a)) (q (w 0x17f2023c295043a 0x5fc2fb40bd8b1e 0x31e0c185f68183 0x17da075c1b10bed) (w 0x7942fb40f78302 0x3f60bc85f681f3 0x17da081c2090bed 0x71c2fb410783c6)))) (q (q (q (w 0x47640b85f68237 0x17da090c7410bed 0x20642fb41258f86 0x53642c85f6825b) (w 0x17da0a7c7bb0bed 0x1a1c2fb415b903e 0x5e62ce85f682ef 0x61a0bfc91f0bed)) (q (w 0xed42fb418183ae 0x61626185f68307 0x17da0c3c2fb0bed 0x143c2fb418f8902) (w 0x66e2f485f6832b 0x17da0d0c6970bed 0x13342fb401b8036 0x6ae34a85f6834f))) (q (q (w 0x17da0d7c57d0bed 0x75c0c441a38346 0x6c63c985f68313 0x17da024c0490bed) (w 0x11f42fb41b98f2a 0x70e42385f68383 0x17da0e2c20b0bed 0x1142fb416382c6)) (q (w 0x27e04f85f6808b 0x17da013c0270bed 0xbc2fb406f80de 0x71e16585f6805f) (w 0xdd20e7c0250ba9 0x6fc0fd415382a6 0x9e405c82ec83a3 0x1cf408b82e88173))))) (q (q (q (q (w 0x7542de41178f0a 0x42c01b835906f2 0xdd42e341d38822 0x75e09d846f028a) (w 0xe7c00a41d9801e 0x121c220874a83bb 0x5c42f8842502a2 0x5c600781dd0c1e)) (q (w 0x183c0b880b30bb9 0x2cc0ec81dc8167 0x5c602587828167 0x6e0cf81470035) (w 0x51e1bc818b09d5 0x3620ecc7270759 0x1044124831101c2 0x12ec3d2831b1016))) (q (q (w 0x89c45d8411038a 0x386411849506de 0x2da0eec5350edd 0xb640dd81ff046e) (w 0xaec02082db054a 0x198c1df40b781ea 0x223409b41e3826e 0x79e48385ce83cb)) (q (w 0xbcc077893b1051 0x2cc30040ef87f6 0x17641ca855283df 0x17c20fcc4110dae) (w 0x7ee18a80b7816e 0x7ec102c6ed0b8d 0xbc0fc80b50c1e 0x7e6007801503de)))) (q (q (q (w 0x1b5c2ec863d0465 0x7bc0e38411005e 0xbe0fc8015001e 0x1b6c289883f0aa5) (w 0x542088523062a 0x7bc01780b501a6 0x8ea017c1f9001e 0x4642af875f058a)) (q (w 0xd403483f9013a 0x4dc2b783d70aba 0x7ac44685d30266 0xcc17985bd0f02) (w 0x2da019c42b0c3a 0x1f442e3409d82a6 0xbc30e8033013a 0x186a019c015001e))) (q (q (w 0x65a04ec15303d6 0xd9c30c80ed060e 0x2742e2820100be 0x14c400a80330c1a) (w 0x9ba019c00f005e 0x2234147867f100a 0x20630e8081016a 0x2de44182c5057d)) (q (w 0x7bc076c01502a6 0x1f208cc033001e 0x20408c81c90202 0xcc007802f03de) (w 0x183a017c54d0c76 0xbc076403383ba 0xcc007860f03de 0x14ba017c0430c76)))))) (q (q (q (q (q (w 0x18ec01781ef0ce6 0x23ec03581e6805f 0x1f61cf802e8067 0x20606680c104dd) (w 0x191c45e83c31165 0x1f41ba813d084a 0xbc071800f0276 0x1a94174407d8166)) (q (w 0x10941478837062e 0x199422a87f1118e 0xbc071800f0276 0x1ba017c07d0166) (w 0x80a037c0290372 0x6ec0c982370dca 0x10416c82db054a 0x17e42f280f50576))) (q (q (w 0x10601784e10166 0x5ac0ed867d04dd 0x33641a860c80fb 0x33402c88350d39) (w 0xb1430e82db00fa 0xa3c0ac82a10956 0x54017837d0082 0x6241374041801e)) (q (w 0x16614784190cea 0x1ac2de81eb125d 0x111203ec02f06fa 0x1ac483888503d6) (w 0xb1416d81f700fa 0xbc020801506fa 0x1f626287888083 0xbc38280370246)))) (q (q (q (w 0x2d411940cd8822 0x13dc0e385bd08e2 0xdcc19d81d5072a 0x54c06683590432) (w 0xba076c411005e 0x3d600a800f03a6 0x45c0c5870b1149 0x1044017845b02ae)) (q (w 0x3b407a80b7001e 0x3c00a81ef0082 0x2dc2a68016816f 0x540078411005e) (w 0x2de1db81e4802f 0x171c37680bb0bb9 0x1b3c0c140bb8c3a 0x2741bc84ff05e6))) (q (q (w 0xbc30e80bb0316 0x2ee28c861c813b 0x2292076c51708e1 0x3b40a7818b007e) (w 0x2ec0f1805b00be 0x276017861d013a 0x223405b81530a45 0x1caa05bc041001e)) (q (w 0x17c15f80ed02a6 0x153405b81e3057a 0x10400781ef013a 0x5e00b861d002a) (w 0x864413807d006d 0x1f6208802f072a 0x163449783590199 0x2d41f382eb00d6))))) (q (q (q (q (w 0x5420880170fda 0x1f4036409d801e 0x1fb405a86d7013a 0x1b600a8017001e) (w 0x23ec22781530f79 0x3c279806b0066 0x5400b80410067 0x1ab200bc06d0c3a)) (q (w 0x12540bc40418cde 0x1b601784bb03de 0x13b4035867d0dad 0x5c00a806d0822) (w 0x187203ec02f001e 0x7bc0ac807d0066 0x5c00784bb00da 0x1802036c015005e))) (q (q (w 0x2cc0cf816901e2 0xbc39b821901be 0x109430e8033001e 0x1cdc10c80e70822) (w 0x5c007801500da 0x51c1cf4015805e 0xe7a00bc4610276 0xbc09d846f07ea)) (q (w 0x1d12007c00f002a 0x5631f85c706ca 0xbe2eb86670bb5 0x1f82019c29b001d) (w 0x180431f86450d52 0x1f62a8800e80db 0x3a04ec223001d 0xb1c00740b38452)))) (q (q (q (w 0x2ee157800e816f 0x3a066c111001d 0x43400740df821e 0x3b6084800e81cf) (w 0x3a078c2b1001d 0xacc00740f5820a 0x41601981ac8203 0x3a084c033043d)) (q (w 0xaac007410d8a9e 0x446116800e821f 0x3a02ac055001d 0xab400740eb81d6) (w 0x466115800e822f 0x3a091c2a9001d 0x474007414f8592 0x37606e800e823b))) (q (q (w 0x3a0abc815001d 0x207400741598fee 0x4b6096800e8307 0x3a0c4c86b001d) (w 0x24a40074193867e 0x67e3cb800e832f 0x3a0cdc19b001d 0x239400741998332)) (q (w 0x1d603a800e835b 0x3a016c02d001d 0x6ac00741a7834e 0x6e63b0800e8357) (w 0x3a03cc079001d 0xf8400741b18362 0x7060e0800e8377 0x3a0b1c163001d))))))) (q (q (q (q (q (q (w 0x24dc007409f813e 0x3e00f800e838f 0x33a00fc03300f5 0x1d2019c59f073a) (w 0x1d203dc28d07b6 0x16c435b40cf900a 0x6447480230136 0x7c40f44019800e)) (q (w 0x2f642580bc8047 0x1baa0e4c3890c45 0x461b187f30022 0x10ca030c0610c76) (w 0x18741c487a10696 0x188c2c7844700c2 0x52403e810d017a 0x6543fd40618c5a))) (q (q (w 0x13642ab41d382c6 0x164411d851d0586 0x1ec42b4855f0b5a 0x163c1af835101f6) (w 0xcf42c98139088e 0x1804311810d09c2 0x186030807d0c5a 0xea406286670219)) (q (w 0x1840e780e300a6 0x245c375405380fa 0x3ee1cf80618c76 0x62200ac0150c39) (w 0x1409280190c4e 0x1bc00a800580f2 0x3d400540158052 0x199400a402981da)))) (q (q (q (w 0x1f407d863f00de 0x56086862d00a6 0x50427b817102d1 0xa2403a406f80f6) (w 0x1ec02a80f902d2 0x15400781c080f3 0x18603e8060801f 0xfac0d5806f0015)) (q (w 0x11e423b818b06b2 0x1405689170b8e 0x2fc0da807280df 0xcf4319861d0cce) (w 0x1bc311859300e7 0x14c00a807d00c2 0x56086839f0c5a 0x14e09b82f5083d))) (q (q (w 0x1792030c05b05e9 0x674474406f8f8e 0x149a056c7fb099e 0xad40598251014e) (w 0x5a406580a504e6 0x189c23182dd05b6 0x29e075805503e2 0x16cc30282870e15)) (q (w 0xde4452814702aa 0x12ac264863f0996 0x543fd84cf015a 0x3e40f8871c81f3) (w 0x3e602a81c100da 0x1ba00cc0eb0031 0x237a029c13700a6 0x118c16e837d0d12))))) (q (q (q (q (w 0x1874062860080df 0x16c00e813701ba 0x1bc0f880ad02b6 0x15407c800700da) (w 0x1abc300401d802a 0x18fc03681d303e2 0x1e84300401d803a 0x74086406f8c3a)) (q (w 0x2b628983e4803b 0x114207cc1ed0c39 0x1b407dc13b028e 0x1b8200ec015003a) (w 0x7408640e781ce 0x6a41dc8702803b 0x49620887770676 0xb943c483130d85))) (q (q (w 0x104409280370e0a 0x188c3338632824b 0x187430080c5028f 0x1f400a801d024a) (w 0x65400c8500824b 0xee42a1866109ea 0xdc38b869106f2 0xba00cc4110e7a)) (q (w 0x5a405c85290a96 0x56e31384f5020e 0x13d40b487d90ab5 0x5c60b181d30c4e) (w 0x5ac0178279110d 0x21240b488e90fb2 0x5410c817102b6 0xbe41483eb02c6)))) (q (q (q (w 0xbc00d818b0409 0x3e4098805b0c02 0x49400c861d00de 0x43400a801d00fa) (w 0x121c0e8848a8033 0x6407d801b8276 0x20a2017c015003a 0x1f41f584250bf6)) (q (w 0x73c00a801d005e 0x660868019004a 0x1b6200ec6a30c25 0x1772017c5eb0e5e) (w 0xb64139828510ce 0x171a07cc101056a 0x1b641a385f1062a 0x5406a819b04e6))) (q (q (w 0x35600c80250c76 0x4962e684b70b89 0xd1c09283150d15 0x34c0b5827305b2) (w 0x3540e0819f032e 0x94075863b002a 0xec24740d38032 0x145421c817306c2)) (q (w 0xe24097812b0186 0x35631181cf028e 0x1452092c49b0b7d 0x1872095c05f06ce) (w 0x9cc0cd80b501de 0x6408682d901df 0x5843d880b0825f 0x2c609782c10586)))))) (q (q (q (q (q (w 0x188c0e780bf01a9 0x9cc05a82ec817f 0x1e4206ac26b04e2 0x14541ae84e50896) (w 0x7fc2c280b100d2 0x3bc16e412f821a 0x6408680c9025e 0x30400540c9846a)) (q (w 0xf6c0b480c901df 0x188c075805501aa 0x1f4069810d017e 0x32600a80190c76) (w 0x63400686f50161 0x2fc0648189038e 0x3ac069810d0c46 0x6431d801500aa))) (q (q (w 0x344119400d80fa 0x9cc14285dd0102 0x30413382328103 0x20416e81f103d2) (w 0x18fc01280f90232 0x1842f84081821a 0xf6c0f881ad09f6 0x18615a80d505b6)) (q (w 0x5a41ed812d04d5 0x4fc2f880b7029e 0x622030c10100c2 0x71a02ec10300ba) (w 0x1740d581e90182 0x854095812500bb 0x434040862300c2 0x6431d807d001a)))) (q (q (q (w 0x1f40a3861c801b 0xa240a0826d016a 0x3c0b48189021a 0x18600c807b00aa) (w 0x9cc410824d0e3d 0x20615a82d901aa 0x10942db870d0b9d 0x50c09f81450842)) (q (w 0x40200dc0150036 0xb72040c10d0102 0x33c13982610046 0x184086801b0102) (w 0x133a006c019001a 0x8e02a83db020e 0x18cc311803b0c39 0x3540e380050c7e))) (q (q (w 0x3ec075807d0046 0x6400a800d021a 0xb6c0f88832800b 0x11043424023856a) (w 0xd642d982e504c6 0x8cc269805b0a2a 0x99c0a6832b09f6 0x4640d381af0182)) (q (w 0x1f40118101013a 0x3ec002863f02fe 0x6400a800d021a 0x9442948218800b) (w 0x9b4083808f09fa 0x45c087828900ea 0x1540078169007e 0x3e00c807b002a))))) (q (q (q (q (w 0x9cc27d86f304d9 0xad416d82d903e2 0x6400a80fb0202 0x8e0068005001e) (w 0x1b0417487e70909 0x2c01e84db09e2 0x98445b84fb0082 0x6bc0c481230182)) (q (w 0x8c04e8119034e 0x34002807b001e 0x3c4002c019002a 0x9c4177811c801b) (w 0x9b40db84fa8047 0x4cc09a80b500b6 0x64006800501e6 0x3b407780228077))) (q (q (w 0xec09f85f101ea 0x4ca011c019000a 0xce019827311b6 0x7430e403d8182) (w 0x33407682330c46 0x4cc05a803d038e 0x1408c800d01e6 0x5ca00ec0190046)) (q (w 0x73c07381c90ac2 0x540118215003a 0x76086800501e6 0x43400e801b0075) (w 0x98400d80328047 0x340118111019e 0x6400e800501e6 0xf1c1448168801b)))) (q (q (q (w 0x4d405a805b04da 0x2ec03d80f30266 0x7400680fb001e 0x1600c8015000a) (w 0x125400281290381 0x3e35482d8801b 0x16c2364015817a 0x24200cc0050386)) (q (w 0x3f40b48235121a 0x1d4c32d82eb0032 0x19427383eb07fa 0x1f424a80050226) (w 0x14200cc6af04f6 0x64312833d0272 0x232c314401980fa 0x187400a80190c86))) (q (q (w 0x1f43168047017a 0x56006808300aa 0x14d418a86d90be1 0x1ff200cc27b0d5e) (w 0x9ec00c861d0f46 0x5431d86010c7e 0x340038495000a 0x18fc0b5867a802b)) (q (w 0x940e780e30ffa 0x12540068007002a 0x11ba003c10d000a 0x68c300800f035a) (w 0x1c0808193056a 0x40c265400d800a 0x18fc3348600801f 0x125400284d102d6)))))))) (q (q (q (q (q (q (q (w 0x1fc3004015842a 0x5600a800c8033 0x1cb4118800f0c91 0x1400a816501fa) (w 0x1e0868007001a 0x70402a80a70b45 0x146c24a8005030e 0x180431f800704f6)) (q (w 0x18fc13e8600801b 0x6cc00687130956 0x12540038005007e 0x1802006c007002e) (w 0x40431f82b5083a 0x5ac0f4400f801a 0x9ec35781f104b2 0x3c10a86010c7e))) (q (q (w 0x4340038017001a 0x1802006c0f1000f 0x1a642f8400f8172 0x61c27d81f10052) (w 0x7b409a861d00b6 0x3400380f3000a 0x3340054015892a 0x17c412f80e501be)) (q (w 0x73c00bc0f30052 0x1c00284950252 0x3ec332401b802a 0x62c07a8120803b) (w 0x6c07d801d080a 0x4340068007002a 0x6940be893e800f 0x1c0c980f7127a)))) (q (q (q (w 0x63c3fe400d800a 0x1fe40c481b90042 0x3ac24a86ef094a 0x1c00680f700aa) (w 0x7433e4015800a 0x69c02d818b022a 0x3dc00a817703d2 0x4340028007001a)) (q (w 0x28c29483a0800f 0x942006c0b304a2 0xf9c1f4853f012a 0xf4c01740158166) (w 0x18042fd85470852 0x2a4052824f05d2 0x130400a800d0156 0x12540c281690946))) (q (q (w 0x1c087807d00aa 0xf64051400d800a 0x15142a4824f0f0e 0x5a4059800d0942) (w 0x140038495030a 0x17c178400d80aa 0xf740dd8151009a 0x57c0fe82da802b)) (q (w 0x15a42b385a902c2 0x9dc00a890100d2 0x4cc09b803504ba 0xba436180db0c02) (w 0x125c25184c10a7e 0x1f404182350a62 0x14a404780b5021e 0x1424a818502d2))))) (q (q (q (q (w 0x152200ac00700aa 0x94400a84a10d96 0x43c059800d011e 0x1424a818502d2) (w 0x360b5800700aa 0xf9a00ac8870c01 0x154a00dc4a3105e 0xe6400d84a102f6)) (q (w 0x26a00dc7990146 0x168200ec4a3105e 0x187400d801d0942 0x9cc31b8247002a) (w 0x2cc075816b001a 0x12540c2816900fa 0x360038055000a 0x54c00ac46d0c59))) (q (q (w 0x7602980070037 0x5a42a3824f00ee 0x1f402a8495030a 0x8602d8005000e) (w 0x7200ac79b0029 0x1f407580210196 0x6c029401d80b6 0x1c400a801d0c6e)) (q (w 0x23a43fe82eb00b6 0x1f400684a50952 0x12540c281c101d6 0x3602a8005000e) (w 0x7c431687a90c75 0x3c0aa85dc802b 0x13bc1ac837b0d76 0x1ff400a863b03e2)))) (q (q (q (w 0x3408384a50956 0x1c24a818502d2 0xf5a006c055000a 0xbac30080c50392) (w 0x61c254807d0c3a 0x3e24a8005018e 0x560a481d70c59 0x3c4003800f001a)) (q (w 0x13ec02d806e801b 0x6e0d68158801f 0x49c1a1809f02b9 0x1e142088057023e) (w 0x53c00383e50832 0x1ff40b58018803b 0x24c00e80218c3a 0x4040ab82150142))) (q (q (w 0x68c00d8169029e 0x6e0068005092a 0x188c34980111201 0x5a408d805b026a) (w 0xf941f5802a8023 0x4408081570142 0x12540d1801b0d42 0x4603e800d000a)) (q (w 0x16c2898889026d 0xb34005811b0fb6 0x12ba00ec0070822 0x7a416c809b04e6) (w 0x7400481690396 0x1424a81a3056a 0x1b5a004c0070822 0x2408081570142)))))) (q (q (q (q (q (w 0x1f400680070022 0x72c00740098036 0x68c00481690202 0x3e0068005092a) (w 0x3c008c2150031 0x2430e87fd02d6 0x84a004c005092a 0x128419c81e90092)) (q (w 0x35c02780dd024e 0x130400586530f0a 0x1400385470a8a 0x904121823f0042) (w 0x2dc08082150166 0x64c0b38165000a 0x1f22005c00d0012 0xfac32984110296))) (q (q (w 0x3c3d0861c801f 0xb640f884fb00b6 0x914126854705b6 0x22b2007c601056a) (w 0x104445087fd0bf6 0x8fc2a383eb0062 0x3c08082150486 0x2400581930c02)) (q (w 0x34002800700fa 0x7c434582da8013 0xa409a805b09f6 0x26006800901e6) (w 0x31c32481930fbd 0x6b400881008017 0x1012007c1cf02d6 0x68c3fe800f03ae)))) (q (q (q (w 0x2c0048025092a 0x5c0028007001a 0x340058009039e 0x482004c10d000a) (w 0x1d1c06c8157012e 0x6f4477804b037e 0x1254022819902d2 0x217a005c005021a)) (q (w 0x18b2006c243047e 0xa407086650e76 0x62c1f5800d0202 0x59c1e287fb038a) (w 0x60c02280c70016 0x43425d849500fa 0x2600280070012 0x11d417e80ad02b9))) (q (q (w 0x6e402e8123039a 0x68414781b104e2 0x1f42a087690ff2 0x4340f4849502f2) (w 0x1d4144802700f2 0x24002800701ee 0xb40d681008017 0x9c03c807b0016)) (q (w 0x1c07b80750512 0xb72005c009000a 0xa3c139800b027a 0x9c03c81e903e2) (w 0x3dc00380750512 0x1fc2005c009000a 0xa3c2cf83b302a6 0xa24013800b01e6))))) (q (q (q (q (w 0x2407b800700ea 0x4f409a400d800a 0xa3c00580f3001a 0x1d4144802700b6) (w 0x1400480f7000e 0x2c02581688017 0xa24013807903d2 0x2407b807b00ea)) (q (w 0x4d2002c005000e 0x12003c137003e 0x1b400a80098086 0x14ec18681d88017) (w 0x3613d841d0a72 0x18cc002806b000d 0xb543f740078c02 0x4fc0a18098801f))) (q (q (w 0x1ac00740118292 0x38c062816f04ba 0x2c0088005039e 0x146c0064007800e) (w 0x3612b81de8017 0x1ac0028137071a 0x2c31f400f800a 0x4dc24b800d03ea)) (q (w 0x140c084e1000a 0x1c007806b092a 0x1fb2003c601000a 0xc0a005c06b041e) (w 0x7c4447400d8e4e 0x124c407826501b2 0x1f8c35e822702d6 0x2400384950976)))) (q (q (q (w 0x1cc001400f800a 0x18cc19982f30186 0x46042862d0c3a 0xb8c13f800d05b1) (w 0x7d40f9862d0bba 0x164008400d8016 0x1fb437480b5001a 0xd64057400d80d6)) (q (w 0x42c208803707ce 0xc17a85f08023 0x171c17980c302a6 0x1fb437480850c3a) (w 0x18cc008800500d6 0x1fb400580b503ee 0x14007800d000a 0x5d2001c009000e))) (q (q (w 0x1edc3d785670aee 0x4140f0400d83ea 0x15e40008013001f 0x7cc04287af001a) (w 0x36001863e8003 0x2c00687ad0001 0x125c12987ed0dd2 0x6003800500d6)) (q (w 0x18c046808b0ac1 0x2e099813700ce 0x3604380890a15 0xb7c1d785750d09) (w 0x161c08485610722 0x7d43db87af0afe 0x463d6819103e6 0x1ebc0b68579001d))))))) (q (q (w 0x14da007c19103e6 0x158428483cd0932 0x161c00881e10212 0x3c3d780ff0072) (w 0x343d681350322 0x18fc319851b0016 0x14001800100d6 0x24270800704a6)) (w 0xe7c074846f0003 0x10d0002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h15 h31 h32 h39 h53 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u136 := (R Z3392 u206 206)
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
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1202 32),Z2240,(R (R Z4045 u53 53) u117 117)⟩,⟨Z405,(R u32 Z1407 32),Z2476,Z405⟩,⟨(R u15 Z634 15),Z1799,(R Z2911 u128 128),(R u15 Z634 15)⟩,⟨Z961,Z2064,Z3521,Z961⟩⟩,⟨⟨(R u65 Z129 65),(R Z1259 u17 17),Z2266,Z4127⟩,⟨(R u65 Z452 65),(R (R Z1468 u31 31) u157 157),Z2630,(R u65 Z452 65)⟩,⟨Z719,Z1852,(R u62 Z2978 62),Z719⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z3773,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),Z2329,Z4162⟩,⟨(R u15 Z529 15),(R u62 (R u32 Z1513 32) 62),Z2681,(R u15 Z529 15)⟩,⟨(R u15 Z782 15),(R u98 Z1944 98),Z3117,(R u15 Z782 15)⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3908,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1369,Z2364,(R u39 Z310 39)⟩,⟨Z597,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z597⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z2017 39),Z3318,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2217 u111 111) u123 123),Z3937,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2250,Z4055⟩,⟨(R u1 Z421 1),Z1424,(R (R Z2485 u111 111) u128 128),(R u1 Z421 1)⟩,⟨Z652,(R u34 Z1810 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z652⟩,⟨(R Z966 u81 81),Z2076,Z3613,(R Z966 u81 81)⟩⟩,⟨⟨Z184,Z1267,Z2271,Z4131⟩,⟨Z491,(R u125 Z1480 125),(R (R Z2646 u119 119) u123 123),Z491⟩,⟨Z723,Z1887,Z3007,Z723⟩,⟨Z1023,(R Z2116 u97 97),Z3800,Z1023⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2333,Z244⟩,⟨Z541,Z1534,Z2692,Z541⟩,⟨(R u32 (R u15 Z787 15) 32),Z1955,(R (R Z3122 u123 123) u128 128),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u82 Z1109 82),Z2170,Z3914,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1388 u95 95),(R Z2378 u126 126),(R u39 (R u15 Z318 15) 39)⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2880 u55 55) u64 64) u184 184),Z613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2025,Z3327,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3950,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,Z2255,Z4061⟩,⟨(R u65 Z437 65),Z1436,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u65 Z437 65)⟩,⟨Z664,(R u98 Z1827 98),Z2946,Z664⟩,⟨(R u18 Z972 18),(R Z2086 u33 33),Z3641,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R Z1285 u81 81),Z2294,Z4139⟩,⟨(R Z509 u66 66),(R u125 Z1493 125),Z2656,(R Z509 u66 66)⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),Z3071,(R u15 Z735 15)⟩,⟨Z1063,(R u34 Z2128 34),Z3854,Z1063⟩⟩,⟨⟨Z283,Z1337,(R u62 Z2341 62),Z283⟩,⟨Z548,(R u32 Z1618 32),(R Z2699 u114 114),Z548⟩,⟨Z816,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u127 (R u125 Z3166 125) 127),Z816⟩,⟨(R u82 Z1120 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3923,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),Z2446,(R (R Z348 u79 79) u103 103)⟩,⟨Z617,Z1754,Z2897,Z617⟩,⟨Z936,Z2053,Z3449,Z936⟩,⟨Z1182,Z2228,(R (R Z3956 u53 53) u117 117),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,Z2259,Z4115⟩,⟨(R u65 Z446 65),(R Z1446 u96 96),Z2598,(R u65 Z446 65)⟩,⟨Z671,(R u98 Z1838 98),Z2965,Z671⟩,⟨(R u82 Z997 82),Z2094,Z3704,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4156⟩,⟨(R u15 Z518 15),(R u32 Z1502 32),(R Z2671 u50 50),(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1936 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1076,(R u98 Z2151 98),Z3896,Z1076⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2356,(R Z296 u66 66)⟩,⟨(R Z560 u79 79),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R Z2776 u50 50) u53 53),(R Z560 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),Z2011,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R (R Z826 u79 79) u96 96)⟩,⟨Z1130,Z2198,Z3931,Z1130⟩⟩,⟨⟨Z401,(R u32 Z1400 32),(R (R (R Z2459 u47 47) u64 64) u176 176),Z401⟩,⟨(R u15 Z630 15),Z1781,(R (R Z2907 u119 119) u128 128),(R u15 Z630 15)⟩,⟨Z950,Z2057,Z3495,Z950⟩,⟨(R u32 Z1191 32),Z2232,Z4034,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1205,Z2241,Z4046⟩,⟨Z406,(R u32 Z1412 32),Z2479,Z406⟩,⟨Z643,(R u34 Z1800 34),Z2912,Z643⟩,⟨Z962,Z2065,Z3524,Z962⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2267,(R (R Z4128 u53 53) u117 117)⟩,⟨Z455,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z455⟩,⟨Z720,(R u39 Z1854 39),(R Z2989 u50 50),Z720⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3774,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),Z2330,Z4163⟩,⟨(R u15 Z530 15),(R u62 (R u32 Z1515 32) 62),Z2682,(R u15 Z530 15)⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3909,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1370,Z2368,(R u15 Z314 15)⟩,⟨Z606,(R u98 Z1735 98),Z2872,Z606⟩,⟨(R u82 Z906 82),(R u39 Z2019 39),Z3319,(R u82 Z906 82)⟩,⟨Z1156,(R Z2218 u111 111),Z3938,Z1156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,Z2252,Z4056⟩,⟨(R u1 Z423 1),Z1428,(R (R Z2486 u111 111) u128 128),(R u1 Z423 1)⟩,⟨Z653,(R u34 Z1811 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z653⟩,⟨(R Z967 u81 81),Z2077,Z3632,(R Z967 u81 81)⟩⟩,⟨⟨Z185,Z1273,Z2276,Z4135⟩,⟨Z495,(R u125 Z1482 125),Z2647,Z495⟩,⟨(R u15 Z725 15),(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z3012 u114 114) u126 126),(R u15 Z725 15)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2117,Z3813,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R u62 Z2335 62),Z275⟩,⟨Z542,(R (R Z1548 u96 96) u126 126),Z2693,Z542⟩,⟨Z790,(R u39 Z1962 39),(R Z3123 u128 128),Z790⟩,⟨(R u82 Z1113 82),Z2172,Z3915,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1389 u95 95) u123 123),(R Z2379 u126 126),(R u39 (R u15 Z320 15) 39)⟩,⟨Z614,Z1746,(R (R (R Z2881 u55 55) u64 64) u184 184),Z614⟩,⟨Z917,Z2028,Z3328,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3951,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1234 u96 96),Z2256,Z4062⟩,⟨(R u65 Z440 65),Z1440,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u65 Z440 65)⟩,⟨(R Z667 u79 79),(R u98 Z1828 98),Z2948,(R Z667 u79 79)⟩,⟨(R u18 Z981 18),(R Z2089 u33 33),Z3661,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1286 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),(R (R Z4153 u53 53) u117 117)⟩,⟨(R Z510 u66 66),(R Z1494 u95 95),Z2664,(R Z510 u66 66)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1910 34),Z3087,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1071 u81 81) u117 117),(R u34 Z2131 34),Z3866,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨Z287,Z1341,(R u62 Z2343 62),Z287⟩,⟨Z554,(R u32 Z1620 32),Z2753,Z554⟩,⟨Z818,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z818⟩,⟨(R u82 Z1121 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3924,(R u82 Z1121 82)⟩⟩,⟨⟨Z353,Z1394,Z2448,Z353⟩,⟨Z618,(R u39 Z1763 39),Z2898,Z618⟩,⟨(R Z940 u17 17),Z2054,Z3488,(R Z940 u17 17)⟩,⟨(R u32 Z1184 32),Z2229,Z3957,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1248,Z2261,Z4118⟩,⟨(R u65 Z447 65),Z1447,(R (R (R Z2615 u55 55) u59 59) u179 179),(R u65 Z447 65)⟩,⟨Z679,(R u98 Z1839 98),(R u62 Z2966 62),Z679⟩,⟨(R u82 Z998 82),Z2102,Z3706,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1303 18),(R u125 Z2308 125),(R (R Z4158 u53 53) u117 117)⟩,⟨(R u15 Z519 15),(R u32 Z1503 32),Z2678,(R u15 Z519 15)⟩,⟨Z777,(R u98 Z1937 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z777⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),Z3901,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2357,Z300⟩,⟨(R Z561 u79 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2795,(R Z561 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u39 Z2013 39),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R (R Z827 u79 79) u96 96)⟩,⟨Z1135,Z2200,Z3934,Z1135⟩⟩,⟨⟨Z402,(R u32 Z1401 32),(R (R (R Z2460 u47 47) u64 64) u176 176),Z402⟩,⟨(R u15 Z631 15),Z1792,(R Z2908 u119 119),(R u15 Z631 15)⟩,⟨Z951,(R Z2058 u103 103),Z3496,Z951⟩,⟨(R u32 Z1196 32),Z2233,Z4039,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,Z2242,Z4048⟩,⟨(R u1 Z417 1),(R u32 Z1413 32),(R (R Z2482 u111 111) u128 128),(R u1 Z417 1)⟩,⟨Z650,(R u34 Z1801 34),Z2922,Z650⟩,⟨Z963,Z2067,Z3546,Z963⟩⟩,⟨⟨Z172,Z1264,Z2268,Z4129⟩,⟨Z488,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z488⟩,⟨Z721,(R u39 Z1867 39),Z2994,Z721⟩,⟨(R u82 Z1011 82),(R Z2114 u97 97),Z3794,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),Z2331,Z4165⟩,⟨(R u15 Z531 15),(R u62 (R u32 Z1516 32) 62),Z2690,(R u15 Z531 15)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3912,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1375,Z2370,(R u39 (R u15 Z315 15) 39)⟩,⟨Z607,(R u98 Z1736 98),Z2875,Z607⟩,⟨(R u82 Z907 82),(R u39 Z2020 39),Z3321,(R u82 Z907 82)⟩,⟨Z1167,(R (R Z2219 u111 111) u123 123),Z3944,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1218,Z2253,Z4059⟩,⟨(R u1 Z424 1),Z1429,(R Z2487 u128 128),(R u1 Z424 1)⟩,⟨Z654,(R u34 Z1813 34),(R u125 Z2943 125),Z654⟩,⟨Z970,Z2080,Z3635,Z970⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2281,(R (R Z4136 u53 53) u117 117)⟩,⟨Z497,(R u125 Z1491 125),Z2652,Z497⟩,⟨(R u15 Z726 15),(R (R (R Z1904 u97 97) u103 103) u117 117),(R (R Z3016 u114 114) u126 126),(R u15 Z726 15)⟩,⟨(R (R Z1048 u17 17) u53 53),(R u34 Z2119 34),Z3816,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨Z281,(R u82 Z1332 82),(R u62 Z2337 62),Z281⟩,⟨Z546,(R (R Z1552 u96 96) u126 126),(R Z2696 u114 114),Z546⟩,⟨(R u32 Z796 32),(R u39 Z1965 39),(R u127 (R u125 Z3162 125) 127),(R u32 Z796 32)⟩,⟨(R u82 Z1114 82),Z2174,Z3916,(R u82 Z1114 82)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),(R Z2380 u126 126),Z329⟩,⟨Z615,(R u39 Z1751 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z615⟩,⟨Z924,Z2051,Z3424,Z924⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3952,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2257,Z4063⟩,⟨(R u65 Z441 65),(R Z1441 u96 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u65 Z441 65)⟩,⟨(R Z668 u79 79),(R u98 Z1836 98),(R u125 Z2957 125),(R Z668 u79 79)⟩,⟨(R u18 Z983 18),Z2091,Z3665,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4154⟩,⟨Z512,Z1500,Z2665,Z512⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z3091,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z2145 98),Z3868,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z288,Z1344,(R u62 Z2345 62),Z288⟩,⟨Z558,(R u32 Z1623 32),(R u62 Z2767 62),Z558⟩,⟨Z821,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u62 Z3194 62),Z821⟩,⟨Z1126,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3929,Z1126⟩⟩,⟨⟨(R Z377 u136 136),(R u32 Z1395 32),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z377 u136 136)⟩,⟨(R u15 Z621 15),(R u39 Z1764 39),Z2904,(R u15 Z621 15)⟩,⟨(R Z941 u17 17),Z2055,Z3489,(R Z941 u17 17)⟩,⟨(R u32 Z1187 32),Z2230,Z3959,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1254,Z2262,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u65 Z449 65),Z1453,(R (R (R Z2619 u55 55) u59 59) u179 179),(R u65 Z449 65)⟩,⟨Z715,(R u98 Z1841 98),(R u62 Z2971 62),Z715⟩,⟨(R u82 Z1000 82),Z2103,Z3745,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1306 18),(R u125 Z2321 125),(R (R Z4159 u53 53) u117 117)⟩,⟨(R u15 Z524 15),(R u62 (R u32 Z1504 32) 62),Z2679,(R u15 Z524 15)⟩,⟨(R u15 Z778 15),(R u98 Z1942 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z778 15)⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3902,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2359,(R u15 Z308 15)⟩,⟨(R Z563 u79 79),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z2801 u114 114) u117 117) u126 126),(R Z563 u79 79)⟩,⟨(R (R Z828 u79 79) u96 96),(R u39 Z2014 39),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R (R Z828 u79 79) u96 96)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2205,(R (R Z3935 u53 53) u117 117),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z403,Z1404,Z2472,Z403⟩,⟨(R u15 Z632 15),(R (R Z1794 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),(R u15 Z632 15)⟩,⟨Z952,(R Z2059 u103 103),Z3498,Z952⟩,⟨(R u32 Z1197 32),Z2235,Z4040,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2243,Z4054⟩,⟨(R u1 Z420 1),Z1423,(R (R Z2484 u111 111) u128 128),(R u1 Z420 1)⟩,⟨Z651,(R u34 Z1802 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z651⟩,⟨(R Z964 u81 81),Z2070,Z3553,(R Z964 u81 81)⟩⟩,⟨⟨Z176,Z1265,Z2269,Z4130⟩,⟨Z489,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),Z489⟩,⟨Z722,(R (R Z1877 u33 33) u53 53),Z2995,Z722⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),Z3799,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R u62 Z2332 62),(R u65 Z239 65)⟩,⟨Z536,Z1532,Z2691,Z536⟩,⟨(R u15 Z786 15),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),(R u15 Z786 15)⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),(R (R Z3913 u53 53) u117 117),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1381,(R Z2376 u126 126),(R u15 Z317 15)⟩,⟨Z612,(R u98 Z1739 98),Z2878,Z612⟩,⟨(R u82 Z910 82),(R u39 Z2021 39),Z3325,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3945,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,Z2254,(R (R Z4060 u53 53) u117 117)⟩,⟨(R u65 Z434 65),Z1430,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u65 Z434 65)⟩,⟨Z663,(R u98 Z1826 98),(R u125 Z2944 125),Z663⟩,⟨(R u18 Z971 18),Z2083,Z3639,(R u18 Z971 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2285,Z4137⟩,⟨Z498,(R u125 Z1492 125),Z2655,Z498⟩,⟨(R u15 Z729 15),Z1905,(R (R Z3017 u114 114) u126 126),(R u15 Z729 15)⟩,⟨Z1051,(R u34 Z2122 34),Z3848,Z1051⟩⟩,⟨⟨Z282,(R u82 Z1334 82),(R u62 Z2339 62),Z282⟩,⟨Z547,(R u32 Z1617 32),(R Z2697 u114 114),Z547⟩,⟨Z814,(R u39 Z1971 39),(R u127 (R u125 Z3163 125) 127),Z814⟩,⟨(R u82 Z1115 82),Z2179,Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R (R Z1392 u95 95) u123 123),Z2435,Z332⟩,⟨Z616,(R u39 Z1752 39),(R (R (R Z2884 u55 55) u64 64) u184 184),Z616⟩,⟨Z935,Z2052,Z3445,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2226,Z3955,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,Z2258,Z4114⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),Z2594,(R u65 Z443 65)⟩,⟨(R Z670 u79 79),(R u98 Z1837 98),(R Z2962 u123 123),(R Z670 u79 79)⟩,⟨(R u18 Z985 18),Z2093,Z3670,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4155⟩,⟨(R u15 Z517 15),(R u32 Z1501 32),(R Z2670 u50 50),(R u15 Z517 15)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u34 Z1922 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1074 u81 81) u117 117),(R u98 Z2148 98),Z3895,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z293,Z1349,Z2351,Z293⟩,⟨(R Z559 u79 79),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u62 Z2768 62),(R Z559 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R (R Z824 u79 79) u96 96)⟩,⟨Z1129,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3930,Z1129⟩⟩,⟨⟨Z384,(R u32 Z1399 32),(R (R (R Z2458 u47 47) u64 64) u176 176),Z384⟩,⟨(R u15 Z622 15),Z1780,(R (R Z2906 u119 119) u128 128),(R u15 Z622 15)⟩,⟨Z948,Z2056,Z3491,Z948⟩,⟨(R u32 Z1190 32),Z2231,(R (R Z4029 u53 53) u117 117),(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1256 u17 17),Z2265,Z4124⟩,⟨(R u65 Z450 65),Z1455,Z2624,(R u65 Z450 65)⟩,⟨Z718,Z1850,(R u62 Z2977 62),Z718⟩,⟨(R u82 Z1007 82),Z2106,Z3756,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),(R Z2324 u111 111),(R (R Z4160 u53 53) u117 117)⟩,⟨(R u15 Z525 15),(R u62 Z1510 62),Z2680,(R u15 Z525 15)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1943 98),Z3111,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3907,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2362,(R u39 (R u15 Z309 15) 39)⟩,⟨Z595,(R u34 Z1723 34),(R (R (R Z2804 u114 114) u117 117) u126 126),Z595⟩,⟨(R u18 Z890 18),(R u39 Z2016 39),Z3317,(R u18 Z890 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2211,Z3936,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z404,(R u32 Z1406 32),Z2474,Z404⟩,⟨(R u15 Z633 15),(R (R Z1795 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),(R u15 Z633 15)⟩,⟨Z960,(R Z2060 u103 103),Z3517,Z960⟩,⟨(R u32 Z1200 32),Z2236,Z4041,(R u32 Z1200 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
