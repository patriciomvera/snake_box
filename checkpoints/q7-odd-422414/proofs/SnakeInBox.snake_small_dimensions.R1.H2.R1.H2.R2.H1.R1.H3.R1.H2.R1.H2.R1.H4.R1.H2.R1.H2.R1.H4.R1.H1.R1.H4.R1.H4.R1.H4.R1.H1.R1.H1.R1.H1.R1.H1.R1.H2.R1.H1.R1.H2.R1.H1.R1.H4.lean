import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369175064) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 15638077641) (lf 202317388120112)) (node (node (lf 918828892453707914) (lf 133053121708086) (lf 918828892453707914) (lf 918828892453707914)) (lf 792729753094504590) (lf 133605361361107) (lf 68727329366109)) (node (lf 14429659287) (lf 101717107957927) (lf 9150562459341049888920) (lf 3309875)) (node (lf 990878240020267148) (lf 4094009373) (lf 1612345848116297798) (lf 3539307))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 119860459298954) (lf 134156727894226)) (node (node (lf 82208726765350394861289480) (lf 1876035) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 32439284441139) (lf 14564368595) (lf 3129438)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 1810525) (lf 3440961)) (node (lf 319523) (lf 1135011022027194524) (lf 66527500754985) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 1876003) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 3457297)) (node (lf 50031738707987) (lf 1116994424628740264) (lf 16980353181) (lf 3457359)) (node (lf 1482925) (lf 1679561) (lf 15906726115) (lf 3408255))) (node (node (node (lf 11476787339) (lf 119858445107246) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 663569) (lf 66528306077753)) (node (node (lf 46732801155093) (lf 133056342933606) (lf 46732801155093) (lf 46732801155093)) (lf 12685090997) (lf 14564384981) (lf 3162407)) (node (lf 120409073868947) (lf 102816351084699) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 96218610196615) (lf 118210990497927) (lf 110016824868412175078228012) (lf 15369109520)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15638012041) (lf 64329148555347)) (node (node (lf 3154255887) (lf 117660227125306) (lf 3154255887) (lf 3154255887)) (lf 3288719401) (lf 133605361344659) (lf 1711436585663037532)) (node (lf 14429642899) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3424567)) (node (lf 10403111055) (lf 95509714816837451367415836) (lf 15638257891) (lf 3375473))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 6241787981) (lf 1099011914909499570)) (node (node (lf 114908697059465) (lf 16643981379) (lf 114908697059465) (lf 114908697059465)) (lf 63225878470707) (lf 14832836821) (lf 3285391)) (node (lf 119309428007063) (lf 3825541145) (lf 68725718491165) (lf 3178821)) (node (lf 1368227) (lf 3825606689) (lf 136904835915977) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 15704342563) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094009387) (lf 6376005647) (lf 136905641320661)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 3825639475) (lf 118761685926038) (lf 3424537)) (node (lf 12550643867) (lf 1531963) (lf 778331) (lf 3359063)) (node (lf 1368103) (lf 1876173) (lf 130307900334251) (lf 3539327))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 1728595) (lf 1693419988130136120)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 16711885015) (lf 3162411)) (node (lf 33537319477275) (lf 103366643761306) (lf 1089999767986790562) (lf 3309923)) (node (lf 127005875364007) (lf 117661167575174) (lf 1135037413930598604) (lf 136349106503696)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 7181393995) (lf 1666395641519816786)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 401453) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 14429905047) (lf 101167352037526) (lf 121510733439179) (lf 3391803)) (node (lf 1261710) (lf 139100906021037) (lf 15504007335) (lf 3482023))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 100344827939109294114947084) (lf 66528306159701)) (node (node (lf 936845489248256140) (lf 15369683030) (lf 936845489248256140) (lf 936845489248256140)) (lf 102816619602099) (lf 14832803989) (lf 3449251)) (node (lf 972861642219094152) (lf 101717107974297) (lf 14832853149) (lf 3342661)) (node (lf 434217) (lf 175925618933792) (lf 1117020815994978472) (lf 3187075))) (node (node (node (lf 5033287691) (lf 16643981347) (lf 5033287691) (lf 5033287691)) (lf 4094009357) (lf 1504253957957566534) (lf 139104933028053)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 1777753) (lf 3391773)) (node (lf 102814874558603) (lf 32439015923739) (lf 1802456) (lf 3539287)) (node (lf 30239724199943) (lf 5839069255) (lf 1062978719843958954) (lf 10939924496))) (node (node (node (lf 42333143965709) (lf 102266795671606) (lf 42333143965709) (lf 42333143965709)) (lf 1360113478899417126) (lf 63228026216531) (lf 136905641107641)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796967) (lf 136903762043033) (lf 3359023)) (node (lf 85835946946058649289785356) (lf 4094124085) (lf 893029) (lf 3457383)) (node (lf 8486322021408760414342) (lf 5973352521) (lf 1925295) (lf 10939990040)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 129207314784459) (lf 134706483716307)) (node (node (lf 11745222795) (lf 138550948364346) (lf 11745222795) (lf 11745222795)) (lf 97318524493969) (lf 7852433491) (lf 139104597409980)) (node (lf 31337759301653) (lf 66524279136309) (lf 990912328639266970) (lf 3277117)) (node (lf 2214830105) (lf 851282596235411612) (lf 1908841) (lf 3391859))) (node (node (node (lf 9740205152083657170950) (lf 14362001443) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082649227) (lf 13758980237) (lf 64329148440629)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 47834326425623) (lf 3211529)) (node (lf 1269787) (lf 136901614297241) (lf 16980353237) (lf 3342667)) (node (lf 1482915) (lf 811075) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 1504253957554880526) (lf 9150688575524852891828)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 48934106505241) (lf 3227941)) (node (lf 14698111123) (lf 1414162721943142426) (lf 1859683) (lf 3440987)) (node (lf 88858040197222780681601030) (lf 6912794631) (lf 7315742765) (lf 9664225296))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 11879702695) (lf 102157552558725185994768402) (lf 136905573990584)) (node (lf 10268893331) (lf 1396146674501828646) (lf 16711885001) (lf 3506479)) (node (lf 121508719730843) (lf 68723570860085) (lf 1941733) (lf 3359083)) (node (lf 2751782921) (lf 14564270279) (lf 7315726385) (lf 10201096216))))) (node (node (node (node (node (lf 1138823) (lf 126454038577176) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 14027399305) (lf 202317387923504)) (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 133605361377491) (lf 68727329366077)) (node (lf 100615582834823) (lf 101717107957911) (lf 1794139) (lf 3424565)) (node (lf 990895282651873428) (lf 8389107757) (lf 1612345848116297766) (lf 3195245))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 128656552321162) (lf 134156727894194)) (node (node (lf 82209907429036952849072140) (lf 15435874371) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225610018867) (lf 14832804051) (lf 3162371)) (node (lf 119307280507029) (lf 66524279136281) (lf 68725718605909) (lf 3473729)) (node (lf 352291) (lf 4094107697) (lf 8121032777) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 1876131) (lf 110512261243017) (lf 110512261243017)) (lf 8633913990596238000266) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 119311441748119) (lf 3490065)) (node (lf 50031738707979) (lf 1116994424628740248) (lf 139103053717661) (lf 3490127)) (node (lf 1876141) (lf 1745097) (lf 15906726091) (lf 3441023))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 14027432081) (lf 66527500640313)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 136903762043093) (lf 3227943)) (node (lf 120409073868939) (lf 846779546229620890) (lf 133606435250403) (lf 3514795)) (node (lf 100616656707719) (lf 127007083520135) (lf 139104127639757) (lf 126453501706256)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 1663051) (lf 64329148555315)) (node (node (lf 3154239499) (lf 119859250413626) (lf 3154239499) (lf 3154239499)) (lf 3288719377) (lf 1089990970954121427) (lf 1711436585663037500)) (node (lf 118209782145171) (lf 101167352135846) (lf 12765570287955625000986) (lf 3473719)) (node (lf 10335993998) (lf 103916399665309) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 13355835527) (lf 11677319203) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 7315529805) (lf 133605831098546)) (node (node (lf 114910844559497) (lf 16912449603) (lf 114910844559497) (lf 114910844559497)) (lf 63225610002451) (lf 16443449557) (lf 3293443)) (node (lf 119309428007061) (lf 8120639529) (lf 14832853205) (lf 3227973)) (node (lf 1400995) (lf 175925887434800) (lf 136904835915945) (lf 3449251))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 3020251149) (lf 5033746447) (lf 136905641320629)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 972895731106496662) (lf 3490073)) (node (lf 14698127515) (lf 33539064487979) (lf 778327) (lf 3424599)) (node (lf 30239724216359) (lf 1876181) (lf 15772442827) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 133052584837166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 50033618231379) (lf 1693419987324829752)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 14564384921) (lf 3195179)) (node (lf 51129505521691) (lf 846779546229620890) (lf 1876069) (lf 3342691)) (node (lf 127005875298439) (lf 126457260597382) (lf 1067481769849749676) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 6107521035) (lf 1666395641519816754)) (node (node (lf 9731956871) (lf 128655343566906) (lf 9731956871) (lf 9731956871)) (lf 401449) (lf 1744981) (lf 139104664395965)) (node (lf 118209782145159) (lf 100617260679318) (lf 121510733439131) (lf 3440955)) (node (lf 1228942) (lf 139100906021021) (lf 127008828350631) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 12482723875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 14027432139) (lf 66528306159669)) (node (node (lf 936845489248256136) (lf 126458199326806) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617462112403) (lf 1761367) (lf 3482023)) (node (lf 972878684850667668) (lf 136901614297269) (lf 139103053766869) (lf 3211591)) (node (lf 10773348927599370633250) (lf 581699) (lf 1925227) (lf 3219847))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 1504246260973486094) (lf 139104933028021)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 66526426882133) (lf 3522845)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 1802448) (lf 3178841)) (node (lf 56628540203047) (lf 6912811079) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 9887797121271134789642) (lf 12214362166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899417102) (lf 50033618214931) (lf 136904835801273)) (node (lf 47832446984211) (lf 31339772796951) (lf 16711885013) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 958565) (lf 3506535)) (node (lf 1384489) (lf 7047094345) (lf 1892527) (lf 95667712540696)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 120410282221707) (lf 134706483716275)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (lf 97318457409680) (lf 6241853525) (lf 139104597278908)) (node (lf 31337759301641) (lf 3825655849) (lf 120960977617050) (lf 3350935)) (node (lf 2214830097) (lf 1135011022429913260) (lf 8121032807) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 14832771277) (lf 68727597867093)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 12617996333166656897094) (lf 3227913)) (node (lf 50029725442067) (lf 136901614280857) (lf 14832803997) (lf 3391821)) (node (lf 1417385) (lf 696387) (lf 1630362445917470762) (lf 3539325))) (node (node (node (lf 10403029131) (lf 102266258800686) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 1712209) (lf 9298262528114529304756)) (node (node (lf 15944596496403) (lf 16912449637) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 66526426882073) (lf 3260709)) (node (lf 12550627467) (lf 103916399648939) (lf 63229100089443) (lf 3473755)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 68726792478765) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 96218744414351) (lf 120410953392339) (lf 136904768684216)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 14564270233) (lf 3522863)) (node (lf 121508719730837) (lf 68723570860061) (lf 2007269) (lf 3391851)) (node (lf 3825606697) (lf 15638012103) (lf 7315529777) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 15638143177) (lf 202317119488048)) (node (node (lf 1140973579) (lf 138550679928886) (lf 1140973579) (lf 1140973579)) (lf 3288719405) (lf 120410953375891) (lf 68727329235005)) (node (lf 118209782161559) (lf 101717107859607) (lf 51133398278219) (lf 3359031)) (node (lf 990895282651873420) (lf 8389107741) (lf 1612345848116068390) (lf 3244397))) (node (node (node (lf 13355786375) (lf 133051376877596) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 1679437) (lf 134156727763122)) (node (node (lf 82209907429036952849072136) (lf 15704342595) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 32439150206995) (lf 16443416787) (lf 3187075)) (node (lf 101715094462601) (lf 3825639449) (lf 68725718605853) (lf 3522881)) (node (lf 417827) (lf 4094107681) (lf 8121032745) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 15435874339) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3522833)) (node (lf 10537361555) (lf 1116994424628641944) (lf 9298154428528259072156) (lf 3539279)) (node (lf 1876149) (lf 1876169) (lf 15906726059) (lf 3473791))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 14027399313) (lf 1693419988130267224)) (node (node (lf 954848893111279762) (lf 138553901154406) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443187381) (lf 119311441764505) (lf 3309863)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 1053968771944571042) (lf 3162467)) (node (lf 127005875314855) (lf 127008023044231) (lf 139104127639725) (lf 128652524994576)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 6107537483) (lf 64329148424243)) (node (node (lf 3154239495) (lf 12483076154) (lf 3154239495) (lf 3154239495)) (lf 401455) (lf 981902380739747986) (lf 1711436585662906428)) (node (lf 12282159239) (lf 101167352135830) (lf 12765570287955624935450) (lf 3522871)) (node (lf 10335993998) (lf 139100906021045) (lf 15638257863) (lf 3441009))) (node (node (node (lf 11208417415) (lf 11678277678) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 7315628109) (lf 2007157)) (node (node (lf 792713258540826760) (lf 119861129461846) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031301390908245950482) (lf 14564368533) (lf 3326211)) (node (lf 119309428007049) (lf 8120639513) (lf 14832853197) (lf 3260741)) (node (lf 1466531) (lf 175925887434784) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 6375956495) (lf 139104664576213)) (node (node (lf 14161191059) (lf 15436914790) (lf 14161191059) (lf 14161191059)) (lf 3557187605) (lf 118761685827734) (lf 3522841)) (node (lf 102814874558611) (lf 33539064487963) (lf 14832836817) (lf 3473751)) (node (lf 56628003282983) (lf 125358554317000) (lf 15772442795) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 136351119769646) (lf 15944059559947) (lf 15944059559947)) (lf 26941189349415) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 47830433718291) (lf 136355683172466) (lf 47830433718291) (lf 47830433718291)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3244331)) (node (lf 51131384602653) (lf 102816283967642) (lf 827491) (lf 3359079)) (node (lf 6715398561535624495238) (lf 1646665) (lf 1135037413527748780) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 7181262859) (lf 1666395641519685682)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 401425) (lf 5973385299) (lf 139104127525053)) (node (lf 7896026202252887867526) (lf 1515577) (lf 120410684874907) (lf 3473723)) (node (lf 10335993998) (lf 139100905971869) (lf 15503777959) (lf 3539313))) (node (node (node (lf 13745036271623) (lf 12483584058) (lf 13745036271623) (lf 13745036271623)) (lf 129205167038635) (lf 14832738507) (lf 68727329415253)) (node (node (lf 936845489248239752) (lf 128657222615126) (lf 936845489248239752) (lf 936845489248239752)) (lf 133602945179827) (lf 48934106587159) (lf 3547567)) (node (lf 972878684850667656) (lf 101717107875993) (lf 139103053766861) (lf 3244363)) (node (lf 1384611) (lf 614467) (lf 59930564976683) (lf 3375485))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 1504253957957566478) (lf 9298276040563618513108)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 48934106603545) (lf 3293473)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 1769680) (lf 3359067)) (node (lf 56628003266567) (lf 6912925767) (lf 8389501035) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 117659958689846) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 63227757748243) (lf 136905574121688)) (node (lf 47832446984199) (lf 31339772698647) (lf 14564368537) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 1876195) (lf 3539303)) (node (lf 3288670247) (lf 7047159881) (lf 15705358510) (lf 100065759117336)))) (node (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 129207314768011) (lf 134706483585203)) (node (node (lf 783705509597364358) (lf 14630469699) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318457376912) (lf 7852466261) (lf 139104060407996)) (node (lf 48932092846089) (lf 3825655833) (lf 120960977551514) (lf 3375425)) (node (lf 2214797329) (lf 1135011022429913244) (lf 7047274569) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 14630469667) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 15906513101) (lf 68727597867061)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 12617996333166656897046) (lf 3293453)) (node (lf 50029725442059) (lf 136901614182553) (lf 16980353229) (lf 3359055)) (node (lf 1482921) (lf 630857) (lf 1630362445917274154) (lf 3359103))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 663629) (lf 9298276040562678857908)) (node (node (lf 29139004497941) (lf 16913309820) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 66526426865689) (lf 3309861)) (node (lf 14698111115) (lf 103916399648923) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 88859811120682653817520134) (lf 98531217821732469624815622) (lf 8389501005) (lf 119856431841296))) (node (node (node (lf 918820095555379338) (lf 126456051843126) (lf 918820095555379338) (lf 918820095555379338)) (lf 11745452175) (lf 133605092925651) (lf 1121530463204868280)) (node (lf 10268893319) (lf 1396146674501730326) (lf 16711884953) (lf 3162419)) (node (lf 121508719730829) (lf 4094074909) (lf 1892455) (lf 3457387)) (node (lf 7046832169) (lf 13490512009) (lf 7047094321) (lf 119856968712216))))) (node (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 14564270217) (lf 1990771)) (node (node (lf 1140973575) (lf 12482797626) (lf 1140973575) (lf 1140973575)) (lf 3288719401) (lf 133605092909203) (lf 68726792364093)) (node (lf 12282159251) (lf 100617327796375) (lf 52232909905947) (lf 3408183)) (node (lf 990895282651824268) (lf 68723570810909) (lf 1612345298024710182) (lf 3285391))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 114908697059469) (lf 16241279043) (lf 114908697059469) (lf 114908697059469)) (lf 32439284424723) (lf 14295916693) (lf 3227907)) (node (lf 119307280507017) (lf 8120639541) (lf 68725718556701) (lf 3547567)) (node (lf 811043) (lf 4094042145) (lf 108807751456828358694338600) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 15436374118) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 6376005703) (lf 139104933028083)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 8929061901273685835922) (lf 972895731106496662) (lf 3277079)) (node (lf 10537361547) (lf 1116994424494424216) (lf 6376087639) (lf 3342675)) (node (lf 1026919682631073954) (lf 1745101) (lf 130307900334283) (lf 3506559))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 114912656949392) (lf 1693419988130267192)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 14564384969) (lf 3326247)) (node (lf 1286173) (lf 103366643826842) (lf 1089997568963535010) (lf 3228003)) (node (lf 100617059360903) (lf 126458200129735) (lf 139104127393965) (lf 133050571571216)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 7181279307) (lf 63228563054643)) (node (node (lf 9731956875) (lf 15369453626) (lf 9731956875) (lf 9731956875)) (lf 3288719377) (lf 1089988771796639890) (lf 1711436585126035516)) (node (lf 14429642887) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3359035)) (node (lf 1261718) (lf 103916399599773) (lf 15504007367) (lf 3457393))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 7315496973) (lf 68727597867123)) (node (node (lf 936828446616682632) (lf 14362124374) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3350935)) (node (lf 828746454143238280) (lf 66524279021593) (lf 16980353243) (lf 3293509)) (node (lf 1859747) (lf 175925887369248) (lf 1049465172316979368) (lf 3539321))) (node (node (node (lf 2885804043) (lf 16241680498) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 6375923727) (lf 139104664576181)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 118211594469526) (lf 3375389)) (node (lf 120407060603027) (lf 33539064422427) (lf 14765719760) (lf 3490135)) (node (lf 56628540153895) (lf 1630279) (lf 15772246187) (lf 9663963152))) (node (node (node (lf 24740957921293) (lf 138550143057966) (lf 24740957921293) (lf 24740957921293)) (lf 25841409253391) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 47830433718279) (lf 138554706460786) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 119311441666201) (lf 3309867)) (node (lf 51131384569869) (lf 1548349) (lf 860261) (lf 3424615)) (node (lf 8486285992611741450374) (lf 7047028807) (lf 1925351) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 1666395090623021106)) (node (node (lf 11745239183) (lf 136351925076026) (lf 11745239183) (lf 11745239183)) (lf 97318524526737) (lf 6241820755) (lf 139104597410012)) (node (lf 1253401) (lf 3825655861) (lf 120960977617098) (lf 3522875)) (node (lf 18143888220177) (lf 139100905906333) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 548899) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 15906480331) (lf 68727329415221)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 48934106488855) (lf 3383707)) (node (lf 972878684850651272) (lf 136901614297257) (lf 139103053766813) (lf 3293515)) (node (lf 1417379) (lf 680003) (lf 58830516477995) (lf 3391869))) (node (node (node (lf 5033517067) (lf 16912769148) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 1504253957957533710) (lf 9298276040563618513076)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3178789)) (node (lf 12550627475) (lf 1414163272302936090) (lf 14765719760) (lf 3391835)) (node (lf 56628540137479) (lf 5839052807) (lf 7315742797) (lf 102264245534736))) (node (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 1360112928808026126) (lf 63228026183699) (lf 136905574121656)) (node (lf 10256632912558071889926) (lf 30239992635415) (lf 136903762026649) (lf 3457327)) (node (lf 121506572230805) (lf 8389107771) (lf 1908965) (lf 3342697)) (node (lf 3825541159) (lf 14027399367) (lf 7315726417) (lf 102264782405656)))) (node (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 128657491853515) (lf 133605898215603)) (node (node (lf 1187857) (lf 827459) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 7852499029) (lf 1139544861982818492)) (node (lf 84628054252200188107210772) (lf 8120639543) (lf 120410617757850) (lf 3408193)) (node (lf 1297054836503805968) (lf 1135011022429847708) (lf 7047274537) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 14631067738) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 14027432077) (lf 68727329169461)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 133603213598867) (lf 12617996333166656798742) (lf 3375377)) (node (lf 50031738724379) (lf 833265998702641304) (lf 14832738461) (lf 3408207)) (node (lf 1876137) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 3383707))) (node (node (node (lf 10403045515) (lf 117659421818926) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 663625) (lf 2039929)) (node (node (lf 46731190542357) (lf 128658296356966) (lf 46731190542357) (lf 46731190542357)) (lf 16443154611) (lf 12691900403601361141784) (lf 3326245)) (node (lf 14698373275) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 100617059377319) (lf 127008023060679) (lf 8389500973) (lf 9664503824))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745419407) (lf 118211795902611) (lf 2072701)) (node (lf 12282175639) (lf 1396146124410372118) (lf 136903761928345) (lf 3277107)) (node (lf 846763051944411276) (lf 8389107765) (lf 57731273252903) (lf 3506539)) (node (lf 3825541129) (lf 14564335817) (lf 202317388120144) (lf 10201374744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1782479c4830989 0xa343e948f58ae2 0xee42c048f7852a 0x69c2c148f98766) (w 0xffc1e648fb8342 0x23fe47b860491fb 0x1c74480c7bf0ed9 0x24163df871c9207)) (q (w 0xd9a392c6b50e49 0x1eac3d449078272 0xec2485c7211213 0x13bc1e6490d852a) (w 0x24463df86f0921f 0x1a82489c59b0cc9 0x1ef248ac6b70f7a 0x24043d249178f7e))) (q (q (w 0x1c3e3df870e9233 0x161c48dc6b30ee1 0x245e48b87a4923b 0x2414378491f8d42) (w 0x248618a830c8de3 0x1e22491c43311f9 0x249e3de89258f7e 0x1e12494c6a10c0a)) (q (w 0x17862f086d90f46 0x9c2361c7630d85 0x8641b4492b83a6 0x24443c4492d8272) (w 0x24c614683b0925f 0x1f22499c7c70d41 0x209a49ac6a10d6a 0x166c47f493786ea)))) (q (q (q (w 0x24e6111827291ff 0x24ee0d682bf001d 0xab436b87b10df9 0x4440ca46fd8366) (w 0x24fe18f82f8927b 0x19724a0c3770755 0x1bc44a0494385ca 0x251e146894584e2)) (q (w 0x252631e83790d15 0xa2614485a50c01 0x13324a5c023008d 0x1db24a6c3f707fe) (w 0xdbc483476d924a 0x253e16c82c0920f 0x254612c825b0d31 0x248a4a9c70f0e39))) (q (q (w 0x146c2a885530942 0x13f433d49558a3a 0x2566323862492af 0x64a4adc4fb0aa9) (w 0x4040c7495d8202 0x3fc080887492bf 0x20ec0074961831e 0x4c24b2c09912c7)) (q (w 0x1ed24b3c4eb0202 0x13bc09849698d6e 0x1e443a044ef8202 0x25b627e867c92d7) (w 0x1be43a1c7630e85 0x1ac6358870892df 0x1c263db87b90e3d 0x1c424b8c7bf0ea9))))) (q (q (q (q (w 0x20fc00749738f72 0x25d64b887b4907f 0x3a4bbc857001d 0x5140a38835906a) (w 0xefc357873092f3 0x1f0c350497b8dbe 0x24d649a870c92fb 0x25fe29e85390799)) (q (w 0x22b2272c4e5121d 0x2552487c5490a96 0x1acc37b49818a5e 0x261639182751307) (w 0x15e42bd83990d31 0x3a4c3c1c3038a 0x26261e688439086 0x22b40ac815d001d))) (q (q (w 0x262e2a4854b1076 0x19a2382c7bf0e09 0x1c1438e498d9216 0xd524c8c2fd131f) (w 0x15ec34b4993853e 0x145c49189958af2 0x1d2a4cbc52f0aa6 0x1efc3a449998f56)) (q (w 0x1d4635a87508e93 0x1f12418c831001d 0x1a8437b899b8f22 0x1bea4cec2750def) (w 0xc7c45c46fb8d6a 0x14d41e6499f90ea 0x268e3dc87b69343 0x1bfa4d2c15b001d)))) (q (q (q (w 0xabe36d82af0d52 0x1aa6458883b038d 0x1bfe2bc857b0d31 0x215e46e8857038d) (w 0x1abe0d986af0dbd 0x63a36fc0990321 0x26a60ab89a781f2 0x13f44d5c6470cf1)) (q (w 0x20ee41d89a4935b 0x15d44d2c57b0c45 0x26c6030836c935f 0xc4a4d9c15f0329) (w 0x20fa4dac1a9035a 0x26de0af815b02ae 0x56c4dcc0990329 0x56c0ab800e9377))) (q (q (w 0x17c06a800e937b 0x4440c9818f061a 0x17862f081b2937f 0x27061aa89730e0d) (w 0x1cf24e1c6470c45 0x5640c749c592d2 0x27263df873c938f 0x19d24e5c7b90ead)) (q (w 0x1d4425f49cd8c8e 0x5ec07447518e1a 0x23024e7c2e70962 0x274e47089d188e2) (w 0x27561bb83751051 0x1a841d789050f79 0x20824ecc38513af 0x22524edc89106ea)))))) (q (q (q (q (q (w 0x21ba4eec82506ea 0x23aa4efc811070a 0x16124f0c823070a 0x20b400749e38b36) (w 0x26d64da800e93cb 0x324258817701d1 0xb7616e80e893cf 0x27a62ba857b0c41)) (q (w 0x7ba4f5c47f0991 0x1d8c3e341ef8352 0x15dc2bd86768f8f 0x27be359878e93db) (w 0x27c62bc843d0bd9 0xd5a3bcc7bf0ef1 0xd0a4f9c37b0446 0xec21a1c345037a))) (q (q (w 0x26141d843458516 0x1eac3cd49f58516 0x27de3df87968f37 0x7041a049f98e3a) (w 0x1c241d649fb8376 0x21dc0e988c093fb 0x2806384868c93ff 0xd9a3cbc9690f2d)) (q (w 0xd524b4c2d905c2 0x28161d68a0392a6 0x1b5c503c7b10d45 0x894504c1b30002) (w 0x18c43344a0b843a 0x26dc04987dc941b 0x1ee43cc4a0f82be 0x284618f88e88f33)))) (q (q (q (w 0x284e13986f1075d 0x250ac29f0611 0x1e2a351c6a50d46 0x18bc30a46a59346) (w 0x1c443dc86f2942f 0xc7418f88089433 0x254e4a983569437 0x21b250ec377075a)) (q (w 0x146a50fc8970446 0x1ad438b4a2182be 0x288e07581948d6b 0x159a512c1d30b0d) (w 0x1c2a2b3c1af0aea 0xc7c1d8470b8d66 0x28a62cd866a944f 0x1c8a492c9250e79))) (q (q (w 0x18b434b46b38d66 0x28161ba8a049457 0x1a6a359c6b30f1d 0x2812516c62d06de) (w 0xaa430b4a058552 0x268629989a0945f 0x34c0c74a318a2e 0x28d625586589467)) (q (w 0x28aa51bc98f05f5 0xda251cc6110ba6 0x18b434d4a3b8a26 0x1df63c8877c947b) (w 0xd52385c70b0ee1 0x88c2de4a3f8552 0x1dee3dc877a9483 0xd4a521c5d30d39))))) (q (q (q (q (w 0x24bc1394a458d6a 0x291e257869c925f 0x2d2524c62d0cd1 0x17543474a4b880e) (w 0x1d263a48788949b 0x180a527c4830a3d 0x1eac3b74a518baa 0x295629683cc94a7)) (q (w 0x295e0168031099d 0x132452cc4a90799 0x132252dc43b129a 0x10d428d4a5d87f2) (w 0x298625583cc94bf 0x298e27084e70799 0xd1a532c4f90799 0x128c1e64a678376))) (q (q (w 0x19ec172865a94d3 0xb6c1cc4a6b8cea 0x29be2958a5494db 0x19a2538c0d7031d) (w 0x6ec14d4a7389b6 0x28e42dc429b853a 0x28e63828788853b 0x1c2e2c2870b05f9)) (q (w 0x19ea53ac62d0ce9 0x29e618a8a778b32 0x19d433c82130b5d 0x29f63be85bc94f7) (w 0x1c5638a898304e5 0x29fe186820503dd 0x63c06a8a818626 0x1fc40074a83820e)))) (q (q (q (w 0x2a162a4883e8fe3 0x1a3a543c549117d 0x180a35bc6b70f6a 0x281c3944a898f12) (w 0xd4503c3bf0002 0x48406f80db006e 0x159201bc197023e 0x282206fc5f30be2)) (q (w 0x197208fc2a1054e 0x231a545c69305d2 0x128c2a84a8d8a92 0x3a548c4c9151f) (w 0x15ec53541b5836a 0x23c0c84a938cea 0x2a5e2a48876952b 0x188a54cc5490ff9))) (q (q (w 0xaec1894a9b8ab2 0x155421d8550953b 0xf041e38501153f 0x2a8e2a588b09543) (w 0x154c552c9230aa1 0x2aa62a58962954f 0x6ca555c2bb06d9 0xffc2a8497b92f6)) (q (w 0x12ac34b4aad8aa6 0x2ac62a588b4955f 0x217a559c54b0fb5 0x191c34b4ab58a96) (w 0x2ae62008554956f 0x2aee456813f1031 0x2af642f854710c1 0x2afe34982e90741))))))) (q (q (q (q (q (q (w 0x4522b2c5750ac9 0xfe41f44ac181a6 0x2b0e24184c887d3 0x1472562c0050139) (w 0x2b2629a8ac78832 0x146c565c4af0c41 0xa44f24acd8902 0x63c0c980d500be)) (q (w 0x2b46297869a959f 0x2b4e33a82130cf1 0xec252eca5d099d 0x6ca4c7c2fb131e) (w 0x297c28f42af855e 0x2b5615d862a94bf 0x19a256bc4630aa5 0x18bc48bc6a1122e))) (q (q (w 0x2b6e4e587c095b3 0x281a56ec6a10a12 0x188256fc40d0826 0x13a42644ae18ac6) (w 0x145c033842295c7 0xe141d64ae58a36 0xb7c30e865895cf 0x26364c683ac95d3)) (q (w 0x1d52575c15f06cd 0x16e235bc5090d6e 0x11ac5034aed8baa 0x13d41e64aef88e6) (w 0x13cc5324af189f6 0x2c400f804694cb 0xa4c3004af3816a 0x2bde15d862295eb)))) (q (q (q (w 0x64257ac5a515e9 0x24d417d4af98296 0x2bee047818a926b 0x1e4457ec7c50d41) (w 0xd9c42d4aff8e82 0x2c0e14f82fa9603 0x7ba582c23d1555 0x1f0435042038406)) (q (w 0x1edc584c7b9160f 0x1a843e3874e9617 0x2c3658586888f8f 0x2c3e0f183350621) (w 0x1ede3db87b90f81 0x61a398c731077d 0x1ed43454b1184ce 0x1a844cd87709627))) (q (q (w 0x2c562cd899b8b02 0x166c2c089190cd5 0x1c24347491990ce 0x2c662e08620962f) (w 0x1db62ff876d0b01 0x1a3a3a7c7630e9d 0x24ea3dbc6a10f6e 0x12bc2a84b1b847a)) (q (w 0x2c6658c8b1d8956 0x1f2258fc45b08a1 0x2c8635083590d6a 0x2b9a591c3eb0989) (w 0x1c9c3864b258e4a 0x3c419189348e1b 0x2ca61bd8810964f 0x2cae262802f0991))))) (q (q (q (q (w 0x216a596c37b06a9 0x2cbe1b7837b06ca 0x1542598c45b0aa5 0x2cac5914b3389a2) (w 0x2cd619b867a9647 0x153a59bc4e914f5 0x10f42a94b3989d2 0xf3459ec4411677)) (q (w 0x244a58ccb1910ca 0xb40f74b3f923e 0x2d0e185830d1683 0xc2c18681bd1681) (w 0x2d162528a7a9683 0x153a5a3c3d50975 0x2d125a4c441087a 0x2c6459e83cd14ca))) (q (q (w 0x249c3504b4590ca 0x2d2e04989bc924f 0xefc3b287b10e51 0x1284251854e8e53) (w 0x2c6459e8865079a 0x158426b8728969b 0x11443b684bb081a 0x1efc3a6873d07aa)) (q (w 0x17fc3c787890f22 0x2af442f8b4d08b6 0x124c240847d10c2 0x21742cd8b3d079a) (w 0x181c43288631056 0x2c6423485d30b66 0x1ca64338b4510da 0xc3239ec59b0b01)))) (q (q (q (w 0x1cac1df476d81a6 0x1c4658487108e57 0xba41b3478f86ae 0x1ca62f787289613) (w 0x1f4a58cc37710b5 0x13a45914b3d806e 0x2d360758192968b 0x12fa5a7c4d10aa9)) (q (w 0x134454f4b51969a 0xf5422b808316a2 0x1d043e187ab0e96 0x64a5a8c7c50f22) (w 0x26f25a5c18f1696 0x2d2c0c880af0042 0xdb42e6862a937b 0x9c0c4808f1276))) (q (q (w 0x1f4c2218b4b137a 0x20b422d84610aa6 0x10642968516937b 0x16ba5a9c8611697) (w 0x2d5633d82098412 0x1432567cacf0621 0x11ac077813f15be 0x12fc3f9881108e6)) (q (w 0x134427e853f0976 0x26f42aa855310b6 0x20ac42e845b08be 0x1f043dc875710c6) (w 0x26f63e187ab0e96 0x2d425abc62d0d19 0x219c35083d5137a 0x2d4659984ba937b)))))) (q (q (q (q (q (w 0x148459884510a0a 0x1e443a58741137a 0x1a843e187c50f56 0x2ad41e6886707aa) (w 0x2d4c5a2885f10ca 0x155a3a0c865079a 0x1cbc1df474b88b6 0x26f62ac86208f8b)) (q (w 0x244c2c08b598c5a 0x1efc3d587a50ede 0x2d6e2cd87bd0f86 0x188431582df0cb9) (w 0x44452b831096bb 0xc541918859137e 0x1564436882d1232 0x26fe432867f16ba))) (q (q (w 0xc8c52bc91f0cd5 0xf3c267811110b2 0x21b42cd8549137e 0x13ac3f98b5310ce) (w 0x21941e68b2309a2 0xf544cd49bf8e82 0x219c436859b0a8e 0x1d0433f8b5d0ab2)) (q (w 0x2d4c4df885f10ca 0xeb24cdc865079a 0x19924dfc32d0332 0x2c8c2a484d1123e) (w 0x1ca44bf86970c5a 0x1d04436859b10ca 0x2d4e4cd886f10ce 0x1a82518c4191461)))) (q (q (q (w 0xf54599886d16b6 0x2d4c42f8abd12fe 0x266c4378a3110c2 0x1d0443283cd10ce) (w 0x266e27b86788e83 0x29ea3aec7630eb9 0x19241e3886514ca 0x58c28f4a318e82)) (q (w 0x1d564828754957b 0x219a482cb1510cd 0x12ac2a84b53967e 0x2c7658e874096b7) (w 0x2b3a5afc4e10e81 0x1d3442c84bf01d6 0x1dc43f987910646 0x24642c0831509ea))) (q (q (w 0x189443383d50b36 0x217c26886210ab2 0x28c4436874116be 0xf5458a4919963a) (w 0x1564436886710be 0x2c745188b230c42 0x138459149199232 0x2464567cab51463)) (q (w 0x1c441aa47418e82 0x246639e88668e23 0x193458ac5390d2d 0x1a8456d850a963b) (w 0x15525afc13f15b7 0x1a5a5b0c5530952 0xf544824b6392fe 0x2d9e1ea845096cb))))) (q (q (q (q (w 0x2a3a3a0c5ef0e81 0x29c25b4c7410942 0x63a538c48d01a6 0x1d5c2858b6b8272) (w 0x130c35087c10f72 0x10ec29084690aaa 0x14b44308a710a92 0x1d044328b69079a)) (q (w 0x63c02f81928eaf 0xc8c37281d88f83 0x19ac2c18761065e 0xefc3d2876f0e5e) (w 0x1f0c31d87bf0f56 0x1a845a983d30f7a 0x134427587f3120a 0x217400780110aa2))) (q (q (w 0x166c431882d1056 0x1d5c1e6842510ce 0x218453884870a92 0x18645b1886f16d2) (w 0x1d042ac88650e52 0x1dbe18688588e5f 0x1cbc2a884c30f81 0x1d5c5b4874114e2)) (q (w 0x1e443a68b508e5f 0x2ad41ea89190ee2 0x1d5c397848310be 0x1d042ac886708d2) (w 0x1d5e3e384ba8e5f 0x134442f8ab507aa 0x1cbc4368a7b166e 0x1d0423488650c32)))) (q (q (q (w 0x10d4553472f90ce 0x1f0e21d85548ee3 0x20b63a08b6914e1 0x1cbc39487710ba1) (w 0x1d04416847d079a 0xd840b2477190ca 0x1f0c26187c1031e 0x11f41e6853f090e)) (q (w 0x2a7c1e647c390ca 0x20b4432847d120b 0x2d4c43649198e82 0x18b448c84d109d2) (w 0x152439787c30c46 0x1dc43a0882d10c2 0xd4c34185fe8f87 0xaec3e9885b08c2))) (q (q (w 0x19ac191885915ae 0x1c9c3c487a50e2e 0x2d4c3de87c90f7e 0x134427587f30d42) (w 0x21bc436859b153e 0xa7c30e8b63166e 0xf34430854910ce 0x1c5e10c886508fa)) (q (w 0xec23dec3cf08ad 0x118c47f47bf863a 0x29c62a9891988b6 0x1eac3c6886710da) (w 0x13a443689130f52 0x154426888670c5a 0x1dc43e187170c46 0x2194416847d079a)))))))) (q (q (q (q (q (q (q (w 0x1c5e39787410e52 0x1d5a394c52d0aa1 0xf341ea872909a2 0x120c240885f156a) (w 0x1d0423488650e2e 0x81c4a5471790ce 0x32e06582dc8e53 0xb1216ec1af0ac9)) (q (w 0x6a40f642c5835a 0x15962bd865483db 0x196a32ac57b0cb1 0x6bc2b446598af6) (w 0xb0e0d682c28ad3 0x90a11fc1ab047d 0x6ac12042438356 0x7c60d481f08483))) (q (q (w 0x195a163c1ad058d 0x6b416046578af6 0x196e2bd89428583 0x17aa32ec57b0cb9) (w 0x15dc2d745eb8af2 0x16c62bb85b08b5f 0x17a22f6c5790bd9 0x6b44a745e98af2)) (q (w 0x1d062bd8a348e5f 0x2ba206fc1af01bd 0x12bc54547578af6 0x8ae0d1822a8ee3) (w 0xf72321c5730c85 0xed420b43dd8766 0x8b60d1822c882f 0x19122d3c56f0b4d)))) (q (q (q (w 0x15cc32046458ae6 0xab60d282ac8c83 0x11e20ecc1a103b1 0x68c1144479876e) (w 0x7760d081dc8453 0x157a0edc1a103b5 0x69c2ae455f834e 0x15860d385608abb)) (q (w 0x1bf23d4c103161d 0x14ec2a846fd834a 0x20b60d18a0a8f87 0x2bba4a1c3b515bd) (w 0x1aac000494b876e 0x1ab635680008d57 0x6ca000c6a70001 0x1b640d946a78dae))) (q (q (w 0x1b6636d81b28daf 0xb5a0d9c6dd0365 0x1cb41df42d78e06 0x10c639d8430877f) (w 0x1b42350c7c90d41 0x1ee421846d18f72 0x1b263d586c88863 0x1b0216bc7ab05ad)) (q (w 0x1d8c36546c18f22 0x1b1639386c48d97 0x1b4a366c7270d99 0x1ec43b246d38e4e) (w 0x1b763d886e08db7 0x1e0a370c7b10dd1 0x1ecc37546e98f66 0x1c0e3d187668dd7))))) (q (q (q (q (w 0x1b8a35dc7a30d75 0x1e8c00046e38f46 0x1b5e3d186d68003 0x1b62393c7a30e55) (w 0x1e1c1df46d98f0e 0x1af63b086bc877f 0x1cda36ac7610da9 0x1d84355472b8ec2)) (q (w 0x1cb63b087c48d57 0x1ab2373c71b0dcd 0x6a400746ad8e36 0x6e60dc800e8353) (w 0x3a0d7c1af001d 0x6b400741ab8356 0x6de0db800e835b 0x3a38dc847001d))) (q (q (w 0x203c0074737909e 0x1d86429800e8e77 0x3a3b1c84b001d 0x1c0e3400f8fa2) (w 0x2e00581c6800f 0x157a006c00d038d 0xee42ae41c78772 0x157e1dc85608abb)) (q (w 0x15720e3c56d038d 0x15b42af455d8ada 0x15862ba85688abf 0x1d5a06fc57501bd) (w 0x15ec3b84569894a 0x135c269872c8eaf 0x1d9e18788588ecb 0x2d9a38bc5ef0e2d)))) (q (q (q (w 0x12842a847718822 0x1e1e4e5873e8f07 0x199a3c8c13f1659 0x1e94300868b0746) (w 0x2c1c48a89ef1346 0x8c0f747a395fa 0x1eae06c86228047 0x6b23d8c0290625)) (q (w 0x12323d9c00b000e 0x28a23d5c6210f56 0x21823dcc9150f4a 0x104428747c58a92) (w 0x1f461ba83ac8f93 0x2b72407c9cb160d 0xfc44bd48478822 0x213e2a48b529097))) (q (q (w 0x452429c7170be9 0x434101494f804e 0x1a32101c30d0616 0x1941204a0b9652) (w 0x140698a80946b 0xd9c12c82409517 0x35c56fc36d15bb 0x245438e4ae98012)) (q (w 0x1a34483850a95df 0x2c1c3da89cb161f 0x249c3014b29922a 0x2d461a785bc965b) (w 0x272c3bd868b0a1e 0x2d9e48a8b070f6a 0x2da61d786b30c05 0x10cc2a94b6d86ee)))))) (q (q (q (q (q (w 0x2dc620d851c96df 0x128c5654b7382be 0x188c252862a9597 0x2dde09c819096eb) (w 0x11542868b798106 0x1dfc3a18b7b8eba 0x155422d841115da 0x24cc4b58b7a8eff)) (q (w 0x21a25bdc41115fa 0x21bc43085210efe 0x2b2c43085490ab2 0x1dfe254852b0a72) (w 0x174c58a8aed10dd 0x156457e877d0b72 0x2b944308b5b0822 0x21941e6877f10d2))) (q (q (w 0x1df457e4b7d8e2e 0x2d6a5bfc86915da 0xf345be86210efe 0x1dfc3c1871710ca) (w 0x1e0e38b8865079a 0x1a6c5adc2650bd5 0x218258acb1516fb 0x2ad42a4847d15ca)) (q (w 0xf3438b877f0f06 0xe0c357477f90ca 0x23dc4ef83ae8f07 0x1a3c4ba850c9703) (w 0x2e0e1bd8525027e 0x51c0c880590301 0x43408381ae970b 0xddc35983ae970f)))) (q (q (q (w 0x2e2e49385fe9713 0x1dfa4dec4691379 0x34c2464b8d953e 0x2bb45ac8688971f) (w 0x2d662ea877b1346 0x116422f83d71295 0x20c5ac873f08aa 0x11a409c813d0322)) (q (w 0x20ac43185090a1a 0x3642464b598822 0x8643168b2f0c42 0x16f434786890ab2) (w 0x25c43be87b515da 0x1b3459e4b2f8eb6 0x27943c08323152a 0x4440848aed10b2))) (q (q (w 0x63c2ac802701d6 0x4e409e8b5d0322 0x2194284850d08d2 0xf1c415885d10c6) (w 0x1b36436867f084a 0x2cbc2928b5910d1 0x140c21283c710be 0x175420885250efe)) (q (w 0x1b32597c71710d2 0xe1434746cd8a4a 0x1fcc36689710f6a 0x149459784e909d6) (w 0x10442ea8b8d09a2 0x1b3638b88690efe 0x61406382e701cd 0xc42597c18f0302))))) (q (q (q (q (w 0x1daa59ec10d03d6 0x2bfc22a4b598d5a 0x2e4629f8ad695ff 0x2d725c9c0610481) (w 0x2dfc4d48559091a 0x1dfc1e388650a02 0x2e3433f87170a06 0x87c0fe86ae972b)) (q (w 0x252430185ff0ed6 0x268c3c481c70b7a 0x24545bf885b0ef6 0x218c4368b95160e) (w 0x214c2be86071056 0x7f638b88690baa 0x216c47b819d16d9 0x13f43f98b2f0292))) (q (q (w 0x1e1c28749498fa6 0x133c041846908aa 0x27941f2810f0326 0x2cbc09c8147028a) (w 0x10fc4a481fd09d6 0x14fc5988b910aa6 0xf1c42986cd1022 0x10442ea8b8d0efe)) (q (w 0xec20fec71710d2 0x7ec37e46cd95de 0xec4485866a8f0f 0x3400389e49293) (w 0x11a43124b6d8016 0x252a5cac29f171b 0x2cec55b4b9787a2 0x12f409c8a229733)))) (q (q (q (w 0x2141e8894b0a1e 0x11542288083002e 0x10444e587430e9e 0x118c3e98b071266) (w 0x1094415886308b6 0x154c511c4d110d2 0x1dfc29e8717153e 0x2e6e0fe886f10be)) (q (w 0x245a5cec4610c05 0x140b24b9f8646 0x2e8e04181929743 0x1c744e4811108aa) (w 0x216447b819d075e 0x134427587f3173e 0x18b41b78411153e 0x10f43e98b630d3a))) (q (q (w 0x21a4432845b08c6 0x2e6c436853d0e2e 0x154c3bf81fd10de 0x1dfc0fe886f0a7a) (w 0x2adc21e8b38973f 0x21bc29e8b9b173e 0x25ea0fec77f03fa 0xa7c54d4b9b843e)) (q (w 0x21a42ea87b69537 0xaf4083830c8f6f 0x248614f8920973f 0x2f416485a50df9) (w 0x12f448b866505e6 0x24cc3a789150f4a 0xdbc1aa83ab0cc6 0x21bc5b1869d0c5a))))))) (q (q (q (q (q (q (w 0x180c30285d50bb2 0x24544b9871d0f12 0x23dc0af885b160e 0x21a4303886310ca) (w 0x7f4430852d0e2e 0x2cb25d2c1390efe 0x2e9442f4b2d8baa 0x145c28e84690906)) (q (w 0x116c2318433087a 0x1dfc0fe88610a5a 0xdbc4c64ba590da 0x14b42a94ba78c5a) (w 0x1dfc0fe88611753 0x55442d4ba5974a 0x2b9c1d6881106ee 0x6640a588109757))) (q (q (w 0x2eae1968bab175b 0x6741d7814b13bd 0x2ec627e8a9e975f 0x1e543928baf0fe6) (w 0x147447b85d50c06 0x116c23184330fa6 0x2ebe437852d10d2 0x2b7615d8add1555)) (q (w 0x145a5d4cbaf1751 0x2e645d44baf8866 0x7f4430852d174a 0x133a0fec77f0e2e) (w 0x2794087871787ca 0x297c28b841b02b2 0x1f142968ab50906 0x7f6429877f03fa)))) (q (q (q (w 0x1a343da8acf1229 0x128c29d852113be 0x21bc0fe886b0c5e 0x106e43283cd0a72) (w 0x115a3bfc9a30d19 0x250a567c08707b2 0xf3c2284b9988ee 0x106e20d886c974b)) (q (w 0x142a5d4c7250759 0x25d42844bb392ea 0x21a42ea84110d12 0x27142284bb58bde) (w 0x27162ea84110d12 0xf3c4e285ef10d1 0x2ed4238885f098a 0x271622d886f0a42))) (q (q (w 0x27125dacb0b0d19 0x14ac43084a30952 0x7f4435886d0c5e 0x21941e6853910de) (w 0x3ac260441b8836 0x12a420d8554938b 0x14ac3e28865079a 0x29ea20dc865079a)) (q (w 0x21941e684af0952 0x1d743c94bb78836 0x175420885ff0a12 0x116c29085ef10d2) (w 0x104435b479388e2 0x1e4c43746b78baa 0x217c2c684c48f27 0x19d42aa85990f26))))) (q (q (q (q (w 0x128c29c84a9176e 0xf342958861095e 0x106c0fe886b10ca 0x21941e6852b0f8a) (w 0x163657783ac8837 0xdec09f8bb30d19 0x2ece1bd8bb48f27 0x1a343c8860d0a15)) (q (w 0x1e6414f86148f23 0x1542594cb071652 0x2e942624bb78836 0x2ee60ce83b0974b) (w 0x143a5ddc32d15b1 0x250c3518455009a 0x168c07680ef0d4e 0x17fc25e82910526))) (q (q (w 0x1d0c3a786330756 0x245c38e87891396 0x218c48a8b071266 0x116c238882b10ba) (w 0x1a5c1b785d3065a 0x154c5dd886f0d36 0x12ac268841b0926 0x138442f84f50fe6)) (q (w 0x7f44358865079a 0x250a5decbb710da 0x18b43084bbf87a2 0x2d665ac855c9783) (w 0x2eaa5e1c0930325 0x33c4f24bab95de 0x19c4f2c4c91656 0x11ec5e2c5170a36)))) (q (q (q (w 0x18bc2f78b52978f 0xdbc5d6858c96a7 0xcb45d5886f15a2 0x12ac3f98bab8a36) (w 0x21845db84a109ea 0x106c43283cd177a 0x2f1c55a4bad90da 0x138455a4bbd8f8a)) (q (w 0x21941e68bad177a 0x14943c9441b8836 0x177c2ee897a8f27 0x2eb6075818e956b) (w 0x17542ff4bbd8272 0x106c2798bb6978f 0x1a5a5dbc865079a 0x2f263288b7d96fa))) (q (q (w 0xc545e5c62d0cf1 0x4fc3c84bcd8d1a 0x1acc30247918a4a 0x2a7c5db4bcf8762) (w 0x2a2e06c8a8a97a3 0xd9a5e9c2e90ca9 0x1d625eac139053e 0x48c0c047598f36)) (q (w 0x27bc48c4bd7831e 0x61406480e69233 0xac2674bd9830e 0x1e4c594885a97b7) (w 0x14fc40885210c5e 0x13ac5dd87f28f27 0x1e4c238885f1653 0x17bc511479389a2)))))) (q (q (q (q (q (w 0x2edc268884f10be 0x18bc26885531652 0x7f44358bb70f26 0x2f4c34e479390da) (w 0x14f459d484f8d2e 0x7f41e3884f176e 0x1e4c4378bb70a7a 0x2db23c9cbd110c2)) (q (w 0x4042644a2390ca 0x2db6041818c9677 0x12a45574bbb8272 0x4e409f8b00955f) (w 0x2f4e557884e9603 0x169430281fb0ccd 0x2f7e2ea868897bb 0x133426280d30921))) (q (q (w 0x2f8e08084cc97c3 0xf5c25f801308b1 0x2f9e08284cc97cb 0x1ab2327c64f0c45) (w 0x115c22880510026 0xa7c179876e97d3 0xbce18a80eb0c2a 0x105a3b7c7690ab9)) (q (w 0x2fae22b845100a2 0x133238bc1130e2d 0x109c2dc4bed879e 0x120c5e24427885a) (w 0xbce17984bc885b 0x13125e2c6af0eed 0x18bc5ef4bef87be 0x2fce0f5831297e3)))) (q (q (q (w 0x14725fac15f031d 0x9025fbc163083a 0x2d025fcc36d0722 0x19725a0c65d0cb6) (w 0xf942664bfb85d2 0x2ffe16d82c297fb 0x300e1b68c0186d2 0xdb2602c3e10799)) (q (w 0x5441b44c079276 0x1c741d84c09847a 0x147406b848e9817 0x14b420c8b4b181b) (w 0x2bc42a84c0f878e 0x21b44328bab0fe6 0x304606a830c9757 0x14842988bb31021))) (q (q (w 0x25525d9c86d0c5e 0x2eac24780d710ca 0x106c1e185651766 0x2eae437886b181e) (w 0x1a325d9caad0f25 0x268c30a850b069a 0x25f4583879b1396 0x21842388bb30a42)) (q (w 0x21ac317885f1756 0x28321a6c86d10de 0x145a179c46d05e6 0x10cc0a783c7091e) (w 0x2ab42a98955176e 0x1754345837b1022 0x21b4435862f10ca 0x53e4348b071346))))) (q (q (q (q (w 0x53c29085311415 0x268c436886b0c5e 0x17545b3414f960e 0x53c43084710822) (w 0x18bc42f834d10d2 0x216c436886f10d6 0x189409c8992829f 0xcac4a0434d8a36)) (q (w 0x2ab40fe4a0b8526 0x2d965b28866941b 0x1cb43b4855f0bde 0x1a3c34685dd0c76) (w 0x1edc2d98b071346 0x1484298881106f6 0x21b442e8863141a 0x181c42d885f10de))) (q (q (w 0x2d9e0a781fd07da 0x1d925d5c37713ad 0x11a425d8509081a 0x15642af876916ba) (w 0x17bc4338b6507aa 0x217443188650b66 0xf0c303885f10da 0x2d9c430814f03fa)) (q (w 0x2c1c4e5897d1332 0x17545a8850c9767 0x2ecc43487b70822 0x2d9c430885b10de) (w 0x1ede583877b1396 0x7f43db85211559 0x584247414f829e 0x154c21985170a3a)))) (q (q (q (w 0x1e4c5db83c70a5a 0x2d4c4344793829e 0x155429084d117e2 0x2c1c4d1886f155a) (w 0x2ba606c8ae88f6f 0x6cc55a876505e5 0x204412983870bba 0x1484298868d0d12)) (q (w 0x1edc22d8bdd155a 0x217c415885d10c6 0x25f4484879b1332 0x2bf44f78b071346) (w 0xfb4437886b0c5e 0x2ab42908b0e85e7 0x21842388615053e 0x53c42f879305e6))) (q (q (w 0x268c4e5897d0f36 0x21bc435862f160e 0xbce506814f90da 0xe1e40889df137d) (w 0x1fca3c9c3d5097d 0x21b42aa84fb070e 0x53c0fe86a10e4a 0x2e021c3c2f30a62)) (q (w 0x11943e988110336 0x7f43508725070e 0xe1e1798531029e 0x1a9c5bf86db038d) (w 0x1a3c43483830822 0x18ec4338ab50bde 0x245c2cd85a50c7a 0x13ec3f9832d0cd6))))))))) (q (q (q (q (q (q (q (q (w 0x20ac42e886309a2 0x25f4484886f10da 0xfb43038b071346 0x175443447b783fa) (w 0x23dc43386030bde 0x26fe22d846511fe 0x21bc43687b70aaa 0x1ede0fe8afd13de)) (q (w 0x1eda506c5ef10cd 0x21840a782f30a42 0x26fc0fe414f870e 0xcac14983aa85e7) (w 0x1a3431e863b156a 0x17742ff43878d1e 0x134459447b788ba 0x21ac0a78551137f))) (q (q (w 0x2ed2587c86d10de 0x2c3c290853113be 0x21b4437886b0c5e 0xf0c1fb8be09653) (w 0xf0c1ef8be096a3 0x2d9e5a8855496a7 0x1a344ef853f0836 0x148458389bf1346)) (q (w 0x21ac3178b29161e 0x106e0a7886f10da 0x21b42aa892705e5 0x53c20d81fd09ce) (w 0x11a430a414f90de 0x10f41e3884e85e7 0x106e5568553176e 0x130426983d71285)))) (q (q (q (w 0x4ec0c780eb097a 0x272c28585090272 0x11c44be8b071332 0xfb4436882b10c6) (w 0x217c2738b668277 0x14bc40888610276 0x106c290897f0a82 0x4ee435814f10ca)) (q (w 0x35c20dc4230a39 0x26fe572848f0012 0x277e316836f15a1 0x21a42f788ff10cd) (w 0x155422d846516f6 0x14bc430852110da 0x53c09d81fd155a 0x76247fcafd13de))) (q (q (w 0xcbc19180ef0dce 0x19ac2c284bf0ed6 0x2d942cd83d50abe 0x21b42d985ef10ce) (w 0x294c4cc813b0c0e 0x252a197c97d1212 0x2f94286845d027a 0x21a4208884716f6)) (q (w 0x13ec42f87f3065e 0x25ac47f84d109ce 0x2c1c57e89991396 0xfb4415886312fa) (w 0x21842a088110a42 0x4ec0fe8aad0a5e 0xaec185413b829e 0x4dc06380e8827b))))) (q (q (q (q (w 0x28b41d6414f826a 0x1abc3d0432f922e 0x1b5c376822a8dcf 0x23fe0878bfc90db) (w 0x1332516c283075d 0x52c0c74b0f87c2 0x11a4205829c9653 0xb1214ec51b0a3a)) (q (w 0x2d96189831105b2 0x1ef25bdc10d03d6 0x1ef60ca84cd0106 0x138e27684e30799) (w 0x2ff211fc065047d 0x13dc1e644ed8226 0x12bc53544f789fe 0x12a421d88fc89ff))) (q (q (w 0x102c2888ba491fb 0x2e9660685169703 0xeba5d9c3770759 0xc140f64be586ee) (w 0x13342cb802d040a 0x194c1998676860b 0x76435586e4981b 0x17941c8869c9827)) (q (w 0x194c1c6869a982b 0x1a741af85d0982f 0x2b2620c8ac90bc6 0xd941b480d50585) (w 0x306e2f785669833 0x30761e1840114d5 0x14b45db88650aaa 0x307e09d88610aa2)))) (q (q (q (w 0x308635386e10451 0x307c611c52f0aa1 0x1e6c3084c1f90c2 0x248c2a94c2592fa) (w 0x14b42798c27974a 0x13a4430886514ca 0x19e260fc13b183e 0xe5c34e4c298666)) (q (w 0x16ac59a4c2b8bca 0xf0c1e38bb6966b 0x130405e8be8985b 0x1da43b5872d07a2) (w 0xbdc2098c1297d3 0x114405e81f50032 0x15741ea84c10b0a 0x1a04308861517d2))) (q (q (w 0x148c3a586050bfe 0x20ac42e88630a42 0x15525f4c7b708e2 0x2db422b4c1388b6) (w 0x130407581391826 0x142c2f7886707aa 0x1d74529879b17d2 0x25f43c487430e9e)) (q (w 0x29ac2cc89151266 0x30b409d85b310ca 0x307c435847110de 0x2e265c4860496db) (w 0x2fa62d781bd0cb1 0x2f841fd85ef166e 0x21945b6885f14d6 0x30b409d8c1f0a06)))))) (q (q (q (q (q (w 0x1fcc078885896db 0x19e419d8333185f 0x16b45114c318ca6 0x2ede2f185e5176e) (w 0x185414f82f70ecd 0x724075862d0cde 0x254420585d08cdf 0x2b4c2908a230a12)) (q (w 0x30c45db866f0d2e 0x19be2cc858508e2 0x1d9e19b833d185d 0x174409f840b0a1d) (w 0x305412c881110b6 0x2ede2f2869d1856 0x1a4c2858b011021 0x288c5db85210a82))) (q (q (w 0x18b430a829f0ece 0x11c461886750cf6 0x294c3cd84c10cde 0x24cc4be874f0eba) (w 0x17bc433856707aa 0x4ec4358c1f08e2 0x2d9c5e8456796da 0x159c42f8c1f0a06)) (q (w 0x19be290874a8acf 0x19bc42386090d11 0x2dfc3c487b50bfe 0x307c208886b122a) (w 0x16642b388690baa 0x30b409d886514d6 0x2f8442f460990de 0x15423a5c3cf07aa)))) (q (q (q (w 0x2194304876792fe 0x1542511c13b0b52 0x11c44238b018a42 0x159c4348c1f10d6) (w 0xf3c58f8b3896cf 0x217c5a9830512fe 0x2194499874316ce 0x21a420885610a06)) (q (w 0x19ec3048c1f0ace 0x16e2304c13b1446 0x1dec22885810bee 0x25f4583874314a6) (w 0x219c2ad874b1266 0x21a42088c2d0c12 0x21ac60f85030ace 0x18262378b988acf))) (q (q (w 0x2d1a3a5c02f07d1 0x28343e3c7c708e2 0x159c26884e910be 0x288e09d886b183e) (w 0x1d7425e8bbd0a1d 0x21a420889330e9e 0x13a442f84711446 0x21ac60f856709a2)) (q (w 0x192c61445678276 0x2c7e4fe868c9447 0x2d1e15d823506c9 0x145a5b3c2650d35) (w 0x2ada5b6c441086e 0x2db42714b7f8a6a 0xaec1b34b6d8906 0x192c15b86249733))))) (q (q (q (q (w 0x138c5b68b7e976f 0x28361ea8a0c96db 0x159c0fe84f91571 0x13e42aa4b7f8276) (w 0x4e41b38b1897a3 0x1314234861d0a16 0x218409d81fd09f2 0x1a341b789330eba)) (q (w 0x159c31689150f6a 0x30561fb85549633 0x13e45bf86751632 0x21bc09d856703fa) (w 0x64c4a589c49633 0x155423287d3159e 0x7f41f6882b10c6 0x115c04184510826))) (q (q (w 0x219c58c885f141a 0x17742ea88690bde 0x1ed43a1874f0d12 0x21bc43089151266) (w 0x13e45bf86750c5a 0x271609d856703fa 0x58c408837b10b5 0x2e0428f853113ca)) (q (w 0x24d2216c483085a 0x76435682cb01e6 0x161c2cf80150dae 0x1b8c433855f0b02) (w 0x1cd439c85ef0e06 0x114422b8beb00a2 0x21a4216885f141a 0x1a342ee85df0baa)))) (q (q (q (w 0x1ed43a18a530d12 0x140c48a893312fa 0x20ac42e8863138a 0x19d4316886f0c0e) (w 0x13e45bf867b062a 0x10b609d856703fa 0x4ec2b38bd103f9 0x13e4580842d08b6)) (q (w 0x10b609d856703fa 0x1b8e2af86db0d4d 0x191c381cab90ce9 0x4ec2b381fd09f2) (w 0xdec3c8413b885a 0xf0c3288a7a885b 0x185c16786448acf 0x2f241e647398c22))) (q (q (w 0x20ae20086748f23 0x18b433e485b8d22 0xf342f1884e90c7 0x2716317868c90cf) (w 0x279614882930d5d 0x16862d081cf0b05 0x1e7e396879f0c81 0x1322373c6e70c81)) (q (w 0x1322506c4870216 0x19c0c84ab9890e 0x2dfe15f836c9633 0x12425c0c3f30b01) (w 0xcf433d4bc98942 0x10f45ad4bd18b56 0x17aa5adc69b0d2e 0x11c425e4c1f878e))))))) (q (q (q (q (q (q (w 0x2f8e2728be29853 0x2632615c4710975 0x41c0c74c2d8c5e 0x13a42968ba4985f) (w 0x25fc4334c3194ca 0x30ce14f830a90cf 0xf3261ac6530cf1 0x13e44bf4c37895e)) (q (w 0x154a61cc5550aa6 0x14ac2a84c3b8a5e 0x30fe1308698987b 0x19da620c4ab0cb1) (w 0x41c16242e985d2 0x10c2621c30b0622 0x3fc0c9407180e2 0x18f431d8ab48863))) (q (q (w 0x311e09f850a988b 0x6a25e5cbcb0d19 0x8b2624c02d01a6 0x20c2625c6a70dc2) (w 0x13ac2664c4d828a 0x31461968882989f 0xdb2629c26b0139 0x1940d54c558476)) (q (w 0x3166577894098af 0x1a3a62dc3851109 0x10442864c5d86f6 0x168c2d28ab498bf) (w 0x31360a38c4c98c3 0x2942631c23d06d9 0xdfc1d64c658d66 0xb4c3464c67864e)))) (q (q (q (w 0x1a9a634c37f075a 0x2f92143c285050e 0xf324a9c37712a6 0xeb2635c53f0a76) (w 0xdb2636c371064a 0x20c2637c36905b6 0x31c643d800d0016 0x14fc29e8c5b1025)) (q (w 0x31c60038c7098b7 0x31ce25584a10c41 0x31ca63ac23b06d1 0x12842464c778ac6) (w 0x31ee16d869a98f3 0x295237ec0c50df9 0x5240c84a558952 0x2e3e2508b8e98fb))) (q (q (w 0x20c263fc4110b7d 0x31c2640c15b02ae 0x166c4a44c7190f6 0x3240c34949851a) (w 0x98434e4c83830a 0xadc3258622990b 0x26f64de8aec990f 0x32261b480d506c9)) (q (w 0x6040c1826300fd 0x26864d0851a9917 0x29ea27fc4ff0ce9 0xb0a5f4ca6b17d2) (w 0x174c3014c8d85be 0x131462484cc991f 0x34401381ac9893 0x324e37d82729923))))) (q (q (q (q (w 0x24be5288223125d 0x263a64ac2db0741 0x26441d8498f863a 0x32665e484cc992f) (w 0xb0264dc0d10359 0x3276315862105be 0xc744c8c9910759 0x4244e34c9f86ea)) (q (w 0x32861fc83ea938f 0x1214651c4cf0992 0x329e1418280994b 0x18aa654c4830c55) (w 0x32ae241862105be 0x18aa656c2491411 0x32be2418cab0582 0x2f92658c2391805))) (q (q (w 0x2642659c29518ca 0xc7464b49919436 0x43c084883e996b 0x32e60878192996f) (w 0xeba64fc199193d 0x243265dc3750336 0x11042f64cbd833a 0x3306084818e997f)) (q (w 0x330e3fd81090fe1 0x185a662c3df0799 0xb141864cc788d2 0x2d940f781bd040a) (w 0x7540e68a089993 0x333614787d69997 0x2362667c2a90c29 0x1e6430a4cd193da)))) (q (q (q (w 0x335637d827099a7 0x1efa66bc2a905f1 0x1bc413847bf851a 0xee42b68a0899b3) (w 0x10141fd84cc99b7 0x1c7438282f899bb 0x9b6136835299bf 0x3282670c3150cf1)) (q (w 0x328626784c90056 0x106428e84410ba1 0x33240148b6499c7 0x2fb62688bec99cb) (w 0x339e0ac80d30329 0x33a60a585370a39 0x33ae086810712c5 0x180a5fccbf906cd))) (q (q (w 0x128c28e4ced88b6 0x33c655e8cef891e 0x33ce00180090229 0x9c41a981c91865) (w 0x326a619c6fb0d6a 0x33d6188830b021a 0xde6150837906a5 0x1a72064c0c9031d)) (q (w 0x18bc4644cf78bce 0x17543454cf9918a 0x1b40378a0899f7 0x1be2ad861280db) (w 0xb0267ec64715ed 0x10d416d85d106b6 0x33fe2f186970d32 0x1a64288835b0ba1)))))) (q (q (q (q (q (w 0x1a5451d4d018d2e 0x1a6c1ae851c8d2b 0x34042e185c50d2a 0x10143d586770e5e) (w 0x36467f83cd09c6 0x31cc32386230c42 0x1eac275833e8b8b 0x15e466882c11a02)) (q (w 0x31cc2e281c5037e 0x188c31080d90cbe 0xe4434c45c58c8e 0xb642bb87b30bca) (w 0x19e456986750e5e 0x188c31080d90b8a 0xf5422b45c58c8e 0x28ee23086048d2b))) (q (q (w 0x147237bc6f704ed 0x43c5c78cff8a5a 0x63c2bb8405079a 0x2c6c2e7862118e6) (w 0x16bc0de82c106c2 0x188c31080d9080a 0x34060c083a09637 0x34024cec1d31339)) (q (w 0x3402222c441088a 0x11142e884350872 0xda43d584f101ce 0xb040dd85c519c6) (w 0x188c06c85af037a 0x18846398405079a 0x13a43d544398aee 0x10e40af8c73088b)))) (q (q (q (w 0x188c06c81bd0582 0x18842028b1b0b5e 0x29545638a648873 0x13a43d58aa302be) (w 0x33fa563cc7309f2 0x1d4417f4b1b8832 0x22c40e983d501e2 0x1d4643d88cd1002)) (q (w 0x1d44532815f1635 0x13e427e85f110a6 0x1cbc56384d1053e 0x188c06c84390cee) (w 0x63a21cc6210906 0x10e422247518292 0xcfa21cc5ef18e6 0x17bc53d8cdd0202))) (q (q (w 0x188c569867905b2 0x111621c86750aee 0xe3c06580fd0261 0x10741b481ad067e) (w 0xb643d982350a2a 0x214e06c872f0aee 0x994563c15f06d1 0x11143d588530ba2)) (q (w 0x17bc53d83c30812 0xb642bb87b3046a 0x19e456986750e5e 0x188c31080d90872) (w 0x111652286a08873 0x1aac377472f86ee 0x1c39b48538452 0x223a522c8d50016))))) (q (q (q (q (w 0x20d2671c00d1352 0x33fe447800b000e 0x64a680c15f06d9 0x341607e8d038136) (w 0x7c2683c159134d 0x33fa0f8c2810be6 0x56c1b44cff801a 0x144c25184909a13)) (q (w 0x188c5ba865a9a17 0x3e40ab81949a1b 0x26404d81b89a1f 0x344e06a83129a23) (w 0x3062524c9091491 0x128c2464d158722 0x147c52f84229a2f 0x291e52386549a33))) (q (q (w 0x1a6c34c84410bd5 0x17aa68ec9511a37 0x12bc34e8d1f84b6 0x1a5a68ecd1d078e) (w 0x8141404b6796ce 0x291c32b420b8416 0x291e38b8ca08caf 0x188a690c48302c9)) (q (w 0x17cc6514d2381be 0x1abc3b581c69a4b 0x34a620884509a4f 0x3302695c41108a9) (w 0x13443354d2d828a 0x10fc0c34d2f8aa2 0x328a698c53f0aa6 0x82c0f84d33890e)))) (q (q (q (w 0x33060ab8cc09a6b 0x26c04b8099001d 0x43c04d81949a6f 0x34ee08889b49a73) (w 0x298a69ec0d906d9 0x24c4da4d3f886e 0x18526a0c111011e 0x18bc3f34d4393ee)) (q (w 0x1841b44d458fd6 0x15126a3c15b0322 0xd9a6a4c551153e 0x1a62648c1911922) (w 0x156c43e4d4b8c8e 0x32466a38c909a9b 0x252e209840d1295 0xdb26a7c38d06c9))) (q (q (w 0x18b45c64d51835a 0x245198d18971b 0xf041e185449467 0xa026aacaad1aa7) (w 0xa640f08095812a 0x337e66f83aa9aaf 0xf326acc4fd0aa1 0x8226adc46308ca)) (q (w 0x82633b8679080a 0x196425583c316a9 0x10a44254b558412 0x17fc12781fb05a2) (w 0x212e300868b0d12 0x357620e81530a39 0xa346afc59b0c01 0x358e4bf869c9ac3)))))))) (q (q (q (q (q (q (q (w 0x2bfe2a4841115fd 0x3596329838d0d31 0xfaa6b3c1550a35 0x35a62488be1000a) (w 0x16c25c5c5d51715 0x19cc1098d6b880a 0x7740d882ac8427 0x30435586e50e02)) (q (w 0x9cc1a98357002a 0x1c74488870f04e2 0xd5a0d8c2230756 0x24443878273009a) (w 0xeac0d8871d055b 0x88c15641b18446 0x19ce11185ba855b 0xf32372c96f04e9))) (q (q (w 0x7041cf47018b52 0x247457e439d873a 0x136c3fb439f8ab6 0x136c3fa491d912e) (w 0x10042d84d6d9106 0x1fc426d87608b63 0x4340f380329adf 0x6a467a40338136)) (q (w 0x344e6898c2e9ae3 0x100461b4d73820e 0x30de2aa8a9f0aa2 0x16ba6bac3d50b09) (w 0xf1c2334d778802 0x29ac2a78d798786 0x10444754a6b89fe 0x35f606b84c89af7)))) (q (q (q (w 0x2c8a3cbc7970d15 0x1a7a6bfc4c507f6 0x36061e385390bd6 0x1126c1c3eb0999) (w 0x55c4da4d858806 0x361e088893d02b6 0xd9c1b482391935 0x362e52186029b13)) (q (w 0x15526c6c53112a9 0x139c52a4d8f94c6 0x152c54b88751b23 0x3f44184d9390f6) (w 0x130c5c74d9581f2 0x342e06b8d0a971f 0x3652675c11119d5 0x343d94d9581fe))) (q (q (w 0x30a62a38c288f67 0x1dc26cbc0fd1785 0xffc5a847718a92 0x336e0d38cda96a3) (w 0x159a5aec9e916b9 0x145bd45678796 0x1e7e2b9879e96f7 0x214a3e3c5490f8d)) (q (w 0x15dc61b48538346 0x8264f68208986f 0x28ca523c027148d 0x15c455a4a3382b2) (w 0x31862b78c60956b 0x332a622c5711889 0x13cc6184ccb8342 0x30ae2a38c2a9863))))) (q (q (q (q (w 0x32c2564c5351591 0x15244234cb18012 0x36661ba89d6908f 0x1e4e2f9879310f9) (w 0x188a67fc88f19fd 0x2f6a6cdcb750cba 0x79c5b24bdb804e 0x367e1c28b1e9b3b)) (q (w 0x156c2c14da19132 0x6540018ba09b47 0x7600e81d89743 0x10826d2c76b0abd) (w 0x3541624da78866 0xb1400281ee9b53 0x36ae1ea88e483df 0x30ba6d6c0270621))) (q (q (w 0x35c3154daf828a 0x41c15e83129b63 0xc3416f8da89b67 0x41c0d54da9832a) (w 0x36de2908b309b6b 0x36e6472859b11e1 0x36ee0838c11185d 0x2646dec1470321)) (q (w 0x370604b81929b7f 0x63a6e1c3d513c5 0x21c0524dc581fe 0x2f142d34035806a) (w 0x2f1632a8698810f 0x2ba6e3c5910c45 0x23c6e4ca9500b6 0x33d40f381a89b97)))) (q (q (q (w 0x23842cd88ec9b9b 0x37461cc869a9b9f 0x1c005800d0ec1 0x41c6084dd391b2) (w 0x37560ae81909823 0xf544704dd78132 0x102620480469bb3 0xd9a6edc0cf06cd)) (q (w 0xaec6864a35946a 0x184623886109bbb 0x23726efc53f14c5 0x378646c88d50c5e) (w 0x1d844bb862f1489 0x3784003800b001a 0xa0418083649bc7 0x2c00681ae9bcb))) (q (q (w 0x1eca6f3c575000e 0x340d44de98562 0x37b623087e69bd7 0x1c626f7c2491841) (w 0x18bc44147198db2 0x35b66b688749be3 0x199a6f9c4af17d1 0x3740364df58b36)) (q (w 0x36e0ba817301b6 0x2caa06ec4830c41 0x107455e4df78906 0x2f2e4d18bca957b) (w 0x1a9652686a514a1 0xdb41b4838f1bd1 0xe2c15883629bf3 0x306e60d85d09bf7)))))) (q (q (q (q (q (w 0xaec1b24dfd8816 0x4f4016830c9bff 0x37a41864e018576 0x1a62701c02d03c6) (w 0xfe452c46578cae 0xd921fcc4c9099e 0x307c32a4e0586de 0x36b260fcd1b0cae)) (q (w 0xffc33d4dad8052 0xac432c4e078802 0x5446fd46598576 0x382623086a49bf7) (w 0x2712705c10b0619 0x2e343464e0d9616 0x1d743da8b8d8a16 0x161a707c933122a))) (q (q (w 0x310433d4e1187aa 0x135c3324c418cee 0xbea709cab518c2 0x1e5c3094e158552) (w 0xccc19b8de68f2f 0xddc15487969c2f 0x38661c683668f2f 0x1312584cb0915ed)) (q (w 0x386e3fd880114c6 0x66c1c28a1b163d 0x29ac3fa88090c5e 0x386c289818f0222) (w 0x202c29887ed0a42 0x356c3e584010a5e 0xf341fb88f3100e 0x20042968a630a56)))) (q (q (q (w 0x15542a587fb1532 0x200454c852d14c6 0x330a535c54b0ff6 0xe1a661c4b3021e) (w 0x2c1c48a89a30e3a 0x38764c283aa9c37 0x2004005800d0fe1 0x1d8a70fc801000e)) (q (w 0x2344006800b000e 0x9cc37883aa9c43 0x3400381aa8de3 0x389632386769c47) (w 0x1c2a534ca691655 0x1524694470b83a6 0x1f262a487c89a53 0x3a695cd2b10fd))) (q (q (w 0x1c38d4e278016 0x38a6466800b001a 0xd5a522c00d1489 0x25bc22a47158e2a) (w 0x102c2de496f84e6 0x335666a86a09c57 0x38b644181d311c5 0x120c52f83f90a35)) (q (w 0xfdc1ff88f29c5f 0x9c40278cac9c63 0x33641d54cad84ea 0x160c3168a9a9c67) (w 0x1ac45298667127e 0x12ac32d4a9b9212 0x38d6013818e8cb7 0xbfa71bc28d075d))))) (q (q (q (q (w 0x38ee05d8e39854e 0x333a71ec2d30365 0x30dc33d4ccf88e2 0x390627e86791c7f) (w 0x2a620180a90089 0x390e2bd85770ce9 0x11541ea841111bd 0x74c46f4e4588ae)) (q (w 0x391e13a893910fe 0x2502724c94111d5 0x14fc5784b17962e 0x392e27588b11032) (w 0x8fa366c31f0d99 0x8fe2e88ac90be2 0x1efa564c2bb0c49 0x1402726c31d146e))) (q (q (w 0x17341204e4f8956 0x7045334e5181be 0x394e2308b2c94cf 0x395604d80fd0315) (w 0x1b8e317863d0dc5 0x1b8a3c1c37f0f05 0x27bc48986010bbe 0x166c39087231212)) (q (w 0x395e0a389628dc7 0x395c0c84e599a0a 0x3246648818e9caf 0x27943d04e5b8292) (w 0x397e16986411cbb 0x349a730c6071885 0x1cc2693c62f0c7a 0x540ee4e638b46)))) (q (q (q (w 0x31f2732c27104e6 0x640ed4e67812e 0xc8418c86ae8033 0x39a60ef86a883b7) (w 0x1a2a735c14d12c5 0x269a330c6010cc2 0x1b747324e6d828a 0x25c0c84e658d4e)) (q (w 0x1cf400e85829cdf 0x1df42dd401d8b36 0x39ce0a38a949ce3 0x258a73ac0291539) (w 0x12243124e778136 0x39ee27e86789cf3 0x39f62ea8e7115f9 0x154473fc53b1ab5))) (q (q (w 0x2bc4741c5551d03 0xa5451d4e859722 0x1fec73688189d0f 0x1f6c4b1819d0336) (w 0x3a2604b809b0132 0x348c4d1862d19f5 0x22241bb83ad0e3e 0x1fea67dc5f1116a)) (q (w 0x20644b181991a0a 0x2dd42468af902ba 0x64c0c880cf0c56 0x17c416e8cfb1d12) (w 0x348c27e8e3e99f7 0xc544cf831d0ff6 0x62a67dc87519f6 0x12320c5c0f9028a))))))) (q (q (q (q (q (q (w 0x33ea745c62b16ea 0x156c6634cfb8be6 0x2642f888b51a32 0x243c0758139032a) (w 0x27dc48a8e1506aa 0xeb438e87050e1e 0x21d445b82a906ee 0x18b473d4cc79166)) (q (w 0x22d42ea855b0f2e 0x267c18e87fb0be2 0x21d445b8cc7062a 0x38523cbc8b31112) (w 0x341435887fb063a 0x1c441aa898b0e26 0x64c0c880eb0272 0xaa41bb87971d12))) (q (q (w 0x1e5e4448875116e 0x1e5a4e0c9c11c29 0x24523cbccfb0be6 0x16d42864cc7921e) (w 0x396440c4cfb8d1e 0x33c0ce819b0ff6 0x396674481930322 0x2e364d189cb1719)) (q (w 0x3a3604181c90501 0x24d2704c5251c11 0x64c57c80eb121e 0x243c55d87109d1f) (w 0x3a4e18e82fa9d23 0x326a74acd5b0aa9 0x34140c781910132 0x1c7451681f09d2f)))) (q (q (q (w 0x1c3c0de8d1100ca 0x3541aa82c112c6 0xa7c74b8d050272 0x28b644483770f2e) (w 0x644068809b0229 0x1c3c1aa8139031e 0x1fec18e83ad0e3a 0x1e5c14f8875145a)) (q (w 0x1c42516c88906ee 0x341464d815d121e 0xa7c0c881390326 0x344474987fa9a23) (w 0x3ac1aa87130d62 0x3a240c881930272 0x1e5c14f8875145a 0x2bc2389c88906ee))) (q (q (w 0x12643224797887a 0x28b636e86a68c8b 0x34462ad85f31165 0xbca536c26514d9) (w 0x2b4428d82f38c5a 0xc544d6899e9d27 0x19446ad8556935b 0x191c6914e9789fa)) (q (w 0x341403189629a47 0x3a666748d0715f2 0x3a6445685490d41 0x267a74dc7131176) (w 0x3a6c39283ad1a46 0x22dc14f87131176 0x3a6e44488750552 0x13444598a291171))))) (q (q (q (q (w 0x24242a885f31a46 0x1fec18e83ad0e42 0xa7c15488b71d36 0x1c4c45d88751112) (w 0x64407c89649d37 0x1a8c0088965831e 0xc6c18b82470d4e 0x50c0a083ad06a6)) (q (w 0x1c4439286b50272 0x22b42a486a113ae 0x20e4457889b1d32 0x1c4c45d88751112) (w 0x2dac1aa4e999d36 0x21d444482fb01d6 0xeb438e87050e1e 0x3a6c74c87fb063a))) (q (q (w 0x341472b4e9990ea 0x17c458a4e578316 0x2ab45c883cd0c9a 0x3a6472c87db1162) (w 0x270274dc7131176 0xc746e08b7701d6 0x22dc1548e570ff6 0x39643ed80971d36)) (q (w 0x270643a88891d32 0x259404c814512c5 0xf325bbcd051cae 0x2ab4323864d1542) (w 0x1c4c45d88b10d36 0x64c0a28e769caf 0x31c0c14e77831e 0x2644b18e77028a)))) (q (q (q (w 0x22dc1548e8f0136 0x2ddc3fd831d1cae 0x22244e0836f10ea 0x61e2568186818f) (w 0x15442a984f51ab5 0x146c0138ac09383 0x4e455d818f0322 0x395e14a8d989583)) (q (w 0x166c2e98a2b0ccd 0x29b455b4a2b9abe 0x24246974a6d9a46 0x267c2cd83ad0e42) (w 0x17cc4598a6d1172 0x20641ba87131176 0x1c42536c889018e 0x34144b281391316))) (q (q (w 0x2b0418e8a0492cb 0x22dc15489650ff6 0x20641ba887514da 0x37d2536c889018e) (w 0x267c1d687211212 0x22cc31686471172 0x1c4c45d85f30d36 0x2224063881906ea)) (q (w 0x4e47494ac194da 0x27dc48a8a3f121e 0xaa41d6871d0e1e 0xc744b287fa9a47) (w 0x2b0445b82a91a46 0x1c4c45d887514da 0x2224063881906ea 0x29b6323869a92cb)))))) (q (q (q (q (q (w 0x1f6c560c9c10ff5 0x22c44b28e590332 0x1c42063c0c71032 0x33cc0b249658552) (w 0x11940c880cf12b6 0x22c44bf852f1b82 0x25c06387131176 0x1c4c2a088ba9a47)) (q (w 0x331c38e4d2f818e 0x66c4878e569cef 0x20642978d230fb6 0x1c4c45d88891a5e) (w 0xa345d540c7818e 0x348e1468c588e27 0x1c341538e3b0e21 0x2345044d2f8d42))) (q (q (w 0xc6c18b82210436 0x1bec62c827104ea 0xddc0e98d2f0d42 0x28261468940811b) (w 0x1a9c3b4855f0b41 0x86c00986a30d56 0x240413882fd0442 0xa8415389110e0a)) (q (w 0x337c70e871d0552 0x34be0e983771282 0x34bc71dc5ef1165 0x226c4578839051a) (w 0x22ec45c899f0b66 0x222443a80c710be 0x22ec0e989469a5f 0x19ca4a3c8b50446)))) (q (q (q (w 0x1a9c3b485db038e 0xaa415386a30d56 0x1de4156835306f2 0x1c740e881cb0e1e) (w 0x88c1bb8941128a 0x22d44a3828d0ce7 0x22bc44d899f1a5e 0x22ec42f88751072)) (q (w 0x161a4a3c889018e 0x1da42af844f889e 0x240417e80130d56 0x88415482a70e0a) (w 0x251466f8e1d0e3a 0x74c1bb8c591282 0x22bc44d808c8b0f 0x2f2c379408d9072))) (q (q (w 0x381c1e64bcb84e2 0x1544046890f0a56 0x1fec27e8a9f0aaa 0x226c2c38315063a) (w 0x16cc45d88391162 0x38fc73d408d851a 0xc7472087fa8b0f 0x23471d4c59862a)) (q (w 0x14845e5408d90ea 0xc743fd84fd0aa2 0x25161bb8945062a 0x25140e98c590ce5) (w 0x23445a8223051a 0x20e4457889b128e 0x22ec063885f10ea 0x14b4532408d9112))))) (q (q (q (q (w 0x7440e5811e8ce7 0x11124a2c21b0442 0x36942d044458446 0x1686153811f0d5a) (w 0x29924a3ca650aa9 0x2f2e2a985550a7e 0x9d262cc28d0755 0xa341384d2f851a)) (q (w 0x158c45a82231b4b 0x184c32286169c7f 0x1b6c3d0855d0c8b 0x171272bc6a70d5e) (w 0x28e449f4e8f8ac6 0x278a49fc1d31ac2 0x16643004a398036 0x157431986129d27))) (q (q (w 0x47a74cc7690366 0x2b2c3c84e9b8026 0x9c274ec3c3078e 0x3641604e9f8436) (w 0x3a8e326869a9d43 0xbf22d3c3f30b4d 0x1c1448085a11472 0x38cc38e82210436)) (q (w 0x22bc44d828d0756 0x38ca2d0c1d31072 0x168451cc223051a 0xa3466f45a183a6) (w 0x3a9415485a09d4b 0x1e2451545a183a6 0x9c437a89111212 0x15040e9834b051a)))) (q (q (q (w 0x1bd62d083751032 0x1bd434e85d3127d 0xdbc1ba88190a82 0x169474d45a18b42) (w 0x1c14484866705fa 0x1c84110821b0c5a 0x387471986230e3a 0x226c14685630756)) (q (w 0x22dc14f8839115e 0x28e445a46f58552 0x267c2d088b30dea 0x31c42f808d1172) (w 0x16fa37ac88910ea 0x1aac3b481c7089a 0x1c743bc82ad122a 0xa9c15483ab0de2))) (q (q (w 0x17bc45a828d054f 0x226c37a81d1128a 0x16844598839115e 0x217c04688b9133e) (w 0xab64448875018e 0x168445985ef1169 0x168638e8c58889b 0x113411183530e1e)) (q (w 0x23445c899f055a 0x222443a80c710be 0x1bc62a0869c855b 0x14042568b110bd5) (w 0x2ab42a8843d15e2 0x16cc45886f10aa6 0xdd440c844d0a82 0x22244cf82ad06de)))))))))) (q (q (q (w 0x234063885f10ea 0x1e5c5e942ad9172 0x113629785530aa2 0xdd453685411031) (w 0x26b43fd46f586de 0x25fa3cbc875063a 0x22d249fcc390802 0x22cc15389ad9d1e)) (q (w 0x226c71981d303a2 0x22ca153c8751072 0x251470e8e3f089e 0xa7c4e18559054e) (w 0x21d441c88af1136 0x1c7448a89011222 0x26b445942a78756 0x337c1a981d30446))) (q (q (w 0x1c743878875054e 0x222437a87970756 0x217c156828d011a 0x141c23c42a7818e) (w 0x157430986170c72 0x1ab472b87690e8e 0x88c110821b0d56 0x385451f83530176)) (w 0x1c1438789f7122a 0x1c740e981d10396 0x113e15483ab19be 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,10847144907794660253719),(14,886453928640649942551138517032),(17,1035923583082487945),(25,891813343278465159),(26,82209907429036953385967623),(27,3122240455364105195389349438561857214248787978),(54,16616688715103144019930474951534026758),(55,13651113095330943262770),(56,1032474637155697984122497769489),(67,2434149150677748454006948261855266),(70,1135024766325276758),(74,6494042137350181625991),(84,941344690694856838),(99,963872587053916246),(100,10067550355),(101,116560246309013),(109,25942769225118331704186684376394212782683042488326),(110,1099011914909573335),(111,1859759),(143,16616688732438838669006218255830958086),(157,11677712430),(158,1094477526137757862),(167,65289816507438526236926088),(195,8117544790661948219532),(197,86321931640974),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,155186539809360768382819225098628385595426),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,194621209362531),(236,10846928735012546469894),(237,123617129618052973334986786),(238,10847144912192706764806),(246,819750800968704134),(247,599232499111751435999570624679),(248,55012618834602977764950150),(254,133604085973038),(257,8486331036855090684078),(260,1121530463070388391),(261,833262149740863630),(265,15638143161),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(287,5132034008455146133830219586699419),(288,1053937981860438154),(289,1053944578930204810),(310,94902890714777104454901799),(323,14315123789751940145186),(324,1657391190573965353),(333,11879694480),(334,7505387898412236316570225952514146),(339,1094492369678942294),(342,1117010367815794774),(343,2312442300355490579888528234397714),(352,837769598330101906),(353,1089971177462849682),(354,1089973376486105234),(355,1089973376620322962),(363,127243722429311588778786836),(366,15705358563),(372,1121523863249158325),(377,1666466566462398514),(386,574474002033400409435051335854),(407,792358097817846380900806754336),(417,136351858475160),(418,1441182670238515217),(422,777500098112323837167787278395),(444,11585118260682304167978),(451,63144820480378256014618095235520495650),(462,138551150198940),(463,4243233078744483151910),(479,14794739153262386675778),(494,12027736550504451858438),(500,119311374540934),(508,8412710711340798935190),(516,1049431082355728518),(523,12175328519691929477130),(525,8634067138824306376842),(531,1630361895557636173),(534,7708172398800109287982643586490397),(536,12282175630),(540,9187577560622870315190),(546,3948026603128125538351),(550,9335169527060830576793),(551,11327975890572915331496706373504758218595284410402),(572,12470404365078758055954),(625,1121521666105204940),(626,1026940026482163865),(630,1040450275608289415),(631,968384431072116872),(635,1121521666105114777),(639,76171514204269013838307544),(686,194620672491619),(687,194621209395299),(688,16242262243),(690,1135043461982863572),(691,1139547610359202005),(692,136355885244595),(707,136903694680217),(710,51681073496096),(720,226503422312495),(723,13282196222757367849000),(727,128108541313192),(728,136355079921832),(738,9335174031210683580598),(752,2515288693821595256373964144181282),(756,138554371817676),(757,130307833036972),(758,138554371571884),(772,284756435538809090376894529542),(776,13651113095330339184727),(800,13724918087124272185396),(801,13724936101522781667380),(802,921139219441970303187357696050),(807,1139544311555596466),(810,1117027414004367540),(811,9335169527061367193780),(812,9298262511619103187123),(813,1135043461982658745),(814,1135043461982617780),(816,940945655644524568167362011184),(823,14496276561),(825,1121521666373673177),(842,12322888963682485272590),(848,3539038),(849,14351864145614343323654),(850,4612167954170420625456),(851,14315123789751604543522),(852,963869287847886934),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,3023169),(858,3547451),(859,37782879889577884168896572),(861,3252489),(862,3318029),(864,3481873),(865,3514641),(866,3547409),(868,3449113),(869,3514649),(870,544987235649716256),(872,3416349),(873,3547421),(874,3318049),(875,14647165183078376472610),(876,14794739135668052885538),(877,3187043),(878,3186983),(879,11745312907),(880,3186987),(881,436943330768353162861197389639791285698594),(882,1508732266602610702),(883,2434178864865468816020628893401122),(884,3219821),(885,3219755),(888,139104060145821),(890,76473745663666365623935035),(891,423364206314962958),(893,3547439),(894,282280555164959807612756787240),(895,16980418748),(896,9187528014429429596364),(897,136905573990601),(898,3383607),(900,3121473),(901,31435871654542306642878486),(902,3547447),(903,3383611),(904,423371354281492506),(905,563001634427625504),(906,18136064226218758803505166),(907,1040449725516931207),(908,11695686131284848214050),(909,1035908187906162790),(914,3547457),(915,14647165200672710262850),(916,109962371203209),(917,3318091),(918,14942313105852063088706),(919,563001634427650090),(920,15052993570294320398402),(923,1089951383434608754),(924,921139219441970303187357958226),(925,702641815480746012),(926,1612355193965133894),(928,1117027414004408500),(929,3514703),(932,3023191),(933,119311374540951),(935,3514711),(936,12550643862),(938,2842945),(939,136355885326525),(940,3039579),(942,3514715),(944,1116972981198831736),(945,1053922586415644778),(946,122408203798455938494070850),(947,139103523504328),(950,950360688727310483),(951,222108463186019),(952,12322906983029065572432),(956,3383659),(957,3416427),(958,3481963),(959,1878069771875614780),(961,15089999657227509891106),(963,2312442300053332916468614301057042),(967,423371354281426970),(968,76473745623141674552754376),(969,846805999452776386206116528150),(972,3416435),(973,3449203),(975,297140974714950986839901093940),(977,4612231017761222754398),(980,100616656593031),(981,9003105606939157643476),(984,824256598411174023),(985,1026919683100868776),(987,202318528970829),(988,544992186069614648),(990,100953275899619970961358928),(991,1441182120482701337),(992,1228939),(993,14497259677),(994,119858445148206),(995,517970588104065111),(996,1558304301049856026),(1000,1441184320109936669),(1016,684627416971264024),(1031,2842718),(1045,1121530462131069129),(1046,2170465435547780508135207559380998),(1048,819735405792378934),(1050,837749804301860922),(1053,7896048721899956518998),(1055,981864992377716826),(1057,125903880405126),(1059,58830046847058),(1061,4237642504136466479389822913818292476390613026),(1063,9335169527061367455956),(1065,163425616307353245215308726278),(1067,1135006073687965820),(1069,76473745636648624875774153),(1073,1121523865061097589),(1075,76473708765686172980248776),(1078,2150183021712667094620374800023562),(1145,1094495120471548102),(1146,13429788191944845393964),(1147,11678122033),(1148,196819561537603),(1149,196819561537571),(1150,125359158403281),(1151,127008090284167),(1152,3383655),(1153,2941249),(1154,125358822817992),(1155,102816283074587),(1156,3449209),(1157,3088705),(1158,175925618802705),(1159,14631485535),(1160,3383599),(1161,1693419988130259032),(1162,3383390),(1163,544999332895195192),(1164,15680673827686859087975),(1165,3481959),(1166,9150422813659485626426),(1167,3088478),(1168,100615380738099),(1169,1026940026280878283),(1170,3023183),(1171,3022942),(1172,57180913532976),(1173,11142297321521979711530),(1174,103366642720795),(1175,37782879826509344557883406),(1176,175925618925600),(1177,3506270),(1178,423369154989801494),(1179,1116978477548412987),(1180,11142315338119512449038),(1181,1094477525801844870),(1182,118209782169742),(1183,1139547610560626909),(1184,1441220604195176496),(1185,247615514018863101733507317766),(1187,136904500183244),(1188,4464575984981600755744),(1189,247615514129579596624601300998),(1190,118211527385238),(1191,7896026202252887867535),(1192,139104596893867),(1193,4611951757196500664346),(1194,125359091310746),(1195,136904768422041),(1196,1139547611231568050),(1197,13960290457),(1198,14429659278),(1199,14429667481),(1200,84672663699510),(1201,963850593868234838),(1202,4243174508307478405146),(1203,118207768854664),(1204,102816753819802),(1205,3481935),(1206,1121530463204606105),(1207,28412708573288342992797710),(1208,3383643),(1209,3416379),(1210,3121499),(1211,1134987379708313724),(1212,837755852756664378),(1213,2028448957264014187371642338213922),(1214,3440734),(1215,139103523545288),(1216,139103523528858),(1217,3481903),(1218,1445681871819423758),(1219,139103590367388),(1220,7822338331537795268742),(1221,117658147143775),(1222,4464634531777025081376),(1223,2029367054479845957654),(1224,74959008896551633297866774),(1225,1414228693312036890),(1226,16980418780),(1227,1139531116812337362),(1228,3449175),(1229,1121530461929537689),(1230,3800452647788931833870),(1231,1117010367546572857),(1232,9335079442422691332250),(1233,3416445),(1234,133606032556210),(1235,10336018579),(1236,12550611091),(1237,1139547611231617208),(1239,16309330098),(1240,842270997189091467),(1241,120409073827982),(1242,824241204979908742),(1243,102814740168794),(1244,96217603424395),(1245,102816082477195),(1246,109416789780675346681192522),(1247,73148646153823890047664332),(1248,125359090770065),(1249,1139547611231699122),(1250,14020088512500852293692),(1251,14698602643),(1252,3383631),(1253,3416411),(1254,1139547611231748312),(1255,121508719665298),(1256,8486484121853924925523),(1257,8929260079443331440723),(1258,138548934582331),(1259,51681073430560),(1260,563001633689305117),(1261,1035930179346415677),(1262,1089973374874959933),(1263,139102918713405),(1264,1135035759427665981),(1265,1612355193964904486),(1266,1842027226665984034),(1267,121508115734677),(1268,16309330130),(1269,972895731307430035),(1270,16711983288),(1271,3481969),(1272,138554371612844),(1273,94905289007684416478355482),(1274,2066247026330824744974),(1275,3383667),(1276,3039553),(1277,136351858475181),(1278,209460992081952),(1279,8486484158686758821927),(1280,1445724207648047164),(1281,1445688469694595098),(1282,34758794281953104350126106),(1283,2028448957264014187361744988487686),(1284,1441220604195176495),(1285,1441220608355950633),(1286,1094493471136735379),(1287,842258352066740240),(1288,1117021357562339383),(1289,2213825487468602064910),(1290,828762947891413043),(1291,13651153631026661179442),(1292,2580783),(1293,136349642858551),(1294,4611951761594547175450),(1295,9150422825756194070571),(1296,120960977617083),(1297,1121529912375042229),(1298,13208332681418425950255),(1299,1441218404903419936),(1300,1693419987257720888),(1302,10884029392041627942946),(1303,13651108582383788974135),(1304,1035946126091108552),(1305,15705268371),(1306,70729097265498520043225259),(1307,1445686270402904086),(1309,202317119225873),(1310,139102986403957),(1311,11585073225236054728730),(1312,13355929156954310008879),(1313,139102986403949),(1314,8929251051358054056050),(1315,968389380887666823),(1316,1896150141418274872),(1317,8006823787225169404044),(1318,1711436585058926652),(1319,1094495120404332698),(1320,1657393389530382384),(1321,3449191),(1322,1026942225773961416),(1323,544992735825428536),(1324,1026942225639637192),(1325,8412710711340798976150),(1326,118211594494102),(1327,120410617782426),(1328,1103507267595632840),(1329,125358889951436),(1330,136904500256972),(1331,136351858401432),(1332,68916926151810173283926151),(1333,121506236194840),(1334,1139547611231649980),(1335,125359158419656),(1336,13577794542879871279207),(1337,13872496542762007986201),(1338,136904768684149),(1339,136903694680169),(1340,136903694032953),(1341,9187577553475574890696),(1342,1914089222441615402),(1343,69519986937908557633470598),(1344,8486326530506415587462),(1345,1035928531287302278),(1346,981864992377716831),(1347,15369715807),(1348,226506643734576),(1349,1035943925054292115),(1350,136354072559711),(1351,14497259731),(1352,118761685950614),(1353,9298280542513307254996),(1354,10335953035),(1355,119858982019126),(1356,119856968753176),(1357,1042418959786412277014991396902),(1358,1094477526070509718),(1359,1769677),(1360,136353804820632),(1361,15369683039),(1362,1026941675548319947),(1363,125359091253451),(1364,963850593868234847),(1365,1094477526070542490),(1366,1802441),(1367,139104060383445),(1368,128657222615135),(1369,117657408626704),(1370,309517956149306867213540851746),(1371,1139547611231781084),(1372,1094493471136465043),(1373,8043744272225300602907),(1374,1058466323049701515),(1375,1103503417425625244),(1376,8412706207187052707864),(1377,1094495120471548054),(1378,783707158931955850),(1379,120409141239978),(1380,1099011913835569335),(1381,133605831188693),(1382,1094498968963555482),(1383,12322888963682014994439),(1384,139104597270716),(1385,136905573990569),(1386,1094498968359362743),(1387,14765629585),(1388,4612231017210527285304),(1389,423388948615282714),(1390,73450877460088965743984778),(1391,8633918497494601515146),(1392,1099011915513651410),(1393,136903627784342),(1394,1053963273782313164),(1395,1441220603993653277),(1396,1053958323832209555),(1397,120409141239986),(1398,1630371791766306890),(1399,2629726),(1400,125358889861273),(1401,62871522110316104501043340),(1402,202318260568105),(1403,1099011914909311159),(1404,14698127502),(1405,84672462856331),(1406,3473502),(1407,58829979648014),(1408,1769565),(1409,1396214294534086678),(1410,8966176068551893532811),(1411,3407966),(1412,73450582312183786861117594),(1413,3121246),(1414,563013732344250460),(1415,972895730502123655),(1417,1855551773738893372),(1418,9335151508263737663692),(1419,37782916774041237999517744),(1420,13624262795),(1421,129207314784410),(1422,139104530301141),(1423,4612208486565724749856),(1424,423370803921633306),(1425,1035946675981140168),(1426,1950127361886519325),(1427,4464535452035131523097),(1428,14698127510),(1429,118761685926023),(1430,563008783602286640),(1431,8117522241875204046988),(1432,1802321),(1433,1802329),(1434,1121523315305275561),(1435,9187577553475574882504),(1436,136903963369680),(1437,118761685926041),(1438,127005942538375),(1439,544999333499224152),(1440,623996742240588306150480822446),(1441,8486331036855090659496),(1442,1121522765482574024),(1443,8966176069101918019757),(1444,15906570445),(1445,129207314825421),(1446,1163287),(1447,1704025),(1448,1089990971021205705),(1449,8929264583050610270409),(1450,623997044361362754161677336743),(1451,1711502556964552764),(1452,262474119589653374185372729350),(1453,1139544861848600785),(1454,9298276039463033012434),(1455,3468402267056396263453),(1456,1745104),(1457,1139544861982884040),(1458,8929061901822569136274),(1459,139104597278893),(1460,486432744248049696),(1461,1228827),(1462,76473745663674071132086487),(1463,14765629643),(1464,990912328303329419),(1465,990912328303599755),(1466,133605831123122),(1467,963866538062061654),(1468,221199),(1469,1089998115900416135),(1470,1139544861848600780),(1471,1094477525197996179),(1472,13208332681419164295238),(1473,37782916783065480691146781),(1474,120956816359563),(1475,124806851911818),(1476,4612154436773059362848),(1477,563008784273490000),(1478,8458366497383650343857979038072858),(1479,119861331779735),(1480,13758603409),(1481,1053937981860438159),(1482,134156726722611),(1483,2028466291749516060051783729364998),(1484,1094478076094898330),(1485,145657470096019569166547312004427082432546),(1486,202317387661329),(1487,133603012305043),(1488,8043618171440029876359),(1489,1228815),(1490,8929215044004330766538),(1491,9039755842973612834848),(1492,238048294404128),(1493,563001634427633696),(1494,1261591),(1495,990912328639324365),(1496,16711786649),(1497,1441220604195176480),(1498,563013731404709948),(1499,1121529911972421813),(1500,1441182670305566737),(1501,10066550799),(1502,221207),(1503,2028466291749552949036331521163270),(1504,1666466560019808338),(1505,10067517575),(1506,76473708765686721662124212),(1507,1657393389530579024),(1508,1089990971155439762),(1509,136904500183197),(1510,114857140314784724117061689),(1511,468418345470132256),(1512,1121523315305160857),(1513,9335169527061367455961),(1514,103366642786331),(1515,8117544759873340907660),(1516,66498742345067553988214924),(1517,118211594018951),(1518,13873608934620693921833),(1519,1711436585663029340),(1520,8929206035155875692742),(1521,1026938926232289433),(1522,1441220604195110944),(1523,972895730301067417),(1524,623997044361362754163825082568),(1525,827043686533885362014318592070),(1526,118207567044679),(1527,1040450275608510665),(1528,14020088512500852416604),(1529,1040432131183132807),(1530,14698373270),(1531,1058466873409495179),(1532,76473192009122789901680778),(1533,1135043461982617789),(1534,1040450275608019079),(1535,1089975025887764626),(1536,73146911988722182323912850),(1537,8929066404872709161106),(1538,8412683688093364576391),(1539,8965959886421984624774),(1540,1058449279075721355),(1541,226503153811488),(1542,1139547610493149365),(1543,1090000317138518221),(1544,101167351947411),(1545,1769553),(1546,14497161415),(1547,1139547609687875765),(1548,8929070911221921120426),(1549,1090000867967975594),(1550,76171514204266814009647305),(1551,76473708765685620539818156),(1552,2028384577127457100133599765872650),(1553,16980336856),(1554,522480785271013458),(1555,73148424792895005734387924),(1556,12618090910408166268950),(1557,12618090910408166268998),(1558,37783396492985339107278880),(1559,12282183827),(1560,9187568545176204550346),(1561,1072111691360620170398830813226),(1562,1139547609419415733),(1563,16443580632),(1564,139104932888784),(1565,16980336848),(1566,14698610901),(1567,1139544858761240749),(1568,9298280542513306992820),(1569,8929061902373466046630),(1570,309521584144417456451582492706),(1571,104575551798932480008347677),(1572,972895730300936330),(1573,2150183023526277184971203076702218),(1574,819741454247182390),(1575,118210788794518),(1576,1116992766971658265),(1577,648596970684858415),(1578,1058448728716075162),(1579,94018647244934),(1580,175925887434799),(1581,995408229805039670),(1582,14020088505352482938909),(1583,12765628835850359627802),(1584,309521583849251543470790049826),(1585,1058448728715903115),(1586,1445724207043969072),(1587,1441220608355901472),(1588,14020966716625668972576),(1589,125359158263965),(1590,1441184319908610073),(1591,102816485294234),(1592,819754099772031030),(1593,133605831155925),(1594,1058449279075868826),(1595,1094503917571219669),(1596,981904030141407378),(1597,1139544860908757171),(1598,12550643854),(1599,1630361895557619754),(1600,842273196279382070),(1601,990895282651816076),(1602,1139531664621707437),(1603,1121529913046163637),(1604,103366643761299),(1605,66498447057536491931697290),(1606,1103514961828012178),(1607,202326044966960),(1608,12617998490),(1609,1950085030084952078),(1610,1135011021960085660),(1611,2066283060625804623894),(1612,73148055835491134084399250),(1613,98416425255046),(1614,8966135548799832473746),(1615,2176963519569899757590),(1616,1035946125889290383),(1617,1035946125889290374),(1618,8486488680432355401862),(1619,788223404419432497),(1620,1094498968963571890),(1621,1094498968963571893),(1622,3367548648892260790728930442054176270729756678),(1623,73450582456316567458594962),(1624,8929066404873044705419),(1625,4612167947571941343249),(1626,2029358041783033077782),(1627,981902926401323098),(1628,14429569159),(1629,1441184319573041169),(1630,175925618745361),(1631,138554371711148),(1632,14429937811),(1633,968357492902936600),(1634,8523422700980582056135),(1635,27717746902),(1636,599232499111764944048062873734),(1637,2089335797133173826439968242941962),(1638,837748699420827695),(1639,111829918476942290041921591),(1640,15369437304),(1641,1878064824006098994),(1642,423364756406353958),(1643,11437499272096421175334),(1644,1445681871819456550),(1645,29922832695026112912244742),(1646,128107534688406),(1648,136905573990457),(1649,6641602578040591900730),(1650,599232499111764944048062873743),(1651,120410684416142),(1652,139102919409821),(1653,100615448510550),(1654,202324166148144),(1655,73148092724475682144600210),(1656,599229175598864247485581377675),(1657,963870386017198219),(1658,101167352037514),(1659,1139531665762648237),(1660,9298249004114326233178),(1661,63145347823023719496319548222385512474),(1662,9335174031210079281335),(1663,837768498281513018),(1664,120409074057386),(1665,11745280135),(1666,11745304711),(1667,14698094739),(1668,103366643761291),(1669,133055739748507),(1670,9298276039463032791218),(1671,102814606057614),(1672,7895994656711577985110),(1673,100616455241875),(1674,76473487157030168680571050),(1675,995415378779332754),(1676,1053962723422060682),(1677,1139544861848338604),(1678,1139539362880913579),(1679,130307833036971),(1680,601703846640862854327546560650),(1681,563001634427699247),(1682,968389380350853254),(1683,2535600817310809674953263623241762),(1684,1504261105521393734),(1685,827014675118119710667733123086),(1686,14429692051),(1687,166029410222094),(1688,112712559599764),(1689,8966153565944704819334),(1690,55919534564749182701256838),(1691,96217066496016),(1692,118209245298823),(1693,968374534997622918),(1694,950362337122140307),(1695,1067478470576758987),(1696,968374534997680271),(1697,1860050425496617010),(1698,9298248963432396005392),(1699,12617998475),(1700,1135026967362044060),(1701,1139547611231781052),(1702,8486321992267675230262),(1703,1139513522210095274),(1704,6899847980176219652230),(1705,1135028616763613340),(1706,138553096478876),(1707,788223404620783751),(1708,16711909529),(1709,125358554357905),(1710,1058466873409249419),(1711,1657391190574424112),(1712,1657391190574424111),(1713,1139540463399272636),(1714,1139547610761617589),(1715,990912328639144093),(1716,599232500292505206097327055048),(1717,136355079987368),(1718,9150548930945954291766),(1719,74959009283906837427200087),(1720,828762946549137542),(1721,12282282131),(1722,1612345848116207654),(1723,128108541386920),(1724,14295900304),(1725,1135035757280059467),(1726,972895727415115923),(1727,1049465171511795922),(1728,9335151508263267696812),(1729,8486475169636828758150),(1730,941344690761965702),(1731,968376736503939206),(1732,6936818041062713122950),(1733,13577943169914850902064),(1734,125359023693978),(1735,125358755676364),(1736,1026942225773961431),(1737,995414826875084854),(1738,84122774093878),(1739,10268844167),(1740,423370803787333661),(1741,9298276039463032750258),(1742,73146875099735434166681735),(1743,4612208486565456117789),(1744,623977999130502726961712070685),(1745,13208386729564038815782),(1746,166029410254886),(1747,119860794843274),(1748,74055635513298410416554126),(1749,1135033558256771143),(1750,101167351849095),(1751,12282208403),(1752,1094498966211616915),(1753,133602945056915),(1754,824252750187544710),(1755,761937),(1756,1135043460975263849),(1757,12349530259),(1758,10537255051),(1759,11745337483),(1760,11745280145),(1761,1612355193965043750),(1762,12282183833),(1763,1099011915244781735),(1764,936828446616674440),(1765,114358941212808),(1766,828762948495360138),(1767,1117025763930816617),(1768,76473561092627450245251228),(1769,1116991675178483832),(1770,14698004619),(1771,14698274955),(1772,1089997561311977543),(1773,846779546229465235),(1774,76171477315281164759933111),(1775,1026942225639727261),(1776,1135043461781430389),(1777,76171477310752275358351477),(1778,465521978879489530049099808910),(1779,124806650757288),(1780,8412557571359201657000),(1781,68915413320611904489603206),(1782,133050571571281),(1783,2028392006581302911773276692037642),(1784,9150404784419448447030),(1785,5111783788315420777692592915284168),(1786,1693419988130259000),(1787,1094495120471548039),(1788,68915671624569631903293594),(1789,6899906541816393212043),(1790,1090000867967713355),(1791,1094478076094898346),(1792,1094477526137757831),(1793,68915671629080378624761991),(1794,102816283967549),(1795,136903225057464),(1796,37782879876049490214625297),(1797,968375087236792467),(1798,4612231017210527318076),(1799,601692660903777071975251804186),(1800,1612345298024849446),(1801,511805451490984385436834557390216818393122),(1802,11437499272096421175318),(1803,1121521114201645228),(1804,1139513522210095258),(1805,2535600812172579757642271328534562),(1806,2213861516815712436238),(1807,810742502202212376),(1808,1053941280395296874),(1809,8412526040113959207050),(1810,1139547611231748280),(1811,564555065922452710034360025104),(1812,1035926881885814886),(1813,1630414672786972714),(1814,9150620988537844391975),(1815,8966144560948835467414),(1816,1094495120404390089),(1818,10335936647),(1819,175925887361056),(1820,11437247068317056942099),(1821,129206978396246),(1822,122105824769582096451960866),(1824,16711614617),(1825,16711983320),(1826,827014676889007141744320053262),(1827,747786514375139103323181146126),(1828,96723363782084074471358512),(1829,995414824928854044),(1830,2029367053930090143766),(1831,9150688561780017922200),(1832,124806113878154),(1833,563008783602024465),(1834,96217603448967),(1835,4125806661722910743014263376384913609589063714),(1836,963866533296349201),(1837,12617998493),(1838,1679897640080646178),(1839,297140974715023048830978760738),(1840,6863017558368784269427),(1841,123314898185690955624579138),(1842,411078048925814595148352666896638757109794),(1843,102816082534545),(1844,64684283668457790280884310),(1845,64684431138816591129526358),(1846,10537345171),(1847,11745312913),(1848,1914089222441812010),(1849,10537279627),(1850,8965959893568541810823),(1851,21543731414),(1852,1099011914439475347),(1853,136905573728409),(1854,563008783870836778),(1855,1026942225102381201),(1856,1026939476323311761),(1857,125358822367377),(1858,125354862911633),(1859,24696913937),(1860,963866537121988641),(1861,8966135553199758000274),(1862,792729753093464079),(1864,65894353078069662606385202),(1865,202325776760880),(1866,125358822817937),(1867,76473745672681270453411985),(1868,549957784193497929607120731413282958934050),(1870,76473745663677370271023317),(1871,11142099159290017587238),(1872,950361788171845811),(1873,1139544311153205436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320c34f865301cd 0x13cc698843f087a 0x2f2c2a88a6509fa 0xdbc1ba88190a82) (w 0x226c22745079162 0x197c33f8839115e 0x141c43a885f051a 0x15042978e90889f)) (q (w 0xc743fd84fd0aa2 0x22dc1548507089e 0x31c43a8889054e 0x1542046c2ad011a) (w 0x15842cb40c78ce2 0xcdc35442a78bde 0x88c1a942ad8666 0x17602e8422889f))) (q (q (w 0x2ed2211c71310bd 0xb7c5aa46398c5a 0x156c30b42098412 0x25167348c428f2f) (w 0x194c2d784050cf1 0x72418749ad981a 0x28ae15a864e861f 0x199c335849d0c85)) (q (w 0x28e604487da8c87 0x24a2588c28d13ad 0x17c4b149298b36 0x36bc4b081931b2e) (w 0x16fa5aac0ff05de 0x2ed62ad8b070ef6 0x2243fd8b550fb5 0x22241d88939065a)))) (q (q (q (w 0x2c4442f4b55811a 0xb6c170830a981b 0x87c16486fc9907 0x258a10fc35706aa) (w 0x5640ae8ceb1b3a 0x178c23342c9811a 0x1a742a98aad1d0a 0xcb440c87fb0a82)) (q (w 0xebc1d8836f06ea 0x2ddc3fd46fd9162 0x2bbc37e4b779032 0xa3437e4aef851a) (w 0x174c7158ba499bf 0x14bc568869d0ca2 0x29062088a409c57 0x191c4588e9d0f55))) (q (q (w 0x38fe0ef8c429c67 0x251604682ad1289 0x3032734c6b31abd 0x303644483770be6) (w 0x22d45268db71715 0x1c4c3da885f0be2 0x3034459859b122a 0x303645c888906ee)) (q (w 0xddc4a98b791425 0x39a67348be492a7 0x6444c5c10d1315 0xa543ed80971b82) (w 0x22cc45a85d51cd2 0x222404685f30be2 0x7345a786e29cd3 0x112422382750e7a))))) (q (q (q (q (w 0x22cc2cd8b8908b6 0x22d448889010bde 0x254c5f282230e3a 0x3034734885f051a) (w 0x222441c88af1172 0x299474041cd9176 0x1f6c223cb911796 0x2e0c40c8bab052a)) (q (w 0x17c445a84110baa 0x29942a844499162 0x108a5a7c4630dc7 0x222445d88ad0892) (w 0x19cc2aa4423839a 0x299461e44498aa6 0x1f6c22484631ab6 0x22ec5d588888ce7))) (q (q (w 0x30362318a649713 0x19ca5a7cb4f0aa5 0x108c5c48c3d852a 0x1122211c1cd1162) (w 0x17c445a8a5108b6 0xa9416b44499162 0xe4192863f01c2 0x1aec36b87270002)) (q (w 0x10bc22984170e6a 0x16742cf81d50afe 0x9d405280a30c06 0xddc04484611d0e) (w 0x1c744e489110e42 0x2f9439186c113de 0x254c110821b0ce6 0x226c45a85ef1166)))) (q (q (q (w 0x140c41c88b1115e 0x1c8c4f7844910be 0x254a000c90f17ca 0x112442f80010446) (w 0x243c5f2872313de 0x734211890f187a 0x644488b11176 0xdbc40c85d30de1)) (q (w 0x275c3c48d990c02 0x17cc4598cc70b36 0x39dc66f40e19172 0x1bec5aa41cd9172) (w 0x29043c0872503ab 0x20642a0869d0ba6 0x22d4588836f06ea 0x22e4070885f039a))) (q (q (w 0x38644488ad0002 0x30e45a7846512fd 0x38428389d6839b 0x143a070c0011112) (w 0x7455d855b043e 0x1fec35386dd1d0a 0x22bc1d6832d064e 0x23417788391162)) (q (w 0xa543ed82910526 0x1d7435086b501c2 0x22b44be8a531266 0x150451e401d9112) (w 0xdd41d188190cce 0x1c743d2801d06de 0x331c45a859b0822 0x9ac2f985f11166)))))) (q (q (q (q (q (w 0x38444488ad0002 0xa3442f401d9172 0x76070801d043f 0x17e422a8e8d0b05) (w 0x294c10c85b90bf6 0x25f45da87430ef6 0x10446888933160e 0x38cc45988b5116e)) (q (w 0x22b406f85f30be2 0x38400e821f0506 0x290c6af401d8002 0x24544eb878906de) (w 0x38645c85f31166 0x756350871d03a9 0x38442f8aef1171 0x206448a81d4854b))) (q (q (w 0xa9445a8b1106ea 0x14bc44480e110be 0x38645c8001003a 0xcb41d689df0ccd) (w 0x1c743d289c10ff6 0xa542cd89150fb6 0x14bc45885f31166 0x74070821f1172)) (q (w 0x179c4a240e18002 0x1a743288653137e 0x275c1b786f515a2 0x38429788890be2) (w 0x2e920eac001003a 0x2b4434e86510b86 0x275c297836f0dea 0x400e80e11112)))) (q (q (q (w 0x22c40448672843f 0x1bd43bd8e2a854b 0x24e450986f306de 0x87c45a8223054a) (w 0x444481d510be 0x38461e80e1003a 0x181200ec8b1003a 0x166c4f780e19662)) (q (w 0x17bc37e88b30e46 0x2dda0eac90f0a5e 0xec41d7832d06ea 0x166c07087950e4a) (w 0x255210fc5f31166 0x1c7438783570272 0x255216bc8b1075e 0xb5c1ba88190296))) (q (q (w 0x22d410f885f0446 0x243c29788b103aa 0x7560008889003a 0x22dc1648d110539) (w 0x38945b382ac843f 0x87c45a429d8c8e 0x102c229421f8be2 0x159c2a78ba508b6)) (q (w 0x303c4598a650afe 0x24e413a88b50bde 0xa7410f885f054a 0x27dc4f780e10b32) (w 0x1c8c48889c90ef2 0x22e428383af0e3a 0x22c4487852f03aa 0x74000808d1112))))) (q (q (q (q (w 0x14bc4c5895481c3 0x1f6c42f890f1b82 0x740708295051a 0x604688b10002) (w 0x1c5200ec19d0ff5 0x66440c40e18446 0x270467587fb028e 0x3a243ed81930322)) (q (w 0x1f6a0eac8b11cb2 0x22c45a784fd003a 0x356c4ad421f8aa2 0x6640cd87fb0fb6) (w 0x14ac2968819079a 0x256a14ec8b10a62 0x52c40c42a588ca 0x25843ed819b121e))) (q (q (w 0x243a156c8b11382 0x20645c28ceb1652 0x1fec2808199095a 0x2ab42a8821f055a) (w 0xa7448742ad85de 0xdbc38842ad855a 0xc4c095829f1a62 0x27440c80291b5a)) (q (w 0x1f040c981390336 0x3fc4b08af10fb6 0xbbc44488b11382 0x23400081d50aa2) (w 0x33ac5e1896283ab 0x1f6c40c8b851b5e 0x14040ce8199095a 0x154410f81d50ff6)))) (q (q (q (w 0x756000808d155a 0x15541e684030261 0x392c29d853f02ee 0x387210fc8b11032) (w 0x35cc18a81c9051a 0x59c1ba81651822 0x20c744885f043e 0x3fc4b087c10326)) (q (w 0xa7404682ef1112 0x386c45c421f8002 0x356c1bb83ed1796 0x2e4429d88bb079a) (w 0x6643ed88190a82 0x148410f87fb033a 0x22c4457889b03aa 0xab400088891072))) (q (q (w 0x9ca000c08d0002 0xc7c40941d58112 0xa761458a26843f 0xd9c1b682590741) (w 0xecc1db84c0855b 0xb5e38c83888593 0x1dfa1c4c3d51449 0x187c21c44178c5a)) (q (w 0x1c741a244238c3a 0x31443fa4345922a 0x2c711442f9436 0x194c19d86788893) (w 0x140e32387aa88a7 0x2352283c6b30c01 0x28d41b2458393d2 0x18fe46a8a448b87))))))) (q (q (q (q (q (q (w 0x1f52339c0890fcd 0xa2c35dc7e9063e 0x1a92378c3af075a 0x211c45246f5851a) (w 0x1a5237ec3b7113a 0x1c42372c1d30dca 0xc541884715853e 0x1c6613a83b10392)) (q (w 0x39aa39ac0e90265 0x37a470c477f82a2 0x3471347818016 0xe144784945800e) (w 0x194433c4953904e 0x277e50f88e89317 0x1f324fbc391168d 0xe5c6a54a1f86ea))) (q (q (w 0xfcc3cf4a358bca 0x290e10c8cd48f3f 0x19e2522c28d0d99 0x1d5428446598cb2) (w 0x2aee1ea873c8eab 0x2bbe16e81eb035d 0x2ca619d864b0cf1 0x4c25a3c1d31ae9)) (q (w 0x6025aac4a90962 0x87c4134b7791fa 0x31c418f8dd2843f 0x1c006873a9713) (w 0xe5467f4c118016 0x51c57d4395872e 0x14de29b869c95f7 0x30f615484710c2d)))) (q (q (q (w 0x22f441e889d12f5 0x8e103802298a3 0x81e154826d19ad 0x9b60a081430d55) (w 0x368a663c46d140d 0x37d444b4cdf83a6 0x166c5a34cff9122 0x34463d98e8a968f)) (q (w 0x34426bac469108d 0x2512688c00d1bce 0x2243ee49458fc2 0x366414782749b33) (w 0x12c40734dd38fba 0x270a0bfc17f030a 0x9c54e4e198f66 0x133c0188ca29c37))) (q (q (w 0x88c4754e238622 0x1c6f54e259132 0x30fc68d4deb8016 0x179c2528ae4987f) (w 0x179e34d869d0caa 0x28ea162c2df0589 0x310a493c28f124e 0x2c320f7cb4303de)) (q (w 0x207c6084b438baa 0x310e00181649823 0x3752713c37b1499 0x7ac67a4e2b811e) (w 0x23c58c4cf59ae2 0x38ce0868bc29633 0x3504734c1110325 0x5744f48e2e9cd7))))) (q (q (q (q (w 0x187c2cb4e778906 0x3a3602f809c9d13 0x64c747c05f02c9 0x5646174e91831e) (w 0x2c420180469d37 0x3a340c94e9d815a 0x64a746c111031e 0x2243f44ce599ca)) (q (w 0x85610a84089d4b 0x330a054c01f0151 0xe4c1ca44098202 0x1a562a58694872b) (w 0x2c22661c0d11bb5 0x14e458a4b098562 0x30761e28c1c962b 0x3082043c56f010d))) (q (q (w 0x68c6f74c218346 0x349e0d38d269bb7 0x47a2a3c5471c89 0x27b4104411f834a) (w 0x36e0cb80da8413 0x2c5262fc54918bd 0xffc60e464d8c9a 0x30762b98d26962b)) (q (w 0x8fa58bc377162d 0x18c678423f8bc6 0x36d60868db49a4f 0x123c25183c70835) (w 0x36d46a8441b9a32 0x63c61780271a4e 0x32626a8c15f0322 0x17d264ccbdb0056)))) (q (q (q (w 0x2e846514def84d6 0x4fc4114ba19942 0x36ec6d689b49c8b 0x4440c7819300be) (w 0x3aa60048d269d4f 0x3aae30289250d29 0xd8a756cdbb19e9 0x2d842804363853e)) (q (w 0x2a842338eaf8aaa 0x10862108c1a9d63 0x20a2444c91d1111 0x306c473491d827e) (w 0x295c56c8db89d67 0x14ec0c385509d6b 0x30a41ea88c0830f 0x317c45a4eb7897e))) (q (q (w 0x3aee2ea8d5e9d73 0x3a9475ec4610d29 0x24ba75fc7e911c6 0xb2444d4ec188c2) (w 0x15545258af28593 0x22d426d88049497 0x3b0e09c8c5e95e7 0x3b16410813f1181)) (q (w 0x373a763c2b90359 0x200a75aca571d6a 0x4da764c8b309b6 0x2c8a6c2c5551b0a) (w 0x2441404ecb8946 0x3b36088830c8123 0x109c24f863712f5 0x18de1bd8c5d0d16)))))) (q (q (q (q (q (w 0x311a4bdc2231865 0x1c3c4b88355172a 0x2d2c5318b22972b 0x6f471f4c338906) (w 0x212e55a884a98bb 0x145a71fc28f1d81 0x16542674ec18906 0x3a347358d7301ae)) (q (w 0x16565bd8111031e 0x118c6ad8a631521 0x146908bda9523 0x196c3134d2180be) (w 0x283415e84cf0b26 0x34844da84871ae6 0x4440c7819300be 0x84c74483128b27))) (q (q (w 0x2ff40f583e50cb7 0x51c0c989b517b6 0x4447538daf031e 0x2fbe5f783cc97fb) (w 0x164e7538bfd0b25 0x252255dc55b1575 0x1c6c3f88bfd865a 0xb745848d9a9a43)) (q (w 0x2a72584c2bb160a 0x2c2253fc2bb14fe 0x1f044da4e8982b6 0x3b460a48dc49d9f) (w 0x37760d78ddd1ae1 0x3b4e18980d916c9 0x3b561b483910f01 0x1e0676a82330f01)))) (q (q (q (w 0x396a521ca4306d1 0xdbc5094ed58726 0xdb41b38a138432 0xd9c15c81aa9daf) (w 0x52439d4ed986d2 0x3b760ad8edb82ae 0x26d266cccd9075d 0x190a76fc15919d6)) (q (w 0xeb41d882d51cba 0xc4430383150cce 0x1cf40e4856d16ca 0x39762cd88fb13c6) (w 0x1e3439289011212 0xdb2770c7950f12 0x12243154ee38356 0x56c3b04ee5857a))) (q (q (w 0x12846c14ee782ae 0x185a6c1c4910786 0x1e5a774c1a5034e 0x376425f479788e2) (w 0x360c6514dd99852 0x3bae14589389b07 0x1f2a776ca8b1945 0xcba775c8051dd6)) (q (w 0x33c2197c9150e3a 0x2b1c76c80690012 0xda4030893c99e3 0x3bbe088818e9db3) (w 0xfaa778c1ad17f1 0x3643b643fd87fa 0xb7e16f8c7a8edb 0x3b7a584cb091bb9))))) (q (q (q (q (w 0x36c263dc4b302ba 0x156c63f4db181aa 0xc3e18a830e9bbb 0x331a678ced919e1) (w 0x13a4276447588ea 0x276cc90f198f 0x3bce0af8edf8a96 0x3742663ccc71db2)) (q (w 0x2d246b14dd196ce 0x2d9276cc3cd17d2 0xd741894ef5800a 0xf847218ed91dea) (w 0x37dc266847b0062 0x3bcc08984e90992 0x64a663c90f198e 0x13a42668ed98056))) (q (q (w 0x63a663ccc70226 0x3b7a663ccc7021a 0x197277ac10d17ea 0x32ac06e84e1132e) (w 0x3bd466384831bee 0x133423d8c048cbb 0x24f2655ca631656 0x79c04d8b6502be)) (q (w 0x17d477bc113000a 0x197616e865d1dea 0x15842cb82130621 0x1c5c27683e50906) (w 0x3bd4089865d03d6 0x2d2c4f48caa8427 0xdbc1d5465d8906 0x2d941888ac7062a)))) (q (q (q (w 0x9d413981c90432 0x3a1c3ca87250df6 0x23343f0859b0112 0x331c00288d910ca) (w 0x84c32e8ef711ee 0x21967198ef50226 0x32ac58d815f19c9 0x19740028ef710ca)) (q (w 0x17bc77a81130426 0x197648782138426 0x2cac266847d1809 0x44c0c9447d94c6) (w 0x152446048658cba 0x44c68185f4980b 0x166c7434cab8cba 0x32660028c9899cb))) (q (q (w 0x3bd61e085e316c5 0x6740cc8d310f99 0x3bd407389490736 0xad454c8a6709a2) (w 0xc4c62784cd0ad2 0xac5ed8315153a 0x7f44328dad0052 0x2a341e383c1000a)) (q (w 0x44c23e8e33198e 0x2192663c2130cba 0x84c6028cc70136 0x21961098a871956) (w 0x84c4328c990325 0x1f72432c65d0226 0x152467c4cab8a92 0x27e64fc8a16998f)))))))) (q (q (q (q (q (q (q (w 0x44c001865b19e9 0x138424883e503d6 0x1c5c002821309da 0x113a109c65d10ca) (w 0x368440a444f93aa 0x196e2a58cea89db 0x17d476f823906d9 0x3b7a32ec65b02ba)) (q (w 0x26e232ec65d0576 0x19742fa8aa902ba 0x197610982dd1dca 0x1c5e0ae8b051dbd) (w 0x17c4540465b8cb6 0x2aa2432c213057a 0x197432d88650e2e 0x444651465b8426))) (q (q (w 0x2c7a32ec4830426 0x196a276c4ed13aa 0x2e3c5ae465b8cba 0x2f3a32ec4e909c2) (w 0x2cda38bc59b065a 0x44448748658c92 0x121c3154cf98cb6 0x287c3eb4da1857a)) (q (w 0x3b3a486c3ad121a 0x33e44878ca3090e 0x2fe232dc65b0426 0x33bc28f4a1f8572) (w 0x32960858ca48a3f 0x17ac0e082650bcd 0x14bc572847b109e 0x33be2748e428bcf)))) (q (q (q (w 0x2e92276c32d09d9 0x22e267cc3c7086e 0x3fc1a34ecf8a96 0x6a40d68d710626) (w 0x2aa277bc1b9036a 0x37561098e9b1baa 0x5746ea80630a3d 0x196c1098e9b1552)) (q (w 0x44463d818e9bab 0x37561098dd51df3 0x2fa277dcb1508cd 0x9fc49e4be9894a) (w 0x36454580d70626 0x243c0888ca31b06 0x9fe109865b1baa 0x18428f8aab1dbd))) (q (q (w 0x2aa40ae819100c6 0x196e48782131d36 0x3be2545c15d16e1 0x196e32d8b718426) (w 0x23226eac5491115 0xa344c24ef98a92 0x371c64149859262 0xd9c11983a1157e)) (q (w 0x17cc15d8add1556 0x3b7c6a8815f0bde 0x243c298852f04fe 0xa343004abf8aa6) (w 0x2dc65b88abe95bb 0x3546396821d0365 0x361c15d815b1361 0x33040f485949363))))) (q (q (q (q (w 0x64c02f89b51ae6 0x2afc0888213031e 0x33042c9459584fe 0x139c02f897f136a) (w 0x15540c7819309d2 0x44454382130b2a 0x154c13f8abf16e2 0x35c02f8a848b2b)) (q (w 0x2dc60c78193157f 0x2f4a6c3c5491035 0x3bf62748a63087a 0x35cc5424eff8aa2) (w 0x64c746805f03d2 0x84c2708d5b031e 0x2a1c13f81110b2a 0x13241098b7084ff))) (q (q (w 0x16567358e8c8427 0x243c13f81110425 0x7242cb42138cb6 0x196e4fe868a84ff) (w 0x2d2c3d284691a85 0x27f62688a630cd2 0x179a5b8cbaf15c9 0x25022f3c84f1692)) (q (w 0xa5418f82a913f2 0x27e614a8bce909f 0x13a427388d90799 0x2ebe6f98a7a9693) (w 0x1c5a6a1c0891c7d 0x32426f9c29508c2 0xe1444c8e3f82be 0x1f2a746c36f13aa)))) (q (q (q (w 0x43c5e14f018336 0x1f340ce87ec9787 0x28a42f78c049e07 0x66457387211212) (w 0x13ac54c832309a2 0x3be45468213152e 0x364e1098d929e0b 0x207c1c281991319)) (q (w 0x2954783c8dd1bc2 0x3c26298852f09a2 0x3c2424189e914a9 0x2d242758a6b0646) (w 0x230a52ac4e10a5a 0x3c2e2ea8f098a92 0x1bf46308a4d1091 0x1a3c4c6863d0c76))) (q (q (w 0xe14290871f1346 0x2b9c39089090cd6 0x298c29f8d870332 0x1344543897f1df2) (w 0x29ac52a8a8d0646 0x3c142a98d9309d6 0x298c29f8d8712fe 0x154c6c98a55150e)) (q (w 0x32f42308c64931b 0x1fb44118a55852a 0x1552632c8290f9a 0x271c421498d931a) (w 0x7f40808dc09087 0x66c1468a991956 0x1c9457383ab0332 0x1eee1c28a4d0f76)))))) (q (q (q (q (q (w 0x2b961e3848115c9 0x2a8c4878a6f0aa5 0x152c046498d931a 0x1f32782c15f1b27) (w 0x366a786c199033a 0x2ae2787c1ad0372 0x6bc7874ab98212 0x3c0678087ec9e1f)) (q (w 0x35143f58d9f0f99 0x3c3e55c8f0e9a8b 0x11f22a4c5491189 0x11f61e283c1021e) (w 0x263448784e70aa9 0x1a9614a86a49e23 0x22ea6a2cd450fd1 0x152c40c4f138a96))) (q (q (w 0x2cc12f80809e2b 0xa545ce4081815e 0x17bc2a588b284bf 0x24245268a291562) (w 0x2b9c38f87211346 0x3c5478981991d1a 0x14bc2988a6b1d9e 0x2ab426884e70a42)) (q (w 0x84c4ad842f0aaa 0x29324c6cf11131a 0x6740074b9d870a 0x331666288f29d9f) (w 0x3b5a788c62d163d 0x152c3fd4f178112 0x6fc19f89ec8a97 0x27cc4384f19838a)))) (q (q (q (w 0x1f924f9c87f1026 0x3a1c3eb4f1b9d0e 0x3c7e74387d49e3b 0x20544498b9d1131) (w 0x22d45ce88ba9e43 0x13a44874f239032 0x29ba792c98d0aaa 0x13e427485531546)) (q (w 0x2636792898d0aaa 0x2c8c2f986f50f89 0x3be46c384a3070a 0x116c4bf8c6b079a) (w 0x15342908a87121e 0x281a37ac98d0876 0x36c01b80c109ba 0x1a640e88d8706de))) (q (q (w 0x175c30c87c50a82 0x165c2f98ef90ba6 0x15bc2d28a510c06 0x27bc0e481a1180a) (w 0x263c5e786d10d92 0x1c843918c970e2e 0x12c65e819d0e3e 0x3ac14a8a851532)) (q (w 0x2ae465584c517c6 0x10041fb847d129a 0x1bd41f68b5108ca 0x3c24487845b063e) (w 0x15341098a97150e 0x148437e898d0876 0x8440544037951a 0x4044ae89670266))))) (q (q (q (q (w 0x642060c98d0a9a 0x389c6ea80db82b6 0x23c2ff878b1346 0x166454284671e16) (w 0x12bc52d86750212 0x29a477c8d870946 0x116c4bf8c6b079a 0x15342908a871e12)) (q (w 0x243c01b898d0876 0x1a243848cbc8423 0x191c54c8ef91e16 0x19d45f183150c5a) (w 0x10041fb8e071956 0xdc1088b5108ca 0x2634290854d0876 0x314201bca87121e))) (q (q (w 0x17fc14982910b46 0x149c31e89ef14a2 0x196c39185250a52 0x6641c28ae70f76) (w 0xc8c487898d08b6 0x2a12108c213152e 0x8446c38bc31ce6 0x2954655890f1572)) (q (w 0x13841098a970646 0x263452a8cab1ab6 0x2a5c1918a87121e 0x3c247858a8d0426) (w 0x11f627585508423 0x243c108865b9532 0x32aa108c0371df2 0x15442708d5b14aa)))) (q (q (q (w 0x2a1c487898d0646 0x2afa364c213152e 0x2cec4ae818f1932 0x1b2454c84eb0202) (w 0x2a344878ef90422 0x2e9a108cf09006e 0x32ac6b18b63033a 0x13845318d5b087a)) (q (w 0x243c4c6855109a2 0x84c54b8323150e 0x196c1088037151a 0x2a12108c037121e) (w 0x196e4878109021e 0x844364c4e90aa1 0x2ab2108c037121e 0x237a01bc211006e))) (q (q (w 0x36e452a88e91be6 0x263422d8295179e 0x6741098117085e 0x1b4663585508423) (w 0x38c42418a6f16e1 0x131237ac037131a 0x2954403471787ee 0x1f5a3ddc7e711ce)) (q (w 0x1a2c5288377052a 0x1e9c3d689a313de 0x263422d862f0cd2 0x18bc47447a78baa) (w 0x1eec6a28d9f14aa 0x29ac2178f0d18ca 0x29bc6ad83f717c6 0x148421d852b0a62))))))) (q (q (q (q (q (q (w 0x1bd401b898d0426 0xc7c23e87ba92cf 0x1eee109888111da 0x224a3d3cb330f4d) (w 0x84c43f87e5109e 0x84c23e842e909f 0x281c3d3884e940f 0x213e4aa80368f4f)) (q (w 0x225c413819b1965 0x52c3d388e90fd2 0x356c3dd884f02be 0x259c5b8846908f6) (w 0x1bd401b898d08b6 0x264413f82108f4f 0x3a345f180eb14d6 0xfdc4a687eb0336))) (q (q (w 0x29bc6ad88290802 0x263421d852b0a62 0x9fe1098885006e 0x63c437814b089d) (w 0x1c74075870f0be6 0x32f4108819d131e 0x13846ad87eb052a 0x263423e85511016)) (q (w 0x23c418f88eb006e 0x84c44282a904fe 0x1e9c2b088ef1132 0x57c42742118dea) (w 0x158401b827f0422 0x210a108c7a70dea 0xf242338e2b1786 0xdc4c68211078a)))) (q (q (q (w 0x11ec77e85e68423 0x14bc4ca8b710906 0x84601b898d0422 0x14bc5378e311629) (w 0x9fe2748e43131a 0xdc10884e90aa2 0x179e1c286a48423 0x14ac5518d5b1566)) (q (w 0x3c54558852f1e26 0x148401b85310422 0x2552352c98d08b6 0x84c55186f59e0a) (w 0xde3528211006e 0x2b92108c6b30755 0x2b8459146a594de 0x35542a284a3095e))) (q (q (w 0x263421d854d006e 0x37cc60246b3921e 0x1e9e65585ef033a 0x26343598c6b08ca) (w 0x32aa3ddca87006e 0x6640ce8d871cfe 0xddc3dd8cc7163e 0x2a1c77c8521131a)) (q (w 0x84c54b83231baa 0x38c46c94843951a 0x213e4c6821314de 0x15d42bd80dd1545) (w 0x9c442c484f909e 0xa6c10b81c9196a 0xbb436f82370892 0xb1c07282190356))))) (q (q (q (q (w 0x1214075810f1836 0x13144a685130a22 0x100401b854d0426 0x3c34537840307ee) (w 0x14c44c6852b1ab6 0x24444f78c8f14d6 0x351438e8723052a 0x116c6ad8f0d121a)) (q (w 0x10bc5358521131a 0x14c41ce82130686 0x13b2072c52b0aca 0x23746f0881f0332) (w 0x213c76f80e511b2 0x29ac42185310a42 0x19d40ce8f1081cb 0x100418e83771956))) (q (q (w 0x14843598c6b08ca 0x2a1c77c898d0a9a 0xd5210bc213152e 0x1c1c0c889730272) (w 0x196c23382fb011e 0x128c1bd8a5b01d6 0x31ac1e68ce11b0e 0x13fc5a882a9186e)) (q (w 0x2a5c6ea82170a92 0x84c77c890f150e 0x85e4c6843b0a9a 0x19d418a862d1b3d) (w 0x8de4c684011c0e 0x39410b827f1dbd 0x356c3d340e594d6 0x2a1c01b898d09c2)))) (q (q (q (w 0x2a3410bc551121e 0x243c36480e51532 0x37dc787427f81ca 0x106420e89e914c6) (w 0xa6e01b8ec10906 0x84c072827f1b26 0x22547468c2c858f 0xbb650e8897102a)) (q (w 0x20a444c8a0511dd 0x3c3410c82ed110a 0x248c6ad843d1836 0x52c26884e114c6) (w 0x26344aa85510272 0x3b7c072827f006e 0xbb6109842f058e 0x60c28d80cd01cd))) (q (q (w 0x15442688f070296 0x70c1e588d90736 0x84c21782ed038a 0xbb6072827f058e) (w 0xdc21789fd0aa1 0xaa4404862f1002 0x1fdc40382130fea 0xb1c176854b1016)) (q (w 0x364a13fc0e504fe 0x9fc07282130d92 0x2a8c5a4867481cb 0x15ec1e483cb0aee) (w 0x56c54a427f8cbe 0x2a343dd8216858f 0x120c59142179532 0x39e2176c98d1c62)))))) (q (q (q (q (q (w 0xbb467981151276 0x6442f78757004e 0x84c2a68e3f031e 0xd0e01b815f131a) (w 0x147455184811549 0x57c1a1829b0a36 0x85e072898d042e 0x2d441e685ef1d95)) (q (w 0x1534543890f006e 0x2e8a14dc98d0876 0x1bec14782730cb6 0x32ac3e28219047a) (w 0x10f42f88c1b0f5e 0x298c49186691ab6 0xdc4c684d109c2 0x15446638a87121e))) (q (q (w 0x2a5c54683230536 0x85c07282131532 0xdb411e81aa8537 0xd0e01b821317fe) (w 0xdb46ad823b0139 0x2408480d11546 0x63c0c880270686 0x57c4c6852b1c7e)) (q (w 0x130c0c7423b806e 0xe760af851b0aa2 0x8ec1ce8aa312a9 0x39410b829b02be) (w 0x20c1b78e1c842f 0x1acc0a48c7d1922 0xc7414681d30aa2 0x2a5c60287c509d2)))) (q (q (q (w 0x17bc1098a99121e 0xdc10b80e50be2 0x3c5478682368537 0x14ac2988a6f1ab6) (w 0x8de13f898d0a42 0x172c1b6861d0871 0x8dc28d851d0b9e 0x2994176854b1e26)) (q (w 0x84c14d815f1636 0x39410b85ef04fe 0x2fa45a24237806e 0x243c2748b1514f6) (w 0xdc2f7827f131a 0x57c11d89548537 0x85c13f82370536 0x3b641f540e581ca))) (q (q (w 0x2634627894d0bde 0x85e4878101006e 0x11f4072423781ca 0x279c01581b88477) (w 0x17c28980c1098e 0x4046838193031e 0x306072823b09d6 0x4c409a82e301d1)) (q (w 0x8dc0608ede8477 0x325433a89fa84ff 0x100420181370c3a 0x14c453789cf06da) (w 0x2aa45fb8abd047a 0x63c57880fd0686 0x57c71f89a91636 0x8dc0608aa304fe))))) (q (q (q (q (w 0x39401b898d0426 0x3961dc8b588183 0x361c0ce8e731955 0x3ac32d8c9f196a) (w 0x17c43e281d3051a 0x17bc6028213152e 0x6744fa4237806e 0x64c54880831956)) (q (w 0x2a6418e8a87131a 0x243c2f887c503a6 0x17bc6028213152e 0x2a54655427f806e) (w 0x32d46ea819d02b6 0x9fc075865b046e 0x30143e2828d03a6 0x2a5c01b85ef0be2))) (q (q (w 0x263211bca990426 0x8da13fc0c11dfe 0x38c46194217842e 0x85c2978995131a) (w 0x17bc37a80c1006e 0x85c29789950426 0x9fa01bc0c1006e 0x30410b852f132a)) (q (w 0x3bcc4aa4037806e 0x30410b852f132a 0x9642e84037806e 0x84e7868f008183) (w 0x85e3fb81991029 0x232211bc0371229 0x232213fc8eb18be 0x10d420f429b923a)))) (q (q (q (w 0xd0e52688c285db 0x13321cec19b0fd9 0xfac20fc02b004e 0x10d6088893d099a) (w 0x208a23ec0371755 0x203a240c8050332 0x66440d4485806e 0xd3c52644ed8ffa)) (q (w 0x1d743da85bd18be 0x2bf449989150efa 0x13fe20880370baa 0x326a288c3770685) (w 0x1c547074549821e 0x264c5c6454b806e 0xdc0e986f68acb 0x1c7c38785648b7b))) (q (q (w 0x203c13f45658e3a 0x196e1bb854a8b9f 0x208a359c08f1311 0xa543f246c989fe) (w 0x10bc4a084ff0deb 0x257c01b86a10e4a 0x356c27f88d08def 0x4e42c986f70aaa)) (q (w 0x196c09f86c90a76 0x2fba37bc5210692 0xdc35b470793d2 0x31ac1f683868d6f) (w 0x212446788e906ee 0x1b241da841111a2 0x272c4d1813f0a12 0x1a84583865b0e4a))))))))) (q (q (q (q (q (q (q (q (w 0xfaa32dc0370a42 0x13346a984351886 0x51c77b43eb8222 0xfac0c9818f083e) (w 0x11a432d44358222 0x1bdc16e8acb16ba 0x196c58585108cb7 0x152a32dc0370a42)) (q (w 0x336a37bc37b027e 0x16042c2881303ae 0x177c31e83d3086a 0x121c2cd81430282) (w 0x152c347868d070e 0xddc5058b231042 0x17bc40e880d102e 0x148437b865b1aa6))) (q (q (w 0x2c1c4d186a10e4a 0xdc1a4897d14a6 0x31ac1f68ab48e1f 0x1c5646688a3108a) (w 0xf4c3b5855f0e79 0x23ec47c83870d5e 0x148450587150b36 0x18ec2f785df0ae2)) (q (w 0x1484347868d0c7a 0x1a8439285b30c0e 0x25f45298b071346 0x1c3c32d8377006e) (w 0x1c5623285548e1f 0xeac100826d1c79 0xa542308e87159e 0x177c47187150fd2)))) (q (q (q (w 0x152c347868d0bde 0x235c4138c6b06ee 0x1c3c46c88511152 0x1c944d187430f12) (w 0x2c1c49989150dee 0xdc32d85210d42 0x159601b85648a97 0x1c3e0e285751b35)) (q (w 0x1cf619081cf05f9 0x230439583d317d5 0x177c31e85ef0366 0x1a3c34683bd08be) (w 0x268c3a18a0b070e 0x1a8458389330e4a 0x22f444e85b30a42 0x231c01b8377107a))) (q (q (w 0x19d21e9c54b0cb6 0x14ec29f8e430e02 0xddc346862d0a97 0x2c1c37b89a30d92) (w 0x17bc01b83d30a42 0x2cdc4158bca8cb7 0x1cae1bb8b568d93 0x390c2908d5314f6)) (q (w 0x268c39586c88f4f 0x1e9c01b8e43160e 0xdc58389a30a42 0xc1232dc3d30cb6) (w 0x1864395c67b0be6 0x31ac38385a907be 0x31aa3d3c53f0a96 0x4441f584cd182a))))) (q (q (q (q (w 0x1ebe7218a7a87d7 0x1eee526897518bd 0x131433a858b0c41 0x35222c5c4a3095e) (w 0x22fc1e9858b0f4e 0x18e43d747a78cb6 0x1e9c1bb85211aa6 0xeaa31cc03707a6)) (q (w 0xc5414a862d1402 0x100470387dd0cea 0x14ec63585551ab6 0x22fc1e985210c72) (w 0x173a1e9c65b06ee 0xf4c29085ef0536 0x17bc47545cf806e 0x1c1c2348639908e))) (q (q (w 0x14842e7853b0a7e 0x2d7a2e7c3d31192 0x354c4148b2308d2 0xf4c2e788c90a42) (w 0x1c543f5465b806e 0x36e448a87891d0e 0x1c945dc47a7806e 0xc5435082951016)) (q (w 0xfdc70387eb17c6 0x14fc29d85551ab6 0x196c46e8c6b0f4e 0xf4e01b83d30b9e) (w 0x173e59184a31209 0x2c5c2b285d51c89 0xddc146842f0756 0x14842f9813b0b26)))) (q (q (q (w 0xf4c2f784e909d6 0x14422b2c0370692 0x664573871f1346 0x231c3fe881b065a) (w 0x13a429085ef0aca 0x2342288c3d309d6 0x17bc23483770d6e 0x14446ef88bf13d2)) (q (w 0x3a42288c3d30a42 0x19745ae8565890e 0x164e274834905ba 0x44409d842f1a45) (w 0xdc1a48ba10be2 0x196c5c785648cb7 0x13a427585930692 0x159628883d30952))) (q (q (w 0x2334400832d0f71 0x14442b28ddf11b2 0xf4c27584e909a2 0x2c4409d4511806e) (w 0x1d8c2348bda8acb 0x164e01b8c5f0a16 0x290232dc089001d 0x104457647a78baa)) (q (w 0x1c845248b948f8b 0xcb40cc83ad0e3a 0x20a4464852113aa 0x23c440580370536) (w 0x134427484eb1bbe 0xa6e28888dd07a6 0x23ac16e8d7516b9 0x211c623882287a7)))))) (q (q (q (q (q (w 0xdc58389cb006e 0x230467287dc8a23 0x24542888789118e 0x32ec3ee480f806e) (w 0x1a8428887251036 0x203a288c28d006e 0x11a4288813b0be6 0x15546ad83f7098a)) (q (w 0x144601b8349130e 0x203e4ad83f717c5 0x25fc29c85210a21 0xa6c1a48541130e) (w 0x210e04780ae8a23 0x132464e80d10c55 0x1c942178930909f 0x209a47cc0370d42))) (q (q (w 0x142c6238ec51cba 0x133426483cf08d2 0x294c40788f90222 0x25f44e587250f4a) (w 0x4ec58386a1122a 0x14e44c385f1079a 0x19fc1a485210a7a 0xa6c28885ef1572)) (q (w 0x150414d48fb806e 0x17c42b248fb91f6 0xa6c2a0881b06ea 0x144628888fb006e) (w 0x25fa2b2c113161d 0x3c0a47dc349130e 0x203c499875d188e 0xf141e18d5b0782)))) (q (q (q (w 0x15541fb84c508d2 0xa6c29088fb006e 0x23ee14d85410a22 0x356c482c19b0fb9) (w 0x14e42a085551036 0xa6c28888fb117e 0x23ee2008c388a23 0x191c33a8e43127d)) (q (w 0x144614d8511121b 0x1884487c70705b9 0x213a48ec3c30782 0x139c4bf484f921e) (w 0x27a46ba88d0921f 0x259e4c3890e927f 0x1504288829b0692 0x10bc1d8429b8536))) (q (q (w 0x25d601b89d68a23 0x261e57b82bb1681 0x1de45ae85590f89 0x3c8435b87b508d2) (w 0x224c44c8815070a 0xdc217858c8ef3 0x316c52289528b1b 0x2fca2c6c58d006e)) (q (w 0xaec66085950222 0x17cc0fe85450b1a 0x354c290829b0ef2 0x1fc416387ca8b2b) (w 0x3c324a9c1990336 0x1fb439d815b152a 0x24c109498d92a6 0x33044c6810f0326))))) (q (q (q (q (w 0xa6c3bc8595131f 0x4e42c945958a42 0x26ec0c781931396 0x121c6a4865d160e) (w 0xb742fa803716ba 0x148414d87790b2a 0x1d8c1c287ba8b27 0x4e40ad8edb12ee)) (q (w 0x26a44ae818f083e 0x26f22cac4eb0202 0x2d0c423877b0c5a 0x164a32ec411160e) (w 0xa6c29087790b2a 0x13142c78b228b27 0x164c2518acb09c2 0xc7c59245939aa6))) (q (q (w 0x165601b88710d42 0x2e840c784871d1d 0x20542ca81110326 0x85c2758d488b2b) (w 0x165614d88990b2a 0x225a3bcc4a31461 0x17bc3bc829b0b2a 0x2f3a2cacd530b26)) (q (w 0x39d477b499188c2 0x16340888e890326 0x7f46608d4909d6 0x16546a985450be2) (w 0x354c2c985ef0ef2 0x3524275898e8b1b 0x17bc3bc85950b1a 0x63a2c6cd530b26)))) (q (q (q (w 0x1ff44ae8101141e 0xd0a2c9c1990336 0xe1429083439616 0xdc2c688c91036) (w 0x7f42c98b108b2b 0x206c1c285950be2 0xa6c2c688c91116 0x19720fec0371aa6)) (q (w 0x11842f3458d806e 0x16563aa89308b27 0x179e08889b11369 0x38da20bc4170e3d) (w 0x1c2471b465d870a 0x390c2c588648e13 0x13a46a98d4909d2 0x74c3ea41fd83fa))) (q (q (w 0x24ec56f458b8fc6 0x7ac0898a9c8e3f 0x1940a681aa8eab 0x224a3bccdff1732) (w 0x5244af4993908e 0x273e2758554937b 0x1f143448af51839 0x25c44f7877d0f6a)) (q (w 0x1adc28483830eb6 0x1ade01b85d50822 0x14ec29f8ddf0e0d 0x225c35b846913af) (w 0x148444788931132 0x241c1c349e98afa 0x272c4d1871d0a16 0x233c4748b07122a))))))) (q (q (q (q (q (q (w 0x18e442388a51092 0x15d430f8c6b07da 0x241e01b84690a42 0x1ade46886b711b1) (w 0x241e2ba890713ad 0x38724ebc0371485 0x1ac09b8083085e 0xdbc0be817b06b6)) (q (w 0x7b40de8d9b13ae 0x724624802d02a2 0x100c1468597060a 0x17cc09d85550802) (w 0x31ac1ef84cd120e 0x18e435b80371bbe 0x2d74234857d0a42 0x1de2035c53b120e))) (q (q (w 0x1ac3aa8af70eae 0x5340d7406b920e 0x5ee5c98190829b 0x7f414d806b13d1) (w 0xf7c395406b85da 0x390c30c8c6b0b52 0x14fc274854b0e0e 0x2cac49d417d8a76)) (q (w 0x5440a642ed8c56 0x5463848a4c829b 0x1ae0fe817d00d5 0xdc1468c131659) (w 0x22fc6ef85f310c2 0x7f403588c31192 0x116c6ef855480d7 0x14243ad89ef0bfe)))) (q (q (q (w 0x224420885d50b36 0x223c4498899112e 0x23a2182c0370a42 0x1a3c3468849188a) (w 0x268c42383ed03e6 0xf4c37e8c6b0f66 0xe3c6cd893f160e 0x11a4290836f0716)) (q (w 0xdc16e8acb16ba 0x2d7423483051cb6 0xa6c03582dd1596 0xdbc1a1430583fa) (w 0x232472d80370a42 0x7f414d83051116 0x224c290858c860b 0x9f460343439132))) (q (q (w 0x52463e86df0136 0x1ac14d83430bea 0x8e40d5406b83fa 0x2d0c31687028687) (w 0x230c29084e918d6 0xc1403588bf1192 0x1cc2035c03703fa 0x166c6af89e50f6e)) (q (w 0x224416a863b0d06 0x1e942f7838719fe 0x24544d1871d0f12 0x20cc438831f160e) (w 0x226444b8887111a 0x17c403542d5806e 0xfb429082d4860b 0x1aa16ac88f18d6))))) (q (q (q (q (w 0xb5450684350bde 0x223c03581fd1bbe 0xc7c54d42d58536 0x10bc1b78c5886b7) (w 0x245438e89bd1cb6 0xc1416a813b006e 0x2c221c5c03703fa 0x31ac5068565029a)) (q (w 0x17bc38789871bbe 0x7f429d838b0576 0x53618282d500d6 0xb5625184af1591) (w 0x2243eb84651795 0x17c409d828d133a 0xdc43884e91c86 0x5f4035829b1122))) (q (q (w 0x7f42748e4318d6 0x8f430e836c8717 0x9c1fb809d098a 0x1b245e58715031e) (w 0x31ac0be814918fa 0xe2c18284e91c86 0xc160fe806b029a 0x7f40be8e4307d5)) (q (w 0x5342748305141a 0x2aac58281aa82fb 0x15940be877902f2 0x390c6358305141a) (w 0x53403581fd09d2 0x53625787ae80d7 0x222c0bcc521108d 0x14e442784691126)))) (q (q (q (w 0x5f6447890f0a7a 0xd6c3c687151e39 0x17bc44881d30b36 0x21c444b85f10276) (w 0x23ec33a41fd806e 0x243c4bf81fd0c8e 0xa6c035817d111e 0x7f649f88be82fb)) (q (w 0x3c5a182c03712f9 0xa3472687e5053e 0x1d8c4a9815b152a 0x3b5a1c5c823100a) (w 0x393454a829f1b32 0x1ff44db8953051a 0xe2c423881b196e 0x17cc09d880f11fe))) (q (q (w 0xdc1ef84cd01d6 0x23fc4c685108717 0x121c1c543d3901e 0x25fc487870708d2) (w 0x14e429e852103fa 0xf4a1c5c06b02fa 0x121c284875f0e4a 0x243c146870708d2)) (q (w 0x21ec43f841112fe 0x17cc09d838b10ee 0x14e429e817d0a42 0x2c0a1c5c03700d6) (w 0xfe4315870d01d6 0x148442384690d42 0x56c6c443d3806e 0x188459582ed0eae)))))) (q (q (q (q (q (w 0x6644fc42ed87f2 0x20143f2859b1826 0x26421efc82311be 0x166c0cd83eb852a) (w 0x211c40d88c10fba 0xf4c47443df87be 0x11a438a83df118e 0x203c50d85f505da)) (q (w 0x243c4bf82dd0a7a 0xbb6035852103fa 0x5f21e9c0370d99 0x3c7a176c38b05da) (w 0x166c57e89ef0e2a 0x243c176888310fa 0x1ac29081fd12fe 0x29120fec0370716))) (q (q (w 0x32840c942ed806e 0xd6c390438b8202 0x2e240e9859b0762 0x70c46688d9051a) (w 0xf7e4bf81c5037e 0xf7411686eb0e65 0x9cc12681d10826 0x180c13a845508ae)) (q (w 0xdc3f184610112 0x10d62cd835a87bb 0x74c21a8ea504e9 0x24444e489ef07ba) (w 0xec438e87210e46 0x203c38a8a1b11ee 0xfb41e2813b0966 0x1c821eec03709ce)))) (q (q (q (w 0xc7c0e98931086a 0xf7c1ee88c71182 0x4ec29e85b30536 0x1ac0fe85ef0be2) (w 0x26443ea43dd806e 0x21ec4078715085e 0x25fc487859b051a 0xf74441887b10fa)) (q (w 0x17bc2f8813b0a7a 0x7f601b806b03fa 0x6641ae895f1001 0x15ec40f86ff0c46) (w 0x203c4c743dd8aea 0x1ac29e83dd12fe 0x1aa0fec17d03fa 0x5f60be81fd1daa))) (q (q (w 0x24320fec03715b5 0x379c70c43dd89d2 0x1ac1ee817c87bf 0x2474234899282fb) (w 0x4ec2348594886b 0x121e01b85f30e0e 0x18b4243891f19fd 0x85c3fb832d086a)) (q (w 0xdc44988970822 0x10d4447880e886b 0x14f429c896712fe 0x222c035888f0a42) (w 0x10d603585410536 0x2e646ff856518ad 0x15ec3ab897f121e 0x179a243cda115ee))))) (q (q (q (q (w 0xb744878755141a 0x5f403584870aea 0x1946ff4435886a 0xf3c77044b39732) (w 0x203c2668f1d042e 0x166c44781110e2a 0x25fc50685ef1122 0x1ac33f853d12ce)) (q (w 0x5f421a8897111e 0xa6e03585410536 0x243c50685650bcd 0x1ac243857512fe) (w 0x1ac1ee817d0536 0x5f65c7830c80d7 0xa6e6358ddf16a5 0x14321eec0370975))) (q (q (w 0xdc2854435806e 0x12ee01b8508890f 0x130225fc037097d 0xdc25e44c1806e) (w 0x131601b850e897b 0x115a22ac03708a9 0xdc2284457806e 0x116601b845888a3)) (q (w 0x2b62284c03713b1 0xdc49a450b806e 0x143e01b8b268a1b 0x1e8a2a5c037122d) (w 0xdc3504565806e 0x165601b8b068b1b 0x2bf22f3c0371265 0xdc59045ff806e)))) (q (q (q (w 0x10b601b842c8c3b 0x2b3a311c0371705 0xdc3de4639806e 0x4ee01b813a8d07) (w 0x311a350c0370e5d 0xdc5c546b7806e 0xe7e01b839e8d93 0x1e4a366c0371849)) (q (w 0xdc59f46eb806e 0x1c1e01b8d2a8e07 0x2c32384c03712dd 0xdc706470f806e) (w 0x1c4601b87108e57 0x39f2397c0371ca5 0xdc67d4733806e 0x111601b84448eb7))) (q (q (w 0x1c4a3afc0371659 0xdc5da4713806e 0x1e4e01b8cd48ef3 0x1b923d1c0371339) (w 0xdc3c746e5806e 0x1ef601b8b108f1f 0x3ad2407c03712c9 0xdc3dc484f806e)) (q (w 0x23ee01b8b428f73 0x3ada483c037124d 0xdc52b490d806e 0xb2601b82c8922b) (w 0x37621a2c0370689 0xdc4944917806e 0xde01b832e923b 0x1162197c74f097d)))))))) (q (q (q (q (q (q (w 0x5f4313491f92d6 0x189e1ea84c082fb 0x151e20885471169 0x249e46086951159) (w 0x18143018253010d 0x24ce0138c989253 0x2d4249ac3151cf5 0x14c414d493f8a5e)) (q (w 0x254e08481928537 0x1c224b2c5f30275 0x165a384c4110446 0xfa62d58b3507d2) (w 0x27aa159c2b31c15 0x29dc30049678216 0x25f62908a4c92df 0x261e47783851049))) (q (q (w 0x9c24c6ccdd0b5d 0x14776499183ee 0x267610080869327 0x1c624c8c9911cc9) (w 0x1cda38cc7250df6 0x2bec6cb818f028a 0xc5c1b883aa93af 0x86c11086ab0366)) (q (w 0x9d413981cb03a2 0x1cda4ecc7250df6 0x1cda4f4c093011e 0x27d607c80fd1ce6) (w 0x27e607e80f90e6d 0x27f609888fd0169 0x115c2bf85ef11c1 0xa3c33982751476)))) (q (q (q (w 0x279c0984a078fce 0x318434749e78aa2 0x152c15087b50c76 0x28362868237122a) (w 0x1ed2507c15b18c5 0x28763478a1b846e 0x1f9a518c43d1835 0x209427d819b0e2a)) (q (w 0x290646a854112fe 0x8dc39287b5070d 0x283a521c3770b1a 0x1d7c28688e7053e) (w 0x3ac4fc8881063e 0x22540a4818f1b8a 0x213445388d31486 0x29041f688ef0a42))) (q (q (w 0x66c4128c6b052a 0x3bec4764a4591aa 0x14fc4ad845b148a 0x66c4128c6b1482) (w 0x275a522c7e711aa 0x135c50649d793ea 0xeaa4faca43063e 0x39ec3d0831513ca)) (q (w 0x18b44fa88ed0c82 0x1c943da846b0d1a 0xa842c6823703fa 0x3fc44a88810e22) (w 0x56c46288b701d6 0x38ac4ae81930272 0x229c469808f152a 0x20941c28521109a))))) (q (q (q (q (w 0x29044778a4513ae 0x9d4187888093eb 0x1c9437d89d90756 0x21ac44a828d0b1a) (w 0x2dc0ab80d50106 0x1cdc0c9818f1b82 0x229c46989f513f2 0x20941c28d97109a)) (q (w 0x29044778a4513ae 0x275e11b871c816f 0x23544e049d98756 0x10fc5eb49f5816e) (w 0x27d43f3819b104a 0x2dc2a888d515e2 0x239a506c0b70aa6 0x260c4b58939140e))) (q (q (w 0x19cc11b85ff0f12 0x225405b855308b6 0x3414435828b0292 0x28340a281470e6e) (w 0x27d43f3819b104a 0xa0410c878e816f 0x225409c8737005a 0x37047338e6f019e)) (q (w 0x20940ce87e7012e 0xa0c05b88070332 0xa3443549f5874e 0x2a224fac9f5140f) (w 0x2f4c2e98a0d846e 0x154c2a8845b14ca 0x1f9c5c888d50a82 0x201c0cc8825033a)))) (q (q (q (w 0x17bc6e74a41816e 0x29943af860511ce 0x23542a9855108b6 0x20940ce87e71722) (w 0x291605b88070332 0x25041b78e5b1129 0x2f2c476832d0756 0x1e24522853b1ab6)) (q (w 0x290447782370e3a 0x1f9c0cc882511aa 0x27d405b8807033a 0x14ec03a88428a77) (w 0x3a0c635854d080e 0x6743f38199104a 0x210e46a80b7100e 0x14ec03a81470301))) (q (q (w 0x210c2a98d5b095a 0x6643f388251d06 0x235405b8807033a 0x2de111861c80eb) (w 0xdb229dc7b11501 0x34623d8c2b9019e 0x25f2421c16101a6 0x249422a497d86de)) (q (w 0x29ca4faca51124b 0x11c40fe4a418c5e 0x2926198830c948b 0x4ea52ac4710989) (w 0xcec33e4a5784ea 0x296e1e987e88677 0x154a534c52f137d 0x15042a84a6b9ab6)))))) (q (q (q (q (q (w 0x1d9e38a8766950b 0x317a074c0e90261 0x35fc33a4a878a42 0x122e6b4848a9513) (w 0x121a546c04d0d45 0xa7c09c86150eb2 0x2a0406a81948eb3 0x41c0048005013a)) (q (w 0x2a0611b8c0a81ab 0x21c254bc15b0f01 0x2a6672388910f46 0x130254dc471090d) (w 0x4345b24aa388e2 0x6741a24aa5800a 0x2ac61468bce9553 0x53a559c9ef0bfd))) (q (q (w 0x1bda020c97f0082 0xa541e946f78a4a 0x2b3e3a784c0957f 0x115256cc28d1501) (w 0x334c2ca45478a8e 0x27d620889f495b7 0x1154572c96b0bfd 0x28c0b7843495eb)) (q (w 0x1c9436289cb075e 0x104422a87450e7e 0x118409c85f1116a 0x40a488191cb2) (w 0x8b4139813b18ea 0x9440ff86a70dc2 0x28c052836f05a2 0x1bec36283af0762)))) (q (q (q (w 0xd2441c88af0e4a 0x22d4209800108c2 0x197447a416f8822 0x1b5c35e878500e6) (w 0x9541d882d10366 0x9d42bf8e3a80e7 0x80403980a283ff 0x1c741d783b10d86)) (q (w 0x217c0ff86f91222 0x115c51d86030be2 0x22bc0b787450f2a 0x104c20684611072) (w 0x38ea039c411116a 0x52442f89610f46 0x67440c87fb1cb2 0x104445a80730336))) (q (q (w 0x1d2c33d40738002 0x118457a40a38622 0x7fe5d4858c82df 0x17bc2cc86c91169) (w 0x1cac45c8a7b0cea 0x148445882d5116e 0x4ea128c385095e 0xb5614682558be2)) (q (w 0x166418a867d133d 0x27bc39286050756 0xe1416a85ff0b1a 0x286c79142d59176) (w 0x2064290825105aa 0x22ec1e684af18d6 0xf1c1e188b112fe 0x2062128c45b0952))))) (q (q (q (q (w 0x22c474242d59cce 0x365c16389628cfb 0x6643fd80011352 0x10bc1b789d8858f) (w 0x299414689631986 0x3a0c42f809319d6 0x31f454a87511722 0x44588e671d0a)) (q (w 0x17fa35ec2c71032 0x52435e46c594fa 0xb1e16388190002 0x3f40c781490001) (w 0x1af40cd88188d7b 0x1f6c00e82c70fb6 0x35e4597401d858e 0x392c0918b848d7b))) (q (q (w 0x22b4039816e8daf 0xa2c36b85510a62 0x63c4b1808310be 0x1dfc4d48c7d1cb2) (w 0x6740cd87fb1032 0xb1c3ed801d0002 0x1ce6ad80b2803b 0x6020b7c0a716ed)) (q (w 0xffc07442c781c6 0xb8417440e98786 0x22ec1c88d4a85d3 0xec236bc5d30baa) (w 0x166418a86d70a0e 0x2b4c33a86790d52 0x346c53281c1003a 0x22c453686470a7a)))) (q (q (q (w 0x22ec6b286a88a0f 0x1b5e2e985d50dae 0xc7433d84fd0ff5 0x1df42ff46f9862a) (w 0xd9410c85bb0e7f 0x22d436b8559056e 0x2340de8c870ac6 0x1d2c2c482e88e97)) (q (w 0x2c4a174c08d190e 0x217a2c4c5d5046e 0x741b785f30f7a 0xa3437c8a808e97) (w 0x21d44b285ab003a 0x18043bb85a68df3 0xdfc4f7831b0d5e 0x1d7c3de85ff1502))) (w 0x5a7851a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,10847144907794660253719),(14,14362001441),(17,126455515504777),(25,891813343278465159),(26,82209907429036953385967623),(27,9335043359741414146080),(32,42041460303322384242085078286308941969),(46,128656552321165),(53,133605495619799),(54,16616688715103144019930474951534026758),(55,13651113095330943262770),(56,1032474637155697984122497769489),(57,8412670157499313275016),(58,16241279009),(64,62871669594184056575180936),(67,297137347494716228791800496162),(70,117660227911766),(72,6494042137350181625995),(74,6494042137350181625991),(81,75264192524140601371189414),(84,114910240563337),(91,481917599077490714),(96,8707921672961711906989),(99,136905641132217),(100,10067550355),(101,116560246309013),(106,1035928531287302288),(109,12550520971),(110,1099011914909573335),(111,1859759),(112,32340979549718945017839630),(114,32040297801453765893636102),(116,517519691585255102223878340744),(143,2028404386284037923462673126735878),(157,1425454),(158,1094477526137757862),(166,9187514498132184047816),(167,65289816507438526236926088),(168,4612167954169078341664),(183,564566249851293671611146838159),(188,121503216263250),(189,1053937981860438170),(190,604188189753717388217981264050),(191,56826155056903920744022156),(195,117110606110860),(197,86321931640974),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,155186539809360768382819225098628385595426),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,194621209362531),(230,139104932888721),(234,1360113478899417105),(236,10846928735012546469894),(237,123617129618052973334986786),(238,10847144912192706764806),(246,819750800968704134),(247,599232499111769452597506064552),(248,55012618834602977764950150),(254,50583642456090),(255,4026990624),(257,8486331036855090684078),(259,6369444173129812637842476311650351),(260,76171514204267911373545639),(261,833262149740863630),(264,202863922315312),(265,85772108693537),(266,128103306305670),(267,837755302798901281),(271,1116992773615460380),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(283,413),(285,65289816381322892860866696),(287,626468692609219500911581560987),(288,1053937981860438154),(289,1053944578930204810),(296,8154424768011894743126),(298,1925166),(303,24696946705),(310,122407096840672632358789126),(319,104581381609640741120475162),(323,14315123789751940145186),(324,1657391190573965353),(333,8929264588548503953565),(334,11806461172968749006865),(338,13490135185),(339,1089998668676251814),(342,9298001285247925452954),(343,2312442300355490579888528234397714),(345,968375087236817043),(352,837769598330101906),(353,1089971177462849682),(354,1103514962096447634),(355,8117274542246364078220),(356,188030850195478),(362,7896048732895005294620),(363,2515266397298923014271456770277404),(366,15705358563),(367,139102986346675),(372,75264598429079662849597526),(374,66524144853024),(377,1666466566462398514),(386,420),(391,824256598410469415),(407,1932092624492609558),(413,9187577554574280925337),(417,842269349062525062),(418,30789479956497),(422,777500098112323837167787278395),(429,127248408177052279909048358),(433,846779545692618803),(444,11585118260682304167978),(451,63144820480378256014618095235520495650),(452,13208332681419566800943),(453,126458267320473),(458,1139514620849135674),(462,702645106968297489),(463,517972787932479526),(479,14794739153262386675778),(489,66524144861216),(494,1540279456911474758),(495,76473745663674068514472104),(500,616563963369094313988234461318),(501,57178363002897),(508,8412710711340798935190),(510,126457192980614),(516,118207634554904),(523,1445790178949693500),(525,73148646149317537614151818),(527,118761685377159),(528,73148720008353628869181578),(529,9187573052623585460403),(531,1630361895557636173),(534,940939013525403965817992208413),(535,136351656902713),(536,12282175630),(538,1558296054712582170),(540,9187577560622870315190),(546,481918149437308975),(547,136904499765393),(548,1026919682631098536),(550,9335169527060830576793),(551,94909974701381909530165295),(552,183623811153990),(553,1139547609419391129),(554,183623811153934),(555,183623811121166),(556,183623408467982),(570,19109680895795185690677187267669344262),(572,12470404365078758055954),(574,68723436552224),(576,1053928084913078305),(578,347),(579,1558296054712647706),(581,73148498570862451714842824),(601,1094478076094898315),(605,1558296054712647754),(606,1540279456911474710),(607,1540279456911376406),(608,1540278906820018198),(610,1558295504352788506),(625,1121521666105204940),(626,1026940026482163865),(630,981870490875019297),(631,968384431072116872),(635,1121521666105114777),(639,563008783468159035),(641,76473745663672971553325268),(643,42041886288398862895713973643783094320),(644,68722698223645),(645,563016481593032760),(646,30790016974870),(647,544983387359035417),(648,11807033199947459985440),(655,8929210537655118545042),(667,1139540462795194525),(669,8486326530506415587471),(675,100953940049993600305070094),(676,118209513709706),(677,66528238829624),(686,194620672491619),(687,194621209395299),(688,16242262243),(690,563016481660305512),(691,1139547610359202005),(692,136355885244595),(705,15369650290),(707,136903694680217),(708,68727262240828),(709,8486322008206566809616),(710,432),(713,563008783467651089),(714,416),(720,226503422312495),(723,170161124071171192663866334698526709399584),(727,128108541313192),(728,136355079921832),(734,463901001343385614),(737,8633923006042299809964),(738,9335174031210683580598),(743,8486529216131966361800),(752,2515288693821595256373964144181282),(755,428),(756,138554371817676),(757,130307833036972),(758,138554371571884),(767,424),(772,284756435538809090376894529542),(776,13651113095330339184727),(782,32438948806682),(785,4612172457219889520669),(787,1540287703248683030),(795,2329664114094884505091516547099688827202001722914122252317),(796,1504258905759424519),(799,1089970077414260850),(800,13724918087124272185396),(801,931043344219167655751412285492),(802,921139219441970303187357696050),(806,1139544312092729548),(807,1139544311555596466),(810,1117027414004367540),(811,9335169527061367193780),(812,623997043402050974995499638963),(813,5387097863744825712655),(814,1441220603389673501),(816,940945655644524568167362011184),(823,14496276561),(825,1089950282311655439),(830,963856642188910678),(833,12323397936965328486480),(842,1504258906229702670),(848,68723436568618),(849,14351864145614343323654),(850,8966171587494670934216),(851,14315123789751604543522),(852,963869287847886934),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,64080595611957619311370374),(858,3547451),(859,12765561280206010277917),(861,1116992772810154000),(862,66498631524977229295648908),(864,3481873),(865,3514641),(866,59380809154602),(868,68726658236496),(869,3514649),(870,63779392733266),(872,125358822719645),(873,3547421),(874,3318049),(875,616567589703709694666426114134),(876,14794739135668052885538),(877,3187043),(878,3186983),(879,11745312907),(880,3186987),(881,136904500281548),(882,31133049948863736691679246),(883,2434178864865468816020628893401122),(884,3219821),(885,103369872980071943854538774),(888,96723215973965194959642656),(890,128652524994609),(891,1094443435035156509),(892,9187518997881238659158),(893,3547439),(894,128657490935875),(895,16980418748),(896,9187528014429429596364),(897,66528238952536),(898,3383607),(899,100953939833753197487767566),(900,32342123342433154566053902),(901,31435871654542306642878486),(902,3547447),(903,68727262249052),(904,32989308665882),(905,68723436544032),(906,14497161361),(907,972895731106586825),(908,130872972157180921396854798),(909,1035908187906162790),(911,73450877460084016599351430),(914,3547457),(915,14647165200672710262850),(916,109962371203209),(917,563016481593065532),(918,14942313105852063088706),(919,68726657777681),(920,15052993570294320398402),(921,68726658187306),(922,534854176828936406932898627730),(923,1089951383434608754),(924,921139219441970303187357958226),(925,702641815480746012),(926,11437526317883373985814),(927,363),(928,1117027414004408500),(929,3514703),(932,3023191),(933,127007955853398),(935,3514711),(936,12550643862),(938,8966158069546815512711),(939,136355885326525),(940,54105149440898290397438034),(941,7708172341677700124820318760296474),(942,3514715),(943,68726658039856),(944,1116972981198831736),(945,1053922586415644778),(946,122408203798455938494070850),(947,139103523504273),(950,116010826260627),(951,222108463186019),(952,12322906983029065572432),(956,517972787932512298),(957,3416427),(958,3481963),(960,76472970648196653763477643),(961,15089999657227509891106),(963,2312442300053332916468614301057042),(967,32989308600346),(968,76473745623141674552754376),(969,26391433527334),(971,111829881547431942942285874),(972,3416435),(973,3449203),(975,2434178864865653283477311055216692),(977,463901001410535438),(979,13356005718149116157999),(980,100616656593031),(981,9003105606939157643476),(983,1121530463070650568),(984,842273747041968275),(985,1026919683100868776),(987,202318528970829),(988,66527366414392),(989,4612167954171158822938),(990,4026916896),(991,1441182120482701337),(992,1228939),(993,14497259677),(994,1630371791766306907),(995,517970588104065111),(996,1558304301049856026),(1000,1441184320109936669),(1016,684627416971264024),(1031,517946946456313882),(1045,1121530462131069129),(1046,2170465435547780508135207559380998),(1048,819735405792378934),(1050,837749804301860922),(1053,7896048721899956518998),(1055,981864992377716826),(1057,8634062617628936134794),(1059,58830046847058),(1061,284383374490713565741235274140450503101979439223078946),(1063,76171477310779759725838392),(1065,163425616307353245215308726278),(1067,1135006073687965820),(1069,76473745636648624875774153),(1073,1121523865061097589),(1074,75264598424583762018476232),(1075,76473708765686172980248776),(1078,2150183021712667094620374800023562),(1092,9150548933144977547322),(1145,1094495120471548102),(1146,13429788191944845393964),(1147,11678122033),(1148,1116992773346943008),(1149,68727262240860),(1150,125359158403281),(1151,127008090284167),(1152,3383655),(1153,2941249),(1154,981863889644036125),(1155,6979706897),(1156,3449209),(1157,3088705),(1158,103371644061172647422779414),(1159,1139536064883138775),(1160,3383599),(1161,1693419988130259032),(1162,66527433523256),(1163,103372086837060417840930838),(1164,15680673827686859087975),(1165,3481959),(1166,66527366348848),(1167,233651187531790),(1168,100615380738099),(1169,1026940026280878283),(1170,202865264640014),(1171,100953792421997815033102350),(1172,61146921947822517541241761887934545954),(1173,11142297321521979711530),(1174,103366642720795),(1175,37782879826509344557883406),(1176,175925618925600),(1177,1089990971020664967),(1178,136905573474361),(1179,1116978477548412987),(1180,11142315338119512449038),(1181,1094477525801844870),(1182,118209782169742),(1183,9335142493917321765065),(1184,1441220604195176496),(1185,247615514018863101733507317766),(1186,810742502202146832),(1187,136904500183244),(1188,4464575984981600755744),(1189,247615514129579596624601300998),(1190,118211527385238),(1191,7896026202252887867535),(1192,139104596893867),(1193,14429610126),(1194,125359091310746),(1195,136904768422041),(1196,1139547611231568050),(1197,13960290457),(1198,14429659278),(1199,14429667481),(1200,84672663699510),(1201,963850593868234838),(1202,1892398),(1203,972895731307700371),(1204,102816753819802),(1205,3481935),(1206,1121530463204606105),(1207,13577925153317049958448),(1208,3383643),(1209,3416379),(1210,4026925088),(1211,1134987379708313724),(1212,837755852756664378),(1213,1072111691360831840131811246127),(1214,1711489367120257131),(1215,139103523545288),(1216,139103523528858),(1217,3481903),(1218,252227420206399502),(1219,1135040157474242621),(1220,7822338331537795268742),(1221,1139547609419653304),(1222,1049465171444301974),(1223,968376734692081697),(1224,411078048925822023393198867443441444667426),(1225,8486470648443270512787),(1226,16980418780),(1227,1139531116812337362),(1228,3449175),(1229,1121530461929537689),(1230,297137347494716231541116469282),(1231,1117010367546572857),(1232,9335079442422691332250),(1233,3416445),(1234,133606032556210),(1235,10336018579),(1236,12550611091),(1237,1139547611231617208),(1238,76473745605103084304244904),(1239,16309330098),(1240,8966085996559346000006),(1241,120409073827982),(1242,824241204979908742),(1243,102814740168794),(1244,96217603424395),(1245,102816082477195),(1246,118210050629785),(1247,73148646153823890047664332),(1248,125359090770065),(1249,1139547611231699122),(1250,14020088512500852293692),(1251,14698602643),(1252,3383631),(1253,3416411),(1254,1139547611231748312),(1255,14430109849),(1256,8486484121853924925523),(1257,8929260079443331440723),(1258,138548934582331),(1259,321),(1260,4026990640),(1261,1035930179346415677),(1262,1089973374874959933),(1263,9150639005139001606187),(1264,1135035759427665981),(1265,1612355193964904486),(1266,1842027226665984034),(1267,7969804172997873025160),(1268,1089951383904444530),(1269,972895731307430035),(1270,16711983288),(1271,3481969),(1272,138554371612844),(1273,6369256027706776000641441565368346),(1274,4612167953620664713230),(1275,9335147005211651268781),(1276,1089955232597753970),(1277,136351858475181),(1278,4624936612328326437093035213947016),(1279,8486484158686758821927),(1280,1445724207648047164),(1281,1445688469694595098),(1282,34758794281953104350126106),(1283,133052584837169),(1284,1441220604195176495),(1285,1441220608355950633),(1286,7248412720),(1287,129205167079563),(1288,1117021357562339383),(1289,6973639401789924311054),(1290,828762947891413043),(1291,13651153631026661179442),(1292,2580783),(1293,381),(1294,68726725247036),(1295,626468388938756412872705859722),(1296,120960977617083),(1297,1121529912375042229),(1298,13208332681418425950255),(1299,1441218404903419936),(1300,1693419987257720888),(1301,1139544311555612853),(1302,10884029392041627942946),(1303,13651108582383788974135),(1304,8929282592500579123370),(1305,15705268371),(1306,9335174031210683146397),(1307,1445686270402904086),(1308,963849490866233359),(1309,202317119225873),(1310,139102986403957),(1311,11585073225236054728730),(1312,113643639274792352479641625),(1313,309521583517151596751792594978),(1314,517964540790104090),(1315,968389380887666823),(1316,824258249557745814),(1317,7674638260566769148044),(1318,1711436585058926652),(1319,1094495120404332698),(1320,1657393389530382384),(1321,3449191),(1322,12765664862997775466522),(1323,1360182748199043086),(1324,1026942225639637192),(1325,9150233609146070204432),(1326,118211594494102),(1327,120410617782426),(1328,1103507267595632840),(1329,125358889951436),(1330,136904500256972),(1331,136351858401432),(1332,76473487368719694414119116),(1333,125359091253393),(1334,1139547611231649980),(1335,125359158419656),(1336,13577794542879871279207),(1337,13872496542762007986201),(1338,136904768684149),(1339,136903694680169),(1340,136903694032953),(1343,73450729886136376067539078),(1344,3758489632),(1345,1035928531287302278),(1346,16980312221),(1347,1558366974286454810),(1348,9187577553474769576146),(1349,120960977576075),(1350,117570471080877648846643206),(1351,14497259731),(1352,1026938926567440529),(1353,9298280542513307254996),(1354,10335953035),(1355,9335079424828693086347),(1356,747786514375157185341655736334),(1357,12765664863547799822362),(1358,1094477526070509718),(1359,1769677),(1360,136353804820632),(1361,12618090910408099020822),(1362,1089973376687325319),(1363,125359091253451),(1364,30789479899153),(1365,1094477526070542490),(1366,1802441),(1367,139104060383445),(1368,468418345470124064),(1369,369),(1370,309517956149306867213540851746),(1371,1139547611231781084),(1372,133605160050835),(1373,13208413755560050876503),(1374,1058466323049701515),(1375,66524144730129),(1376,8412706207187052707864),(1377,1094495120471548054),(1378,783707158931955850),(1379,120409141239978),(1380,1099011913835569335),(1381,133605831188693),(1382,1094498968963555482),(1383,1932092074401251350),(1384,139104597270716),(1385,136905573990569),(1386,1094498968359362743),(1387,14765629585),(1388,3758481440),(1389,63779392602162),(1390,202317388120111),(1391,8633918497494601515146),(1392,1099011915513651410),(1393,136903627784342),(1394,335),(1395,1441220603993653277),(1396,1053958323832209555),(1397,120409141239986),(1398,1630371791766306890),(1399,8634098644228005576842),(1400,125358889861273),(1401,8634040080387332194393),(1403,1099011914909311159),(1404,14698127502),(1405,86321730297995),(1407,58829979648014),(1408,1769565),(1418,1135044011537080521),(1420,13624287371),(1421,129207314784410),(1422,139104530301141),(1425,1035946675981140168),(1428,1121529912375025817),(1429,118761685926023),(1431,8117522241875204046988),(1432,1802321),(1433,1802329),(1435,9187577553475574882504),(1436,136903963369680),(1437,118761685926041),(1438,127005942538375),(1443,13208413748961638539311),(1444,977399330868134008),(1445,129207314825421),(1446,1163287),(1447,136904500281489),(1448,1089990971021205705),(1449,8929264583050610270409),(1450,995412625906122888),(1453,1139544861848600785),(1454,9298276039463033012434),(1456,1745104),(1457,1139544861982884040),(1458,8929061901822569136274),(1459,139104597278893),(1460,486432744248049696),(1461,1228827),(1462,76473745663674071132086487),(1463,14765629643),(1465,990912328303599755),(1466,133605831123122),(1468,221199),(1469,1089998115900416135),(1470,1139544861848600780),(1471,1094477525197996179),(1472,13208332681419164295238),(1474,120956816359563),(1475,124806851911818),(1476,9150404814659709632569),(1479,119861331779735),(1480,13758603409),(1481,1053937981860438159),(1483,2028466291749516060051783729364998),(1484,1094478076094898330),(1485,145657470096019569166547312004427082432546),(1486,1711436585058926621),(1487,133603012305043),(1489,1228815),(1490,8929215044004330766538),(1494,1261591),(1495,623997044361362754164160659656),(1496,16711786649),(1497,1441220604195176480),(1499,1121529911972421813),(1501,10066550799),(1502,221207),(1503,2028466291749552949036331521163270),(1504,1666466560019808338),(1505,14429593735),(1506,76473708765686721662124212),(1507,1657393389530579024),(1508,1089990971155439762),(1509,136904500183197),(1510,114857140314784724117061689),(1512,1121523315305160857),(1513,9335169527061367455961),(1514,103366642786331),(1516,66498742345067553988214924),(1517,118211594018951),(1518,13873608934620693921833),(1519,1711436585663029340),(1520,8929206035155875692742),(1522,1441220604195110944),(1523,972895730301067417),(1526,118207567044679),(1527,69823878770938177635631308),(1528,14020088512500852416604),(1530,14698373270),(1532,76473192009122789901680778),(1533,1135043461982617789),(1534,4464575984980996653081),(1536,73146911988722182323912850),(1537,8929066404872709161106),(1540,1058449279075721355),(1542,1121521666105155729),(1543,1090000317138518221),(1544,810742502202245148),(1545,1769553),(1546,14497161415),(1547,1139547609687875765),(1548,8929070911221921120426),(1549,1090000867967975594),(1550,37783396502000237560561704),(1551,76473708765685620539818156),(1552,247605539200129040543652315146),(1553,16980336856),(1555,73148424792895005734387924),(1556,12618090910408166268950),(1557,12618090910408166268998),(1559,12282183827),(1560,9187568545176204550346),(1561,73450914547256639172042952),(1562,1139547609419415733),(1563,16443580632),(1564,139104932888784),(1565,16980336848),(1566,111829881506892948957519927),(1567,1139544861848338609),(1568,9298280542513306992820),(1570,309521584144417456451582492706),(1572,972895730300936330),(1573,2150183023526277184971203076702218),(1574,819741454247182390),(1575,118210788794518),(1576,539769061058762446553242501160),(1577,648596970684858415),(1578,1058448728716075162),(1580,175925887434799),(1581,995408229805039670),(1582,8929061902373466005673),(1583,1558304301117038618),(1584,309521583849251543470790049826),(1587,1441220608355901472),(1588,14020966716625668972576),(1589,125359158263965),(1590,1441184319908610073),(1591,102816485294234),(1592,819754099772031030),(1593,133605831155925),(1595,1094503917571219669),(1596,981904030141407378),(1597,986406528176316550),(1598,12550643854),(1599,1630361895557619754),(1600,842273196279382070),(1601,103916131229862),(1602,1139531664621707437),(1603,1121529913046163637),(1604,103366643761299),(1605,66498447057536491931697290),(1606,1103514961828012178),(1608,12617998490),(1609,1950085030084952078),(1613,98416425255046),(1614,8966135548799832473746),(1616,1035946125889290383),(1617,1035946125889290374),(1618,8486488680434569994374),(1619,788223404419432497),(1620,1094498968963571890),(1622,3367548648892260790728930442054176270729756678),(1623,73450582456316567458594962),(1624,8929066404873044705419),(1626,2029358041783033077782),(1628,14429569159),(1631,138554371711148),(1632,14429937811),(1633,103366643605651),(1634,601708682971479263127449272524),(1636,599232499111764944048062873734),(1637,2089335797133173826439968242941962),(1638,837748699420827695),(1639,111829918476942290041921591),(1640,15369437304),(1643,11437499272096421175334),(1644,2213825487468602114080),(1645,29922832695026112912244742),(1647,108203104088588605979025455),(1649,6641602578040591900730),(1650,202318260527121),(1651,120410684416142),(1652,139102919409821),(1653,100615448510550),(1654,202324166148144),(1655,16711983319),(1656,599229174639565999459250823302),(1657,963870386017198219),(1658,1040432681274458250),(1659,1139531665762648237),(1660,8929291605748087439565),(1662,9335174031210079281335),(1663,113648177664765879021682744),(1664,120409074057386),(1665,11745280135),(1666,11745304711),(1667,14698094739),(1668,103366643761291),(1669,133055739748507),(1670,9298276039463032791218),(1671,102814606057614),(1672,73450656238788712510881960),(1673,100616455241875),(1674,76473487157030168680571050),(1675,995415378779332754),(1676,1053962723422060682),(1677,1139544861848338604),(1678,1139539362880913579),(1679,130307833036971),(1680,4665330586742711273958622269661216),(1682,968389380350853254),(1683,599229175598796675348692066443),(1684,1504261105521393734),(1686,14429692051),(1687,166029410222094),(1688,112712559599764),(1689,8966153565944704819334),(1690,55919534564749182701256838),(1691,96217066496016),(1692,118209245298823),(1693,968374534997622918),(1694,950362337122140307),(1695,1067478470576758987),(1696,968374534997680271),(1697,563008781253206033),(1699,12617998475),(1700,1135026967362044060),(1701,1139547611231781052),(1702,8486321992267675230262),(1703,1139513522210095274),(1704,145657470096019569166547280476480911769634),(1706,138553096478876),(1707,788223404620783751),(1708,16711909529),(1709,125358554357905),(1710,1058466873409249419),(1711,1657391190574424112),(1712,1657391190574424111),(1713,1139540463399272636),(1714,1139547610761617589),(1715,990912328639144093),(1717,136355079987368),(1718,9150548930945954291766),(1719,74959009283906837427200087),(1720,828762946549137542),(1721,12282282131),(1723,128108541386920),(1724,14295900304),(1725,1135035757280059467),(1726,972895727415115923),(1727,1049465171511795922),(1728,9335151508263267696812),(1729,73148498570861897797746822),(1730,65288783417697960520188038),(1733,13577943169914850902064),(1734,125359023693978),(1735,125358755676364),(1736,1026942225773961431),(1738,84122774093878),(1739,10268844167),(1740,981863889644150799),(1741,9298276039463032750258),(1742,73146875099735434166681735),(1744,1094498968694874259),(1745,13208386729564038815782),(1746,166029410254886),(1747,119860794843274),(1748,74055635513298410416554126),(1749,1135033558256771143),(1750,101167351849095),(1751,12282208403),(1752,133605830647955),(1753,133602945056915),(1754,100616790794378),(1755,761937),(1756,1135043460975263849),(1757,12349530259),(1758,10537255051),(1759,11745337483),(1760,11745280145),(1761,1612355193965043750),(1762,12282183833),(1763,1099011915244781735),(1764,936828446616674440),(1765,114358941212808),(1766,828762948495360138),(1767,1117025763930816617),(1768,9335151500564874297500),(1769,11142815284410213326886),(1771,14698274955),(1773,247606446115881703097323814922),(1774,13355960682153648021546),(1775,1026942225639727261),(1777,76171477310752275358351477),(1778,465521978879489530049099808910),(1779,124806650757288),(1780,8412557571359201657000),(1781,1026919682631073959),(1782,133050571571281),(1783,15705358383),(1784,9150404784419448447030),(1786,1693419988130259000),(1787,1094495120471548039),(1788,68915671624569631903293594),(1789,6899906541816393212043),(1790,1090000867967713355),(1791,1094478076094898346),(1792,1094477526137757831),(1793,68915671629080378624761991),(1794,102816283967549),(1795,136903225057464),(1796,37782879876049490214625297),(1800,1612345298024849446),(1801,511805451490984385436834557390216818393122),(1802,11437499272096421175318),(1803,1121521114201645228),(1805,8965959893569615552647),(1806,2213861516815712436238),(1807,810742502202212376),(1808,1053941280395296874),(1809,8486470663287348846742),(1810,9298212957725321977899),(1812,1035926881885814886),(1813,14698029195),(1814,9150620988537844391975),(1815,8966144560948835467414),(1816,1094495120404390089),(1817,12282110087),(1818,10335936647),(1819,175925887361056),(1820,11437247068317056942099),(1823,14698381499),(1824,16711614617),(1825,16711983320),(1828,96723363782084074471358512),(1831,9150688561780017922200),(1832,124806113878154),(1834,96217603448967),(1835,4125806661722910743014263376384913609589063714),(1837,12617998493),(1839,297140974715023048830978760738),(1840,6863017558368784269427),(1841,123314898185690955624579138),(1843,102816082534545),(1844,14429905038),(1845,118209782104209),(1846,10537345171),(1847,11745312913),(1848,1914089222441812010),(1849,10537279627),(1851,1094495120403906699),(1853,136905573728409),(1856,1026939476323311761),(1857,125358822367377),(1858,125354862911633),(1859,24696913937),(1861,8966135553199758000274),(1864,981886983818363026),(1865,202325776760880),(1866,125358822817937),(1867,76473745672681270453411985),(1868,549957784193497929607120731413282958934050),(1869,14698340499),(1870,53198934853679317580349574),(1871,11142099159290017587238),(1872,950361788171845811),(1873,1139544311153205436),(1874,1116971880478531599),(1875,14429913271),(1876,73148092724462484783751307),(1877,3837386685927330807822),(1878,127005942538378),(1879,1117010369292337304),(1880,1117010368755073168),(1881,8929287092249566265450),(1884,104580717436712823582015514),(1885,13577366654731286274096),(1886,1504258906229186574),(1887,100954456558789183211757615),(1888,1094495670428688586),(1889,1558330690402746459),(1890,8486484144393913065499),(1891,842273747645841542),(1892,8486466127797655748697),(1894,118209849516210),(1895,5387097863744825597977),(1896,102816619405465),(1897,8929174493463661822102),(1898,16980074653),(1902,102814740168732),(1905,6899884008973238616198),(1906,1094498968963309715),(1907,1116995522328051832),(1908,203417369329699),(1909,747786511497275891038583717902),(1911,14429905050),(1912,626468388938715869480406302854),(1914,1139544861915775181),(1915,1116993322700849286),(1917,9298280542511763652752),(1918,76473487341698646607061201),(1926,85771570913305),(1932,136904567079064),(1933,1657453315397337192),(1935,1657424728094998582),(1937,114857251076362892229705814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c2d385071175 0x217c14685ef116a 0x7441c88af011a 0x1d2c32f857d10ea) (w 0xba437c86a9048a 0x741e942e98be6 0x141c14689648a0f 0xba643a82e91172)) (q (w 0x17fa283c36f12e9 0x20ec0c845a79236 0x32d236bcd0f1b2e 0x1b5c0c987fb01d6) (w 0x20c1468a39003a 0x217c43a81d3011a 0x21d414687a28daf 0x142a36bc6d710be))) (q (q (w 0x1be645b88b9133e 0x1be45e5865d1031 0x22c400e855509a2 0x1be62c6872510be) (w 0x174c45a82191bf9 0x180c3af827308aa 0x163437d828f0112 0x1d2e2ff896b13de)) (q (w 0x356c3df82511581 0x1be422d874b0fb6 0x22c443a801d011a 0x22cc174858d0e4a) (w 0x2602128c85f0dae 0xdbc3de42e982be 0x116c6c546d7803a 0x381c61c46f98aa6)))) (q (q (q (w 0xbb437c88b912fe 0x17fc4f786d7051a 0x21d400e82511176 0xb0a128c85f1162) (w 0xc5456c46d781b2 0x7442f82510df3 0x2704152897e84a3 0x1dde04487a28e97)) (q (w 0xbf416580bd055d 0x1c9438683ad05f2 0x2a042c682930522 0x20e445783150eff) (w 0x2341a48875003a 0x20e4457877e8f0b 0x23ea3bfc349003a 0x22ec2cc86c90cde))) (q (q (w 0x19e44d5867b0c5a 0x1fec2f888b509fa 0x1e143bf899f063a 0x2341288875116e) (w 0x1dfe2f882508cdf 0x18b434583a312dd 0x1dfc45a85d50cf2 0x1ed43c4899f062a)) (q (w 0x267c27e88bb046e 0x1e1643a831d0ff6 0x3a5a41dca771d0d 0x114c33c86510082) (w 0x114e41d87da8083 0x1e2418a88b10082 0x1fec11b878509fa 0x1e164cf8875063a))))) (q (q (q (q (w 0x13f43c2867d08a5 0xc743fd82370f12 0x114e43a8315133e 0x104463f860f0989) (w 0x4e410c815f115a 0xbe414f836706ca 0x1654358877d1396 0xdbc45a83050bfe)) (q (w 0x7438e83ad0be2 0x21d4128866f08a6 0x2702229c237011a 0x104791866f8a42) (w 0x10633e88b109fa 0xc7414a87fb0fb6 0xeb41d78315133e 0x16cc43a801d06de))) (q (q (w 0x346a3c2c7b50e3a 0xb52329c1c10ca6 0x743fd831d15ce 0x236128808d10ea) (w 0x19f479188b10cdd 0x1ed438e85b3011a 0xa54397408d9176 0x22ec04687db05ab)) (q (w 0x1fec27e883a811b 0xec418a899f063a 0x1c7443a801d052a 0x1043fd466f8f12) (w 0x21d418a899f063a 0x19f6458874a8083 0x4540108d1d00e5 0x37040c88281019e)))) (q (q (q (w 0x72412888b1012e 0x2a0433e828308a6 0x23433787db0082 0x1ed42d9801d0f0a) (w 0x1dfc45a4041846e 0xc8c2a540418082 0x23620886c480e7 0x128c28980d70919)) (q (w 0x21fc23887c884a3 0x29bc2a8445390ee 0x19f64878bd28cdf 0x1b164418a2910f9) (w 0x1cc2397cae50ee1 0x25d23bfc45f08ba 0xdd44ba4785852a 0x179a41dc19b0f93))) (q (q (w 0x21d61ea832f865e 0x11f2458cc7f10ed 0xddc50e48b3852a 0x1c3e317870e9303) (w 0x267e47585251045 0x225a39fc73f0b7d 0x8f46004a1d863e 0x12dc4f14a29941e)) (q (w 0x28e6154861c896f 0x7740fb81f90241 0xee42dc88a48243 0x11a426241dd876a) (w 0x1a2c24f864083f3 0x8dc3da83771302 0x249649286028c83 0x240b08ae91a31)))))) (q (q (q (q (q (w 0x29de14a8cec82c3 0x7b253dc5410aa5 0x7b601482050602 0x4bc099840714b1) (w 0x13d427d886694b3 0x2b0611e8d0894fb 0x1962385c59b0e15 0x31042d783c3080a)) (q (w 0xc0c2f982b10576 0x16be649858c880b 0x2a8a32cc28d14a1 0xe4467b4aa387aa) (w 0x1c4bf879115d3 0x16ae15385ab0b52 0x28c2574c53d15d1 0x2acc3024a318866))) (q (q (w 0x2bd60868ec69567 0x1be462806f1185 0x30a43a4c7491d0d 0x2bf647088c10fc6) (w 0x3a1c2c0855b0fc9 0xf543a689ef1236 0x1d2448b474d921a 0x2bf43a688c50fce)) (q (w 0x1854238806e8e93 0x18563a7890c80df 0x28c15386df0be9 0x2a5c20240a382b6) (w 0xc1c11c8281041e 0x83e18189ed15ea 0x444051866d186d 0xaec181830715ea)))) (q (q (q (w 0x19e42688748880b 0x4440518599080a 0x2bd40ad8a95060e 0x101615d80eb0606) (w 0x1d2603a87bd10d5 0x3c343c48a3b0f95 0x20423a6c7bd046e 0x21a4430886f1c12)) (q (w 0x1d3647b874d0fa6 0x1d323e9c8f712e9 0x8cc6fc836906de 0xfa42f98a970f66) (w 0x2a542b08003080a 0x27b4051859902b6 0xc1c57a811101fe 0xfa615d82b10606))) (q (q (w 0x20c044820f10bd 0x11843c489c908aa 0x22b43ed84111d0e 0x28c2cc83e9116a) (w 0xc1c18182bb152a 0x28e57a815b0222 0x166422d8c391881 0x306c2e986010c06)) (q (w 0x1e244f6819100c6 0x8f40ad828d046e 0xaec05185f10276 0x28e57a83030562) (w 0x56c0518d270321 0x2bd415c82bb0222 0x83e11982688147 0x1f32119c4f31315))))) (q (q (q (q (w 0x242418243e9870a 0x1d3615a8a48880b 0x115a408ce431d29 0xfcc4ce486988c2) (w 0x8144b4844890df 0x192c0be8a22922f 0x255a0bec333056a 0x28c18842b58672)) (q (w 0xc40178a9c8623 0x192e0148e1a8063 0x255e3d882591985 0x96448b8de71349) (w 0xb8410282bb1556 0x255c7288ad4922f 0x1ec600487b101a6 0xc3418989171731))) (q (q (w 0x164453f49178576 0xc4c48b8db101be 0x1ec615d80050f62 0x17ac4abc1c11a29) (w 0x15a41b645eb9a3e 0x14745b9806916fa 0x15a60b1852f0a36 0x652188c3110615)) (q (w 0x25a60af809b021a 0x40c0f183350611 0x78c19b83109317 0x12ac77e8c26933b) (w 0x652255c5511876 0x13845a449a59986 0x28ee32386209447 0x2a2a326c3c70c99)))) (q (q (q (w 0x146524a498a5a 0x2bd61e48ef49517 0x26c2220c44119f1 0x2442149b18006) (w 0x287e0048a1e9087 0x8fa57ec6ff1ac5 0xf0c432423f8832 0x2a0e0028a8290cb)) (q (w 0x3a2436c1a310d9 0x13f453e40e98806 0x17a62f585e894fb 0x11d22f5c15b19e1) (w 0x245144475876e 0x2c0e7218bae9453 0x26b2432c3cb10c9 0x58c75449ad8666))) (q (q (w 0x42e085899282c7 0x213a2a6c54d1df9 0x784140484f8cbe 0x13f461141e18136) (w 0xe441c68de69327 0x19f469f851c960b 0x57c4aa467d8a5e 0x151e2a38926960f)) (q (w 0x1bcc2a989cb150d 0x1bce384893908b6 0x23020bfc05902fd 0x249e45687dd1d7a) (w 0x11c429089cb0d6d 0x72418846b78b2a 0x2c265728ebc950f 0x274a585cae50a8d))))))) (q (q (q (q (q (q (w 0x1be56d879900de 0x274e3fb832d112d 0x1eca586cd7b1191 0x270c5368ab704ca) (w 0x287650e88708f67 0x2c3e5368265156d 0x2262588c31f1765 0x27564ea8815070a)) (q (w 0xf72589c3d311e1 0x3c44014b1787aa 0x2c7e58b84bd10fa 0x18aa0a6c4a90299) (w 0x146c64d80cf035e 0x120c595841d0992 0x357c4414b219d82 0x91c4364b2590fa))) (q (q (w 0x21b61aa835300a6 0x37fa593c3151d99 0x29fa595c4b30482 0x12c409b4a7f9c02) (w 0x2cd6075850c965b 0x2e446c78a631d01 0x2a145568a60967f 0xce473d4a618a82)) (q (w 0x2d0e2cd8eaa9683 0x2d163ea86e50fc5 0x1b925a4cd6d0d89 0x1a7a372c089051e) (w 0x289c47440c7818e 0x9746424a2790fe 0x14e40e1870096af 0x1552380cb570a7a)))) (q (q (q (w 0x1c060dd87011aee 0x4e409f83691125 0x2d7e5f088b696b3 0x2dc620584111d65) (w 0x4fc5b884850869 0x14bc462852104ae 0x352c5ab8541104a 0x2a025b8c25d04c2)) (q (w 0xad44038b778332 0x2e0e33d83151102 0x7045c182ef1831 0x95c1418b71112a) (w 0x9741308d4b104a 0x2dc65ab87010a82 0x21f43ea80891d79 0x19ec18a89d89707))) (q (q (w 0x2e2e1ba87010506 0x204c23882a915b5 0x14bc2a08b8b1036 0x1c0433a862d16ae) (w 0x1d9c7868a809717 0x15040e182830fda 0x19ec18a82b516ae 0x1ff25c6c7011716)) (q (w 0x2e3435b8b7796ee 0x2e2c15a867b062a 0x14bc5b887010506 0xa0c5bb46b796ae) (w 0xc5415a8b570a5e 0x2d625bbc7010cf6 0x12ec20584111836 0x121e2ca89cb090e))))) (q (q (q (q (w 0x95c5bb84711a96 0x9741308b570a42 0xd9423887589397 0x272c40a881b06d2) (w 0x14bc2a0852104ae 0x2d5c38086750c5a 0x255c40a475984ba 0x11c42908486902b)) (q (w 0x15041308d4b102a 0x1d6412e825716ae 0x121c4ab888a890f 0x95c5b886b70eb2) (w 0x14bc12e82611a96 0x306c75c448796ae 0x1c744b884350816 0x4e418a801d0762))) (q (q (w 0x445683690cf6 0x148412b8283090e 0x974380852f1a96 0x25fa12bcb5704c2) (w 0x352c12b8be1182a 0x14e412e82610386 0x2f1412bcb570a5e 0x98412e8b570a72)) (q (w 0x2d5c297806b0382 0x121e48f85fe84bb 0x4c235bc41108a9 0x25fa171c13505c6) (w 0x25fa380c541103e 0x191c56947598b52 0x247e111878e902b 0x1ff24b8c55d0d99)))) (q (q (q (w 0x2aec38d49cb863a 0x2d5e40a83de95a7 0x20825acce870fcd 0x180a5b8c8270e06) (w 0x70c37142118422 0xa3430146e395d2 0x70c3b38d7896ef 0x1b8c3a0854f0caa)) (q (w 0x1082371c1c116ce 0x2ba42f282351582 0x1086371852f0722 0x16c5328257041d) (w 0x83e1c88ae90386 0x95c13c86710621 0x83c6e0807d04d2 0x8bc1b283690146))) (q (q (w 0x70432b86990bea 0x1b8c2a0839115d2 0x118458542798842 0x37346f280831a6e) (w 0xa021fcc1c307f2 0x17d41fc83070312 0x6261b483651912 0x230c4568abb1181)) (q (w 0x2a5c0c443f9918e 0x96c29c8c890922 0x14bc210827904c2 0x70c57483910dc6) (w 0x298c5a941898376 0x29145ea8ada84f3 0x18b4290839108e2 0x2b6442f45f58dc6)))))) (q (q (q (q (q (w 0x19ec18a85f5003a 0x70432a8a650b52 0x6242f9853915d2 0x17d637181c312fe) (w 0x22d43a0c48518bd 0x25441b48139148a 0x108429083910bea 0x24b462f45f58dc6)) (q (w 0x2a043ae89831322 0xa342f3837d0bfe 0x209443588e70e92 0x17d403a88d3109a) (w 0x14841c882ef048a 0x6242f9857d0a82 0x195a1bec6e30842 0x96c0f583e30b56))) (q (q (w 0xda43c08a1f1de2 0x10841c881bb0382 0x70c4bf81890be6 0x29943b345f58dc6) (w 0x96c13986571b32 0x2ba40e181c10432 0xf8c2d547498722 0x83c33d81ad0602)) (q (w 0x70432b8a650b52 0x624210839115d2 0x17d437181c312fe 0x116c3a58a4a841f) (w 0x99c12f86030fba 0x322410785d304c2 0x27bc4c1874906ca 0xdf4430828d0bfe)))) (q (q (q (w 0x14bc1c881c30376 0x6ee37181890be6 0x6240dd827912fd 0x1b8c2978ae90386) (w 0x299c08181928313 0x6ac6a58e010c96 0x37fc25987b104b6 0x1552081c3910312)) (q (w 0x1fa20c4cd6b0b62 0x6640cd88090e96 0xb343c341bb91b2 0xeb41d7824b0172) (w 0x1b4c392817502e6 0x5ce527806a8173 0x5d609f83750f1d 0x1fb2107c0051a65))) (q (q (w 0x3a7c353424b865a 0x98618b831b050e 0x9e6110808b0b79 0x308a143c0f31c71) (w 0xb841ef42cd95e2 0x29b44d588151c86 0xdf62a18ea28603 0x1e4c38e82f11281)) (q (w 0xddc1118237088a 0x29b467e839885e3 0x22421efca2b161e 0x21fa1f1c8930ab6) (w 0x88c49544219a9a 0x16ae63585528a87 0xc022d8c2a514dd 0x5346ad4301961e))))) (q (q (q (q (w 0x66c40187e3054a 0x251a2fac8cd0332 0x105c33a4657919a 0x195c2fa84010cba) (w 0x14bc47283850a42 0x14b453285311042 0x2be220bc8cd14de 0x1ee22fac14b1c6a)) (q (w 0x12840984657865a 0x234c30888ae8da7 0x18462b9856d117a 0x239a037c06f0b29) (w 0x238447688ef1d76 0x1f8c3cb87e48dc7 0x1e0647b8a808e93 0x36723c3c74f0979))) (q (q (w 0xa5441d485f800a 0x1b4e25386d290c3 0x3a2c06b80d3122d 0x1552456c2bb15aa) (w 0x2bc2457ce431522 0x110e2aa89c10886 0x10d2337c2a50cdd 0x126c34448b58eba)) (q (w 0x1e0c398863b0a96 0x8dc3da871d0756 0x8dc3c486010b46 0xeac2fc868a8937) (w 0xcac331884a8c77 0x43439d4663864e 0xb2c74c4689820e 0x199c6fa85a518c2)))) (q (q (q (w 0x1cb433185df0c5e 0x1e243da879b0bba 0x8dc182872b0e1e 0x23ec40b880d103a) (w 0x13945f748bd8c5e 0x11b440d88191696 0x1574366846908de 0x318435784930ed6)) (q (w 0x1cac38782d10bbe 0x205c406881d103e 0x92c31788fb1046 0x1c0c33486650402) (w 0x18bc5b884050c5e 0xe8c3024405904e 0xfc62d183f10cce 0x1a9c36d8ce50ab9))) (q (q (w 0x19bc22d87cd17ba 0x207440f85551a92 0x2b6c36682cb101a 0x124c26e84950fda) (w 0x1e942ef83f1117a 0x8dc395870f0f12 0x19fc47d840509a2 0x1f321f8c8270c5e)) (q (w 0x207c4e0855314ee 0x8dc3c485210d0e 0x206c2918c60880b 0x142c3328c0f064e) (w 0x15442688af109d6 0x10142c4868b1046 0x181c40b880d103e 0x8dc3da87a50a42)))))))) (q (q (q (q (q (q (q (w 0x1016413862f07e2 0x10141258b330a15 0xfc61f88521104e 0x10161258a410fd9) (w 0x1cf40e784b71229 0x1634386859b0642 0x51c0a28760839f 0x118404486b68643)) (q (w 0x11be22d8b3888db 0x2c8a25bc4e90aa9 0x18d44b844dd8e2e 0x104435589430ed2) (w 0x1e8432044138826 0x1a844f2860b09cb 0x1df42ea83790b76 0x16242c686b50bfe))) (q (q (w 0x2794272455d86ee 0x182c3cf860089cb 0xde42dd86a10aba 0x1ad42ff877d13de) (w 0xddc2c4849f0b1a 0xde62ea89810852 0x10a41bc83f31735 0x25043af86010636)) (q (w 0x163439285ff13de 0x26041bb8589093e 0x16dc22843798baa 0x4c25f43f38e86) (w 0x30c23c86ab08ae 0xfcc30b8aed0a0a 0x214439883ef07ea 0x1d3c3a188d71152)))) (q (q (q (w 0x1e642ff877d0bce 0xddc2c4849f0b2a 0x225c11385d51302 0x156c04343ef8e8e) (w 0x17f41f783bd084e 0x27944c085ff0efa 0x6cc44b85d509ca 0x235c14988510522)) (q (w 0x21c3bf86c8810f 0x279427282a9147e 0x22a442883790aba 0x127c2c686b511ae) (w 0x17544c083770b12 0x1c42043c89711d2 0xc5c15082fb177a 0xddc2c6870d010e))) (q (q (w 0x39bc3f44087912e 0x20221dec9df0272 0x25d40c7819d01f2 0xfbe04d80990ec2) (w 0x277c1de82950322 0xd3e44b834f0272 0x29840c3807b1b01 0x15042a98b911ab6)) (q (w 0x116c14a875e80f7 0x23542238bcb0fce 0xef618e8ad8830f 0x92444a8a8704e1) (w 0xa144ba886b06e6 0x9c62ff898310d6 0x482142c34510d5 0x1b7408e88b70d2a))))) (q (q (q (q (w 0x29413a80eb0222 0x260c38c86a7006a 0x9c436186cb0e86 0x23b42f385ff0b1a) (w 0xca419683251102 0x19cc1428315063a 0x21ac14588d3109a 0x37b440387e7033a)) (q (w 0x1d456c886a806b 0x56c4ee87bc823b 0x111c4f487370322 0x22044768dbb1c66) (w 0x47418a831d065a 0x1d443588d5006a 0x3ab46e74035900e 0x3714218805f16b2))) (q (q (w 0x48601a88d50e96 0xe1444a8ed11049 0x25d409088ef17ca 0x23b418f8881140e) (w 0x1c742ff89ef006a 0x1d408e8315046e 0x47418a8e408243 0x17c401ac0350242)) (q (w 0x48621585e0823b 0x1e24141809116b1 0xdbc6e7823712ea 0xdb41b480a3060e) (w 0xd411c85f31962 0x1ada048c07502b6 0x239c2f387431bda 0x210c46280cf1cde)))) (q (q (q (w 0x20c0488737023a 0x33c0c84271806a 0x246048873704e2 0x17cc062862711c1) (w 0x7d4165824f055e 0x2a0417e82fb03fe 0xd4469884d063a 0x1c342f3874f01d6)) (q (w 0x201c44088b70b1a 0xd44fc8033021e 0x8401780030692 0xc32010c09100ea) (w 0x235403d402f8672 0x8bc08189568123 0x27740108dc0818b 0x2a0414a87e70122))) (q (q (w 0x861b78035023a 0x7fa048c3151501 0x27943c1858905a6 0x30d42d6863e84e3) (w 0x17cc01a42858cf6 0x25fc6358986855f 0x13f42a882cb91aa 0x25d4540831d100e)) (q (w 0xb4e03a83d311da 0x176c18f831b0dcd 0x1a3434781ff0926 0x148416583cd18d2) (w 0x234c4268551153e 0x1c74473807511aa 0x1f9a1f9c2370f6a 0x2f1c14a8dcf181a)))))) (q (q (q (q (q (w 0x116c15788d50ebe 0x1e2447383f307eb 0x10bc48a43f3846e 0x13cc27a88ed1b9e) (w 0xb4a213c4d1055e 0x109c6ad87e7052a 0xfcc477897f0aa2 0x201a169c2ef11aa)) (q (w 0xf4c18e88ed09fa 0x2e721f9c0751502 0x23bc41282370f6a 0x2354290897f18d6) (w 0xb4e169855311ce 0x2ecc4128e671129 0x7fc01088ef15ce 0xd41528807063a))) (q (q (w 0x8dc38e82d300ea 0xe140c38824884f 0x10ae2a08aac830f 0x10ac4ee80c50509) (w 0xc54476818711de 0x25d454083d307e6 0xd421387e7052a 0x61e16988e700ea)) (q (w 0x2384462877116bd 0x4740c342d3855e 0x23b432b8806823b 0x238446a8a6515e2) (w 0xd520c3c4d1055e 0x277409f81750172 0x1ad403a88d3112a 0x2e6412811d0b1a)))) (q (q (q (w 0xdbc2e98e0715f9 0x2a044ba8603062a 0x8dc3c4845b00ea 0x356c279856687e7) (w 0x23541f982950fce 0x840ff43f3855e 0x1d2c403832d0043 0xfcc4768dcf16b2)) (q (w 0x8dc3c4807511aa 0x136c01b43f3855e 0x1d40104427865a 0x2d643a588068043) (w 0x238446a859b065a 0x102c6184457855e 0xf543b88451118a 0x238446a84e9116e))) (q (q (w 0xd42f888e7055e 0x14bc1fd82d288f3 0x11e42a7867b12fe 0x23b411985f111ce) (w 0x2354010831508ae 0x8dc3c483f3006a 0x23b2169c5e70e86 0x8418a8457050a)) (q (w 0x14bc46280b90206 0x153c290897f0a82 0x8dc3c483f311aa 0x29aa010c11d1102) (w 0x37b40c383c70a7a 0x8601082d311aa 0x293405cc5f111cd 0x8dc1e087b50596))))) (q (q (q (q (w 0xd42a98521030e 0x2e208ec02111de 0xd411b878907ea 0x2e608e802111de) (w 0x239c37185d512dd 0xd454083150be2 0x2e401088ef00ea 0x47615782370f12)) (q (w 0x2e720c3c0b90aa9 0x167441287310a52 0x356c36484930f86 0x239c138818708b6) (w 0xa5414985f10fce 0x2e411b87b5023a 0xabc470802111de 0x234c46a803500ea))) (q (q (w 0x1472010c84d114e 0x5fc0c840358a5e 0x14744be836880eb 0x2bb42dd840b0432) (w 0x17e43c940b98baa 0x4762ff891b1b46 0x5a60b581691389 0x74c1ad878d14e1)) (q (w 0x5fe404859b0fea 0x19ac3d689190aa5 0xc5475341878b36 0x4ec0bf818704e3) (w 0x200453184d10be2 0x30cc03584e91012 0x5fe401880109ce 0x219c405862f0e05)))) (q (q (q (w 0x5fc40488010042 0x200c27084e709a2 0x398a0bfc5ef09d2 0x152c332852303b6) (w 0x23410e8c1d11f6 0x175414487a50f8a 0x17fc3be82370f12 0xe4c1ce83ae830f)) (q (w 0x1d1434e872506de 0x22449284550ba6 0x1f2a0edc28d08c2 0x200420881db14d6) (w 0x1024717867c83b7 0x76c3fe856902be 0x1fcc40284e112fe 0x139c400817f0be6))) (q (q (w 0x2a9c76041db89d2 0x139c4008a6f09c2 0xc5459e842e850b 0x1fc414280210a16) (w 0x1344537816116e6 0x20244008a6309ce 0x3542142c17f09d2 0xc9c195852308be)) (q (w 0x142c387875f011a 0x2a72046c5d5051a 0x2fec5648dc70986 0xaec3d887f10966) (w 0x1fd404680210eaa 0x202c14287fd030e 0x1fbc2f987f303b6 0x138426887ff0ff2))))))) (q (q (q (q (q (q (w 0x298c21284e91012 0x15f40bf88051002 0x84241834c811b 0x20242c4862d0c5e) (w 0x200453787f709d2 0x2342c686b509ce 0x1fdc1bb817f100a 0x120c4d04187811a)) (q (w 0x76e27384e90cfa 0x1f2a142c91f12c9 0x1fb42e98b3f04be 0xa141b783750d3a) (w 0x1fdc40282370f12 0x139c537817f011a 0x61c40581db0272 0xa3c38441879002))) (q (q (w 0x17cc3f9808908c2 0x2343fb817f100a 0x2b5c3e581870ffa 0x139c400897f14c6) (w 0x1f2c6a1896483b7 0x175431187ed167e 0x1ff420881db1016 0x200404687f7030e)) (q (w 0x1622046c17f100a 0x1ac56b41878c5e 0x118431687cb01ba 0x298c26886c90e06) (w 0x5fc16e88051002 0x200c27488090b36 0x2e446e841db811a 0x3a1c57b8a2b0f96)))) (q (q (q (w 0x1c0c3c4842f0c5a 0x202c4bf8237122a 0x298c27384d103b6 0x166c0bf82dd1002) (w 0x23440184e91012 0x25fc2a6855282ff 0x1344381862f1016 0x13a4404880109ce)) (q (w 0x234401817f0042 0x5fe5728d28811b 0x3704737815b0811 0x36e04c80da83b7) (w 0x11842f387430d05 0x1f2c06d8409011a 0x11840bf428583b6 0x17c41e78805055f))) (q (q (w 0xa140af87fd099a 0x76c3e580db0812 0xa343bb40db811a 0x23447f88030fea) (w 0xa1637c8ea683b7 0x263c06d87f303b6 0x76e0ab87f10292 0x27c0ed8ac50329)) (q (w 0x1fc2165c0db0812 0x76c0ca82cb083e 0x1fc20edc409011a 0x76c3e58bc31982) (w 0x1fd43d1880283b7 0xb4e2f788048597 0x9cc22a825f0b6a 0x8dc37d87430f12))))) (q (q (q (q (w 0x1184165858d0bce 0x6440c780830222 0x1f2c06d87f3051a 0x36e0ed815b152a) (w 0x76e18087591399 0x1ac165ce3114dd 0x2340358550869b 0x1fb41ba880f0042)) (q (w 0x64409c815d028e 0x39a406d87f70fea 0x3bac14d8d5c86b7 0x17fc41d89830fda) (w 0x200c3e58801149e 0x1c24169429b8f46 0x1e8c401829b0ffa 0x23dc2308eef0fea))) (q (q (w 0x26402f87cb0fe6 0xd6c0418063011e 0x63a06dc0db0fee 0xb4e06d829b8812) (w 0x64a1adcd7d0fe1 0xd6a1c9c0db0812 0x10241698393083e 0x1f2a06dc08d01b6)) (q (w 0x2f345d942d3852a 0x156c3e2435b86ee 0xe76147891c8727 0x10ec77d893f08cd) (w 0xfd654f846687e7 0xfee0a381450355 0x1e4a21dc1450fe1 0x369222bc78f074e)))) (q (q (q (w 0x33cc57d44798432 0x14162e280208987 0x3a22a6cca90041 0x136c463455d81fa) (w 0x12fc26084710ffa 0x9601280448acf 0x82022c52f0a35 0x108445845699a1a)) (q (w 0x18ac01045ad90fe 0x171635280208b77 0x11a42ac860f0b75 0x17864ac80208bb7) (w 0x13442748c290081 0x89c20a85be8bfb 0x10566cd8020844f 0x231a2dfc4610dc9))) (q (q (w 0x1b32305c8e915fe 0x1df42dc88470d02 0x5fa307c4110bfe 0x1bb41ec87271702) (w 0x104439f822910a6 0x3b9a114c30514a6 0x118430543d98136 0x182a311caeb0c17)) (q (w 0x36631180d91a32 0x3641b7829507dd 0x1d842f883d90106 0x25c3f480990136) (w 0xf665bf802081b3 0x19ba107c20f0041 0xea448a43ef89fa 0x1e242d1845f0c0a)))))) (q (q (q (q (q (w 0x2ad4330460b846e 0x27941d583270656 0x20c2a346238e62 0xaa418b886c8c4f) (w 0x2242c541fb83f6 0x120e24180208c57 0x8215bc2b70041 0x189401046218c42)) (q (w 0x18a631480208c4b 0x19522b1c5630041 0x24ec010463f8c0e 0x158630385608c83) (w 0x8230dc61b0041 0x1864010461f8c3e 0xb0e30382c28c33 0x82248c6070921))) (q (q (w 0x181c24746478c8e 0x12262448020891f 0x8215dc2bb0041 0xafc01046498c92) (w 0xaf615e8020857f 0x8232ac6071525 0x2d74010466f959a 0x19f655b80208ce7)) (q (w 0x82340ca9d0041 0x19340104683963a 0x1a1e5cf80208c9b 0x8234acacb0041) (w 0x23cc01046a596ea 0x1b0e30389be8d6f 0x82365c60716f5 0x181c5d246dd96da)))) (q (q (q (w 0x1b963038b148dc7 0x82373c60716a1 0x181c60746ed8f56 0x1c263038bd28df3) (w 0x82387cc730041 0x32bc010471798ee 0x1cde3038cc88e4f 0x8239ec60716c9)) (q (w 0x10e4010474599fa 0x1d1e64380208873 0x342a3aac6071961 0x270c01047598c0e) (w 0x1dc66fb80208ed3 0x378a06ec0dd0041 0x2bdc01047838c0e 0x1e666ff80208f1b))) (q (q (w 0x8209ec13d0041 0x181c6d4479f9a96 0x193e32780208f57 0x823d6c607183d) (w 0x327401047c3976e 0x1f9e71880208f8b 0x306a3f9ce2f0041 0x181c22648078c0e)) (q (w 0x20665368020889b 0x82412c9ab0041 0x3a2c010484d9456 0x826303820890a7) (w 0x213a433c6071831 0x181c0f7484f8c0e 0x21ae570802083df 0x82436cc330041))))) (q (q (q (q (w 0x181c62e48819cee 0x58e3038162912b 0x82432c8650041 0x3b9401048a79b42) (w 0x110630384409163 0x3b4a45bc6071265 0x181c6c148bd8c0e 0x17ae30385ea918b)) (q (w 0x82469c9b10041 0x1ac01048d59b62 0x2386760802080d7 0x82259c4b30041) (w 0x27dc01048e7946a 0x23be662802091db 0x82479cab90041 0x181c58146f78dee))) (q (q (w 0x108e211802091f7 0x2a9238fc71f0041 0x181c15349198c0e 0x247e5558020854f) (w 0x29a220dc6070835 0x344401049258c0e 0x122e303848a925b 0x82281c5030041)) (q (w 0x273401049339476 0x24fe3038c8c9277 0x28a24a8cb990041 0x181c2f449578c0e) (w 0x245e48b80208bd3 0x300a4acc6071461 0x181c5e4496f8c0e 0x12ae30384aa92e3)))) (q (q (q (w 0x824bec60714f9 0x192c01047b18f62 0x261e4d780208c97 0x820bec17d0041) (w 0x181c28f40318062 0x26865ab80208a3f 0x824d5cb210041 0x1ecc010417382e6)) (q (w 0x26be59580208f67 0x8240ac8150041 0xdf401049b194fe 0x1be303806e86fb) (w 0x217a308c6070c21 0xc04010485f8c0e 0x26fe56180208603 0x1b5a162c6070589))) (q (q (w 0xf7c01046d78c0e 0x22b6456802087bf 0x3124e1cdb30041 0xb2c01040c58c0e) (w 0x76e0ed80208597 0xfca1a6c34d0041 0x2ca401043f38c0e 0x863a680208c0f)) (q (w 0x27023a6c8f714ad 0xa5454045b18b62 0x273604d8cb891ef 0x1d024cfc411133d) (w 0x121426247418a4a 0x104409c85bb08d2 0x6bc2f88763136e 0x55c0ad89cd035a))))))))) (q (q (q (q (q (q (q (q (w 0xc740cc81fe93bb 0x231408884091902 0xdbc4ee815f1dba 0x17cc4e6815702b6) (w 0x55c1a181ad06ca 0x3b8a4eec15b139a 0x277e4e689dd035a 0x34924f4c31d03fd)) (q (w 0x4240ca827d1a7a 0x1b7c4e689dd13be 0x1d6c1ab49cd93ba 0xd5e09f852506f6) (w 0x2e14c82970015 0x6a214cc1471371 0x14321bdcd391372 0x156c738475b8552))) (q (q (w 0xe7c44849b98bfe 0x21bc30049dd9126 0x6f44d6486f8c06 0x224466f8870935b) (w 0x1e7432249df9126 0x27e615480b693ef 0x142a503c62d0a95 0x287e4418885085e)) (q (w 0x1caa514c87b121d 0x220c5148885070a 0x28a6409852109d2 0x134428584eb085d) (w 0x2b5c3ea4a2b9106 0x2bfc43f4a31832e 0x21dc22d883112ae 0x2c1c2a98cc10106)))) (q (q (q (w 0x28d643d8c810322 0x2c1c08788b70325 0x28a6514887b146a 0x7fa51ac3750f79) (w 0x13ac06d842f1462 0x204c1ba84e90a7a 0x28a64428a2910e2 0x28aa518c87b14c5)) (q (w 0x28a65188a2909d2 0xf1c20c85350dc5 0x28ae3a587d48a6b 0x21ec0cc819b0fea) (w 0x1c242e9825e9463 0x13ec3a5897f0faa 0x8dc3c4887b09fa 0x1c7414a85109477))) (q (q (w 0x1de443f4511846e 0x178c10c805110de 0x1a7443386ab0ba6 0xe0403681b30142) (w 0x25d4192811b06de 0x31c40f982951502 0x299429e8ae9182e 0x20bc43c85110cbe)) (q (w 0x1e2435f887b10e6 0x30ac00d8a31046e 0x28ec3fa80ed1026 0x21dc2f3874f1852) (w 0x286514804109a2 0xca408c806d02e1 0xdd409f87d118da 0x20bc43c80a110e2))))) (q (q (q (q (w 0x8dc367871d10e6 0x204c615801b1462 0x30a451d87f501da 0x134443b85e70e9e) (w 0x3202036ca290082 0x21c40c9818f0126 0x1f546e0813b146a 0x30a451880eb00da)) (q (w 0x10426885e70e9e 0x1b64098a2910ee 0x28628b84a10dc5 0x109c2208af10fe9) (w 0x10443d88830e12 0x466036852f1452 0x28443d851512a9 0x46e514806d0a5e))) (q (q (w 0x1b408d84f3132d 0x204c0cc811882e3 0x1c242208af10fea 0x21ec0368a290a5e) (w 0x2ab40498eb08233 0x2bc40ac88310326 0x19c0b887090882 0x28443d811b0a36)) (q (w 0x3ac514806d0a5e 0x89404582768237 0x11d42f981c90276 0xf5c1e884bd054e) (w 0x21f43a786fb079e 0x19b42f3858d065e 0x14d434b887f10ea 0x46453284250882)))) (q (q (q (w 0x21e4036852f0236 0x104268887b105e 0x2dbc050406d9452 0x21dc43d8a650a5a) (w 0x13442f3874f1852 0x4ea045ca290082 0x27cc41880a18136 0x2c1c02f813902b2)) (q (w 0x1be443d8193031e 0x4662c686b50a5a 0x149408dcb6b1489 0x3ac532811910ee) (w 0x2214409887b0116 0x22e514804100da 0x271434585271c25 0x21cc4178385064e))) (q (q (w 0x199410087b51026 0x1046f882370f4a 0x22c441850b1452 0x1b6268806d110a) (w 0x1b1c25d8523077d 0x6c05e80f70826 0x11c46148c2b142e 0x45c439882f10f2)) (q (w 0x2bc421284eb0082 0x1e6c2f3875d0e9e 0x19942d18703060a 0x1e9451d88851be2) (w 0x220c43d84d1046e 0x334247408b89fa 0x21dc0a585190302 0x16ac219843f0116)))))) (q (q (q (q (q (w 0x13ec57884f518d6 0x22e036887b09d6 0x3de1e6843f165d 0x12b4679816f1915) (w 0x63c07b83c709c2 0x14c455685530322 0x29c03f41198296 0x60c0c6826300b2)) (q (w 0x2efc52a407f8302 0x3ac076807f0272 0x1d741ee84bd0036 0x1042f384710e9e) (w 0xf1c24984e1095a 0x1fd4268882f10f2 0x21ec045811910ee 0xc1200dc06d0aa6))) (q (q (w 0x29e614807f9332 0x3b6075810f0082 0x2acc43e8599054d 0xa3c45b80410f8e) (w 0x26c014802b0276 0x29ac3ea845b0326 0x313407685530036 0x21ec045811910ee)) (q (w 0x6c07b84d100da 0x1b443d8aad0aa6 0x2f2c50f401b8116 0x22c00d88fd0a82) (w 0x6e03684d110f6 0x13bc26380cd0475 0x25fc29c83f70806 0x1b608088fd150a)))) (q (q (q (w 0x21ec47e83f70999 0x664409408b8202 0x3b63fa8541019b 0x3b443d819b1455) (w 0x3b42a0881281db 0x5c67398d9481db 0x31320c0c7b910f9 0x21ec3a541839b2e)) (q (w 0x63406687f4831b 0x19344358180819b 0x6c441842f0942 0x111c5358a6109a2) (w 0x3b443d8b91150a 0x1c1a066c0cd031a 0x17cc2f788590112 0x179c2cd874310fa))) (q (q (w 0x33a414a88771566 0x13d422d89231106 0x1fd42a98a8509fa 0x1f54076887b033a) (w 0x66c40940ed819a 0x33606687d501da 0x21f2076c5ef0f5d 0x1bdc43841818bde)) (q (w 0xeaa0c6c8851026 0x8dc4fe871d0506 0x4a4095812d0886 0xc5443d89c111fa) (w 0xc5414189d88257 0x204c0668885070a 0x2b402d8a94825b 0x27045aa8d95011e))))) (q (q (q (q (w 0x21ec2d8812b1a92 0x22141c281990fea 0x204c0cd87d5019a 0x4940c9412d825a) (w 0x1554096803f0152 0x1fd444283850256 0x66c3ea80cd0332 0x12c452c41259026)) (q (w 0x2474441412b878e 0xa342f780ed10fa 0x7c43dd885910fe 0x36540c880650272) (w 0x4ac22d80ab0152 0xe1425484af16c2 0x21dc4e08521054a 0x21ec06685b1110a))) (q (q (w 0x1f5401d803f024a 0x204c0cc87f50336 0x63c640818c8157 0x2ac6a4801b024e) (w 0x1f542d888770076 0x6643fa887b0336 0x4ba055c0cd1026 0x24c6ca88310192)) (q (w 0x1f540cc87f5011e 0x2ac09288130336 0x23f45968d5a8193 0x3b422180ae81db) (w 0x270409280ab0192 0x6640cd87f50faa 0x4ba055c87b1026 0x60c0c840c99b2a)))) (q (q (q (w 0x24c41840ed8156 0x49e0718125811e 0x23c064412b81da 0x2ac076812701da) (w 0x49e11b85a08193 0x1d4442c887106ee 0x2ac06688851b82 0x3260648129062a)) (q (w 0x4c2094c1710155 0x2ac06481290256 0x49462689a68193 0xee064803b0156) (w 0x3b2064c2e10681 0x166c0c0403b8076 0x220c3af8ab310fe 0x154c27e845b052a))) (q (q (w 0x1f5406688850aa2 0xdbc60440ed8076 0x1c744a083ab10e2 0x2244fa887f046e) (w 0x365418a8dbf10b2 0xa54098845b026e 0x13ec4ad840310ee 0x221443d8c6b0a62)) (q (w 0xec3ea80ab019a 0x2d0c43e40ed81da 0x116c2f780411106 0x154c43f84eb09fa) (w 0xa2c1bb80e10aa2 0x4e40bb814910e2 0x36540668885031e 0x1f5468288590112))))))) (q (q (q (q (q (q (w 0x3b407188310076 0x60443f40e18156 0x116c43b89f51612 0xa2c2a885550a62) (w 0x1f5404480cd110a 0x25846df88590076 0x51c076818f0246 0x181a01dc0e10156)) (q (w 0x21ec2d540e189fa 0x31145bb896481c7 0x152c3c485a510fa 0x182c11b89150f72) (w 0x2214439882f085e 0x116c268803b019a 0x2ac43d84471106 0x3b455680e281db))) (q (q (w 0xdbc72d40ed8156 0x22144a083ab10e2 0xe1a091c0ab019a 0x21e42178123074e) (w 0x3344428873105e 0x1c743da88830076 0x31ac1f684f9046e 0x2ac43d80ed0a42)) (q (w 0x48e0ce87d481db 0x3b601d87f501da 0x29d2092c6e50da1 0x31ac4d18bdf0802) (w 0x29442a8878b0a42 0x3a0c091412988b6 0xec3fa80ab10f6 0x11a4310403b81da)))) (q (q (q (w 0x3b60a58d8c8157 0x12b463e814902dd 0x48e43d8e831ab6 0x8dc3d2842f0d89) (w 0x4b63d389648257 0x21fc09685c510ed 0x17fc3be812b0bde 0x21c400d887b110a)) (q (w 0xeb448586c4825b 0x19341b78717085e 0x356c091812d06fa 0x3a146b6803b07fe) (w 0x3a0c00d8b3f088e 0x2eec21a412390f6 0x3ac077894308b2 0xf5443a846b08e6))) (q (q (w 0x1fd44178879163e 0x179c3ae874f0e86 0x35b42f7812d90fa 0x13fc43f41318082) (w 0x21dc2a088850262 0x148475783ed0a62 0x2cfc22381230aa6 0x1c7a09bc87b1d0a)) (q (w 0x4e42618c7d0126 0x35b40968c5f0be6 0x21fc2f3875d0082 0xfb429888770262) (w 0x48c2a985211d5e 0x21c47428b3f088e 0x21ec741801b026e 0x4b61bb81fe8247))))) (q (q (q (q (w 0x21642a9845b0739 0x220c09187d50be2 0x252c22c413190fa 0x1d3c0c98b170106) (w 0x179c07580ef0e86 0xfb402083d510ea 0x20bc43c8c6b1bbe 0x21dc26887f510f6)) (q (w 0x3be2f7887d0262 0x4c604485f110b1 0x179c3a184610e0d 0x48c3ea887701de) (w 0x1baa077c87b0232 0x43c2f380410e9e 0x64c0c880eb189a 0x3bc041808910b2))) (q (q (w 0x3be09187d509a2 0x20c63e8a4310e1 0x220c439882f10f2 0x2a1444283ed0a42) (w 0x4de43d855118d6 0x4ae6b685ef0255 0x1c1c09586e700d5 0x21dc22d85e70e86)) (q (w 0x21ec2a88c6b0a62 0x602095c1370aaa 0x20c209bc7071612 0x21646828dbf0316) (w 0x4dc0b7c0830112 0x4ac3a1808b0082 0x14c422d88770bce 0x21ec2a8855518d6)))) (q (q (q (w 0x1c1a045c1230faa 0x2c243a1887d0bde 0x5bc07688770bce 0x13ac071804108b6) (w 0x21ec04580ef09f6 0x12fa045c1230faa 0x64c07584bd172e 0x1d3c09b8083010a)) (q (w 0x20bc43c85e70e86 0x2cbc0208c4d0022 0x13cc47e8425087e 0x134427e84e914ca) (w 0x2f2c22d81230faa 0x21ec07688770116 0xa3c2f98858810b 0x1f542f7887f0252))) (q (q (w 0x2f2c54288850246 0x38e045808510f6 0x1cbc584813110fd 0x3bc071887c81df) (w 0x2142a8806b0082 0x2f2c22d80ed10ee 0x48c3ea887b0116 0x6c5428124810b)) (q (w 0x21ec0458bcb010a 0x22e298806a810b 0xd4a071c43d0d39 0x6ec41340ef869e) (w 0x49629e83cc8247 0x2812094c7010d3d 0x230c4118893027e 0x4c61ba880e8257)))))) (q (q (q (q (q (w 0xbe209bc36f03fd 0x81a00cc2fb0032 0x1fbc4a1416f874e 0x3c42b786310976) (w 0x152c3ae80f301ea 0x11c42f380a7122a 0x134432f8eaf07da 0x66440f41718aaa)) (q (w 0x5c409141779002 0x740bb8947085e 0x4e4522417185de 0x23c344811a8303) (w 0x2066e480808237 0x6643f88181185d 0x38cc040808f0236 0x356c00e81710076))) (q (q (w 0x84c0bb8767080e 0x25fc276876714c6 0x14bc29e821302ee 0x2062a085210a72) (w 0x25ba08dc4eb1675 0x56c3aa8a0f02f6 0x256c2ae81b482e3 0x5ee29c81bf024a)) (q (w 0x6064a2819b1821 0x56c6e282c302e1 0x60404089a902f6 0x4ec1468a0c82f7) (w 0x346c34c85f10ba6 0x62e1cc845b0307 0x63607c89e7031d 0x5ec19e863f0315)))) (q (q (q (w 0x13ec4ad8043029e 0x2040c081bf024a 0x3240c140438a72 0xb9c0c140c9837a) (w 0x3260de80c91b0a 0x6f417282eb1b09 0x3fc22d80c882f7 0x100c17180fd02f6)) (q (w 0x71409284fb12b6 0xcec04080430a72 0x100c17180fd02f6 0x49427d895b0802) (w 0x2040218539038a 0x7040c681b68087 0x5ee002855c8193 0x332c0e5892918b1))) (q (q (w 0xaac17e82c90c22 0x1d3c3cd81a50546 0x1434392870d0f12 0x163411b85e7060a) (w 0x8c469a4183851a 0x95c0c1813b0132 0x3fc06689fb0cbe 0x2402580e901d6)) (q (w 0x53c18a817b0192 0x256c22d806d0806 0x91409283ed09f6 0x20402181c10386) (w 0x209a021c52f0a72 0x1fca036c7e90336 0x1c9c2a688d501a2 0x14bc4a386728193))))) (q (q (q (q (w 0x146c52f83cd0fce 0x21ec16e84830cde 0x3242418a20819b 0x2af406640e990f6) (w 0x138c3b888ef1062 0x153415f848314be 0x322066c87b0192 0x19ca092c87b02be)) (q (w 0x120c34a80cd0a5e 0xb72066c0e9024a 0x133c1f083e510da 0x43c066848310f6) (w 0x3a40ac883081d3 0x120c470851b00ce 0x3a643d8d9100cf 0x5cc067815d1061))) (q (q (w 0x26fc2c782dd0b96 0x19c07487710d6e 0x1e6c1824067819a 0x3a60ad8754819b) (w 0x2b6a092c3731cad 0xcb41a241738c5a 0x2954208876282f7 0x62e18f83ac8307)) (q (w 0x5660ac815d1069 0x2b6a0c6c5251535 0x11c44078a450d0a 0x286c52641bb8552) (w 0x2a605489e6837b 0x2652112c0a7117d 0x3c443a42318a5e 0x135c18c884a848b)))) (q (q (q (w 0x15ac3818df509a6 0x24242cd88a11082 0x17fc4f785951346 0x73e1828a53039e) (w 0x134c26b86631be9 0x98e2ea89b884af 0x262213bce731311 0x5e44ca428f9c56)) (q (w 0x215a170c5f111a2 0x156c23882e10c1e 0x17cc46886a91c52 0x6fc0e285f1139a) (w 0x15ec3c688bf0386 0x2cc432c42e18aea 0x8dc3c488470a42 0x11c442b82e10276))) (q (q (w 0x7140e186a9117e 0x15d42bd878d037e 0x23643c1825685cf 0x268c4f784d10caa) (w 0x16542ff87c71212 0x23442f78e29060a 0x15dc2b583cb05ce 0x215c45f88a11082)) (q (w 0x6fc0e281c30d52 0x95e2ba857b0f1a 0x1952138c27118b1 0xf2c1e488d91446) (w 0x14941c2872b0aee 0x95c0888751103e 0x70c0e281bf10ae 0x15d42bd878d117e)))))))) (q (q (q (q (q (q (w 0x1634392827084af 0xdbc170813b04e3 0x95c2bc857b0d32 0xc541968cd085c3) (w 0x3714400808103fe 0xb843548a450272 0x265434c852106de 0x15ec2ba878d04ae)) (q (w 0x70c0e281bf0af2 0x24c3594257917e 0x6740c98daf128a 0x8940ff80eb02ee) (w 0x6fc1e583c9078a 0x89640081c3038a 0x6746d782771289 0x6fc1e281c502ee))) (q (q (w 0x20041e583c90386 0x70c11286a884ef 0x15ec5a081bf038a 0x27b418a8e4309a2) (w 0xdd409488dc844b 0x15ec1e2836f06ee 0x89437641298af2 0x4a41e5857b0aea)) (q (w 0x1bb2112c257111e 0xb861e5857b0aea 0x1a644ca85410731 0x15e40e1857b038a) (w 0xb9c0c3885685cf 0x6fc0e182e10252 0x223c11288d9038a 0xc5462c422584ae)))) (q (q (q (w 0x8dc09d81ef0e3a 0x7140df85f10bde 0xb84094822511a2 0x37320f7c257111e) (w 0x207c18a8daf0532 0x1f8414a883b13b2 0x4a4138813b1b82 0x7bc112c88f0222)) (q (w 0x27b45c441ef84ae 0x70c0df81c5062a 0x3c6427e8e4284af 0x203c5de8e1484e3) (w 0x163438682570252 0x1cd214cc1ef10f6 0x5c44c480fd0ea2 0x1344400829f19c6))) (q (q (w 0x7142858a41142e 0xf240e181bf078a 0x4ea0b8c3490796 0xc6609c82e79cde) (w 0x7fc522828d0086 0xdbc1ca852113b2 0x5c446e86ff132a 0x24241a082570692)) (q (w 0x9c446c83050f36 0x1aa4170847103de 0x22fc0df81c50386 0x18cc1238cda82e3) (w 0x50c0fa835301ea 0x333c61e89d90282 0x203c66b82a91c2a 0xb840b8888f0252))))) (q (q (q (q (w 0x6fc12b88bf0d52 0x1ad438681c3038a 0x2364182879b0b1a 0x5060f7887b04e2) (w 0x26220a1c299111d 0x31f44a28a95116e 0x20044c7819d0292 0xf4c66084910236)) (q (w 0x50c4e6813b051a 0x6fc1e583c9078a 0x236443d81c3038a 0x50e0a081ef04e2) (w 0x1d447398549130d 0x2f0c1fd81f082e3 0xa3409d80971cde 0x223c09489d90506))) (q (q (w 0x7bc0df825702e2 0x4d20b8c1430282 0x13ac0808c4f004a 0x23da012c1bf078a) (w 0x1f840128801033a 0x6fc1a0825702e2 0x5040f78271038a 0xdbc37f88dc804b)) (q (w 0x1c9412b81ff15ce 0x9440f81ef0b1a 0x404479873482e3 0x940b8817709d6) (w 0xd041e581410286 0x7bc13881c5037e 0x223c09481fe804b 0x33bc46c831f0283)))) (q (q (q (w 0x2734176813a8287 0x50e67788d90286 0x2b1c6d680611ae1 0xab41d083470572) (w 0x1d44118893d1b8a 0x70c0df81c502be 0x8940888cef004a 0x5020a1c14310f6)) (q (w 0x207a0a0c2ef04ae 0x7fc1b783851cb6 0x95c0a0823110ae 0x7140e1802505de) (w 0x55405c4141837e 0x1ed41c2877b103e 0x156c11b81ff0b2a 0x17cc2f88e2911a2))) (q (q (w 0x1e34012823110ae 0x50443d85750af6 0x2e60e181bf038a 0x2e605c8ad90275) (w 0x5561e5876d091d 0x28820b8c5311acd 0x15d42bd878d02aa 0x215c146850882ef)) (q (w 0x7140e181bf0462 0xc540aa8171103e 0x15d42bd878d0172 0x940a1814110f6) (w 0x17c40de88d083df 0x5dc29081ef0276 0x5540b8881f070a 0x8c442b80b9062a)))))) (q (q (q (q (q (w 0x942bd85750f1a 0x6fc0e281c30286 0x334205cc14110f6 0x294c73081c91b86) (w 0x38a40ff8305062a 0x4a40a0887b0be6 0x70c0a186a9111e 0x50605c81bf038a)) (q (w 0x4a40a087bd0275 0x25d20a0c0b9111e 0x50e05c888f0252 0x251438881391cdd) (w 0x50c146813b052a 0x4a40a08987053e 0x7140df80b9111e 0x1740c240b98386))) (q (q (w 0x14840b5851d103e 0x260438881390792 0x223c1cd829f0252 0x15ec2ba878d130e) (w 0x215c46885d50172 0x7140e181bf0462 0x2e7440f405d804a 0x17436185210a62)) (q (w 0xf2c1e485f111a2 0x8c442b85951346 0x940e281c3037e 0x50631781ce80bb) (w 0xb0428680eb17e9 0x261c2c18489053e 0x23640a0887b038a 0x17443d825704e2)))) (q (q (q (w 0x1aa4012823110ae 0x1760df81c50386 0x1740a0c5f31199 0x95c6fa814080bb) (w 0x3743c183051212 0x70c0e285750af6 0x23640df80250462 0x89206ec05d19de)) (q (w 0x17602e80dd139a 0xdbc0948e3f111d 0xa34012825713b2 0xa3a02ec05d0276) (w 0x7140c08e9b1c66 0xf240e181bf078a 0x37605c80250796 0xf1474d85f51311))) (q (q (w 0x17406e83cb0792 0x371413b4129804a 0x37405c800302a6 0x9602e8129004a) (w 0x1d2a02ec11310bd 0x2b3c2f340b9804a 0x44e32387ae81bb 0x12341e184a50f5d)) (q (w 0xc2a094c0d3171e 0x12440354141862a 0x54e0128b3e8287 0x1e4c2c6862b1925) (w 0x5ae01283cc82ab 0x25520b8c02512fd 0x945314177804a 0x6fe0128b368303))))) (q (q (q (w 0x2bc20e1c02514c9 0x9400641c5804a 0x1e0128006801b 0x138a0e7c02516c5) (w 0x943c841ef804a 0x89601286dc83e3 0x13da118c0251871 0x946ad4247804a)) (q (w 0x9c60128de884af 0x1fca13bc0251c05 0x94226428f804a 0xae601289c08533) (w 0x3a12160c0251795 0x9422442e1804a 0xcbe012886c8653 0x29ba19dc025121d))) (q (q (w 0x946ef433d804a 0xe060128c6a869f 0x1d9a1c3c0251259 0x947414395804a) (w 0xe6e0128a6a8733 0x2a5a1cec0250b9d 0x946c743a7804a 0xba601282e8877f)) (q (w 0x12aa1e2c0251bd5 0x944be43c9804a 0xb3601282cc8797 0x1eca1e6c0251341) (w 0x3d7804a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,8412526042863006523531),(6,98967590600851),(7,657604719695413264),(12,767611684168065468537604784168),(13,119309226369078),(14,14362001441),(16,824258247879999602),(17,126455515504777),(18,229),(23,1121496924475826326),(24,896319142465953906),(25,891813343278465159),(26,139102919409818),(27,9335043359741414146080),(29,12214255649),(32,14362787926),(33,9335047882586253582369),(34,139102919475354),(46,7932937721842857205875),(51,986406528108871734),(53,121510666362994),(54,1116978479159509025),(55,70730646931578211273465906),(56,1032474637155697984122497769489),(57,544999332492271641),(58,56826155056903920744022155),(61,9335106468966781132945),(63,343),(64,1139532211961094177),(66,12215099446),(67,9150639005135713271863),(69,121510464561266),(70,119311441264664),(72,12415533088),(74,6494042137350181625991),(80,9597673518),(81,1121499123834839191),(83,517963990832963606),(84,534853269986943699626056925327),(85,134155586125907),(91,481917599077490714),(92,16979796113),(96,8707921672961711906989),(98,1139513521807401075),(99,9335174027361385939129),(100,68917110632761708053446770),(101,116560246309013),(102,371),(106,1035928531287302288),(108,1116995523670302840),(109,14429650968),(110,47834259308566),(111,1859759),(112,136901345615986),(113,1139531666031222972),(114,32040297801453765893636102),(116,842273197621600371),(118,15302615197),(119,6369290704535133238451958136061979),(123,564567156656573059495279935640),(129,139100771770541),(133,1035946124077547667),(137,9335174024062582718578),(140,8412701705239176388760),(141,14430126233),(142,34760639186070445586989094),(143,2028404386284037923462673126735878),(144,2515288693821595278891962281033762),(145,1139547055636545569),(146,33798608172834084806772845579677294219875745857570),(147,4026990639),(148,9187514496482782371991),(149,4746623645332425819207001845456928),(150,68723436617760),(152,517946396431851546),(155,12684034080),(157,1425454),(158,842274297670320242),(160,100617260679225),(161,8154442783510117376146),(166,1121522765885251784),(167,65289816507438526236926088),(168,4612167954169078341664),(169,14429692049),(170,8486322008206633984042),(172,986390583378493498),(176,1053962721878720659),(177,8080637777418975797363),(180,114852565094406978030247963),(181,14228750536),(183,6369444173129775730842979851952161),(184,16980353224),(185,134697892593714),(186,50031738830877),(187,14765744282),(188,121503216263250),(189,544961395582771217),(190,9187496482082192269426),(191,58829979648070),(192,14564384972),(193,7018293122932747845498288541982746),(195,563016481593188412),(196,16644907176),(197,1441218405239021600),(198,104576695600647841765367834),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,155186539809360768382819225098628385595426),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(221,37783175023969513712836634),(222,68726658138172),(223,1121530463070642376),(225,16711885004),(226,14564294809),(227,194621209362531),(230,139104932888721),(231,139104597409992),(234,1360113478899417105),(236,10846928735012546469894),(237,9335174024613143969906),(238,199027308986435),(240,792729753094529159),(246,833264349032538255),(247,136903762043084),(248,9335174026261874442440),(252,1558361475654434842),(253,52174531574135881641439197620817240110),(254,50583642456090),(255,4026990624),(257,8486331036855090684078),(259,6369444173129812637842476311650351),(260,76171514150199426742018163),(261,833262149740863630),(263,1035946121862733938),(264,486432744248115248),(265,85772108693537),(266,128103306305670),(267,837755302798901281),(271,1116992773615460380),(274,9335174018015335997554),(275,1630361895557357579),(276,9774940824157369249809952844001855288899333668874),(277,10994736874783114616842),(278,10994736881380184383498),(280,16980582608),(281,139104932765880),(283,413),(285,65289816381322892860866696),(287,76473229078273864857125019),(288,1053937981860438154),(289,1053944578930204810),(290,463919145969704985),(291,136903761952921),(293,702645112874147868),(296,121510397894811),(298,1925166),(299,14228791441),(302,1139529467410391213),(303,24696946705),(304,7870322672225898957079418149060642),(305,563013182521401386),(310,122407096840672632358789126),(312,842273747646120104),(315,6899911046515666509959),(316,463903200903553035),(319,104581381609640741120475162),(322,118209781293088),(323,11437373171306787553299),(324,1657391190573965353),(327,986406526230118514),(332,1139547059864674419),(333,118207835881496),(334,11806461172968749006865),(338,13490135185),(339,1044962120431878259),(342,9298001285247925452954),(343,58829979566097),(345,968375087236817043),(346,136904768413849),(347,102816485367922),(348,14765203601),(349,102816619585650),(350,100617327632498),(351,102816350888050),(352,16711811229),(353,819754100241612915),(354,1103484175300837491),(355,8117274542246364078220),(356,188030850195478),(357,8412710713540157775986),(358,139102919426201),(361,83572547788824),(362,8389484561),(363,2515266397298923014271456770277404),(366,15705358563),(367,139102986346675),(368,10537345169),(369,972877035583225992),(371,10335952942),(372,16980336827),(374,66524144853024),(376,4612167936026800947247),(377,1666466566462398514),(384,1139547609688113266),(386,420),(391,824256598410469415),(392,1121499123901980838),(396,9731162139),(400,1116979029653635192),(404,98967590625448),(407,8671005662968737759346),(413,139103053750487),(414,14832853192),(417,842269349062525062),(418,30789479956497),(422,1026942225505460338),(423,121510599254173),(427,940939013525403961419945697309),(429,940931153109909574209830871072),(433,846779545692618803),(444,20771621588241142702370563892550434850),(445,7932888173449453944978),(446,1139527816330846322),(448,14832697501),(451,8043744285425212391538),(452,13208332681419566800943),(453,126458267320473),(457,13356005722548236771419),(458,16980312209),(460,14496800913),(461,14765686929),(462,1035949424827359432),(463,517972787932479526),(467,1139513522344231051),(478,30239724142617),(479,14430109900),(482,98967590600871),(484,1139545410664882291),(485,1139539912904876147),(486,9335174016363585175666),(489,66524144861216),(491,76473745587108476802629746),(492,842266599142613106),(494,1540279456911474758),(495,76473745587108477003858034),(497,8634112156672665083962),(500,702640715096104976),(501,57178363002897),(503,1121521666238914705),(504,1116978477884399644),(505,9187473962436532502643),(506,118761283190928),(508,886440030163260558108099764314),(510,126457192980614),(514,930978063257944152151251673116),(516,118207634554904),(522,9298276030114096889970),(523,9187514498132384464943),(525,70730241085215083955568755),(527,118761685377159),(528,8634112154473641828406),(529,9187537010630480781426),(533,16980189341),(534,940939013525403965817992208413),(535,136351656902713),(536,12282175630),(538,1558296054712582170),(540,9187577556224219463794),(541,5792975780659187466264),(546,481918149437308975),(547,136904499765393),(551,94909974701381909530165295),(552,183623811153990),(553,856725237389530740534217719834),(554,183623811153934),(555,2176927492972508094490),(556,183623408467982),(566,1504261105521123345),(567,136903963369553),(572,166037731794982),(574,68723436552224),(576,1053928084913078305),(577,120410953375858),(578,347),(579,4966629390),(581,69521278381151396816289907),(589,20771641873126626801578155610669908002),(601,846779546564911218),(603,16711868624),(606,1540279456911474710),(608,1540278906820018198),(610,1558295504352788506),(622,1035946675981140177),(626,2535598340524258100388636762972194),(630,981870490875019297),(641,76473745587107379573063794),(642,9335174026812032729202),(643,12683968544),(644,68722698223645),(645,563016481593032760),(646,30790016974870),(647,544983387359035417),(655,8080637785666051260531),(667,1139540462795194525),(669,8486326530506415587471),(673,91277847448039477437923375),(675,100953940049995807582715918),(676,118209513709706),(677,66528238829624),(687,194621209395299),(688,15705333875),(689,129208120270962),(690,563016481660305512),(691,846825948315481241548315213846),(692,9298276030114432434290),(707,136903694680217),(708,68727262240828),(709,8486322008206566809616),(710,432),(713,563008783467651089),(714,416),(723,359),(725,125358285848733),(726,896339319089546933522122850346),(727,26391433527310),(728,125359023661201),(733,124258908258418),(734,463901001343385614),(735,463918594066341905),(737,8633923006042299809964),(749,97863179329587),(752,1139547609016713330),(755,428),(756,8744810645413869043827),(757,66195625441946407068024947),(758,138554371571884),(762,14698127495),(766,103372345032980684209872918),(767,424),(771,1121515066619011186),(772,284756435538809090376894529542),(773,66526359658529),(776,1666451723256750181),(778,129665780637790831972638742),(780,134705409843314),(781,134705409581170),(782,32438948806682),(783,124808731189362),(784,134155586912370),(785,34714767659307675242650105332763147167800521818146),(786,134154512908402),(787,100953940049995807583232080),(788,1099002567986659442),(789,8486322008206566809615),(795,2329664114094884505091516547099688827202001722914122252317),(796,1504258905759424519),(797,114859759342610677852766264),(800,842271545871089778),(801,931043344219167655751412285492),(802,921139219441970303187357696050),(803,139104933027954),(804,136905641074802),(805,842273745229897842),(806,139103926132850),(807,1139534962686836850),(809,1139547610627408053),(810,9298280537014675341427),(811,66527366414361),(812,1657393389530382383),(813,5387097863744825712655),(814,1441220603389673501),(816,940945655644524568167362011184),(825,9298276030116244635762),(830,1139547610761887858),(832,842273746773524594),(833,139104060350578),(835,101167351881842),(848,68723436568618),(849,14351864145614343323654),(850,124259109585010),(851,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(858,3547451),(861,1116992772810154000),(862,66498631524977229295648908),(864,3481873),(868,68726658236496),(869,1040433780785995891),(870,63779392733266),(873,959382729375531144),(874,3318049),(875,950359589014364275),(876,14794739135668052885538),(877,3187043),(879,11745312907),(880,3186987),(881,8117553798412569755763),(882,1135044009322422387),(883,981902930294153331),(884,3219821),(888,96723215973965194959642656),(889,32342123247851515010039822),(890,128652524994609),(891,563012631691485213),(893,3547439),(894,128657490935875),(897,66528238952536),(898,3383607),(900,9335169523761758806131),(901,36573806387904480635379734),(902,3547447),(903,124259378307186),(904,32989308665882),(905,68723436544032),(906,14497161361),(908,130872972157180921396854798),(909,1035908187906162790),(911,70729060313450380912541810),(914,3547457),(916,109962371203209),(917,563016481593065532),(918,14942313105852063088706),(919,481941791085092944),(920,15052993570294320398402),(921,68726658187306),(923,569508639874179046496250413171),(924,921139219441970303187357958226),(925,702641815480746012),(926,6863013045421294633075),(927,58830449360938),(928,563008783400542234),(929,3514703),(930,9335174021861613166706),(931,1121520564580032626),(932,7505070978808051422927532427984912),(934,1360182754641494030),(935,3514711),(936,12550643862),(938,6899902034917157068915),(939,136355885326525),(940,121510196109427),(941,517946396499173398),(942,3514715),(943,68726658039856),(944,1116972981198831736),(945,1053922586415644778),(946,122408203798455938494070850),(948,1139547610090455154),(950,116010826260627),(951,222108463186019),(955,463901001410535441),(957,3416427),(958,3481963),(959,1837523629186359362),(960,95667175751712),(962,4026794001),(963,1932092624492707862),(966,1099002566443196530),(967,32989308600346),(969,26391433527334),(971,111829881547431942942285874),(972,846779546565165170),(973,3449203),(975,1139547610761625714),(977,463901001410535438),(980,100616656593031),(981,74053569468954403721560179),(982,76473708729631534216478835),(983,1121530463070650568),(984,102816619323506),(987,202318528970829),(988,66527366414392),(990,4026916896),(991,1441182120482701337),(992,1228939),(993,1121511768487010418),(994,8338874179505261527154),(995,517970588104065111),(996,32438814507037),(1000,1441184320109936669),(1001,95667175784480),(1016,684627416971264024),(1027,1062978718233084019),(1031,517946946456313882),(1032,136903694909585),(1034,1139547609419292786),(1036,1139547609687883890),(1042,1139547609419415666),(1045,1121530462131069129),(1046,2170465435547780508135207559380998),(1050,837749804301860922),(1053,32438814482449),(1055,981864992377716826),(1057,1053962721878532243),(1059,58830046847058),(1062,1139534962821079154),(1063,9298194907592080949304),(1065,8338910223695174844530),(1067,1135006073687965820),(1069,76473745636648624875774153),(1072,3959660561),(1073,1121523865061097589),(1074,1121522765482598514),(1076,183623139598350),(1079,7464223872398003729398358012690466),(1082,56630755123222),(1088,986406525961592946),(1092,9150548933144977547322),(1098,6863017558368448749683),(1107,1017931725567844466),(1110,8338910223695779127410),(1111,1121515068900688017),(1112,1017933924591100018),(1113,68723436421137),(1114,1932094823784333338),(1115,981902925864427635),(1118,7785363769252576936051),(1122,69521278376613707965841523),(1129,968376736503914610),(1130,124255217016946),(1136,990912328974811250),(1139,9335174026808475754610),(1142,9335110950026084720754),(1146,13429788191944845393964),(1147,3758358545),(1148,1116992773346943008),(1149,76171514150219770190430323),(1151,127008090284167),(1152,3383655),(1153,2941249),(1154,981863889644036125),(1155,6979706897),(1156,3449209),(1158,103371644061172647422779414),(1160,3383599),(1161,1693419988130259032),(1162,66527433523256),(1163,842273745968218226),(1164,837770147146031219),(1165,3481959),(1166,66527366348848),(1167,842273747041992818),(1168,100615380738099),(1170,76473192153257771737383027),(1171,100953792421997818657062926),(1172,61146921947822517541241761887934545954),(1173,11142297321521979711530),(1175,37782879826509344557883406),(1176,175925618925600),(1177,1139547610090717298),(1178,136905573474361),(1179,1116978477548412987),(1180,11142315338119512449038),(1181,1139547610493419634),(1182,118209782169742),(1183,1103481976277581939),(1184,1441220604195176496),(1185,247615514018863101733507317766),(1188,4464575984981600755744),(1190,118211527385238),(1191,7896026202252887867535),(1192,846779546565034098),(1193,14429610126),(1195,8670811987839701573747),(1196,1058460825155879027),(1197,13960290457),(1198,14429659278),(1199,14429667481),(1201,963850593868234838),(1202,1892398),(1203,972895731307700371),(1204,986391135013691527),(1205,3481935),(1206,1121530463204606105),(1207,6899902032168378056819),(1208,981904029939548275),(1209,3416379),(1210,4026925088),(1211,1134987379708313724),(1212,837755852756664378),(1213,1072111691360831840131811246127),(1217,3481903),(1218,252227420206399502),(1221,824256599686324359),(1222,1049465171444301974),(1223,968376734692081697),(1224,411078048925822023393198867443441444667426),(1225,139104932815001),(1228,3449175),(1229,1121530461929537689),(1230,1121499123834757255),(1231,9298212941230567546955),(1233,3416445),(1234,846779544618819726),(1236,12550611091),(1237,8670960626972531286130),(1238,1139547610358931637),(1239,70729097265501268822294642),(1240,69520134538887693346193522),(1241,120409073827982),(1242,824241204979908742),(1243,102814740168794),(1244,517973337956999210),(1245,102816082477195),(1246,118210050629785),(1247,986407080079573106),(1249,100616455217266),(1250,14020088512500852293692),(1251,14698602643),(1252,3383631),(1253,981868287690743863),(1254,14429937839),(1255,14430109849),(1256,8486484121853924925523),(1257,1116994972370288697),(1258,138550948626493),(1259,321),(1260,4026990640),(1261,1035930179346415677),(1262,70730646787462470421659686),(1263,7261682063565781206096727329161263),(1264,1135035759427665981),(1265,1612355193964904486),(1266,1842027226665984034),(1267,7969804172997873025160),(1268,32989040082969),(1269,972895731307430035),(1271,3481969),(1272,138554371612844),(1275,990463861641951598581708652594),(1276,4243233054552609906714),(1279,8486484158686758821927),(1280,1445724207648047164),(1281,1445688469694595098),(1283,134698295296056),(1284,1441220604195176495),(1285,1441220608355950633),(1287,129205167079563),(1288,1117021357562339383),(1289,6973639401789924311054),(1290,828762947891413043),(1291,13651153631026661179442),(1292,2580783),(1294,1116994974383554617),(1298,13208332681418425950255),(1299,96723216208173269390852128),(1302,10884029392041627942946),(1303,13651108582383788974135),(1305,15705268371),(1306,32438747398173),(1307,1445686270402904086),(1308,517946396431958042),(1310,139102986403957),(1313,309521583517151596751792594978),(1314,517964540790104090),(1315,968389380887666823),(1316,14698520715),(1318,1711436585058926652),(1320,1657393389530382384),(1321,3449191),(1322,12765664862997775466522),(1325,9150233609146070204432),(1326,118211594494102),(1331,136351858401432),(1337,13872496542762007986201),(1340,136903694032953),(1341,16980246685),(1344,3758489632),(1345,126456119541907),(1346,16980312221),(1348,9187577553474769576146),(1349,1035948325248360595),(1350,117570471080877648846643206),(1351,14497259731),(1354,10335953035),(1356,747786514375157185341655736334),(1357,12765664863547799822362),(1359,1769677),(1360,136353804820632),(1361,12618090917005437362198),(1364,30789479899153),(1366,1802441),(1367,139104060383445),(1368,468418345470124064),(1369,6979977264),(1373,13208413755560050876503),(1374,1058466323049701515),(1375,66524144730129),(1376,129205234262155),(1384,139104597270716),(1385,7261672134656253607546756510081111),(1387,14765629585),(1388,3758481440),(1389,63779392602162),(1390,202317388120111),(1391,8633918497494601515146),(1393,136903627784342),(1395,1441220603993653277),(1396,139101979762861),(1397,120409141239986),(1398,1630371791766306890),(1399,8634098644228005576842),(1401,8634040080387332194393),(1402,139104597401805),(1404,14698127502),(1408,1769565),(1410,1139535512979595432),(1412,56630687440910),(1414,1135035763588563019),(1416,11806479223651947700256),(1417,9298275974030614200352),(1419,1540287703315832914),(1420,13624287371),(1421,129207314784410),(1423,103371643899063401802555474),(1425,1035946675981140168),(1426,111230326025534421112111152),(1427,118209782366265),(1431,8117522241875204046988),(1432,1802321),(1433,1802329),(1434,83016886444082),(1436,136903963369680),(1437,118761685926041),(1441,4464575984433455562766),(1442,4665404862538723675837768451358734),(1443,13208413748961638539311),(1444,931005871429888218025383362614),(1445,129207314825421),(1446,1163287),(1447,136904500281489),(1450,995412625906122888),(1453,1139544861848600785),(1459,139104597278893),(1460,486432744248049696),(1467,202317387923503),(1468,221199),(1470,1139544861848600780),(1473,100953792259829745339252783),(1474,120956816359563),(1475,124806851911818),(1481,1053937981860438159),(1489,1228815),(1494,1261591),(1496,16711786649),(1497,1441220604195176480),(1502,221207),(1504,1666466560019808338),(1505,14429593735),(1512,1121523315305160857),(1516,66498742345067553988214924),(1517,118211594018951),(1519,1711436585663029340),(1522,1441220604195110944),(1523,972895730301067417),(1526,118207567044679),(1528,14020088512500852416604),(1530,14698373270),(1532,76473192009122789901680778),(1534,4464575984980996653081),(1544,810742502202245148),(1545,1769553),(1547,1139547609687875765),(1552,247605539200129040543652315146),(1556,12618090910408166268950),(1559,12282183827),(1565,16980336848),(1566,111829881506892948957519927),(1567,1139544861848338609),(1572,972895730300936330),(1573,2150183023526277184971203076702218),(1576,539769061058762446553242501160),(1577,648596970684858415),(1578,1058448728716075162),(1580,175925887434799),(1581,995408229805039670),(1583,1558304301117038618),(1587,1441220608355901472),(1590,1441184319908610073),(1591,102816485294234),(1596,981904030141407378),(1597,986406528176316550),(1598,12550643854),(1600,842273196279382070),(1601,103916131229862),(1604,103366643761299),(1608,12617998490),(1613,98416425255046),(1616,1035946125889290383),(1617,1035946125889290374),(1619,788223404419432497),(1622,3367548648892260790728930442054176270729756678),(1631,138554371711148),(1632,14429937811),(1633,103366643605651),(1638,837748699420827695),(1639,111829918476942290041921591),(1643,11437499272096421175334),(1644,2213825487468602114080),(1650,202318260527121),(1651,120410684416142),(1653,100615448510550),(1657,963870386017198219),(1658,1040432681274458250),(1663,113648177664765879021682744),(1664,120409074057386),(1665,11745280135),(1666,11745304711),(1667,14698094739),(1673,100616455241875),(1675,995415378779332754),(1676,1053962723422060682),(1677,1139544861848338604),(1680,4665330586742711273958622269661216),(1686,14429692051),(1687,166029410222094),(1688,112712559599764),(1691,96217066496016),(1693,968374534997622918),(1696,968374534997680271),(1699,12617998475),(1700,1135026967362044060),(1703,1139513522210095274),(1706,138553096478876),(1707,788223404620783751),(1708,16711909529),(1711,1657391190574424112),(1712,1657391190574424111),(1714,1139547610761617589),(1718,9150548930945954291766),(1719,74959009283906837427200087),(1720,828762946549137542),(1721,12282282131),(1724,14295900304),(1727,1049465171511795922),(1736,1026942225773961431),(1739,10268844167),(1740,981863889644150799),(1746,166029410254886),(1747,119860794843274),(1749,1135033558256771143),(1750,101167351849095),(1751,12282208403),(1754,100616790794378),(1755,761937),(1756,1135043460975263849),(1757,12349530259),(1758,10537255051),(1759,11745337483),(1760,11745280145),(1761,1612355193965043750),(1762,12282183833),(1765,114358941212808),(1766,828762948495360138),(1768,9335151500564874297500),(1769,11142815284410213326886),(1771,14698274955),(1773,247606446115881703097323814922),(1774,13355960682153648021546),(1783,15705358383),(1786,1693419988130259000),(1789,6899906541816393212043),(1794,102816283967549),(1795,136903225057464),(1800,1612345298024849446),(1802,11437499272096421175318),(1803,1121521114201645228),(1806,2213861516815712436238),(1807,810742502202212376),(1808,1053941280395296874),(1809,8486470663287348846742),(1810,9298212957725321977899),(1813,14698029195),(1814,9150620988537844391975),(1817,12282110087),(1819,175925887361056),(1823,14698381499),(1824,16711614617),(1828,96723363782084074471358512),(1831,9150688561780017922200),(1834,96217603448967),(1835,4125806661722910743014263376384913609589063714),(1837,12617998493),(1839,297140974715023048830978760738),(1840,6863017558368784269427),(1845,118209782104209),(1846,10537345171),(1849,10537279627),(1859,24696913937),(1864,981886983818363026),(1865,202325776760880),(1869,14698340499),(1870,53198934853679317580349574),(1872,950361788171845811),(1874,1116971880478531599),(1875,14429913271),(1878,127005942538378),(1879,1117010369292337304),(1880,1117010368755073168),(1887,100954456558789183211757615),(1889,1558330690402746459),(1890,8486484144393913065499),(1891,842273747645841542),(1892,8486466127797655748697),(1895,5387097863744825597977),(1898,16980074653),(1902,102814740168732),(1907,1116995522328051832),(1908,203417369329699),(1915,1116993322700849286),(1933,1657453315397337192),(1935,1657424728094998582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16aa1f0c025088d 0x9403d43fb804a 0xffe0128b4e80f7 0x7320edc02503b5) (w 0x942d841cd804a 0xfbe01283ee8827 0xb2a1a6c0250699 0x9400542cb804a)) (q (w 0x3de01280f68017 0x3b208cc0250231 0x9406440ed804a 0x960128d908193) (w 0x7fc4ba849f1cbd 0x1782212c589037a 0x1d3c14f84bd08d2 0x109e07885e70a1a))) (q (q (w 0x70419982770621 0x4ec111873e84ef 0x110644383b9076a 0x2f92221c7570c49) (w 0x7ee1bb8bb303f6 0x3341db83b9145d 0xedc1d980dc819b 0x2d3416444479136)) (q (w 0xecc51242c992ba 0xc6c4ec44498772 0x1a643ce836f0db2 0x20dc44f865f0e72) (w 0x1b34316828d0776 0xc143cd86170546 0xeee45583b70772 0x22a418f8e0513b1)))) (q (q (q (w 0x2bb414f85d30776 0x86410e86170b72 0x17fc39f879b0efa 0x924625421d860a) (w 0x228c2d384488777 0x205c0cc87be889b 0x20c1648c7d0ff2 0x1c9437d874f04ea)) (q (w 0x74c22487750ee6 0x217414685ef1146 0xba429086fc8593 0x22ac3ec864d0736) (w 0x1df422c8aed0112 0xed41d985ff12d6 0x229410e88a50772 0xedc1dc83b50592))) (q (q (w 0x131210ec85d051a 0x25ac3ae845916f2 0xecc44e85ff0bce 0x1132164c3b7076a) (w 0xbbc16480c90ac6 0x87422088a510ba 0x33610e8887019a 0xf7422884d11825)) (q (w 0xc142ff899912d6 0x226c1db83b50766 0x17c40ee40cd819a 0x1df42c084510bee) (w 0xc142ff8a5312d6 0x3341dc83b50766 0x33606685f31146 0x121a0eec53303e1))))) (q (q (q (q (w 0x111a0f8c3b50766 0x20c0c980eb0222 0x336066887303e2 0x7c613b899d0651) (w 0x2ce210ec6910a9d 0x267400342c984ae 0x25614b80948767 0x4b214bc31503fd)) (q (w 0x2b5c0c0412d863a 0x26ac5a58180876b 0x6643e843b78906 0xae462d816a8773) (w 0x3c7c152c493054a 0x1abc48e859b0efe 0x9241e9887910fa 0x9cc0d081f71c5a))) (q (q (w 0x17fc4c189ef04ea 0x10bc14687bd05a2 0x1cb20fbc0cd15b2 0x6cc22e845f054a) (w 0x21f4129832b123a 0x20bc43c8b251106 0xb4414685ff13de 0x87a152c0cd085e)) (q (w 0x1c4c32e889718fa 0xbb421780b911e2 0x20c04486bb054a 0x8dc38e8ad903ee) (w 0x11a431241f78f7a 0xf5c2978502854b 0x9dc1d943d78c9a 0xece0418b0884ef)))) (q (q (q (w 0x11642628a8d0ea5 0xf76066894309be 0x6840d38e111089 0x1c1388d4e8883) (w 0x5be1d4816e888f 0xee2224c9210e21 0x193c1a3444d863a 0x14f42a944598ed2)) (q (w 0x334416445f877e 0x11ce066876488d7 0x1ab223ac0cd0d55 0x3343984489819a) (w 0x124606686a2891f 0x32b20d8c0cd0361 0x33408f4493819a 0x9b6066826c823f))) (q (q (w 0x290a252c0cd0c6d 0x3343bf44a9819a 0xde606683788957 0x8a224dc0cd0935) (w 0x3343114229819a 0x12b60358550819b 0x12ca0a1c1431a2d 0x2403a44af8bd6)) (q (w 0x92e125882680eb 0x25d41d682950d75 0x2212258c58d0e4a 0x2c4447444b3837a) (w 0x12ee475887f1126 0x12fe3dc8bed13c5 0x24a20eac28b03a9 0x25d43c4820106e2)))))) (q (q (q (q (q (w 0x80611b8ab31502 0x14342f3860d0f0d 0x1ce19180f100e6 0xc7c334860d05f5) (w 0x56c0a389d48987 0x1f143ae81f8898f 0x2264442880f0bce 0xc1c1cf885283f3)) (q (w 0x329c4ba43078392 0x22ec0cc8dab060e 0x7e421881111016 0x17cc47588e5161a) (w 0x4e400485f101be 0x57446484c700ca 0x64c0a3882902b6 0x134448641f98132))) (q (q (w 0x202c19688f0860f 0x2c5c31680aa89a7 0x14c1aa40ab9226 0x124435344df86a6) (w 0x38541d2835289c7 0xc142c686b10d6a 0x4744dc44ef8552 0x121e1ea8486823b)) (q (w 0x230227bc9e5091d 0x189227fc8c31372 0xed216cc2e505b2 0x2cba172c3950676) (w 0x1ee219dc4e1069e 0x65c41443238646 0x1ac2a943b58fd6 0x209c0cb87e88a23)))) (q (q (q (w 0xe04373808a832f 0xfc61f888288117 0x10560d781ad0829 0x279a28ac9ff1ba5) (w 0x43c0c7801f09d6 0x146427582e28a33 0x133a171c01f021e 0x64a28cc4cd12e2)) (q (w 0x1fa2171c10f05c6 0x16642178915033a 0xa415380db09d2 0x134417181930126) (w 0xa9e08783e511fe 0x63c189835d1c7d 0x146415381eb0d96 0xa9e1f2810f000a))) (q (q (w 0x43c0c78149131d 0x1bcc3f2451985c6 0xa340ce87d70fba 0x20c04d80db0276) (w 0xb8c0878bc30326 0x17bc09c851b8a32 0x43c1f284cf0906 0xa9e087818f054e)) (q (w 0x132c2a88759031d 0x14b445b43e5821e 0x25642a944cb8302 0x132c14682730432) (w 0x604041858d0df6 0x2a6445e8a468997 0x4ec0148083021e 0x43c1468bf50136))))) (q (q (q (q (w 0x4ec265858d0df6 0xa9c01583e50136 0x26e0878193116e 0xeac17c834b0fad) (w 0x9be137819d063a 0x9bc13a819d0b15 0x8dc38e803b02aa 0x9be2c6870d0df6)) (q (w 0x187c28d82190ba1 0x20c5ed813904e6 0x9bc0c9853b031e 0x10f4153858d0df6) (w 0x119c21988e10a32 0x4ec14680db129a 0xb8c04d810f069a 0x195c3f4434b9786))) (q (q (w 0x2ce4268819d0fc6 0xa9c0c9806b083e 0x340c1a5809b01b6 0xb8e1718bc3021e) (w 0x13a427082dd0ce5 0x26fc2418025076e 0x340c1a5845f05c6 0x26e08782a70136)) (q (w 0x46629881190aa1 0xfcc1da872b032d 0x148429582cb04ae 0x65e06d85510aaa) (w 0x1384012839b0425 0x44408c8045032e 0x4644ea818f0202 0x1140c781010222)))) (q (q (q (w 0xec09880c8804b 0x31ec0ac81af0e76 0x9409c815d0296 0xea012c9c70136) (w 0x31ec0ac873b0262 0x26c09c815d0296 0x1160128483138e 0x26c39d81990535)) (q (w 0x38ac10940c9938e 0xfea064c0c912be 0x257c2988aad01ee 0x9423d80450192) (w 0x11620380ae804b 0x11a064c9d5101d 0x11e05780b1041a 0x1542058c145058d))) (q (q (w 0x5aa045c1810116 0x40408d894d0946 0x6042a8808b0426 0x4660ce87d68117) (w 0x13ac0a380790675 0x155c275808d1d9e 0x1e604d853f1a5a 0x2362aa84eb0425)) (q (w 0x1e60468079077d 0x13ac4af80a912b9 0x6d40ce80db0812 0x34b404d800f0372) (w 0x2a64af86bc811b 0x164054853f0115 0x1e404681471b7a 0x59406b811a80f3))))))) (q (q (q (q (q (q (w 0x4044ae818f00be 0x1e601280790426 0xfc73581b90681 0x129c369847f0266) (w 0x22bc04d82571676 0x13ac2aa810109d6 0x209c3958828807f 0x14841a789d50332)) (q (w 0x1444274845f0aa6 0x22e01f80db0aaa 0x6d40cc83991821 0x254c04d81b9036e) (w 0x2a608489ea811b 0x27c449785d11c41 0x6dc0da8977051a 0x6bc0d588350372))) (q (q (w 0x20c04b813b0152 0x26c12b8395011a 0x369c0c080db08b6 0x9401f808b08c6) (w 0xe742a8402580f2 0x118c0c084650be6 0xec18e81268117 0x39ac73989d501b6)) (q (w 0x118c0c083950012 0x1e4012808b0276 0x22c5478b3a8117 0x1e423182570302) (w 0x60403b80468117 0x26c4e7855509ce 0x1e4012808b011e 0x1de04388f0804b)))) (q (q (q (w 0x1e640783a50eb5 0xa0c043c2810275 0x236357848e8117 0x199a054c0fb041d) (w 0xdbc1b140fb8c76 0xec07589d90a1a 0xc74012818f0222 0x36c0c781110076)) (q (w 0x63c14680610202 0x273409d815b0322 0x257470f4109804a 0x6e40da81b7033a) (w 0x33044e6800f013a 0x263a04dc09b004a 0x26c012803f02a6 0x152468040258212))) (q (q (w 0x26e0dc8414807f 0x23aa04ec5e30cf9 0x148431686930d1a 0x5c1cf410986de) (w 0x15439f4127802a 0x8bc09d405380a6 0xbfc14f85da80ab 0x231a098c1d30712)) (q (w 0xdcc4c841339852 0x266426184bc828b 0x109a0c0c9090d62 0x6040994197863a) (w 0x1c740fd41339332 0x6062ca8973046e 0x5a40c641b58e26 0x63636a819e82d3))))) (q (q (q (q (w 0x21fc0cfc3770849 0x7ee43c882f10e2 0x1daa00cca2d0031 0x1ea106c55f0912) (w 0x15c4300420f8bde 0x88c4c8422f8ade 0xa6e23a86ee8503 0xdcc1b882930031)) (q (w 0x7fc15c842e854f 0xae640983750962 0xa9c0c542c7810a 0xb2e0d08da4854f) (w 0x14bc1e48b5b1875 0x126c1d2866085c7 0xa3432c828908ba 0x225c44988990baa))) (q (q (w 0x8dc3da8789111a 0xd0618f80768677 0x237c46588450501 0xc7c17682a68503) (w 0x211443e82a907a6 0x1ac411b871d1196 0x94c09042a7860a 0xcac1d18d5f0c0a)) (q (w 0x200c090c59b064e 0xd2e19687ff0fde 0x20841a6c3cb1509 0x203440e8120869f) (w 0xd2c1a7834d06c7 0x72450a434f8b66 0xf3c23489e3142e 0x40828be70992)))) (q (q (q (w 0x17742ef81b308e6 0xc5450e89d30656 0x1e6c333856518ce 0x134438e87a514a6) (w 0x1c0c11b83050b36 0x18bc44688331122 0x1ef40908ad8820b 0x1e242d985f10276)) (q (w 0x2ab4757432b846e 0x150405c815304ae 0xed621b8b7c873b 0xede35787a10c85) (w 0xefe40180b90fc5 0x1ee201bc4d1006d 0x15c434543c989a2 0x297419743e58ae6))) (q (q (w 0x2a8c463432f8906 0x135c30543f391c6 0x3ea1fdc025003a 0x226207dc3270c7a) (w 0xc9e3eb87f70172 0x116c3dc83a90c09 0x1504542855309a2 0x186411f44098b36)) (q (w 0x5aa11fcb4b15ea 0xa4c1d8441f8ca2 0xccc15944278636 0x2740f783008567) (w 0x7be19b8894813b 0x10de49985f105b9 0x120c32382251511 0x117653c8580844b)))))) (q (q (q (q (q (w 0x606467818111d5 0x2f0222fc6a111c9 0x2c8c3d7846388d2 0x2124399885488e7) (w 0x221223ac1a3034e 0x1c5419e447b8e82 0x88c411447f8aa2 0x123e324899a8913)) (q (w 0xcf2251c0730fed 0xcf623f83ff09f2 0x11fe2a98aad08cd 0x11aa0d3c1a70419) (w 0xaac151811d07b6 0x277c17f89dd0b3e 0x21c4448888d03a6 0xc1452986b11126))) (q (q (w 0x8362e38628823b 0x1fc4488aa31115 0x22442df87d680ff 0x1fdc191889687b7) (w 0x39461e43239122 0x9b43b740e581ea 0x107428f44a7987a 0xe2a20ec00902ba)) (q (w 0x4c406e438b8906 0x9e414381a701ea 0x16cc0e983d50712 0xc14529858d0e1a) (w 0x1da4750893284f3 0x101620288268987 0x1fac3e683570fb9 0x132e05c83da86af)))) (q (q (q (w 0x1cba039c4db00e5 0x222419144cf88c2 0x22445a388968647 0xc145298b4689af) (w 0x13842df87e889c3 0x144637b882089cf 0x22643eb84610d91 0x36ac15788c88a33)) (q (w 0x33343bb42af8fd6 0x13a4256451b8fae 0x222425188968a3f 0x3f401e823a8947) (w 0x128e2518000807b 0x4ea0efc1df0275 0x9ac12041e783ce 0x8e611c813a8483))) (q (q (w 0x4ea0f4c1e90275 0x25c09d40998132 0x9f613e813a812f 0x4ea13dc27b0275) (w 0x9ac39b40df81be 0x149e3aa813a8a47 0x4ea295c26b17f1 0x355c09d452d9a0a)) (q (w 0xce019813a8a67 0x4ea105c20b0275 0x373409d45359a6e 0x15266e0813a8a7f) (w 0x80a2a6c26b1725 0x9ac541420384d6 0x157636f813a8aaf 0x8a2b1c9bb0275))))) (q (q (q (q (w 0x9ac56f402384d6 0x15ae135871e8acb 0x42a29dc26b0a75 0x315409d410b84d6) (w 0x35613580d48aeb 0x5822bbc26b0b85 0x9ac0f6416184d6 0x7860f0813a83db)) (q (w 0x4ea2bcc9690275 0x9ac4d7457b9caa 0x163e13587d28b07 0x1e022d0c26b1361) (w 0x36fc09d45a584d6 0x316062813a8b57 0x1d3206cc0d90275 0xd0c09d426b84d6))) (q (q (w 0xdee1bd813a8687 0x4ea005c00b0275 0x3a409d45b1939a 0x25604a813a81d3) (w 0x4ea0fcc1f90275 0x7bc09d45c39a06 0x10de21b813a83df 0x4ea02ec05d0275)) (q (w 0x9400e413b9bae 0x16a420f8678803b 0x63c4a78190883f 0x148459945c5804a) (w 0x12f2285c50b0b8f 0x3c414f862d054a 0x104579850f14e6 0x179c3a782370f4a)))) (q (q (q (w 0xdc41db42a5900a 0x7fc3d282930522 0xede18f823707a6 0x294c14381a70711) (w 0x69e2c683050e1a 0xd440ca80830b79 0x150401b43518272 0xbb412a4037950a)) (q (w 0x1f5c2cd83ea8a1f 0x6641df43eb9122 0xf241ca43bf8336 0x143c00e84e70793) (w 0x281a2dec255063e 0x2a142a0869b09a2 0xefc62c882106de 0x8dc38e831f0b7a))) (q (q (w 0x3021dfc2550a1e 0x106411f869d0c32 0x14bc57a85e31696 0x145c16d820c8183) (w 0x1284341869b1ba2 0x304166816b1c9e 0x3b40bb8551155a 0x222412240c18a5e)) (q (w 0x5de00e80250fee 0x83644c862f19fd 0x74c25a8a1711c9 0x83466b82a91c2a) (w 0x1c3411b87a5109e 0x8fe182879b0b1a 0xd4422b8221034d 0xbf407580f509ae)))))))) (q (q (q (q (q (q (q (w 0x163438681d305f2 0xc7c11f830514a6 0x741df82550b66 0x282447241a78a1e) (w 0x1c7418f81a71122 0x69e12a83bf046e 0x29ec1be82570fd1 0x2a04413836f052a)) (q (w 0x8dc38e87d103fe 0x2abc1ce84e6847f 0x29ec22d8b770ba6 0x7dc00e8123150a) (w 0x1e2447182ef04aa 0x157a1a8c1a7046e 0x5c17f8a250552 0xa1c36d849101ea))) (q (q (w 0x9d4110801d04c2 0xa346d2871318b2 0x23c41bb82551c5a 0x1bec3868a5306a2) (w 0x8dc2c683050e3a 0x214444b85b305de 0x5e0d388e311ae 0x19ec33c82f31afd)) (q (w 0x274112806a834f 0x68c07a8492813b 0x74c49582ff050e 0x24ac02783ba8443) (w 0x89641988910f46 0xdcc11088451cad 0x2b6416882250552 0x1c7414687bd084e)))) (q (q (q (w 0x163438686fb046e 0x184a110c3050f36 0xa6a179c5730ada 0x68c124822d017a) (w 0xbe417e804f0026 0x74c3d1892b19ae 0xdc40e58e56817b 0x2114154837319ae)) (q (w 0xa3462c80bd1122 0xa3405e8c58845b 0xa6e27481a6817b 0x2b6411083150082) (w 0xc5c11242f985de 0x2b6414687bd084e 0x1bec11b871d111a 0x197c17c42258b1a))) (q (q (w 0xaa4182879b05e6 0x95433f85b3044a 0xc5411942f9802e 0x8c405e851b04ae) (w 0x8dc38e85b31122 0x9542c6870d0df6 0x4c2484351802e 0x74c3d1828705fe)) (q (w 0x68c10d8e570d4e 0xc6c18b84df06a6 0x74146822d074a 0xd44009c2a905e6) (w 0x19fc32f85b305f2 0x1c3437d82370e3a 0xc143cd858d0d6a 0x8c217cc01704aa))))) (q (q (q (q (w 0x70c089893b0802 0x5c17c864715ea 0x2b6c2cc88628227 0x13241e784690b0a) (w 0x1c3417f80eb099a 0x13c41828a530b1a 0x202c0e982f98082 0x1efc18a88e50442)) (q (w 0x197c1778ad90e26 0x1e6c17982370e3a 0x8941a8c2a9060a 0x8dc38e801286a7) (w 0x163435a870d0df6 0x23ea1bec3050f36 0x13a425b85510dca 0x3d426f84908777))) (q (q (w 0x98613082ff050e 0x95408985b306a5 0x16740464287802e 0x18142ef85dd0c6a) (w 0x148422d868f0d1a 0x1fdc27e85510aaa 0xc741d2831b062e 0x224444c80bd051a)) (q (w 0x1e2438e8833111a 0x1c3437d82370f6a 0x105c4ff408d8b1a 0x200c13684fd0aa2) (w 0xc5c0e981d10366 0x143417f831d0636 0x68c10d8139175a 0xdf41bb86a1101e)))) (q (q (q (w 0xa1c04682a905e6 0x1634182870d0f36 0x197c2d982ef04aa 0x1ef2046c113002e) (w 0x95408980ed13aa 0x9e428f80408437 0x1c4c12a82ef11ca 0x16cc12a82250436)) (q (w 0x86e04680170226 0x72112c27911c9 0x1924408428784f2 0x156410b843909fa) (w 0x22441ed838907c2 0x9541828a53003a 0x23400b82ef0436 0x66427e88028637))) (q (q (w 0xa1c20b88210aa2 0x200a1a9c25501da 0xe042a884fd04f2 0x9bc4a083151c0e) (w 0x1c741f082c1051a 0x95418d8225046e 0x23410d801d05de 0x2302137c0170226)) (q (w 0xd4c13782870a22 0x44c12a831b044a 0x5c10d801d011a 0x14b4736871a802f) (w 0x44e4ea89e8811b 0xdc40fa81a10031 0x7fc5408cd706e6 0x1e6c179858d0e1a)))))) (q (q (q (q (q (w 0x154200cc2a9060a 0x7d61e580b90086 0xb9c67980cf02c9 0x86e01282130a92) (w 0x16ac2968e6d12ed 0x63c2e1843a844b 0x9be2d580eb01e2 0x9e6414819b0fd5)) (q (w 0x7d2143c9051035 0x81c4a041f5869a 0xddc392870d0d6a 0x3d40e882fe840f) (w 0x91c20f867a85ff 0x5e2f78016848f 0x1ef421383170249 0xf0c0ee412595b2))) (q (q (w 0xc6e15388e283bb 0x2fc148837109c5 0x2a040ff81a103ae 0x16343868cd71c2a) (w 0xc143cd82a905e6 0x2fe11b871d084e 0x52c06441a1844e 0x3ac03c40c98272)) (q (w 0x75e0c981910272 0x376a1a6c01705c5 0xa44610435386fe 0xd4c0ff8975062e) (w 0x22641318aed00ae 0xf8c4498427069a 0x8dc38e888d1122 0x98e00b85950ef6)))) (q (q (q (w 0xd4e402844d1045 0xdf647288b30fc5 0x16543bd83410341 0xc143cd855b0c2e) (w 0x25da1bfc2a9002e 0x1544683852106b6 0x1c7427e857b0276 0xc7405f43898f6a)) (q (w 0x16543bd880b044e 0xc143cd855b0c2e 0xb4c23e43a58552 0xdfc1c483a5025a) (w 0xb9c0c0823706fa 0x98c00b834d0192 0x17ec283869e84c7 0x13c62f84550a42))) (q (q (w 0x11dc316822900a6 0x1d0c30b86130932 0xc143cd85e70eba 0x175c2ec85d31bba) (w 0x16543bd84110b72 0x115424b84aa8453 0x14c0278c5f098a 0x8a41518c210d5e)) (q (w 0x377420885b90bb2 0x1dec2f3875d0e86 0x224444688330b2a 0x98c445889307c6) (w 0x5c11b871d084e 0x13c1c98898809f 0x1dec44888931116 0x13e13180170b2a))))) (q (q (q (q (w 0x1ea029c4e91511 0x7fc09586f506de 0x1c741778a11144e 0x4aa03dc017046e) (w 0x13a40d38a85062a 0xfb40b8412b802e 0x134424e83dd0aa2 0x1f1c07880f301ea)) (q (w 0xf545518471199e 0x1ec32f812b0082 0xbbc42488df1186 0x179c3ae874f0e86) (w 0xc143cd82a905e6 0xc7c0d0407b802e 0x1dec36c879d0c8a 0x1c7421382f30b2a))) (q (q (w 0x1e6c2ad8617046e 0xdcc1b882a9060a 0x68c6ee883c8257 0x62c077880e8343) (w 0x163435a82370e3a 0x68409582a9002e 0x16543bd82ef0636 0x272c2cc896c81df)) (q (w 0xf5405f8581062a 0x14c0208797044e 0x185c30984690c5a 0x1e6c52982ef0ab6) (w 0xaa42ca877b060a 0x15444e8817880a7 0xa6c401804109fa 0x644608315063a)))) (q (q (q (w 0xbbc03d80ef00a6 0x19fc15483050f36 0xc6a00cc263009e 0x6ea03dc2ef06fe) (w 0x2394460837d0632 0x1ec1dd80530082 0x64131818105de 0x277200cc04f002e)) (q (w 0x1fc1ea879705ee 0x5c44888931116 0x249c2308748809f 0x20c04b80538a8e) (w 0x13c154807b83ae 0x1e6c2f3874305c6 0x740128017060a 0x287410640bf8032))) (q (q (w 0xf8410b40ef912e 0x13c12f87d707de 0x224c44c85d501de 0x8dc3d2878905de) (w 0x7400b83050f36 0x2eb2027c0bf0032 0x1c341a08e150192 0x5c05f804f0b1a)) (q (w 0x237c58487e481df 0x239458487ea8257 0xea418b812b06f2 0x20c0758e1508ea) (w 0x3240eb82e7031e 0x163438680ef0cbe 0xc143cd82a905e6 0x6400e80bf009e))))))) (q (q (q (q (q (q (w 0x13c154807b002e 0x1d0c00c8025003a 0x5c182879b0bce 0x1b6415589f68033) (w 0x3694124812708d6 0x167c71b83171a5e 0x224c56c81d30b36 0x223444883e313be)) (q (w 0x8dc38e82ef1066 0x1e6c529858d0df6 0x13e00c8017060a 0x8840e9831505f1) (w 0xbbc46f822d100a 0xbcc38682370e3a 0x64027879b0552 0x5c2c686fb060a))) (q (q (w 0xbb43df88e90cbe 0x5c00c82370e3a 0x150c1d18cd680f7 0x2fe154844503a6) (w 0x174c136853713fd 0x369443781b303a2 0x276c1468ad9084e 0xdc41b980bf054e)) (q (w 0x27e422282cb06de 0xaa4179807b0446 0x1e2438e82ef009e 0x163438686fb046e) (w 0x19fc00c83050f36 0x185c16786cc809f 0x3cc6d284b908d6 0x74c512859f01ea)))) (q (q (q (w 0xf8c4ef8893023a 0x1bec177888d1122 0xc143cd8a530b1a 0x2f203dc019002e) (w 0x1c7446f8013063e 0x1ad438686fb046e 0x5c182879b0b1a 0x7403d867f0032)) (q (w 0x2ef42774013809e 0x4c05ec22313f2 0x64027801d00f6 0x2bb42258d2e8027) (w 0x224c44c81d3144a 0x163437d889107c6 0x16543bd830514a6 0x13e0098019002e))) (q (q (w 0x1c7417783510975 0x4c00c8017046e 0x2fc22f407b809e 0x7205fc2a90446) (w 0x81c1bb81d304c2 0x212447588df00f6 0x13c15482f3017e 0x1ad43cd80190026)) (q (w 0x163418286fb0e1a 0x664b28013802e 0x15c07985b701c9 0x1d7451c807914aa) (w 0x11c47748c3d0bce 0x13e182879b003a 0x91a02bc1a30595 0x24c450e83151762))))) (q (q (q (q (w 0x21ba03cc2370e3a 0x1e444c85d50706 0xbb43df83170fee 0x224c14689310f7a) (w 0x4c2be82ef1066 0x6411b87890e3a 0xa345134079802e 0x8dc38e812480f7)) (q (w 0xc143cd82a905e6 0x2fe2c686fb00ae 0x124406181730d31 0x21bc0e8804d0ba6) (w 0x24c46d289390d4e 0x1e2438e828d084e 0xc143cd82f3046e 0x88c2c686fb00ae))) (q (q (w 0xdcc1b8836f13f2 0x2fc061c2a9088a 0xbb406140bf8cbe 0x8dc38e82ef00f6) (w 0x4c2be867f017e 0x2fe03c80170032 0xaa417981b511d5 0x3562061c3050f36)) (q (w 0x23241a0880b0a62 0x36940d981d104da 0xdcc21389310f7e 0x111422786a106e2) (w 0x15c061822313f2 0x1e415482f3017e 0x1ad437d82370e3a 0x64182879b0b1a)))) (q (q (q (w 0x17f42514079802e 0x148405c80f10aa2 0x11c442387d7064e 0x224c171888b08da) (w 0x179c3a7874305de 0x19fc03c801d004a 0x138a05fc019002e 0xdc41b980f30396)) (q (w 0x13602684ef1b4a 0x1e6c46184a7009d 0x24e2027c01d060a 0x88c4fc8445009a) (w 0x1bec14682e3009e 0xbfc182879b05e6 0x5c2c6870d0552 0x15f402b80bf003a))) (q (q (w 0x642c686fb0026 0x13f42aa401380f2 0x126a026c2c1042e 0x28745f882890852) (w 0x175422d804d112e 0x224c44c828d0cb2 0x1ed43c482ef111a 0x15c0098079046e)) (q (w 0x6400b858d0df6 0xc747208804809f 0x1c7472483150682 0x13c0098017046e) (w 0x640278079017a 0x1ad403c804f02de 0x4e00c858d0e1a 0x1da426182db0ca5)))))) (q (q (q (q (q (w 0x66009801705de 0x13e00c896505b9 0xa5444883c90fad 0x225c50e83d312ca) (w 0x65c3fb407985de 0x134427484fd0082 0x2f600c82dd03b6 0x5c00982ef00f2)) (q (w 0xe6463c87c480f3 0x37c46a814b02a6 0xa544ea87d705ce 0x1c7444b83d30316) (w 0x1f5a05fc2ef046e 0x10944ea83e104be 0x8dc3c480bf0cbe 0x175444688330026))) (q (q (w 0x5c44980791132 0xbb405e889680f3 0x1e400b801305de 0x116c16089d4817b) (w 0xa34449875f0f7a 0x5c17688971132 0xc9a03cc079017a 0x225c08b859b1d0e)) (q (w 0x8dc00c81770f12 0x19fc4b282dd1122 0x13da05ec079002e 0xfec6af87b70c7a) (w 0x225c50e859b1bea 0x1e943c4888d1066 0x5342a840bf846e 0x2fc026825708ca)))) (q (q (q (w 0x21d406e84d1092a 0x97c3eb854901d6 0x1754177889107aa 0x8dc3c488931132) (w 0x1e400e8017017a 0x132c19140bd92ca 0x2f400e80250032 0x2fe00b82dd00f2)) (q (w 0x116c6b0804d112d 0x8dc2ea875f0f12 0x224c44880bf1132 0x2f41468079002e) (w 0x11842da8454817f 0x30e0ea825f0112 0x1f5c05c820f042d 0x28744ec836f0186))) (q (q (w 0x2fc05e828d1126 0x163437d82370f12 0x1e417785e70e86 0x30c3eb40bf802e) (w 0x1d0c05f804d04ae 0x16342f387890df6 0x224c009864d046e 0x2fe05e8079002e)) (q (w 0x1d7c22d804d0675 0x2f414680bf1132 0x5c419889300f2 0x2f62cd83b680f3) (w 0xa543f187df0f9e 0x5c02740bf87a6 0x236c6dc83b68193 0x4c1a080771766))))) (q (q (q (q (w 0x5c11b871d08ea 0xd0456c40e580f2 0x4040548e9081df 0x218439d40a98716) (w 0x2e4683813b001e 0x1d8208ec52d01da 0x2fc21f80b18162 0x150433f80b9038a)) (q (w 0x25942d58a8514f6 0x49603c80130a5a 0xbbc05f89370961 0x259433f81250172) (w 0x2f205fc01300f2 0xdc4ed881d101a 0x10bc0ff87d1047e 0x259411b871d017e))) (q (q (w 0xbbc009867f00f2 0x39201bc017009e 0x67a027c03712ca 0x4b41f288050fde) (w 0xc542c340bd86ee 0xd6c11289d503fe 0x1c7427e85510a42 0x1faa05fc2370f6a)) (q (w 0x202c1f0831d11ee 0x8dc3da80bc81cb 0x202c0728112817b 0xdc03c80bf017a) (w 0x4c027865f002e 0xa340ea8a5a806f 0x23e42c686fb0172 0x8dc38e807b0446)))) (q (q (q (w 0x5c01b807905de 0x13e00b803701de 0xe6c05ec36f0b1d 0x76c27c81711032) (w 0x193400c82dd017f 0x5c01b804f0026 0x13f470383f481cb 0x202c18a82e10582)) (q (w 0x1c4c3df8ad913aa 0x8dc38e80790f7a 0xde0728037009e 0x1faa027c48f1021) (w 0x86a072c8eb0186 0x2e41ce82571876 0x10fc20480b081df 0x29ec2d5847f011a))) (q (q (w 0x208a058c52d0a82 0x1f8a089c7e50336 0x1cbc41041258e5e 0x49600e81250336) (w 0x116c4ad81710aa5 0x2c41438113024a 0x259411b8789023a 0x84c2158eb0823b)) (q (w 0x3bc08e8127804a 0x4c064864d00f2 0x3261778037002e 0x1d8c3c7804b0455) (w 0xb9c37080f90272 0x1bd407d86a70a92 0x39241bb8a0b0522 0x1c7423a88cf11d6))))))))) (q (q (q (q (q (q (q (q (w 0x12e11b87b50f4a 0xa7c06f841310a5 0x152407580f90a1a 0x3be01b80250026) (w 0xa4414a818d0365 0xf944a08a0b01f6 0x1c740b3822506ee 0x47608b87b50f4a)) (q (w 0x1f341fd85290199 0x27641f2849f052a 0x9e40de858901f6 0x12c077811d13aa) (w 0x1e423a83410a5a 0x1e943c4871d00ee 0x32401b82370f6a 0xbbc152404b802e))) (q (q (w 0x214c289839a819b 0xa7c06f86a50b76 0xb9c07580cf0a1a 0xdc01280130a92) (w 0x1fac0ce880a819f 0xfb429084a881df 0xf945508eb108fe 0x12c06780ef06ee)) (q (w 0x1e423a8341004a 0xdc11b87b500ee 0x13a025c0170192 0x1ffc1bc404f89fa) (w 0xc7402783531016 0x33c18a83a9062e 0x12c32f801307c2 0x5c23a82370e3a)))) (q (q (q (w 0x1de064803700f2 0x9e2067c6f51c91 0x18b449a40fb844a 0xddc0de868d019e) (w 0x13f42a8852101f6 0x139208ec7b50e3a 0x250428685d50542 0xf9423a871d019e)) (q (w 0x33e11b87b506ee 0xea418e8a511009 0x9bc160845b019e 0x1dc08e821301de) (w 0x4c025865f00f2 0xdc00e82370f12 0x2ca025c0170192 0xdbc041862d187e))) (q (q (w 0x316420389390a96 0x1404091835309a2 0xe7412b8395085e 0x1c7401282ef0172) (w 0xa342c686fb046e 0x38c0e240778c9a 0x150453d8a8506de 0x23a40898c59019a)) (q (w 0x8dc38e80251422 0x29ec071847e8193 0x30c3e640cd8a82 0xdbc1ba80cd019f) (w 0x24e4752831f18b2 0x1e403b80c9051a 0x1c742f387430026 0x163437d82370f12))))) (q (q (q (q (w 0x1de0258017006e 0x2ddc27c85d3039d 0x8c416e845b03b6 0x4c03b80190c8e) (w 0x5c02582370f12 0x143405d861c8033 0x1cfc028811f0922 0x1abc353876b038e)) (q (w 0x24e46d280150396 0xdcc46d8e250a86 0x31644a08e4906e2 0x1c7403c8013051a) (w 0x163437d8057046e 0x5602580170032 0x14600b80190682 0x13c40582f106a5))) (q (q (w 0xbc4402407787c2 0x1c7403b8e4101de 0x5418a831d046e 0x6403c8013051a) (w 0x1440258017006e 0x5608c87f68027 0x130a00bc5ab0119 0x116c2a3401985be)) (q (w 0x12e07d80ee806f 0x2012028c45b0e5d 0xa1a027c7e5009e 0x1444454077824a) (w 0x744498891009a 0x1f940ce8804809b 0x23ac37a847c80a3 0x2361e381dc80f3)))) (q (q (q (w 0x2ee3eb89d311ed 0x3692064cd6f1a41 0x1c62071cad9061e 0x25e410b40fb81fe) (w 0x1bec1b881448233 0xa342c687bd15b2 0x47e3898976823b 0x472092c1070f55)) (q (w 0x390208ec3750912 0x43439e412d8672 0xdea0a2c00503ce 0x5360888a8b18f6) (w 0x23120a9c0ff0a91 0x44439e81e9029a 0xa3438c414d80ba 0x82a0b3c1110106))) (q (q (w 0x5be53383470486 0x3c7c4e283951109 0x1e243da852106ea 0x8dc16388130b36) (w 0x21400d887d1106 0x5320b9c01310e2 0xa644e941779516 0x225c08283eb1132)) (q (w 0x209c14a87c8820b 0x246c55d41798fd2 0x22cc47841818bfe 0xdf403c81810fd2) (w 0x4082825505c6 0x21d20c0c17302ee 0x41c0ae871b1ade 0xb9c0a980eb021a)))))) (q (q (q (q (q (w 0x5dc00081810a92 0xa543e6418182e6 0x36c05d8a810772 0x35c6d783151b8a) (w 0x328c2a488c50eda 0x1c940b9805d0222 0x1f5a02ec1810b1a 0x2ee44b889119ca)) (q (w 0x166c12a8abb1e35 0x62e2ff891b13de 0x1fa40c6cba31611 0x200a0c5c5490316) (w 0x25d419689db002e 0x238c3f182951502 0x243200bc5490316 0x159c1ea83f31d92))) (q (q (w 0x5c07580ff0317 0x179c3a7805d0002 0x2df200bc1730302 0x153c37284dd08c6) (w 0x1e6c27484730782 0xd6c442405d860a 0x1c743da85210a5e 0x21c4210823700ba)) (q (w 0x4c274817704aa 0xc94516405d802e 0x2a044ba81d904a6 0xa54230863904be) (w 0xad417387f70fae 0x24642cc859f02b2 0x27741f181c90b02 0x223443883d504aa)))) (q (q (q (w 0x25ac4f780131066 0x11720acc5ff1236 0xf5412a87d10842 0x4c042801b1026) (w 0x163439285ff1236 0x162430680dc82e7 0x27544bb83d50e22 0x52c0ae82e30ec6)) (q (w 0x3ac08681070272 0x3da06ec54905ce 0x2ab42a98dc5078e 0x3de298814b08fe) (w 0x19c40198125001d 0xf9c024808308c2 0x292424384510a9e 0x249420584330782))) (q (q (w 0x264c6e8808d0dc6 0x17fc4b589ad0a5e 0x41ea825503de 0x17e4252404981ee) (w 0x1f7c3e687eb0b3a 0xa4c14882950b02 0x275403c89750ab6 0x11041ea80f70092)) (q (w 0x5640b9825501ba 0x17fc3be891b0002 0x5c02e82370f6a 0x41c0ae871a8093) (w 0x1762a482e7021a 0x23614a89db12e9 0x21f402e87e301ee 0x1f52024c0130092))))) (q (q (q (q (w 0x25d44428295072a 0x21dc4098375085a 0x4c43880850036 0x163435a82370f6a) (w 0x20fa02ec5e70eba 0x26b40fc40dd9546 0x3a74141800b08fa 0x403f80dd00b6)) (q (w 0x3ac08681070222 0x1524173809702a6 0x5c0f785e70e9e 0x1f40848268824b) (w 0x2ce410e839f04f6 0x9740e4893d0782 0x19d41e783f704aa 0x195445e80d70916))) (q (q (w 0x259c571898d099a 0x246d782b3001a 0x1ed4274814d0222 0x2a02006c1ef046e) (w 0xa5474384d114f2 0x1e2444587d70f8e 0x3ac0c6407d846e 0x36bc2d580dd001e)) (q (w 0x4fc22487d08213 0x5663ee87cd06ea 0x166418a87ab0ced 0x2c247438a810106) (w 0x1e2438e8159052a 0x1f720b9c07d046e 0x3ac551881b10c2 0x1f40a2810902e6)))) (q (q (q (w 0x174092800d0002 0x12400b85e70e9e 0x15240468158801b 0x21f40a681111b5e) (w 0x163439288910026 0x25d420684f680bb 0x131463684d509b2 0x4e440189db097a)) (q (w 0xb9c0a983e101d6 0x2244009887d0a92 0x163439288cb108a 0x1f62f3875d0e9e) (w 0x80446f83d102fd 0x1f8c14a846104aa 0x17400089d100fa 0x230442288910cbe))) (q (q (w 0x3600b8049001a 0xb2200bc52f07bd 0x140a024c86500d6 0xb640b7405d8c9a) (w 0x388c650832f1102 0x19c24181110236 0x14bc25940678026 0xae443f83750a42)) (q (w 0x21c404282551026 0x57477b407d8026 0x4262a482e7021a 0x274c1668a490a7d) (w 0x166c1f58519062a 0x22c408488971126 0x3403e825505ba 0x14d421887ca8237))))))) (q (q (q (q (q (q (w 0x166c0558e8709b6 0x27bc3d2874f02f2 0xb742ff82370bce 0x4ec2fa8ef68157) (w 0x4055811a824b 0xb7445881250212 0x34033807d04aa 0x19c04687e280cf)) (q (w 0xb744588109024a 0x19e006807d04aa 0x22143b4852f0031 0x6632f801303f6) (w 0x1f3c3ef819f0fd5 0x57417386f50fae 0x7fc14a83150a7e 0x3b400b89d512ea))) (q (q (w 0x37c45882550cbe 0x19c12a80df0032 0x148445a4017801a 0xae42f38411027e) (w 0x95443b887f1026 0x5c0098871010a 0x19e08685c28033 0x1f66d785ab1dee)) (q (w 0x44444489d30cd5 0x2ec2cd854902a6 0x2ca046c8971122 0x95c0b5800b080e) (w 0x25c326884d072a 0x37e14f88528167 0x2a8405989d50e22 0x41c088813902ca)))) (q (q (q (w 0x9542a482e702a6 0xcb4413410980fa 0x36c14a8a811076 0x1c9408880a902b2) (w 0x8dc3d2808d0b1a 0x3400b85ff13de 0x3b1438840a98032 0x214c055829f13b6)) (q (w 0x23416e80a90002 0x17fc4f782370f4a 0x6400b800d04aa 0xebc14a83568153) (w 0x1ad439289d500f2 0x1d7411b87b50b1a 0x371422c40798bce 0x270c15e88d5040a))) (q (q (w 0x42403c80a90d0e 0x1e94046807d05ba 0x9542ff89ef046e 0x6600c8017001a) (w 0x1c44442829f0ed1 0x204c1ba865f03f6 0x4fc0098871010a 0x95443b881305ba)) (q (w 0x340098871010a 0x25da054c019002e 0xcc316876317be 0x100420185210cea) (w 0x5ac23f8a8507ee 0x39c1b78d310386 0x35e418a833903fe 0xf842d582c10a7e))))) (q (q (q (q (w 0x8dc3da82551b5e 0x17445381428067 0xb7421b864d07be 0x1ca404340ab84aa) (w 0x16c0328d55015a 0x21e04c82e702a6 0x21c14a80790fad 0xa0c18a86870a7e)) (q (w 0x2ac4ea897503fe 0x95416e817d0066 0x640548017001a 0x1c6c3978000801b) (w 0x19c3b18d3b107e 0x36bc2d582c108b6 0x21451a8812802f 0x3400cc01310e2))) (q (q (w 0x47c05c80c88067 0x38cc3b08001106a 0xcc74d8e2b1cd6 0x59c0c94079801a) (w 0x21e00680330222 0x3dc4138abb06c5 0xdf41a782808133 0xcc009809911c6)) (q (w 0x260c11b878908fa 0xdcc16885ff1236 0x163c1ba80870002 0x1634006828d1502) (w 0x3bda03cc079020a 0x3a6c71580879c66 0x274c04480fa8133 0x2ec1f587d70f2a)))) (q (q (q (w 0x341468033112e 0x4441978dee8153 0x1f34230891c8157 0x163c1ba80f7104e) (w 0x14740318c528193 0x14c40a58af90bea 0xa34064803281f7 0x3046f740c9801a)) (q (w 0x2ac05480c906fa 0x3401980790132 0x6b40a08ad880f3 0x3a6c7158e330352) (w 0x6a4088841c8157 0xb14730830d005a 0x26b42978def1032 0xc541b789d515a2))) (q (q (w 0x3542d2858f01ee 0xcc00680790156 0x274c444894880f3 0x92a055c8971122) (w 0x3263de8ad906ea 0x23c73984310156 0x38cc2ab8ef71cd6 0x482055c00d0066)) (q (w 0x17fc4f7837d055e 0xcc142800c81ab 0xcac06689da8067 0x15c75f80d51bde) (w 0x260c4b5836f045e 0x17fc3de8ad913de 0x340548713051a 0x1e405580330002)))))) (q (q (q (q (q (w 0x8c411982568003 0x1ef456c89d5062a 0x4006803387c2 0x2a62bf890680f3) (w 0x224434857f04e9 0x2ae44887d71d0e 0x10fc5ec82eb0ced 0x5ac1c085991a62)) (q (w 0x116c6bc8e071566 0x276a06ac2c11c82 0x22443482750152 0x2ac1ba80d50f9a) (w 0x169418a828d13de 0x260c4b5858f06de 0x3400080790bfe 0x224a006c9650003))) (q (q (w 0x1e63eb889905aa 0x3ab200cc0190019 0x2a66e2843100be 0x17bc0c2854101c9) (w 0x36f402f80591ce6 0x1c4c0648daf19ea 0x27bc4c180a913a6 0x17fc3a1836f062a)) (q (w 0x42f387bd15b2 0x1ef200cc00d0032 0x27bc146822f023a 0x30c44940c98bfe) (w 0x3542f780c90fae 0x2b641b783150066 0x4c14680570f7a 0x179c3a180010afa)))) (q (q (q (w 0x642ff898313de 0x3fc2b34001801a 0x3bdc291841d01d6 0xec00e80250aae) (w 0xb8c183400d8026 0x7e200cc01d072a 0x2341f884ed085a 0x24244b989a30032)) (q (w 0x16544f7874f0eba 0x54c2ff85e7060a 0x38cc77b807d01d6 0xb9c12a8099020e) (w 0x4c000803b0a92 0x54c55080b28033 0x275406f83548067 0x165408c89730066))) (q (q (w 0x1f477b80990032 0x41c09c825505ba 0x942a482e702a6 0x4c000803b1c66) (w 0x174c22d8b768033 0x2e404087090aa6 0x155c77b4033872a 0x38cc6e2843100be)) (q (w 0x1fc21684ec811b 0x36ac0758e73080a 0x26400685231dee 0x268c019808d0aae) (w 0x1d3c3ae890912e6 0x179c182859513de 0xec719801d0bfe 0x3600c80130002))))) (q (q (q (q (w 0x174438786910735 0x1402019c3950c42 0x17043418257008a 0x2641ca8c790066) (w 0x2a54032805b1632 0x38cc77b808f0862 0xc2c01180ac8067 0x1c4418a829f0406)) (q (w 0x1c7401984c718b2 0x10c409c8119046e 0x3bdc0478a9500b6 0x38cc012800d0aae) (w 0x6400980010076 0x20141968e48801b 0x346f7402391d2 0x7d4093400d8032))) (q (q (w 0x1dc0218b308033 0xb8c09380b10226 0x1b2019c5ff13de 0x20c09581870642) (w 0x11600e8dc50862 0x61c6d785ab0ec1 0xddc02280510426 0x27bc05d80330096)) (q (w 0x401d80670bfe 0x235477b40338026 0x84c07f8dc50f82 0x95416e803300fa) (w 0x4009803b00ce 0x72448c4033801a 0x20c02f826b18a6 0x401d8dc50862)))) (q (q (q (w 0x166c48340458026 0x12e19688030f96 0x3afc02280ef1282 0x260c4b5871d0176) (w 0x642ff823713de 0x341468001003a 0xe5c1c340458066 0x1f040d680cd0f52)) (q (w 0x10c4010853b1d22 0x94060812701fe 0x4c000803b0aae 0x36e448387ea80cb) (w 0x27bc38e80bb1282 0xc5403bc5ff046e 0x8402f84151b5a 0x155c07f8dc50862))) (q (q (w 0x3afa010c0130076 0x17fc03b896b0096 0x7402280650042 0xcc006828d0002) (w 0x3bda006c0331bde 0x32010cdaf1ce6 0x27544ec40338bde 0x11605480b9062a)) (q (w 0x2a845568e4f16f9 0x12e01283950102 0x8c1f8822302e9 0x11410b84ed0096) (w 0x8411b871d051a 0x26401989651c66 0x4c000803b001a 0x38740e48d72808b)))))))) (q (q (q (q (q (w 0xc544ea8ef7051a 0x2a405c808300be 0x38cc0108dc50862 0x401d800d12ca) (w 0x7941e2404b8026 0x30bc06b8a6705b2 0x372c77b8ead1ae6 0x193412b8501080e)) (q (w 0x8a032ce33072a 0x276438e831512f6 0x2754011c2370b1a 0x12c146821700ca) (w 0x844b28033008a 0xec00680251c66 0x2d9a010c0130002 0x13ec2cb81710c36))) (q (q (w 0x23aa019c9e70312 0x276403c8377016e 0xc4c2f7829f0066 0x7ac015801f000e) (w 0xc5419a83310d96 0x2a409c805f18a6 0xa3407f8dc50862 0x4c01d800d12ca)) (q (w 0x8a015c0210002 0x3bc2f7807906ee 0x2594146802b024e 0x401d800d0042) (w 0x17c6b8400d8026 0xce46e284311b76 0x29c2e38a448043 0x4e407584ed0047)))) (q (q (q (w 0x35c40478a950326 0xf8419e801d1b76 0xec0068e330042 0x276a015c0010026) (w 0x316407584ed1546 0xec71985570a46 0x1c742f3874f0026 0x3a72019c01d046e)) (q (w 0x41c0b2805b0016 0xcc2a482e7012e 0xac18a83370666 0x38cc01083e1067a) (w 0x4009803b001a 0x13cc12b80ae8017 0xae33b8679042a 0x191c12b8d55008d))) (q (q (w 0x2a5402d802b0c92 0xcf46dd8d71011e 0xae719802107c2 0xce32486711021) (w 0x11609483030c49 0x64c02f855702c9 0xcc0228549031e 0xcf4012800b0056)) (q (w 0x341f080130076 0x3ac011400b8002 0x23c54a81930272 0x316427683151d5a) (w 0xcf400e82370e3a 0xec4b28e330042 0xf840e689d50026 0x15c0d884808047))))) (q (q (q (q (w 0xa3462c871d1222 0x17bc0158315042e 0x25940e689d50046 0xf84010800b0afa) (w 0x34009803b1c66 0x36b40c9400b8002 0x2cbc0a38d71021a 0x381c2338381087e)) (q (w 0xb046bc8daf025a 0x5e12a80168043 0x11fa011c0130076 0xddc69880ef0102) (w 0xa341d580ab06de 0x8419980e7062a 0x4c01d812d1b5e 0x27bc00582c11af2))) (q (q (w 0x1c742ff896b1306 0x8c0068001046e 0x4c01d800b01ee 0x3ba011c00d0002) (w 0xdbc3168c591402 0x1f0403a8521008a 0x239c0db8147170a 0xcdc18a8025070e)) (q (w 0x36bc010833301ce 0x8c00b82c11af2 0x3400580f7025a 0xae00980010076) (w 0x1441bb85d50421 0xb741eb804d01de 0xc54160845b004a 0xa340108333066e)))) (q (q (w 0x3dc0968023002e 0x4c000803b001a 0x280c4a040338016 0x14ec14f80ef06ee) (w 0x239c0c781930272 0xac1468387021a 0x940118033002e 0xc5407b812d002a)) (w 0x2c0108333066e 0x4c000803b001a 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523744),(3,98967590600839),(5,1523857),(6,2031802),(7,657604719695413264),(9,1523767),(10,837753103238774817),(11,15436562589),(12,9335169523206901882913),(13,119309226369078),(14,704545),(16,1121497474567217296),(18,1761313),(23,1121496924475826326),(24,896319142465953906),(26,139102919409818),(27,100953940049995807583772686),(29,12214255649),(30,65289816583986525561307271),(31,8080642281020415205514),(32,14362787926),(33,9335047882586253582369),(36,9187514496482848940146),(39,75264266175962172908306448),(40,1053925885352951841),(41,503673403058466311730403331116305863819278),(42,102815948431406),(43,20267261987),(46,76473745623140574906990706),(51,12282028078),(53,121510666362994),(54,1116978479159509025),(55,70730646931578211273465906),(56,1032474637155697984122497769489),(57,544998782669348889),(58,6936786505969716887691),(61,96723216208173269390843936),(64,1139532211961094177),(66,12215099446),(67,1116993322700906634),(69,765703205647949870),(72,12415533088),(74,6383339152709354840110),(77,9298275986130812846194),(78,9335174026812301434994),(80,9597673518),(81,1121499123834839191),(83,517963990832963606),(92,16979796113),(94,103913512886304),(95,76473745609622072462794784),(97,13578308006559208562705),(98,1139513521672708142),(99,9335174027361385939129),(101,116560246309013),(103,911224825362513765096300601372),(108,1116995521522630702),(109,14429650968),(110,6937123870436884031633703570169878),(111,8338910223693027098675),(112,136901345615986),(113,91280651690958680584699936),(114,911224825362946160141035077679),(116,842273195205484590),(118,1794205),(119,1134990678645768225),(123,120408805449872),(125,120407060512815),(129,139100771770541),(133,1035946124077326383),(137,1053928084376207393),(145,1139547055636545569),(147,1139547055368306721),(150,16711606425),(152,886458763679773548573985464342),(153,1042420474522404676952757035030),(155,12684034080),(157,14697979950),(158,842274297670320242),(160,100617260679225),(167,65289816507438526236926088),(168,4612167954169078341664),(170,8486322008206633984042),(176,1053962721878499375),(177,8080637777418975797363),(180,7708172341678216737237175869120541),(181,14228750536),(184,16980353224),(189,544961395582771217),(193,7018293122932747845498288541982746),(197,6937198172229635205717515674771478),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,95117554827398),(220,99515601338502),(223,1121530463070642376),(225,16711885004),(226,14564294809),(230,16980582545),(231,139104597409992),(237,1139547610426310770),(239,100616656707630),(240,792727004248072238),(243,100616522227758),(246,833264348562579503),(248,9187320822454533054599),(250,1139539908609597473),(251,1117019163639275552),(254,50583642456090),(255,4026990624),(260,76171514150199426742018163),(265,85772108693537),(271,1116992773615460380),(279,24696889392),(280,16980582608),(283,413),(284,102815813951534),(285,65289816381322892860866696),(288,1053936882281431087),(290,463919145969704985),(296,121510397894811),(298,1925166),(299,14228791441),(303,24696946705),(309,1360166255457517582),(312,842273747646120104),(315,1121499123834781831),(316,1134992877669023777),(317,94019452526638),(318,11476787246),(319,104581381609640741120475162),(323,981870490338148385),(327,986406526230118514),(331,12415631392),(334,11806461172968749006865),(342,9298001285247925452954),(343,76170813119859436326576215),(347,102816485367922),(349,102816619585650),(351,102816350888050),(352,16711811229),(353,819754100241612915),(361,83572547788824),(363,2515266397298923014271456770277404),(366,15705358563),(370,16980304017),(371,10335952942),(372,16980336827),(374,66524144853024),(384,1139547609688113266),(386,420),(392,1121499123901980838),(404,98967590625448),(414,16711901329),(417,842267148361449518),(418,30789479956497),(421,911193387757036434792366186553),(451,8043744285425212391538),(458,16980312209),(461,14765686929),(467,1139513522344231051),(473,78621994311697),(474,9335151509913944686795),(478,30239724142617),(485,1139539912904876147),(486,9335174016363585175666),(492,842266599142613106),(496,16711393425),(500,702640715096104976),(504,1135043456009134108),(508,886440030163260558108099764314),(510,126457192980614),(511,16711909521),(525,70730241085215083955568755),(529,9187537010630480781426),(531,175925551767584),(535,136351656902713),(536,12282175630),(538,1558296054712582170),(545,9150580471538992431218),(547,76471457997162163891142791),(553,856725237389530740534217719834),(554,183623811153934),(556,76472896852210410891444338),(567,136903963369553),(572,166037731794982),(573,76169041732499659815100442),(575,14765621392),(577,120410953375858),(578,347),(585,411077715827796721407849408258558233034758),(598,119861264703602),(599,8080520683831348519046),(607,108206793631067477715124262),(608,1540278906820018198),(615,481941791085092881),(617,1135043455740772409),(622,1035946675981140177),(624,544992185599582255),(630,981870490875019297),(639,70730646931577661047914538),(642,9335174026812032729202),(643,12683968544),(644,68722698223645),(645,563016481593073720),(650,91282385865063193073369135),(655,136903829151858),(659,6899902023371278147630),(661,76473192009122788559372335),(662,10268762158),(665,765704855117422638),(666,80273945772048),(669,8486326530504804917295),(671,828762946549137454),(676,10067517486),(677,66528238829624),(678,1053936882281472047),(683,126456119320623),(686,10335903790),(688,15705333875),(689,102814404665390),(690,8633918497493259206703),(691,846825948315481241548315213846),(692,9298276030114432434290),(693,70729060223369592003510319),(698,1058448728715903022),(699,8633923006042299793455),(700,986391135013363758),(705,70729097265501268687601711),(709,8486322008206566809616),(710,432),(711,79168864116768),(713,563008783467651089),(714,416),(720,69520134538887691735285807),(722,79168595681312),(723,359),(726,896339319089546933522122850346),(727,26391433527310),(728,14429937710),(733,124258908258418),(735,463918594066341905),(737,10067435566),(738,819739804778512417),(752,1139547609016713330),(755,428),(756,8744810645413869043827),(758,138554371571884),(766,103372345032980684209872918),(767,424),(771,1121515066619011186),(772,284756435538809090376894529542),(776,1666451723256750181),(778,129665780637790831972638742),(780,134705409843314),(781,134705409581170),(787,100953940049995807583232080),(789,8486322008206566809615),(800,842271545871089778),(803,139104933027954),(805,842273745229897842),(806,139103926132850),(809,1139547610627408053),(813,5387097863744825712655),(814,1441220603389673501),(832,842273746773524594),(856,3449143),(861,1116992772810154000),(864,3481873),(875,950359589014364275),(884,3219821),(888,96723215973965194959642656),(893,3547439),(898,3383607),(900,9335169523761758806131),(901,36573806387904480635379734),(902,3547447),(909,1035908187906162790),(914,3547457),(919,481941791085092944),(928,563008783400542234),(929,3514703),(930,9335174021861613166706),(931,1121520564580032626),(935,3514711),(936,12550643862),(942,3514715),(943,68726658039856),(945,1053922586415644778),(958,3481963),(962,4026794001),(966,1099002566443196530),(969,26391433527334),(972,846779546565165170),(973,3449203),(975,1139547610761625714),(982,76473708729631534216478835),(984,102816619323506),(990,4026916896),(991,1441182120482701337),(993,1121511768487010418),(1016,684627416971264024),(1027,1062978718233084019),(1034,1139547609419292786),(1036,1139547609687883890),(1042,1139547609419415666),(1045,1121530462131069129),(1057,1053962721878532243),(1065,8338910223695174844530),(1067,1135006073687965820),(1069,76473745636648624875774153),(1074,1121522765482598514),(1110,8338910223695779127410),(1129,968376736503914610),(1142,9335110950026084720754),(1146,13429788191944845393964),(1148,1116992773346943008),(1149,76171514150219770190430323),(1151,127008090284167),(1152,3383655),(1153,2941249),(1156,3449209),(1158,103371644061172647422779414),(1160,3383599),(1163,842273745968218226),(1165,3481959),(1167,842273747041992818),(1175,37782879826509344557883406),(1176,175925618925600),(1180,11142315338119512449038),(1182,118209782169742),(1183,1103481976277581939),(1184,1441220604195176496),(1188,4464575984981600755744),(1192,846779546565034098),(1195,8670811987839701573747),(1196,1058460825155879027),(1201,963850593868234838),(1202,1892398),(1205,3481935),(1207,6899902032168378056819),(1211,1134987379708313724),(1217,3481903),(1218,252227420206399502),(1221,824256599686324359),(1224,411078048925822023393198867443441444667426),(1228,3449175),(1231,9298212941230567546955),(1234,846779544618819726),(1236,12550611091),(1241,120409073827982),(1242,824241204979908742),(1243,102814740168794),(1246,118210050629785),(1252,3383631),(1253,981868287690743863),(1259,321),(1260,4026990640),(1264,1135035759427665981),(1268,32989040082969),(1271,3481969),(1287,129205167079563),(1288,1117021357562339383),(1289,6973639401789924311054),(1292,2580783),(1305,15705268371),(1307,1445686270402904086),(1310,139102986403957),(1314,517964540790104090),(1318,1711436585058926652),(1321,3449191),(1322,12765664862997775466522),(1344,3758489632),(1354,10335953035),(1357,12765664863547799822362),(1359,1769677),(1360,136353804820632),(1361,12618090917005437362198),(1364,30789479899153),(1366,1802441),(1368,468418345470124064),(1374,1058466323049701515),(1375,66524144730129),(1376,129205234262155),(1385,7261672134656253607546756510081111),(1388,3758481440),(1390,202317388120111),(1395,1441220603993653277),(1396,139101979762861),(1397,120409141239986),(1399,8634098644228005576842),(1402,139104597401805),(1408,1769565),(1410,1139535512979595432),(1412,56630687440910),(1417,9298275974030614200352),(1421,129207314784410),(1423,103371643899063401802555474),(1427,118209782366265),(1431,8117522241875204046988),(1434,83016886444082),(1436,136903963369680),(1441,4464575984433455562766),(1442,4665404862538723675837768451358734),(1444,931005871429888218025383362614),(1450,995412625906122888),(1460,486432744248049696),(1473,100953792259829745339252783),(1474,120956816359563),(1475,124806851911818),(1489,1228815),(1505,14429593735),(1512,1121523315305160857),(1534,4464575984980996653081),(1547,1139547609687875765),(1559,12282183827),(1567,1139544861848338609),(1572,972895730300936330),(1576,539769061058762446553242501160),(1577,648596970684858415),(1580,175925887434799),(1583,1558304301117038618),(1591,102816485294234),(1598,12550643854),(1600,842273196279382070),(1601,103916131229862),(1604,103366643761299),(1608,12617998490),(1613,98416425255046),(1631,138554371711148),(1632,14429937811),(1633,103366643605651),(1644,2213825487468602114080),(1651,120410684416142),(1653,100615448510550),(1657,963870386017198219),(1658,1040432681274458250),(1664,120409074057386),(1673,100616455241875),(1676,1053962723422060682),(1677,1139544861848338604),(1696,968374534997680271),(1699,12617998475),(1700,1135026967362044060),(1706,138553096478876),(1714,1139547610761617589),(1718,9150548930945954291766),(1719,74959009283906837427200087),(1724,14295900304),(1739,10268844167),(1740,981863889644150799),(1746,166029410254886),(1747,119860794843274),(1750,101167351849095),(1751,12282208403),(1754,100616790794378),(1755,761937),(1757,12349530259),(1758,10537255051),(1761,1612355193965043750),(1762,12282183833),(1783,15705358383),(1789,6899906541816393212043),(1803,1121521114201645228),(1807,810742502202212376),(1814,9150620988537844391975),(1817,12282110087),(1824,16711614617),(1837,12617998493),(1845,118209782104209),(1859,24696913937),(1865,202325776760880),(1875,14429913271),(1879,1117010369292337304),(1880,1117010368755073168),(1887,100954456558789183211757615),(1889,1558330690402746459),(1891,842273747645841542),(1892,8486466127797655748697),(1898,16980074653),(1902,102814740168732),(1907,1116995522328051832),(1915,1116993322700849286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdbc0778081018d 0x180c2e989d91282 0xa3411b871d0f12 0x116c096801512ca) (w 0x2c01083150582 0x4009803b001a 0x24bc42b4023802e 0x6b40db865b0bc2)) (q (w 0x150449780ee8057 0xce6de8b850106 0xa7c49c8a1906b1 0x64c18981390106) (w 0xac08681eb031e 0xa3402882230066 0x5c01185ef12ca 0x8419b833301ce))) (q (q (w 0x3dc22d8d79091a 0x540128daf0582 0x4c01d800d025a 0x4b410980010016) (w 0x401d800d0016 0xf5476440018026 0x200a005c567121a 0x179a006c7fd1546)) (q (w 0x1ac2a740138c2a 0x5e1a48000802b 0xdb429386d71a31 0x2011c00118de) (w 0xadc000402b8562 0x1161c680008067 0x2023c2350001 0x1904000404b847a)))) (q (q (q (w 0x16e0af8000809b 0x202fc15b0001 0xd74000406586c2 0x1e60a4800080ef) (w 0x203ec1570001 0xda4000407f86ca 0x2361b580008103 0x2047c3670001)) (q (w 0xaec000409786da 0x15602a80008133 0x2054c2390001 0xe4400040ab857e) (w 0x2be1c78000815b 0x2058c35f0001 0x26dc00040b39352 0x2ee3408000816f))) (q (q (w 0x2060cc170001 0x31f400040c79902 0x3361ec80008193 0x206ac7450001) (w 0x1d1c00040d79912 0x3be295800081cf 0x207bcd470001 0x359400041059922)) (q (w 0x4266608000820f 0x208cc2710001 0x1e34000411b957a 0x47e3cc8000823b) (w 0x2090c13d0001 0x37ec00041258f86 0x5e00b82d68253 0x2095c1630001))))) (q (q (q (q (w 0x3b9c000412d8ac6 0x4fe76e8000827b 0x20a1ce5b0001 0x26f40004145855a) (w 0x5262b28000828f 0x20a5c56b0001 0x283c000414d923e 0x55e2ba800082a7)) (q (w 0x20acc8430001 0xba4000415b874e 0x57e2bb800082bb 0x20b1c9510001) (w 0x330c000416182c2 0x59e4ab800082cb 0x20b7c5e90001 0x2b04000417395d2))) (q (q (w 0x5de582800082eb 0x20bcc5790001 0x28c000417d8622 0x5fe4d280008147) (w 0x20c0c9170001 0x2bac000418592de 0x6263d88000830f 0x20c6c64b0001)) (q (w 0x40c00040318062 0x65e2c180008207 0x20cec5a10001 0x314000419f915a) (w 0x6864698000818b 0x206cc0d90001 0x3b5400041a391da 0x6c66808000834f)))) (q (q (q (w 0x20d9c4af0001 0x16c400041b58686 0x3a607480008377 0x20dec7510001) (w 0x7c400041c79d8e 0x75e13b800083ab 0x20ecc9b30001 0xfc00041dd888e)) (q (w 0xfe3c287d48003 0x5f2056c0ad03b9 0x5f20efc33703be 0x24fc68d41e98412) (w 0x23a06bc0d700fe 0xccc0be41eb853e 0x77c02a827b0652 0x1540ea81b483bf))) (q (q (w 0x106c13e8ce680ab 0x3a402d8d190046 0x2da011c1bb04aa 0x3a609c813f0e82) (w 0x75608680a10329 0x13fa06ec0dd0e35 0x41c29085d3148a 0x36d40ec40c18182)) (q (w 0x71a083c0a903be 0x41c0d880a3025a 0x36ec29f410782f2 0x1a5c1da851c82f3) (w 0x22141c283ae83b3 0x275c0efc0851026 0x7ae1b781ea83df 0x189a0dfc82b037d)))))) (q (q (q (q (q (w 0x6ec2aa819108b6 0x8c12a85e70e86 0x4e45808a4483e3 0x246c1fc804103e2) (w 0x6ec01182550bfe 0x7e6569876283e3 0x64c059852d01b2 0x4cc075812d163e)) (q (w 0x11c40f884d10036 0xc143a7891b07f2 0x95402085e70bfe 0x1c6a00dc1bb0046) (w 0x20c05085351612 0x16c09d81911466 0x202455f87ca8047 0x1e940208b4901e2))) (q (q (w 0x954011412d846e 0x452011c1bb0082 0x6ec0c781910142 0x14d41d9871a8267) (w 0x2cc296855d0322 0x34c2218aac8277 0x63c0998eb10156 0x7c617381bb020a)) (q (w 0xa7c047836f0759 0x10bc0968b4905f6 0x1c9438687a50276 0x6ec020858d046e) (w 0x36dc397412d85ce 0x2dc3b1871b18be 0x4e40dd80410a5a 0x1c6a0fdc07d00be)))) (q (q (q (w 0x8063f88d6f048a 0x170c06fc0df1669 0x8dc3d2842f1692 0x10bc5a482010376) (w 0x8dc3ae87a503f6 0x6c0dd80410bce 0x17c12a82dd0046 0x7ea00dc12d00fa)) (q (w 0x4ec020412d890a 0x2c0f841fb8376 0x1d3c0fd85c502b2 0x28464d81570bce) (w 0x63c0c880eb01b2 0x6c0dd80410aba 0x2c12a812c8017 0xb7421780de81b3))) (q (q (w 0x8042e180eb0316 0x9542f3874f0076 0x16c00d805f00fa 0x6ec02080d90016) (w 0xebc4f482d28017 0x27a40f58b348037 0x654075800d063a 0x8640da85ad0142)) (q (w 0x179c3a78041030a 0x6ec01185ff0efa 0x27a401f40d984aa 0x5fc075836f001a) (w 0xfe2f3874f032a 0x8641b7801b0b59 0x16343928097011e 0x14a00dc5ff0efa))))) (q (q (q (q (w 0xfc041801b053e 0x179c3a182e701b2 0x8c09d83050f36 0x6e0dd804104aa) (w 0x200c3e584cf1009 0xfe59a89cb063a 0x6ec020813b0265 0x51413e80c880a7)) (q (w 0x17402980ab019a 0x8c0dd801b01ce 0x6e005825505ba 0x14b42908a45016d) (w 0x14e09c84fd0aa2 0x1f7420785d700e1 0x291400b8c511186 0x15445408521049e))) (q (q (w 0x136426a89e9063a 0x3ac009800d09a2 0x8c40e6819308b6 0x19fc2f3874f0b2a) (w 0x7cc03781a50546 0x30468d83290c5a 0x1d7422982190162 0x1e6c30881390bce)) (q (w 0x954029805b060a 0x6ec020800b0036 0xa0c0f0400d818a 0x27a41d78e1f0fe2) (w 0x1c9406b836f008a 0x28400640178b1a 0x17c0628017036a 0x179c3ae845300fa)))) (q (q (q (w 0x954029805b0272 0x6ec020800b0036 0x29144cf8a54801b 0x206c4e58ae6802f) (w 0x1d7400b806f9192 0x342c687250bce 0x4e4020845300a6 0x16c2f3875d00f2)) (q (w 0x6ec00582550036 0x14cc01f85c2801b 0x39c0968041070e 0x214c0268065053e) (w 0x95416e800b0376 0x17c006807d00b6 0x25401f40718036 0x27844f4402d805a))) (q (q (w 0x133c3e6403f900a 0xfc15787411042 0x1bc038802d0a92 0x4b42c687250082) (w 0x214c0268065053e 0x3402e805f00fa 0x16c03c800b05ba 0x6ec12a801b0272)) (q (w 0x21fc23d8812807f 0x3402e803f10ee 0x6c09c805b00f2 0x95416e800b0376) (w 0x134401b8554801b 0x179c3a180410026 0x34c04185bb01d6 0x63c0c885c501a2))))))) (q (q (q (q (q (q (w 0x8c00681bb03f6 0x154200dc25505ba 0x152429080eb0bfa 0x14c2768213148a) (w 0x1e409c81bb0082 0x170c0168006806f 0x19402682130a66 0x4b40738853053e)) (q (w 0x1e402f807d006e 0x3401d80410036 0xb7401185e70e9e 0x1e0dd82550016) (w 0x2e3f484bf0fc5 0x1822006c1e70351 0x10d40fe83ed1072 0x1d7429081711536))) (q (q (w 0x1dc3d6401b8bce 0x9ec68940238056 0x2a46da81b5032a 0xb604b800703aa) (w 0x754016855d038d 0x434189402d800e 0x4f40fc8962806f 0x246c033807d00be)) (q (w 0xfe0dd82550bfe 0xfc04c80371ded 0xb402f807d001a 0x60c4b14037800e) (w 0x374675403f816e 0x22a029c0eb021a 0x84c0e38a810142 0x1d3c02985490626)))) (q (q (q (w 0x3418a83390bce 0x17c03e817900aa 0xb740cf802d00f2 0x6ec01b810704aa) (w 0x2082003c965000e 0x1c0e9858b07c2 0xb609884c0801b 0x109c146822f0925)) (q (w 0x8dc3c4871d0f7a 0x5f201bc58d0df6 0x194a029c33703ca 0x15c456e4045808a) (w 0x59407140558ade 0xdbc03f82190356 0x1760e380070f7a 0x40c0af802b0f59))) (q (q (w 0x1960d581848057 0x6440c7802718a5 0x31c3df87f080cf 0x1a037c07d00be) (w 0x2f4047407180ce 0x326c0ca408b8586 0x3bc002800718a6 0x16003808b0012)) (q (w 0x22e0d88a13011d 0x542002c0450009 0x7041204095870a 0x2860a481850586) (w 0x1fb2054c0930321 0x24c418e880b0cba 0x4f417680c68157 0x3160488ea68183))))) (q (q (q (q (w 0xb2032c16700c9 0x4ac20d402d87aa 0x1840c240c782c2 0xa342d740a18142) (w 0x20c064c0970432 0x1c0c781911936 0xa340aa40cd82ce 0x174283817481a7)) (q (w 0x1c146858d0df6 0x35e0d5809680bb 0x1202ec05d0199 0x1c02e88f905ca) (w 0x7bc39280aa800b 0x252066c28d0b1a 0x33400340958a4a 0x7fc1f487ea81b3))) (q (q (w 0x37e18a80dd868a 0x212002c00501b1 0x1c06d8005077a 0xa3405581de800b) (w 0x454050819481b3 0x16003805d000a 0x240c780d10291 0x1602e8005000e)) (q (w 0x1846a080bd0101 0x24f40848111136a 0x50409b808c8103 0x140e381ab0352) (w 0x1c0298dee81a3 0x2f605e802a80a7 0x22e43ed817b0ff5 0x56c02980bc81c7)))) (q (q (q (w 0x23205eca95000e 0x20c10c81950146 0x5f40e482750f26 0x2a0437d836f062a) (w 0x1c146858d0b1e 0x1d410c812881cf 0x14241c183f11322 0x1d6168836f05de)) (q (w 0x15f40de80eb0315 0x394284807507e2 0x38c02a836f0366 0xa3402b858f1502) (w 0x179c3a78743152a 0x8dc3c4858d0df6 0x2a5405e80e70102 0x1c02e800501a2))) (q (q (w 0x1c2002c005185e 0xe00280a90006 0x63c07e80650141 0x1c6e281910166) (w 0x1cc46340038006 0x1a002c8770ffa 0x2a5464d80830192 0x1760c78191004e)) (q (w 0x32fc2f683c7165d 0x28c13280190426 0x1640318dc5100e 0x314c0b3804b02a6) (w 0x63c0c88027000e 0x66001810500ba 0x84c62c83150041 0x2341b7858d0e4a)))))) (q (q (q (q (q (w 0x1840128cf30146 0x1c0c7802718a6 0x86001819100ba 0x7242ea8e930b2d) (w 0x9ac028812701ca 0x159c1e78083051a 0x158407580210316 0x1740c78025018e)) (q (w 0x179c3a787430322 0x8dc3c4858d0df6 0xc00e8019000e 0xc6e280a08007) (w 0x9c0038c530012 0x6402e818f0322 0x6e41d0807e8007 0x17c0d681b70356))) (q (q (w 0x26001807d00f2 0x4c26888fb0aa1 0x2f0c0c9804101d6 0x35540048e330126) (w 0x16c03c85ef039a 0x3bdc06040138006 0xc03e805f000e 0x134405380048033)) (q (w 0x104001805b072a 0x64c0758e331786 0x38cc47c40218126 0x6600980070032) (w 0x17c09f81990fe1 0x5b41d5402780fa 0x1634522828d0e4a 0x10bc276801d07e2)))) (q (q (q (w 0x640138e330042 0x1e409c80070026 0x141a00cc00300b6 0x6ac007807f0516) (w 0x1f402f8007035a 0x216c23f40218006 0x256440381c308ce 0x17c02d82311b4e)) (q (w 0x75c069404b8006 0x1c0258219008e 0x84c06c40478bde 0x11c003858d0e4a) (w 0xc03c82130042 0x37c6d6404b8032 0x11c025810d0326 0xc03c82130042))) (q (q (w 0xc32025c0070032 0x1694003405183d2 0x6400180790426 0x169202cc04b085e) (w 0x17621780790426 0x3141a58ebf01c5 0x1d0c3c4858f0b4a 0x17bc14685e7046e)) (q (w 0x16cc003867f00b2 0x6400180790426 0x142426940598096 0x84c14683f101ba) (w 0x12c02c806180f2 0x6600180070032 0x2ac5e184530081 0x16343ae872500de))))) (q (q (q (q (w 0x4e402d80790bce 0x7400b84ec8097 0x4e42f3875d0096 0x25da025c07900b6) (w 0x38cc02cc76301d2 0x17c00381cd0096 0x18e00c800300fa 0x1a7447f801b1b31)) (q (w 0x96c0e181550b5e 0x57c03f81730432 0xb0c02a858f06de 0xa3403780450022) (w 0x18c109807d0272 0x1e242c6872500f2 0x64001805b046e 0x163439280d9000e))) (q (q (w 0x1e40318213000e 0x50455440118006 0x75c0d487f1001e 0x17c02981030232) (w 0x1c00c800300fa 0x164a00dc01100c6 0x1d8c00789770a4a 0x1f402f80b7027e)) (q (w 0x17c67a805080a7 0x43406f800300fa 0x1c001807900a6 0x1f402f805880a3) (w 0x4400d805080a7 0xc03c80630426 0x5bc38440118032 0x1040028a450a42)))) (q (q (q (w 0x38cc01f40059542 0xe542f3875d000a 0x1f402f813905ca 0x4400c800300b6) (w 0x14043804a800b 0xc03e805f000e 0x1a002c0110032 0xc002801100ba)) (q (w 0x3c0a083448037 0x17c00381ad0352 0xc03c821300fa 0x40c0118312801f) (w 0x3c08681dd03c6 0x17c00d81030482 0x1400880070032 0x4400280610006))) (q (q (w 0x82002c003000e 0x4c00281f5008e 0x64c00f8b54801f 0x246a4801181fa) (w 0x16c27e8551001e 0x3e002800300f2 0x846bc803d08cd 0xf2c0fa8a9f0aaa)) (q (w 0xc03e80790172 0x2c4c0f74013800a 0x1bc410f83a3070a 0x662c6872501ba) (w 0xa1c18f850b1489 0x7401d806d04f2 0x13d4065401b8032 0x8609a812f0612)))))))) (q (q (q (q (q (q (q (w 0x9e4143816907e1 0xc5406e801d00da 0x8dc3ae87b50042 0x7c014801b0bce) (w 0x2407e8d970326 0x4e4003800f0026 0x14001805b00f2 0x100c048814e8013)) (q (w 0x5c4021828d008a 0x13f411885510a72 0x1c004800300f2 0x1aea007c0050172) (w 0xa3403d8a810186 0x1bec39285e70e86 0x4e11b87890b1a 0x154c384843d08fd))) (q (q (w 0x1e400980430aa2 0x2e400380090006 0x77200dc005001e 0x1dc0588c531316) (w 0x6c01581030862 0x17c00380b9001e 0x3e00480050006 0x1f402f80e90ec5)) (q (w 0x14843ae827f0022 0x13f42a88d490bce 0xc02d80790272 0x460078009000a) (w 0x5e00e8017050d 0x1d740298d970032 0x16c03c81390bce 0x6e6cb80528033)))) (q (q (q (w 0x179c06e875d002d 0x7c0148021062a 0x3fc218801b18a6 0x2400780110032) (w 0x17c09c8007000a 0xe001805b00f2 0x4942e482510119 0x5dc19f86990066)) (q (w 0x191c41288150602 0x2bd40e140058a0a 0xc7401688028013 0x294c4cc86b1000e) (w 0x3c06d87fa801f 0x6340c9400f863a 0x385c5c3819c8023 0x1c0d180d50bde))) (q (q (w 0x5e001809902a6 0x16c0d88db50301 0x64a00cc0030132 0x6e0cf8b870a76) (w 0x46c08781ab0001 0x16c2418109051e 0x25c0418a128003 0x860038195011e)) (q (w 0x22a011c1f7000d 0xbf414f858b0112 0xa602d800705f6 0x3c440185bf0f95) (w 0xac00780288057 0x27245c1833d000e 0x36438e87210e0a 0xa340e18041000a))))) (q (q (q (q (w 0x2c6c07680010426 0x17bc003805b067a 0x18ac13940298006 0x369c2e882191b4a) (w 0x186430181530ba6 0x137448889ef0846 0x11bc38e8723037e 0x1ac3df828d1672)) (q (w 0x17bc06d84e90092 0xa60148003000e 0xc32380090009 0x3d417a8036800b) (w 0x3c18b805701e6 0x16341828ad90df6 0x1c2f780290082 0x66400682fc8013))) (q (q (w 0x7400380f11552 0x1fb2006c58d0e1a 0x31643e5838507c2 0x3440588030b7e) (w 0x8dc38e801d000e 0x64c0418274801b 0xea400780eb05ea 0x163418286fb001a)) (q (w 0x17bc0048025000a 0x2740f74009800e 0x7ba006c03b0006 0xec146800d000a) (w 0x1600385ef0012 0x1400385ef03ed 0x20841ea870a8013 0x50c00e819901e2)))) (q (q (q (w 0x316417e836f1c5a 0x8dc2c6871d0e1a 0x36003801d01e2 0x3440484e11005) (w 0x17bc003801d085e 0x2522004c0050012 0xec00380011ada 0xc2f7887d1106)) (q (w 0x35b422d80148003 0x166c5fe8ab109a2 0x1fd401d8003000e 0x17bc43e80011106) (w 0x6002842f0012 0xc323852f03b1 0x40b085c5019a 0x16076805b000e))) (q (q (w 0x40b085c515b1 0x14217805b000e 0x37bc32680be800b 0x147a004c003000e) (w 0x19a006c0050006 0x6f41f0800f99e6 0x8dc38e80ab00f2 0x1c0008009001a)) (q (w 0x7340d382128013 0x27847618104801b 0x2934405401586de 0x276418a831d009e) (w 0xa341ff8521002a 0xc04f83e109da 0x179c3ae82370f6a 0x40048005001a)))))) (q (q (q (q (q (w 0x3c0de400d800e 0x94006821300f2 0x2da2004c0070012 0x174c1b787d508c2) (w 0x5c40e788190736 0x191c32681db09f2 0x1c146803b0006 0x3404a8884801b)) (q (w 0x21fc042881310ee 0x46f780090076 0x1a004c005000e 0x36004842f15b2) (w 0x1a6461f82670169 0x2764316836f1a36 0x1344203828d0a96 0x95c1ca812302d6))) (q (q (w 0x193409381a71542 0x10bc00380010006 0x3e004800d004a 0x5b422d875f1051) (w 0x35544f080151d5e 0x31641b7814309da 0x8dc38e8025051a 0x3c00385e70eba)) (q (w 0x10bc0028001001a 0xa5c09040018012 0x9642a68190800b 0x77448884788013) (w 0x24c40e481e30e3a 0x2c9c08589b50176 0x2640a980070222 0x362f780030346)))) (q (q (q (w 0x1f4577820508b1 0x4440a480bb061a 0x404c80070342 0x1644002400f8006) (w 0x15a43388c48800b 0x6a45778031023a 0x52405d830d00fa 0x26400381a10222)) (q (w 0x240c340158006 0x2b2014c05b0362 0x173405d811f03c6 0x6477b819f021a) (w 0x2640a98017001a 0xd2006c0030312 0x16c00c81b100d2 0x67a00bc0030132))) (q (q (w 0x65c1b78017000a 0x40c006800f1bde 0x1600380030002 0x22427489010015) (w 0xec44c28c490e3a 0x39ac0e483150062 0x2ec18689b5051a 0x26400381110216)) (q (w 0x17bc00c801b0006 0xc003809902a6 0x33640e48c828017 0xdbc07d828d0742) (w 0x61c54a821904b2 0x26402d80190362 0x163a006c0070006 0x58c0a4836f152a))))) (q (q (q (q (w 0x3e00380030132 0x1f45c38aef0175 0x340cf800f00be 0xc002800b002a) (w 0x2e1c00840058002 0x642ab819f035e 0x26400381530bde 0x240b1400b8006)) (q (w 0x260018007029a 0x1e40138e330425 0x14012800b0012 0x17943cf40018002) (w 0x181c40a83cd02ee 0xc28280010006 0x262308b42800b 0x1600084fd0009))) (q (q (w 0x400184fd03b5 0x14c1b781048017 0x46cb80070f7a 0x14c54a814a801b) (w 0x400180071b2e 0x1340d78852801f 0x46001805f00b6 0x8404b80f90355)) (q (w 0x56001804d0002 0x219426683fd0475 0xc080814709e2 0x5e00080b31b2e) (w 0x5c0088a950029 0xa3400080b31b2e 0x13406b4015800e 0x2c0028dee802f)))) (q (q (q (w 0x13ac2564005800e 0x1612005c0010006 0x166c49883d51206 0x1fa435d858b0fc6) (w 0x6e2df88e28033 0x64c0c880fd0021 0x1ae2010c0010166 0x103401c88f50dd2)) (q (w 0x168c1268455014a 0x72c743825f08c2 0x145413a827303a2 0x24444e489ef0d82) (w 0x6c14e871d0e46 0x9e0008117000e 0x9c441800910f9 0x2e433f828d0032))) (q (q (w 0x17bc2d98005000e 0x2c01080830082 0x1a004c00102ba 0x1405c80090026) (w 0xc542d240098002 0x17bc0008e41002a 0x2e2f78023000e 0x390418a800d0b49)) (q (w 0x1c00580090002 0x26c0608a94801b 0x2cc00180071b2e 0x1c00980090002) (w 0x1fa004c00d0016 0x2e00181ab009a 0x714334853d1479 0x64c00f823b09a2))))))) (q (q (q (q (w 0x242407b800b01fa 0xc7c4ec830506de 0x1c2f7864d051a 0x2401d80b30006) (w 0xeaa005c001034e 0xdbc14f80eb146e 0x440ba8153031e 0x1f8a006c00718a6)) (q (w 0x2082009c58b1b86 0x5600e819b0b7e 0x1c2c13a80eb1745 0x4c1ea87750df6) (w 0xa3400a858b0fc6 0xc7c00080b9003a 0x48c01d80070016 0x160048005034e))) (q (q (w 0x64430d81ed0b2d 0xc003805b0052 0x151405781428017 0xfdc33a800b070e) (w 0x15542338d790b52 0x39042a88bd1153e 0xc00084fd01c2 0x27641c280ce8017)) (q (w 0x3940368113063e 0x17fc4f7896b1306 0x1aec0618a108033 0x640a1836f13b2) (w 0x17fc4f7898312d6 0x17bc007828d0016 0x14004803b004a 0x2a5400b4005800e)))) (q (q (q (w 0x2cc0018d970022 0x52005c0250002 0x345a280fd037a 0x39042aa831508b6) (w 0x4059800709fa 0x84041803b003a 0x169c009400f804a 0xec00e806d002a)) (q (w 0x1aec18f801a8023 0x440de80fd001a 0x940598021001e 0x14000803b003a) (w 0x1c004800b051a 0x1600380051bde 0x1f477b818d0861 0x3fc0c0802f00be))) (w 0x400180050132 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h56 h59 h61 h79 h80 h95 h96 h97 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3933,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R u98 Z1837 98),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R Z298 u66 66),Z4047,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1176 u95 95),Z2096,Z3194⟩,⟨(R u79 Z545 79),Z1369,Z2273,Z3560⟩,⟨(R Z719 u80 80),(R u32 Z1514 32),(R (R Z2615 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R (R Z1900 u97 97) u103 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z374,Z4088,Z374,Z374⟩,Z1236,(R u98 Z2145 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z590,Z1403,Z2329,Z3616⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1552 u96 96),Z2656,Z3849⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,Z1072,(R u98 Z1948 98),Z2989⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1282,(R Z2196 u59 59),Z3395⟩,⟨Z637,(R Z1442 u96 96),(R u112 Z2371 112),Z3684⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),(R u119 Z2727 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R u56 (R u39 Z2021 39) 56),Z3086⟩,⟨⟨Z475,Z4155,Z475,Z475⟩,(R u82 Z1325 82),(R u112 Z2250 112),Z3498⟩,⟨Z663,Z1490,Z2513,Z3756⟩,⟨Z949,Z1781,Z2778,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u98 Z1841 98),Z2920⟩,⟨⟨(R u39 Z310 39),Z4054,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u56 Z1189 56),Z2109,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u79 Z551 79),(R Z1388 u95 95),(R Z2297 u61 61),Z3575⟩,⟨(R u79 Z761 79),Z1525,(R u119 Z2621 119),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R u34 Z1916 34),(R Z2963 u125 125)⟩,⟨⟨Z386,Z4099,Z386,Z386⟩,Z1248,(R u98 Z2154 98),Z3324⟩,⟨Z601,(R u32 Z1411 32),Z2349,Z3632⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1623 32),Z2681,Z3860⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4007,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1081 18),(R u39 Z1967 39),Z2994⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨(R u79 Z647 79),Z1447,(R u63 (R u39 Z2396 39) 63),Z3716⟩,⟨Z917,(R u98 Z1740 98),Z2733,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),(R u112 Z2255 112),Z3517⟩,⟨Z674,(R (R Z1497 u95 95) u125 125),(R Z2539 u97 97),Z3773⟩,⟨Z961,(R (R Z1794 u97 97) u103 103),(R Z2800 u120 120),Z3916⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u82 Z1010 82),(R u39 Z1866 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,(R u56 (R u32 Z1197 32) 56),(R Z2115 u97 97),Z3220⟩,⟨(R u79 Z557 79),(R (R Z1392 u95 95) u123 123),Z2307,Z3591⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1535,(R u119 Z2633 119),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1052,Z1929,Z2968⟩,⟨⟨(R Z403 u80 80),Z4117,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1262,(R u98 Z2161 98),Z3333⟩,⟨(R Z613 u80 80),Z1423,(R u112 Z2359 112),Z3641⟩,⟨(R u18 Z891 18),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2699 u120 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1093 18),(R (R u39 Z1979 39) u55 55),Z3003⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2223,Z3452⟩,⟨Z652,Z1464,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3724⟩,⟨Z934,(R u39 Z1751 39),(R Z2751 u125 125),Z3899⟩⟩,⟨⟨⟨Z262,Z4034,Z262,Z262⟩,(R (R Z1151 u31 31) u55 55),Z2076,Z3113⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1343,Z2259,Z3536⟩,⟨Z692,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z967,(R u34 Z1810 34),(R u127 (R u119 Z2847 119) 127),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1886,Z2946⟩,⟨⟨(R u79 Z340 79),Z4064,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1214,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z568,Z1398,(R Z2324 u111 111),Z3602⟩,⟨(R u32 Z789 32),(R Z1547 u96 96),Z2647,Z3835⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3995,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1063,(R u98 Z1938 98),Z2975⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,Z2185,Z3352⟩,⟨Z618,Z1430,(R u112 Z2367 112),Z3670⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4017,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R (R u39 Z1984 39) u55 55),Z3015⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2232,Z3491⟩,⟨(R u79 Z657 79),(R (R Z1473 u31 31) u61 61),Z2488,Z3737⟩,⟨Z938,(R u39 Z1765 39),(R u56 Z2757 56),Z3904⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,(R u119 Z1162 119),Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z539 79),(R (R Z1363 u31 31) u59 59),(R u112 Z2266 112),Z3542⟩,⟨Z707,Z1507,(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u18 Z973 18),(R u98 Z1827 98),(R u56 Z2872 56),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u98 Z1838 98),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,Z1182,Z2102,Z3195⟩,⟨Z546,Z1370,Z2276,Z3566⟩,⟨(R Z720 u80 80),(R u32 Z1515 32),(R (R Z2616 u55 55) u59 59),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z377,Z4091,Z377,Z377⟩,Z1239,(R u98 Z2148 98),Z3317⟩,⟨Z595,Z1404,Z2335,Z3617⟩,⟨(R u18 (R u1 Z836 1) 18),(R u32 Z1617 32),(R u56 Z2664 56),Z3854⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z1074,(R u98 Z1949 98),Z2990⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,Z2200,Z3397⟩,⟨Z638,(R Z1443 u96 96),Z2374,Z3686⟩,⟨(R u82 Z912 82),(R u98 Z1736 98),(R u119 Z2729 119),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R u112 Z2052 112),Z3091⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,(R u82 Z1328 82),Z2252,Z3501⟩,⟨Z664,(R Z1494 u95 95),Z2525,Z3763⟩,⟨Z951,Z1782,Z2787,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),Z1852,Z2921⟩,⟨⟨(R u39 Z316 39),Z4055,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1190 32),(R Z2111 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3577⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1532,Z2623,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z398,Z4101,Z398,Z398⟩,Z1251,(R u98 Z2157 98),Z3325⟩,⟨Z607,(R u32 Z1412 32),(R u112 Z2356 112),Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2682,Z3861⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,(R u18 Z1082 18),(R u39 Z1971 39),Z2995⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),(R Z2220 u123 123),Z3437⟩,⟨(R u79 Z648 79),Z1452,(R u63 (R u39 Z2399 39) 63),Z3719⟩,⟨Z922,(R u98 Z1742 98),(R u119 Z2738 119),Z3895⟩⟩,⟨⟨⟨Z244,Z4031,Z244,Z244⟩,Z1129,Z2065,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u82 Z1334 82),(R u112 Z2256 112),Z3519⟩,⟨Z675,(R Z1498 u125 125),Z2541,Z3774⟩,⟨Z963,(R (R Z1795 u97 97) u103 103),(R Z2802 u120 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u39 Z1867 39),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z331 79),Z4060,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u56 (R u32 Z1200 32) 56),Z2117,Z3222⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),Z2309,Z3593⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1536,Z2636,Z3831⟩⟩,⟨⟨⟨Z139,Z3985,Z139,Z139⟩,Z1057,(R u98 Z1932 98),Z2969⟩,⟨⟨(R Z404 u80 80),Z4118,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1264,Z2170,Z3335⟩,⟨(R Z614 u80 80),Z1424,Z2361,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),Z2700,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R (R u39 Z1981 39) u55 55),Z3004⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),Z2226,Z3458⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3725⟩,⟨Z935,(R u39 Z1752 39),Z2753,Z3900⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4036,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2077,Z3117⟩,⟨Z528,Z1344,(R u112 Z2261 112),Z3538⟩,⟨Z694,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨Z970,(R u34 Z1811 34),(R u127 (R u119 Z2850 119) 127),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z1887,Z2947⟩,⟨⟨(R u79 Z343 79),Z4081,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1232 u96 96) u120 120),(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z573,(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u32 Z791 32),(R Z1548 u96 96),(R u56 Z2652 56),Z3837⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,Z1064,(R u98 Z1942 98),Z2977⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R Z2191 u59 59),Z3353⟩,⟨Z625,Z1436,(R u112 Z2368 112),Z3672⟩,⟨(R u82 Z906 82),(R u34 Z1716 34),(R (R Z2722 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2011,Z3016⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R u82 Z1319 82),Z2233,Z3493⟩,⟨(R u79 Z658 79),Z1478,Z2499,Z3738⟩,⟨Z940,Z1766,Z2762,Z3907⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1167,Z2091,(R (R Z3122 u123 123) u128 128)⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),(R u112 Z2267 112),Z3543⟩,⟨Z716,Z1510,(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R u56 Z2875 56),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u98 Z1839 98),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u39 Z304 39),Z4049,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u32 Z1184 32),Z2103,Z3196⟩,⟨Z548,Z1375,Z2281,Z3572⟩,⟨(R Z721 u80 80),(R u32 Z1516 32),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z378,Z4093,Z378,Z378⟩,Z1241,(R u98 Z2151 98),Z3318⟩,⟨Z599,(R u32 Z1406 32),Z2339,Z3619⟩,⟨(R u18 (R u1 Z838 1) 18),(R u32 Z1618 32),(R u56 Z2665 56),Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4005,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u98 Z1950 98),Z2991⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨(R u79 Z645 79),(R Z1445 u96 96),Z2380,Z3688⟩,⟨(R u82 Z914 82),(R u98 Z1737 98),(R u119 Z2730 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R u112 Z2055 112),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z507 u66 66),Z4157,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1329 82),Z2253,Z3505⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),(R Z2537 u97 97),Z3765⟩,⟨Z952,Z1792,Z2788,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),(R u39 Z1854 39),Z2922⟩,⟨⟨(R u39 Z319 39),Z4057,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2112 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u79 Z555 79),(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3579⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1533,(R u119 Z2626 119),Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,(R u34 Z1922 34),Z2965⟩,⟨⟨(R Z400 u80 80),Z4114,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1259,(R u98 Z2158 98),Z3327⟩,⟨Z611,(R u32 Z1413 32),(R u112 Z2357 112),Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2693,Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R u39 Z1973 39),Z2997⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1296 18),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z650,Z1453,(R u112 Z2472 112),Z3721⟩,⟨Z924,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2739 119),Z3896⟩⟩,⟨⟨⟨Z249,Z4032,Z249,Z249⟩,Z1130,Z2067,Z3111⟩,⟨⟨Z516,Z4165,Z516,Z516⟩,Z1337,Z2257,Z3521⟩,⟨Z687,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z964,Z1799,(R Z2805 u120 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u39 Z1868 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,(R u56 (R u32 Z1202 32) 56),(R u34 Z2119 34),Z3223⟩,⟨Z562,Z1394,Z2320,Z3594⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1545,(R u119 Z2639 119),Z3832⟩⟩,⟨⟨⟨Z146,Z3986,Z146,Z146⟩,Z1058,(R u98 Z1936 98),Z2971⟩,⟨⟨(R Z405 u80 80),Z4119,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1265,Z2174,Z3339⟩,⟨(R Z616 u80 80),Z1428,Z2363,Z3665⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),Z2710,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),(R (R u39 Z1982 39) u55 55),Z3012⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),Z2227,Z3473⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3733⟩,⟨Z936,(R u39 Z1763 39),(R u56 Z2755 56),Z3901⟩⟩,⟨⟨⟨Z275,Z4039,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨Z532,Z1349,(R u112 Z2262 112),Z3539⟩,⟨Z695,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1898,Z2948⟩,⟨⟨(R Z349 u103 103),Z4083,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1233 u96 96) u120 120),(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z585,(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨(R u32 Z794 32),(R Z1549 u96 96),(R u56 Z2653 56),Z3847⟩⟩,⟨⟨⟨Z176,Z3997,Z176,Z176⟩,Z1069,(R u98 Z1943 98),Z2978⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R Z2193 u59 59),Z3378⟩,⟨Z627,Z1440,(R u112 Z2369 112),Z3680⟩,⟨(R u82 Z907 82),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u56 (R u39 Z2014 39) 56),Z3017⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,(R u82 Z1322 82),Z2239,Z3495⟩,⟨(R u79 Z659 79),Z1479,Z2511,Z3739⟩,⟨Z941,Z1770,(R u56 Z2767 56),Z3908⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4044,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u119 Z1171 119),Z2093,(R Z3123 u128 128)⟩,⟨(R u79 Z543 79),(R (R Z1366 u31 31) u59 59),(R u112 Z2268 112),Z3553⟩,⟨Z717,(R u32 Z1512 32),Z2594,Z3806⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R u56 Z2878 56),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),(R u98 Z1840 98),Z2912⟩,⟨⟨(R u39 Z307 39),Z4051,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u32 Z1187 32),Z2106,Z3197⟩,⟨(R u79 Z550 79),Z1381,Z2289,Z3574⟩,⟨(R Z723 u80 80),Z1519,(R (R Z2620 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u34 Z1910 34),(R Z2962 u123 123)⟩,⟨⟨Z383,Z4097,Z383,Z383⟩,Z1247,(R u98 Z2152 98),Z3321⟩,⟨Z600,(R u32 Z1407 32),Z2348,Z3620⟩,⟨(R u18 (R u1 Z840 1) 18),(R u32 Z1620 32),Z2671,Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4006,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R u39 Z1963 39),Z2992⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1287,(R Z2218 u111 111),Z3427⟩,⟨(R u79 Z646 79),(R Z1446 u96 96),(R u63 Z2394 63),Z3706⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),Z2732,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R (R Z2060 u103 103) u120 120),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),(R u112 Z2254 112),Z3506⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),(R Z2538 u97 97),Z3769⟩,⟨Z960,(R (R Z1793 u97 97) u103 103),Z2799,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),(R u39 Z1855 39),Z2932⟩,⟨⟨(R u79 Z328 79),Z4058,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u56 Z1192 56),(R Z2114 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u79 Z556 79),(R Z1391 u123 123),(R Z2302 u61 61),Z3589⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1534,(R u119 Z2632 119),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u34 Z1924 34),Z2966⟩,⟨⟨(R Z401 u80 80),Z4116,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1260,(R u98 Z2160 98),Z3328⟩,⟨(R Z612 u80 80),Z1414,(R u112 Z2358 112),Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2696 u120 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u39 Z1976 39),Z2998⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3451⟩,⟨Z651,Z1455,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3722⟩,⟨Z926,Z1746,(R u119 Z2742 119),Z3898⟩⟩,⟨⟨⟨Z261,Z4033,Z261,Z261⟩,Z1141,Z2070,Z3112⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1341,Z2258,Z3524⟩,⟨Z691,Z1500,(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨Z966,(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,Z1877,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z334 79),Z4063,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1211,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z565,(R u32 Z1395 32),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z788,Z1546,(R Z2644 u123 123),Z3833⟩⟩,⟨⟨⟨Z159,Z3989,Z159,Z159⟩,Z1059,(R u98 Z1937 98),Z2972⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,Z1268,Z2179,Z3341⟩,⟨(R Z617 u80 80),Z1429,Z2365,Z3668⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),Z2719,Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4016,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),(R (R u39 Z1983 39) u55 55),Z3013⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1311,Z2231,Z3488⟩,⟨(R u79 Z656 79),(R (R Z1471 u31 31) u61 61),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3735⟩,⟨Z937,(R u39 Z1764 39),(R u56 Z2756 56),Z3902⟩⟩,⟨⟨⟨Z277,Z4040,Z277,Z277⟩,(R (R Z1155 u31 31) u55 55),Z2083,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z533 u15 15),Z1355,Z2265,Z3540⟩,⟨Z704,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R u56 Z2871 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R (R Z1899 u97 97) u103 103),Z2958⟩,⟨⟨Z353,Z4087,Z353,Z353⟩,Z1235,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨Z588,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨(R (R Z799 u15 15) u48 48),(R Z1550 u96 96),(R u56 Z2654 56),Z3848⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1070,(R u98 Z1944 98),Z2984⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1280,(R Z2195 u59 59),Z3392⟩,⟨Z628,(R Z1441 u96 96),(R u112 Z2370 112),Z3682⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4023,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),(R u56 (R u39 Z2017 39) 56),Z3071⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,(R u82 Z1323 82),(R Z2249 u48 48),Z3496⟩,⟨(R u79 Z660 79),Z1481,Z2512,Z3741⟩,⟨Z948,Z1780,(R u56 Z2768 56),Z3910⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u119 Z1174 119),Z2094,Z3177⟩,⟨(R u79 Z544 79),(R (R Z1367 u31 31) u59 59),Z2269,Z3559⟩,⟨(R Z718 u80 80),(R u32 Z1513 32),Z2604,Z3808⟩,⟨(R u18 Z984 18),(R u98 Z1836 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
