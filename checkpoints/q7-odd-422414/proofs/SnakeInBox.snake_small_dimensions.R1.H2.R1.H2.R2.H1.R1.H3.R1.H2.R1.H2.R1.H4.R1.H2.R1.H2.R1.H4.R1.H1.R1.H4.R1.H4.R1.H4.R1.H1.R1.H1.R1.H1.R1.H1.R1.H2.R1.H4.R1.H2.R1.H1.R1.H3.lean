import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2577050 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858445107246) (lf 90119) (lf 90119)) (lf 7315365933) (lf 63228026200147) (lf 2039929)) (node (node (lf 9731956875) (lf 15369715802) (lf 9731956875) (lf 9731956875)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3440943)) (node (lf 32437539397651) (lf 499757) (lf 53332555800657) (lf 3359079)) (node (lf 1026919682631073954) (lf 1663051) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 1006706695) (lf 15369420854) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 8929188018558074372242) (lf 1794235)) (node (node (lf 3422724115) (lf 16107044965) (lf 3422724115) (lf 3422724115)) (lf 1098981675319574676) (lf 8265118743802991411352) (lf 3522875)) (node (lf 120407060603019) (lf 1728707) (lf 8929260084949279064226) (lf 3482023)) (node (lf 127005875298439) (lf 7315529805) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 7583703087) (lf 16443449557) (lf 3350935)) (node (lf 99516339658901) (lf 991287) (lf 6510321755) (lf 3424585)) (node (lf 10335993998) (lf 5839069255) (lf 1612345848116068390) (lf 3187075)) (node (lf 1400875) (lf 5033746447) (lf 132506789224625) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 16107724912) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 118761685926038) (lf 3522845)) (node (lf 12282175639) (lf 12685107379) (lf 121510733455517) (lf 3178841)) (node (lf 811043) (lf 5973286983) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 102816082649227) (lf 62128917192781) (lf 16309313715) (lf 1335397)))) (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 63228026183699) (lf 1693419988130267224)) (node (node (lf 11745222795) (lf 133055537627226) (lf 11745222795) (lf 11745222795)) (lf 434227) (lf 136903762043093) (lf 3211569)) (node (lf 50031738724379) (lf 103916332548252) (lf 1585320401457315920) (lf 3211625)) (node (lf 56628540203047) (lf 6107521035) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 6241820755) (lf 7315628093)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 3691307031) (lf 51133398278219) (lf 3440961)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 860261) (lf 3391859)) (node (lf 8486322024707295297670) (lf 14027432139) (lf 1080994218402152620) (lf 95667980976156))) (node (node (node (lf 9740205152083657170950) (lf 14630469699) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670225) (lf 1761367) (lf 3514795)) (node (lf 1237015) (lf 335897) (lf 6241869901) (lf 3359055)) (node (lf 1253521) (lf 6912925767) (lf 127558852821158) (lf 3416479)) (node (lf 32438747488267) (lf 1504253957957533710) (lf 132506722107568) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 1777753) (lf 3260709)) (node (lf 14429642899) (lf 12550824091) (lf 1008927827197329612) (lf 3473755)) (node (lf 1859747) (lf 7047159881) (lf 132506789404841) (lf 102264245534736)) (node (lf 8633913991695816810658) (lf 62128917192721) (lf 8121131123) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 120410953392339) (lf 16712106200)) (node (node (lf 44533509398543) (lf 126458870415456) (lf 44533509398543) (lf 44533509398543)) (lf 499765) (lf 136903762043081) (lf 3424567)) (node (lf 10404368996933625331722) (lf 21475328048) (lf 15101272273) (lf 3391851)) (node (lf 88859811120682653817520134) (lf 120410282221707) (lf 15772442795) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 117660227125306) (lf 10134560903) (lf 10134560903)) (lf 96768768688294) (lf 5973385237) (lf 208914457788476)) (node (node (lf 10403111059) (lf 133056342933606) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 12765570287405265141786) (lf 3547567)) (node (lf 1286173) (lf 1679561) (lf 1908965) (lf 3277173)) (node (lf 7046766631) (lf 14832771277) (lf 62129722499121) (lf 13087506460))) (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 12617996333166656897046) (lf 3375377)) (node (lf 47832446984211) (lf 1531963) (lf 6510321741) (lf 3162451)) (node (lf 15100780697) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3359103)) (node (lf 90067113590792198824411146) (lf 7583965261) (lf 64329148555315) (lf 1597603))) (node (node (node (lf 95118293049483) (lf 15369683030) (lf 95118293049483) (lf 95118293049483)) (lf 102816619602099) (lf 66526963769431) (lf 3260711)) (node (lf 14429905047) (lf 4094124085) (lf 1008927826794610844) (lf 3375457)) (node (lf 1417379) (lf 14564270279) (lf 136905372803241) (lf 119856431841296)) (node (lf 1417261) (lf 132506252353737) (lf 8121131093) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 26941189349415) (lf 120410953375891) (lf 1990875)) (node (node (lf 14026940559) (lf 136354475212896) (lf 14026940559) (lf 14026940559)) (lf 12685058227) (lf 136904298930377) (lf 3359035)) (node (lf 14698127515) (lf 680003) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 127005875314855) (lf 1679437) (lf 7315742797) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14832804051) (lf 3227907)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 100617260679318) (lf 990912328639266970) (lf 3260741)) (node (lf 8117414155484147122316) (lf 1876173) (lf 57731273482311) (lf 3375481)) (node (lf 11879653543) (lf 6376005707) (lf 1657386792527724592) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 15436636262) (lf 5033517067) (lf 5033517067)) (lf 797232803100295312) (lf 119311441748119) (lf 3244315)) (node (lf 10268893331) (lf 1414163272303001642) (lf 6241755165) (lf 3359063)) (node (lf 1335331) (lf 963880284776317062) (lf 66527500754985) (lf 3473791)) (node (lf 96218878664843) (lf 5436416017) (lf 1666395641519685682) (lf 14631067738))) (node (node (node (lf 1140973575) (lf 133055269191766) (lf 1140973575) (lf 1140973575)) (lf 102816619585683) (lf 66526963769429) (lf 3309867)) (node (lf 14563877015) (lf 4094124085) (lf 6376087639) (lf 3539297)) (node (lf 1876137) (lf 15638077641) (lf 1925227) (lf 126453501706256)) (node (lf 7315234859) (lf 1080978823225868432) (lf 136905641074869) (lf 102266258800686))))) (node (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (lf 7315234829) (lf 63228026216531) (lf 66528306077785)) (node (node (lf 96216999387275) (lf 126458467762266) (lf 96216999387275) (lf 96216999387275)) (lf 8929061900174174208146) (lf 103972048106303450790821912) (lf 3457327)) (node (lf 50029725442067) (lf 499741) (lf 12986944728738600517712) (lf 3408231)) (node (lf 1368103) (lf 6107537483) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 1360113478899384334) (lf 8929206032956583854226) (lf 133056612221114)) (node (node (lf 1812127763) (lf 16108003440) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 9150562459341049888920) (lf 3350935)) (node (lf 120409073885339) (lf 1859779) (lf 8929278099347788546210) (lf 3506545)) (node (lf 6715398561535624495238) (lf 5436448781) (lf 132507057873101) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688721) (lf 14564368533) (lf 3416479)) (node (lf 954848893111279762) (lf 8120623129) (lf 53332555816989) (lf 3490121)) (node (lf 1286297) (lf 6912811079) (lf 1612345298024710182) (lf 3219847)) (node (lf 32438747504683) (lf 1504253957957566534) (lf 132506990739664) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 63225878454323) (lf 972895731106496662) (lf 3178789)) (node (lf 14429659287) (lf 12685107371) (lf 121510733389981) (lf 3211609)) (node (lf 1368227) (lf 7047028807) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 129205167055019) (lf 53331750395921) (lf 16309182643) (lf 15435874339)))) (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 102157552558725185994768402) (lf 136905641238745)) (node (node (lf 11745222791) (lf 136354072559706) (lf 11745222791) (lf 11745222791)) (lf 4094074931) (lf 123709622509769) (lf 3162419)) (node (lf 50031738707987) (lf 103916332482716) (lf 1585320401323098192) (lf 3309929)) (node (lf 56628003266567) (lf 7181262859) (lf 15906726115) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 7852433491) (lf 208914994790492)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 30239992635415) (lf 12765570287955625001034) (lf 3473729)) (node (lf 14698111115) (lf 1646787) (lf 893029) (lf 3424627)) (node (lf 3288670247) (lf 14832738507) (lf 1067481769849749676) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 14631329882) (lf 900812294115631238) (lf 900812294115631238)) (lf 7583703081) (lf 48934106587207) (lf 3547567)) (node (lf 47830433718291) (lf 991273) (lf 6241869853) (lf 3457359)) (node (lf 1843353) (lf 5839052807) (lf 127558852591782) (lf 3441021)) (node (lf 58827831894059) (lf 1504253957554880526) (lf 1085497268139327664) (lf 12482723875))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878437907) (lf 53332287348821) (lf 3309861)) (node (lf 118209782145171) (lf 12550758555) (lf 1008927827197329564) (lf 3490139)) (node (lf 434221) (lf 5973286921) (lf 136904835915977) (lf 9664225296)) (node (lf 8633859947400709554314) (lf 132506252353741) (lf 66528306159669) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 133605092925651) (lf 136905574121688)) (node (node (lf 10035389090457605750796) (lf 128657893703776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 434197) (lf 136903762043033) (lf 3522871)) (node (lf 10537361555) (lf 1597507) (lf 123709823844560) (lf 3457387)) (node (lf 100617059377319) (lf 1053962173263995074) (lf 1062978719843958954) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 7852499029) (lf 3129438)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 12282380454) (lf 14832853203) (lf 3178821)) (node (lf 10478164998020038606868) (lf 1745097) (lf 1941733) (lf 3309941)) (node (lf 401449) (lf 15906513101) (lf 62129454063665) (lf 117658213859356))) (node (node (node (lf 2885804043) (lf 1597541) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 12617996333166656798742) (lf 3490065)) (node (lf 47832446984199) (lf 33539064487979) (lf 53332555702301) (lf 3277139)) (node (lf 15100780689) (lf 127008023060679) (lf 62129454243913) (lf 3383707)) (node (lf 90068884478223274941366282) (lf 5436448785) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 126458199326806) (lf 112710479093899) (lf 112710479093899)) (lf 100617462112403) (lf 53332287348761) (lf 3309863)) (node (lf 118209782145159) (lf 4094124077) (lf 6510338139) (lf 3408225)) (node (lf 1482915) (lf 15638012103) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 3288703019) (lf 132505178546321) (lf 112434528969722038816768052) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (lf 26941189349391) (lf 133605092909203) (lf 1990843)) (node (node (lf 14027202705) (lf 15436914790) (lf 14027202705) (lf 14027202705)) (lf 16443154611) (lf 123709622395033) (lf 3391803)) (node (lf 102814874558611) (lf 811075) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 100617059360903) (lf 5436448843) (lf 7315742765) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 3288719405) (lf 16443416787) (lf 3260675)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 450613) (lf 1810525) (lf 3293509)) (node (lf 1269911) (lf 1876181) (lf 57731273252903) (lf 3408249)) (node (lf 11342766217) (lf 5436432399) (lf 1657386792259289136) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 15704342595) (lf 9597722763) (lf 9597722763)) (lf 1080961228892078224) (lf 119311441649815) (lf 3293467)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 123709890978005) (lf 3424599)) (node (lf 319523) (lf 1035937878814244998) (lf 66528037642313) (lf 3506559)) (node (lf 129204361732267) (lf 7584096337) (lf 1666395090623021106) (lf 15033172003))) (node (node (node (lf 3154255887) (lf 136353804124246) (lf 3154255887) (lf 3154255887)) (lf 133603213631667) (lf 53332287332377) (lf 3326251)) (node (lf 14563877013) (lf 4094124077) (lf 778331) (lf 3162467)) (node (lf 1482925) (lf 14027399305) (lf 59930565173323) (lf 128652524994576)) (node (lf 4094042157) (lf 1728595) (lf 1117027414004498644) (lf 11677491246))))) (node (node (node (node (node (lf 155659) (lf 11677769774) (lf 155659) (lf 155659)) (lf 11879686315) (lf 50033618214931) (lf 8121131097)) (node (node (lf 9731956871) (lf 128657491050586) (lf 9731956871) (lf 9731956871)) (lf 8929061901273685835922) (lf 103972048137830297449857048) (lf 3506479)) (node (lf 32437539397643) (lf 103916399665309) (lf 1585320401457348696) (lf 3424615)) (node (lf 56628003282983) (lf 7181279307) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 1744981) (lf 7852630109)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 3691405351) (lf 9150593986187708924056) (lf 3375425)) (node (lf 12550627475) (lf 630857) (lf 1876069) (lf 3539313)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 132507057873069) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 14362001475) (lf 13745036271623) (lf 13745036271623)) (lf 3288702993) (lf 16443482325) (lf 3449251)) (node (lf 954862087250813074) (lf 434201) (lf 6241869909) (lf 3162443)) (node (lf 1286289) (lf 4899528711) (lf 128108608413863) (lf 3375485)) (node (lf 58827026571307) (lf 1504246260973486094) (lf 132506990739632) (lf 11677319203))) (node (node (node (lf 13624270987) (lf 16241942642) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 118761685827734) (lf 3195173)) (node (lf 118209782161559) (lf 102816351084699) (lf 123709890928797) (lf 3359067)) (node (lf 1400995) (lf 5973352521) (lf 136905372803303) (lf 95667175669776)) (node (lf 129204361715851) (lf 62128917192777) (lf 1099011914909499570) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 783705509597364358) (lf 15033213024) (lf 783705509597364358) (lf 783705509597364358)) (lf 3557187605) (lf 136904298930391) (lf 3277107)) (node (lf 50031738707979) (lf 103915929829532) (lf 15101305049) (lf 3342697)) (node (lf 56628540137479) (lf 99740291233316286277107722) (lf 15906726059) (lf 102264782405656))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 6241853525) (lf 208914994790460)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3506497)) (node (lf 14698373275) (lf 1679555) (lf 958565) (lf 3506547)) (node (lf 335911) (lf 15906480331) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 15033172035) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703057) (lf 48934106488855) (lf 3383707)) (node (lf 47830433718279) (lf 991257) (lf 6510321749) (lf 3490127)) (node (lf 1843345) (lf 6912794631) (lf 127008761233574) (lf 3473789)) (node (lf 58827026554891) (lf 1712209) (lf 1990771) (lf 12483584058))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 92484965266054652776169490) (lf 66526426882133) (lf 3326245)) (node (lf 12282159239) (lf 846779546229620890) (lf 1008927827197264028) (lf 3539291)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 136904835915945) (lf 13087408144)) (node (lf 8633913990596238000266) (lf 123709085556881) (lf 7852679253) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 118211795902611) (lf 16712007896)) (node (node (lf 10035389090457605750792) (lf 131956428636256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 958517) (lf 136904298930389) (lf 3211577)) (node (lf 10537361547) (lf 581699) (lf 1859683) (lf 3244397)) (node (lf 127005338443943) (lf 981896882577490058) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 96768768655502) (lf 7852433429) (lf 3162371)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 12282380438) (lf 121510733439131) (lf 3195205)) (node (lf 10478164998020038606860) (lf 1876169) (lf 2007269) (lf 3342709)) (node (lf 7046832169) (lf 15906611405) (lf 1657386792527921232) (lf 119857237147676))) (node (node (node (lf 5033287691) (lf 1876163) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 12617996332616565440534) (lf 3162391)) (node (lf 10256632912558071889926) (lf 33539064422427) (lf 6510321693) (lf 3293523)) (node (lf 15100747921) (lf 118210990497927) (lf 62129454243881) (lf 3408255)) (node (lf 90068884532266470469812234) (lf 6510223433) (lf 1666395641519816786) (lf 14362632278))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 66526426882121) (lf 3162411)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 6510338135) (lf 3490145)) (node (lf 1417385) (lf 13490512009) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 4094009387) (lf 132506252353681) (lf 136905641320661) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 123157516910646) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189316623) (lf 8929206034056162730178) (lf 1925339)) (node (node (lf 7674638247921714299016) (lf 15704342629) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058197) (lf 136904298930329) (lf 3473723)) (node (lf 120407060603027) (lf 1630403) (lf 133606435250403) (lf 3408241)) (node (lf 127005875364007) (lf 6241755211) (lf 7584194637) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 14295916693) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 450601) (lf 53332555817045) (lf 3342661)) (node (lf 1269903) (lf 1026937276964864194) (lf 1612345848116297798) (lf 3424633)) (node (lf 15637749927) (lf 5436399631) (lf 132507057856721) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 15705071722) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 118211661586583) (lf 3375389)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 123709890977997) (lf 3473751)) (node (lf 352291) (lf 1646665) (lf 66528037642281) (lf 3539327)) (node (lf 102815948431499) (lf 6510223377) (lf 16443662563) (lf 15033720928))) (node (node (node (lf 3154239499) (lf 123159932829786) (lf 3154239499) (lf 3154239499)) (lf 133602945163411) (lf 66526963769417) (lf 3359023)) (node (lf 972861642219094152) (lf 4094124061) (lf 778327) (lf 3309923)) (node (lf 1876141) (lf 15638143177) (lf 59930565173291) (lf 131951059927056)) (node (lf 3288702989) (lf 50033618231379) (lf 1103514964915290292) (lf 13087653934))))) (node (node (node (node (node (lf 548883) (lf 15369355310) (lf 548883) (lf 548883)) (lf 12684992683) (lf 63227757748243) (lf 8121032793)) (node (node (lf 11745239183) (lf 131956025983066) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 123709622509781) (lf 3522863)) (node (lf 50029725442059) (lf 103916399599773) (lf 1585320401457348688) (lf 3457383)) (node (lf 56628540153895) (lf 7181393995) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 5973385299) (lf 7852630077)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 3691405335) (lf 1794139) (lf 3408193)) (node (lf 14698111123) (lf 696397) (lf 827491) (lf 3359091)) (node (lf 8486322021408760414342) (lf 7315496973) (lf 132507057627309) (lf 10940022812))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 7583703085) (lf 16443416725) (lf 3482023)) (node (lf 954862087519273109) (lf 991285) (lf 51133398294557) (lf 3342667)) (node (lf 1843357) (lf 56630687899719) (lf 127558852821190) (lf 3391869)) (node (lf 58827831877675) (lf 1504253957957566478) (lf 132506990543024) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 118211594469526) (lf 3227941)) (node (lf 12282159251) (lf 12550824107) (lf 123709890863261) (lf 3391835)) (node (lf 1466531) (lf 7047094345) (lf 132506789404873) (lf 100065222246416)) (node (lf 129205167022219) (lf 53331750363153) (lf 2007157) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 102158438020455122562727954) (lf 16712106216)) (node (node (lf 1187857) (lf 15369764960) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 123709622509721) (lf 3326259)) (node (lf 10404224881745549475850) (lf 499761) (lf 15101305041) (lf 3359083)) (node (lf 88858040197222780681601030) (lf 129207314784459) (lf 130307900137643) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 13087752250) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 7852466261) (lf 208914994659388)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3522881)) (node (lf 8043618171440365453450) (lf 1745091) (lf 1876195) (lf 3539315)) (node (lf 2751782921) (lf 13758980237) (lf 62129722695729) (lf 10469531676))) (node (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (lf 91882494582086001678942224) (lf 12617996333166656897094) (lf 3293449)) (node (lf 47832447000599) (lf 11511308763640348606488) (lf 53332555767837) (lf 3539279)) (node (lf 10537345169) (lf 56630687883271) (lf 1908841) (lf 3539325)) (node (lf 58827831861259) (lf 6510223437) (lf 64329148555347) (lf 1597475))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3162407)) (node (lf 14429642887) (lf 1548349) (lf 995415378645057692) (lf 3318163)) (node (lf 1384611) (lf 14027399367) (lf 136905372803273) (lf 117657408552976)) (node (lf 8633913991695749628042) (lf 132505178579089) (lf 7852679221) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 133605361377491) (lf 1990891)) (node (node (lf 11879456911) (lf 133055940280416) (lf 11879456911) (lf 11879456911)) (lf 7852236853) (lf 123709622493337) (lf 3326265)) (node (lf 12550643867) (lf 614467) (lf 63229100089443) (lf 3309933)) (node (lf 100616656707719) (lf 1053954476615417994) (lf 7584194667) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 14564368595) (lf 3187075)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 12282282134) (lf 14698569883) (lf 3227973)) (node (lf 12684861589) (lf 1745101) (lf 1892455) (lf 3252619)) (node (lf 860201) (lf 5436432455) (lf 1657386792527921200) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 132503030849681) (lf 119311441748167) (lf 3162395)) (node (lf 10256777027746147745798) (lf 32439015923739) (lf 6241820701) (lf 3342675)) (node (lf 123155772539024) (lf 127008023044231) (lf 66527500755017) (lf 3441023)) (node (lf 102816082665643) (lf 7583965257) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 1140973579) (lf 131955757547606) (lf 1140973579) (lf 1140973579)) (lf 102816485367955) (lf 66526426882073) (lf 3244331)) (node (lf 5972893705) (lf 499771) (lf 794719) (lf 3514795)) (node (lf 1482921) (lf 14564335817) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 3020251149) (lf 1008921229187940496) (lf 136905641320629) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 8043744303020015894674) (lf 1925307)) (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 9150593986187843240136) (lf 3506491)) (node (lf 102814874558603) (lf 1663171) (lf 8634112179769926238370) (lf 3457393)) (node (lf 127005338427527) (lf 6241787981) (lf 7584194605) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 14832836821) (lf 3326211)) (node (node (lf 99516071190675) (lf 136355683172466) (lf 99516071190675) (lf 99516071190675)) (lf 450585) (lf 53332555817037) (lf 3211591)) (node (lf 1237135) (lf 1630279) (lf 1612345848116297766) (lf 3449251)) (node (lf 15637815465) (lf 6375956551) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 16107044931) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 118761685926086) (lf 3490077)) (node (lf 10268893319) (lf 1414162721943142426) (lf 123709890977949) (lf 3490135)) (node (lf 417827) (lf 5436416071) (lf 108807456308923179341512744) (lf 83572547584016)) (node (lf 129205167038635) (lf 7583965201) (lf 16443662547) (lf 1876003))) (node (node (node (lf 3154239495) (lf 14630559834) (lf 3154239495) (lf 3154239495)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3408175)) (node (lf 1269787) (lf 499765) (lf 1843297) (lf 3342691)) (node (lf 1876149) (lf 15638012041) (lf 59930564976683) (lf 133050571571216)) (node (lf 7315267629) (lf 63227757764691) (lf 1117027413064843444) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d92460c41708bd 0xf0a461c24d0482 0x14f2462c3db09ee 0x14fa463c3150636) (w 0xcf2464c15b02c2 0x230c2dd48cb86ee 0x1c063a98700919b 0x233e44885511131)) (q (w 0x1544468c4810f39 0x23563a986a491a7 0x22f444a84810f41 0x1abe32586ae91af) (w 0x234645988d11121 0x1aa439ec73f0e79 0x23663a9867c8d53 0x18ca46dc5510c11))) (q (q (w 0x1bc2326c64d0ea2 0x1d4c3a848dd8ea6 0x238631986f111bf 0x1d4c34c48e38a12) (w 0x22bc1f487788d33 0x1c1e323870691cb 0x237c39c48e78a86 0x235433e48df8c66)) (q (w 0x23a60de85768cfb 0x1d44475c7530e35 0x23be31985bb11db 0x23c606d827d0569) (w 0x8da329c6f70ca5 0x62410f48f383c6 0x221c26187be91eb 0x23e63ad863291ef)))) (q (q (q (w 0x233247dc2f50f7d 0x72c11048cd8aa2 0x23fe30385ba91fb 0x2406378871b0a12) (w 0x9bc33187410d15 0x3c40a0426f82da 0xdcc2a285748d17 0x17241d985c49207)) (q (w 0xce019804c920b 0x241e1b7837708c9 0x1712484c6990d49 0x6742a4490b8aca) (w 0x243e2498614921b 0x1bca488c49d0c29 0x72489c7470e92 0x7248ac8470faa))) (q (q (w 0x1fdc40b87c90112 0x246637b86f4922f 0x2476283891b8d5a 0x1b3248fc7210d95) (w 0x1a1634286cd8dee 0x1a9a348c6450d21 0xc44490c7470e92 0x474090801c9247)) (q (w 0x1b963a986e4924b 0x192434f49278de2 0x24a63a4869a8c93 0x20ca324c6490dd5) (w 0x249641787cd124a 0x1f6642587d90039 0x2494091811b023e 0x48e37287448237))))) (q (q (q (q (w 0x1f763ee884f0039 0x1f3641787cd0039 0x19b419486410d79 0x1d5e3ab8632924b) (w 0x24ae27d84fd10d5 0x88c496c6470d05 0x13f4436492f8d56 0x1cfc36d493189ee)) (q (w 0x1b663a986d88db7 0x1f2640b87c90039 0x18cc34187210eb1 0x1a1a499c2230d07) (w 0xb0443d46878c96 0x11c441549359032 0x1bc249bc81d1032 0x1d243a349398db2))) (q (q (w 0x24f624986109277 0x226249fc1bd0301 0x250e40e89418582 0x5b434a87430cc9) (w 0x21c43ea81808d2b 0x251635983288fab 0x19060b686410cd9 0xa4e19482930d7a)) (q (w 0x185429a85f7127d 0xc42336c1630c22 0x1064230491b9236 0x58c0b382b8927f) (w 0x4a409287d8928f 0x2240a04949825a 0x119a4a6c1291297 0xc424a7c31d0642)))) (q (q (q (w 0x1d4c364492f925e 0x1b9a4a9c6f112a3 0x159443946e78e92 0x67411b495590ee) (w 0x22c4201888292af 0xc4446a875092b3 0x2576181895b8c66 0x257e41d82f50f75)) (q (w 0x25863e082f51081 0x1ef24b1c3030f51 0xc8c2a649658606 0x15442a04967863a) (w 0x22a434a82ce92d3 0x251e4a3801c8d2b 0x145c449496b929e 0x25be0f0823292db))) (q (q (w 0x6924b8c41508c1 0xde42ba41a582c6 0x1d6a4b9c5c70b8a 0x14d4307475b8dee) (w 0x9e415a49758a62 0xddc1be85c892ef 0x25ee323871e92f3 0x25f63ff84711021)) (q (w 0x25fe3db84cb10f9 0xb724c0c7530e1d 0x1caa4c1c2fd0396 0x13ec43e472b8e7e) (w 0x1c9e3a98726930b 0x16aa387c8d50e1d 0x1d0431a48d58a66 0x5b40048663130f)))))) (q (q (q (q (q (w 0x7360e281cd1313 0x1ca24c5c4f71125 0x72c11247298e92 0x88433e8310931b) (w 0x264611f82f7131f 0x224c9c25d0561 0x1c7231ac6370c6a 0x179c31646379276)) (q (w 0x26562f485d88e3b 0x19fa4cbc20503d9 0x1e924ccc69b0e92 0xb724cdc2bf0582) (w 0x72c40849099212 0xb043fb499d9086 0x268627b8896933f 0x22624d1c4f71039))) (q (q (w 0x13dc4c249a589ee 0x269e0c48224930b 0x18ba325c64b0d41 0x3240a046a185fa) (w 0x26ae0c485429353 0x14860b4852f0a41 0x17142e3837907ed 0x1b2647586c8935b)) (q (w 0x191e38f86470d55 0x176a38fc2c110d1 0x13dc42748eb84ce 0x1c4e3908712935f) (w 0x81e103820b0465 0xb6a4d8c1b90465 0x72c2c349b384ce 0x26de3a48710936b)))) (q (q (q (w 0xb624dcc4f70fb9 0x13dc44849bb8c96 0x26fe27b8834937b 0x1b424e0c5950b85) (w 0x270e35986d18e82 0x1b124e2c54f0a79 0x8fc3be46c58e82 0x85c12089c7901a)) (q (w 0x271e46189c69393 0x1c6a4e5c5970c61 0xefc2a146d98db2 0x191438887050b12) (w 0x89433f86810c86 0x16e21dfc5170396 0x1cfc38246438b2e 0x19fe26e833c8c8b))) (q (q (w 0x1a0601e804108cd 0x1184382c43f0679 0x502388c3b1120e 0x5ec12d4907824e) (w 0x171c0df8574939b 0x122c19e49cf8b86 0x126419e49d1890e 0x19fe26d867e93a7)) (q (w 0x18524eac4b308c1 0x79411b49d78a9e 0x276e389858693b3 0x277634e892d0441) (w 0x1e1e3c887870039 0x1aca4efc4fb1101 0x261e1948009130e 0x724f0c4fb1115))))) (q (q (q (q (w 0xfc419e416f82de 0x279627d881a93c7 0x5b24f3c4fb0f29 0x13f43ff4925924a) (w 0x21ac08487b293d3 0x1ffc27c880093d7 0x147e297851e93db 0xd624f7c4f71005)) (q (w 0x246c28249f186e2 0x13ac19b84ec9237 0x13b637b872289d7 0x2492391c41708c1) (w 0xb2c21a83a70406 0x4d43178631058e 0x80e32e87450266 0x14121d3c2730569))) (q (q (w 0x1b9c3aa443591c2 0x27ce31984ab0cbb 0x261a4fac4f30982 0x11821c1c3830712) (w 0x54c1fc49f7891a 0x27e619b83330a26 0x160a2d5c3b50b55 0xdd402649fb8b2e)) (q (w 0x15942e44035806a 0x114c49c850886eb 0x10141fe89869273 0x126c24b833c93fb) (w 0x8e42a785c88937 0x274e24a89d293ff 0x16aa4f1c3eb13c5 0x28062e485c3041e)))) (q (q (q (w 0x25e42e285a70679 0x187430b84229407 0x281e26084ae940b 0x1bd24d8c9b1046d) (w 0xf942da44ed89da 0xf6c28346f58aa6 0x1d663ac86329413 0xf2c365c6cb0e42)) (q (w 0x282e1ed85b48e43 0x28360cc85690a91 0x10d2507c3d50a11 0x1d6c36f4a118976) (w 0x1d54319475b8c66 0x285626a84349427 0x1d5250bc4c10869 0x1d1e31987470e92))) (q (q (w 0x1af419447558c56 0x28663a2862c8d7b 0x18c250dc0e50f11 0x23742814a1d9242) (w 0x1bdc36f48dd8ea2 0x144c0a683f88dbf 0x28861e683c2943f 0x18cc16f864b0eb9)) (q (w 0x288e1ad845e85bf 0x1182349c6b10d25 0xb6a512c45f007e 0x52c3c44a2785fa) (w 0x28ae0a682589453 0xada511ca251445 0x28be0208a2d807e 0x144a518c48d0c21))))))) (q (q (q (q (q (q (w 0x51c3d44a33891a 0x236a51bc4cb146b 0xf40d248df91be 0x113a51cc2b3056a) (w 0xecc2894a3b8692 0x23b43194a3d876a 0xb340aa878891db 0x28fe38d85b71186)) (q (w 0xca437d87410d65 0x29062a8853c8d67 0x1852521c0b50569 0x1adc1944a458ada) (w 0x16d431b862a8d6f 0x152402083588c6f 0x23a42a64a478a8e 0x1d2450948e98a8e))) (q (q (w 0x1d2616e869b8d36 0x141a524c5650c19 0x12345114a4b8de2 0x293e0de8572949b) (w 0x179c3174a518c2a 0xf7c0a9876494a7 0x119c07284a494ab 0x1aec1944a5788be)) (q (w 0x296616687888d77 0x14f42a181b10ac5 0x237646e863294b7 0x1baa4e1c9c30651) (w 0x237c40646eb8dee 0x1ff45114a5d9012 0x1d4c38d88cc94bf 0x203440486330ea2)))) (q (q (q (w 0x1d4e2438a228ea3 0x286a34dc69b05b5 0x141a466c99f059a 0x1b2c1e148e191c2) (w 0x18cc32e84ac933f 0x286e1a483c28cbb 0x170a530c3491189 0x60c29f4a638aca)) (q (w 0x299e046814094cb 0x1482534c33f0791 0x6ec01945218646 0x6ee0b4851e8067) (w 0x68a141c1670505 0x58c0d441a382c6 0x147e29a85fa8353 0x17f220fc321083d))) (q (q (w 0x5a429145fb8a6a 0xd6618e83588a47 0x108a140c1670501 0x5940f444238642) (w 0x7b60b281ec83d3 0xe520f5c16503d5 0xc8420e4395863e 0x10861908420883b)) (q (w 0xa120d3c163034d 0x14c4481428582ce 0xd6e18e835a8bfb 0x17fa13fc16704fd) (w 0x5940f745ff8a6a 0xe5e18f839683df 0x15ca1c9c31f0725 0x14c42bb45738a62))))) (q (q (q (q (w 0x16a629985a88aef 0x265a2bac5310ae9 0xc744f8490382ca 0x27c61908a04932f) (w 0x157a0e9c15d03a5 0xc541a8455f8a52 0xe3618b838c86a3 0x15820eac15d03a9)) (q (w 0x14a42b145618a52 0x17ce29685f28ac7 0x63a136c15f04d9 0x14ac2d0418f82b6) (w 0x103e18c840e8b43 0x1032205c3190815 0x5740e8440d8632 0x6460ad819083a3))) (q (q (w 0x146a28cc1610a31 0x2244ec451b82c2 0x28162798a0693b3 0x1a52137c15f04dd) (w 0x253c38846958fe6 0x27e627289f88e23 0x24e20e6c15d0399 0xc5c1c1493989ea)) (q (w 0x281e2798a168707 0x224fec31913f9 0x18fc004463d8c7a 0x18e631c80088c7f) (w 0x5b2004c63b0011 0x19940b6463b8cc6 0x1996333816c8cc7 0x5b2333c66902d9)))) (q (q (q (w 0x1ad4194416d8cd6 0xca635c83288cd3 0xdb2335c6c306d9 0x1d74319436d8d82) (w 0xdb639f836c8c67 0x19aa32fc6f70cbd 0x1ac4330466b8dee 0x1ac63a086fa8cc3)) (q (w 0x195a32ac7410ca9 0x1d0433746578e82 0x19d63a086748cdf 0x19a2331c7430cc5) (w 0x1cdc31c46698e86 0x199639b86648c73 0x19c235ac7370d6d 0x1c6400446718e32))) (q (q (w 0x199e38c86668013 0x193a194c7190651 0x1bbc32d464f8dde 0x1ade37786d48cb7) (w 0x1aea31ec6ef0c79 0x1a8c33d46b98dde 0x1a3e351868e8cf7 0x18fa34bc6a30d2d)) (q (w 0x58c00e463f8d46 0x5ce0b9801c82c7 0x720b4c1690039 0x59400e415982b2) (w 0x59e0b3801c82cb 0x720b8c1710039 0x1f9400e46a38fc2 0x1b063f8801c8d77)))))) (q (q (q (q (q (w 0x72361c7ed0039 0x1fd400e46d58f4e 0x1bde3f4801c8ddf 0x60200ec7630039) (w 0x540c0400f801e 0x6600c8180802b 0x14620c0c7d10301 0xc6c28d45198636)) (q (w 0x146629385188a37 0x6ea28dc5270a35 0x14bc29146fb8646 0x17f60de85fc8a47) (w 0x5620b4c32302d1 0x214c35141598f9e 0x60642a81808d47 0x1b0235dc8590d75))) (q (q (w 0x218436146c190ca 0x1b563d886d48d87 0x1bda377c8690ddd 0x1db400e46f790ba) (w 0x11d423686b8803b 0x1cde23b8a288e33 0x247c39fc3871435 0x165c2da47418eb2)) (q (w 0x185c40585510e87 0x15442cb8a3e8ebb 0x1cfa3b1c6171016 0x15d42e447a7879a) (w 0x1f4646a820f02ea 0x1d8c40687a7139e 0x20443ac864d123e 0x185c4058801100e)))) (q (q (q (w 0x1d8e40487ff13da 0x1ea43f0c109144d 0x24a43d3851309ca 0x12543ac8a13123e) (w 0x20243ff89ed0ec6 0x20043fe8807067a 0x1fe412e86171016 0x1794403833d0ea6)) (q (w 0x185c3fe81bb0c36 0x1d6448f87a68ea7 0x20043ff89ed0ec7 0x111451185131012) (w 0x201c19e87530882 0x1d4e30b880b0ffa 0x24ec2db830f0c59 0x1e9e3ac8a1312f6))) (q (q (w 0x1ffc30b87631015 0x1ff4403833d0826 0x10e440085131012 0x1d4c20989ed086e) (w 0x18643fe8807067a 0x5400781668ea7 0xfac3ae880c8ec7 0x1f8451a475d879a)) (q (w 0x1f964f68a131252 0x271c18847e99002 0x29623f8c2f70fdb 0x1fa452f87f5891e) (w 0x179430d825d0ff2 0x1fa630b87fd0376 0x12c242ac4fb1001 0x4243d44a1b870e))))) (q (q (q (q (w 0x289e25d84e7095a 0x1fd4251c14b0945 0x1d745138a298a26 0x1d6447c897b0dd6) (w 0x13ec1fd8811066e 0x20443f4861b0ff2 0x1d7640087531012 0x1fe4308848d0fc9)) (q (w 0x6ec2f2861b04ba 0x1d7430b88010ffa 0x1f963738a128377 0x1fda3f4c38713e5) (w 0x1b7c22880cf056a 0x1e2405a80bb11f2 0x12743ff89ed083e 0xfec3088469091a))) (q (q (w 0x1d4c19b875d0376 0x1d761b289248377 0x182421881f70366 0x4d416e85b50b6e) (w 0x192c4bd873d0266 0x1d3c3a6874b0cc2 0x4242a885970c5e 0x28043d4880d05fa)) (q (w 0x201c25d84e70762 0xe643e287fb100a 0x13ec3a849f39016 0x144c1e683ed07d6) (w 0x5dc143857513e6 0x202430d85ff0ff2 0x179c30b8753066e 0x1fd44f643ed9022)))) (q (q (q (w 0x24923a8c46914ba 0x24123fac5570ab2 0x5ec2ba87511456 0x20441f685ff02ee) (w 0x179c4008753066e 0x1d043ff43ed8376 0x144c1e68a2309f6 0x1d1427d864c8e83)) (q (w 0x139c3d482fd0c5e 0x1ff43a088010976 0x202c40087531012 0x1fe40dd85e70c2e) (w 0x132c35047418c36 0x19343a281470f52 0x1fe43a0848d13da 0x179c40083ed0c36))) (q (q (w 0x6ee0dd85df0376 0x16e21f6c64d0d49 0x60c15b46a191da 0x128e25185128e83) (w 0x23520ddc6190375 0x1d462e185c9041e 0x20344fd87130eb1 0xcfc4cf47539016)) (q (w 0xc04320499f88be 0x27ce3f284ae93db 0x12ec27287a90212 0x12ba515c3870ff2) (w 0x132c08486310246 0xcfc4744a3f85fa 0x1d4c36685150786 0x274c52ec80711f2)))))))) (q (q (q (q (q (q (q (w 0x28fc3d48a5513f2 0xe1c3fc880d0b2e 0xcf430d86191002 0x202c0dd87fd100e) (w 0x42410149f98c2e 0xf0c3d483410996 0x23e432686cd028e 0x1f143fd88051022)) (q (w 0x2922101c7ff05ee 0x104c4cf4a5f8bea 0x144c1e68a5f0406 0xd2c1a089868407) (w 0x1e241668810933f 0x27e4101849713a6 0x185c40583871456 0x1ff4403833d0376))) (q (q (w 0x1864400861b0ff2 0x80e30c880109f6 0xc4224bc8ed0b69 0x29543d449f9943a) (w 0x107e05a841e943b 0x9ba365c6cb078d 0xf7c2dc4a2b8366 0x29b6006812e94d7)) (q (w 0x202a537c1c71249 0x27cc30b8a71870e 0x139c3d481090976 0x27ce101861b0ff2) (w 0xf341f5838714b9 0x185c40582030376 0xcdc40889f31452 0x39c15a49f38406)))) (q (q (q (w 0x28fc51a4a2984fa 0xfac4068597070e 0x186c3fc86171016 0x159450042038406) (w 0x29ce12e82b494bb 0x17242ca823913f1 0x20324fcc5650b86 0x132c51f89f90b2e)) (q (w 0x80c5388a3505ee 0x202c30d87f913e6 0x1a820ddc1bb0c2e 0x271c4ad42038b2e) (w 0x1a860a6814712c6 0x6ec4f9c6191001 0x29c61ab84668377 0x6ee0dd861910a9))) (q (q (w 0xf2253ac49514bd 0xe0a53bc079069a 0x48c2564a798812 0x29ee3a3862e8247) (w 0x18c453ec5950b8d 0x284c4ae893b0472 0x424091862e94ff 0x187c3fc412385fa)) (q (w 0x18ac17e85971016 0x17a440687470c5e 0x12ec0dd880f1022 0x136c27287a910aa) (w 0x2a063fe8807067a 0x12ac2ea857b0c55 0x1b943938a839276 0x1cee2f487390e76))))) (q (q (q (q (w 0x153c39d87370c11 0x187c405850f0ea2 0x1ffc20181230ff2 0x200427287a90976) (w 0x203c40885e909b6 0x1ff4403833d0376 0x247c1e547379502 0x1cdc46684608e77)) (q (w 0xcf44088439087e 0x136c42a87fd100e 0x18443fe8807067a 0x201c19e843f088a) (w 0x174c25647378ffa 0x1b9c2e9c62f0fc2 0x193450987451252 0x18ba42ac10905fa))) (q (q (w 0x17a426583031246 0x248e39b8a1e919b 0xe0a50fc03902c5 0x2a161a58a818682) (w 0x1c2a543c5e70ba9 0x1ae438b4a898d72 0x2a2e10087178b42 0x2962546c3f90a25)) (q (w 0x48a52cc8110296 0x167449241238996 0x12544914a8f8b3e 0x29643fe8807067a) (w 0x2a461fd84609247 0x1842549c5a50b89 0x2a5e3178a958bce 0x51c3d484cb0606)))) (q (q (q (w 0xcf424a864d0e8a 0x2a6652c87fd100e 0x174e26581090ba5 0x14f254dc6470b75) (w 0x293428b87ff0692 0x153c2b2843b1012 0x1d5c32286150c22 0x125430e880b1246)) (q (w 0x29643fe8807067a 0x2a6440081bb101e 0x3c40d185489247 0x28942918565148a) (w 0x104430e8a2308c2 0x13ec0a6880107f2 0x125428981bb13d2 0x27a63fe8807067a))) (q (q (w 0x248a54cca9b0621 0x1cde39b8a5913d2 0x2332491c0bb1485 0x1afc1a848cd8472) (w 0xfec22f49e98cd2 0x270e4e1840c9487 0x23721a8c02906a1 0x6dc2af48dd87b6)) (q (w 0x38c3c4455f8c12 0x38c2304a9b88c2 0x202c3f483fb153b 0x1afc1a84a9f8c2e) (w 0x140433483c70786 0xf344e7435188fa 0x2a862cb862a8d7f 0x1e240a788c31201)))))) (q (q (q (q (q (w 0x142426184810f52 0xcfc52148c38a0e 0x230a551c4ab1487 0xf6c47c864d1232) (w 0x2d421148c39022 0x1d92552c46508be 0x2a9e28383dd0292 0x1e222d0c7150b41)) (q (w 0x23e448c8481154e 0x153c4e047159022 0x17a4304862b154f 0x284c49d87570e7a) (w 0x23e448c8503079a 0x230c40688110e2a 0x185c40547158982 0x25f42348a9e9187))) (q (q (w 0x12043c48715101e 0xde42e247159022 0x1c5421a4a9f8b8e 0x114c01283ca8e2b) (w 0x8e44ad4aa98696 0x1c5626087149557 0x63a556c0e508c9 0x15040d780210552)) (q (w 0xf542ab836d0792 0x1fec40286710652 0xc040b640218c8a 0x155c0d7c2910d72) (w 0x17a4304862d036e 0x134401086d3081e 0x1f143fd88050b2a 0x1b34509893b0e7a)))) (q (q (q (w 0x114c053842911f2 0xd243ab86db089e 0xe7c1ce83c28553 0x15403c863e8653) (w 0xfcc1e483c30eca 0x1f143fd85c3079a 0x14dc40386be86db 0x154012863e8d7f)) (q (w 0x1afa557c3c90786 0x113c0538aaf06da 0x1ffc1a4897d08a6 0x155c35e87fb0f8a) (w 0x103c2f486090a9e 0xaa419480210da6 0x113c2298429014e 0x23e436d873d0d9a))) (q (q (w 0x1fec40283490eae 0x25f43ff87151022 0x114c053840e8043 0x186440740a7889e) (w 0xeb41cb42a99002 0x1d5c39e855e86db 0x283c207c6690e12 0x201415484d10bd2)) (q (w 0x25f438a88110ff6 0x23e448c80210b5a 0xf6c4714021899a 0x25f4010880d0553) (w 0x1754056840a8043 0x7fc18840ad8bae 0xb1c0b683010c5a 0xe322afc7c5100a))))) (q (q (q (q (w 0x1561e483c300aa 0x15642ab86b90abd 0x1fec40285e90c12 0x1d5c39e86330d5e) (w 0x13342688a131276 0x20141ea83db081e 0x17a426684d10ff6 0x204430c880f0a12)) (q (w 0x23e448c87151002 0x103e0798a70871b 0x15ec2afc2f70c59 0x202c3fc851706a2) (w 0x1fec402861d0c42 0x17a426884790892 0x24ec36680ad1002 0x1d5c50988f90e56))) (q (q (w 0x13442f489450da2 0x11f422487fb100a 0x84408838d08f2 0xe742c140218e2a) (w 0x844074351874a 0x8638a88010c32 0x10d21c6c6410e19 0x244c28246bf8042)) (q (w 0x188417b87f894e3 0x2004509893b0c5e 0x2a6a558c80f0bd2 0x2ac420b84690902) (w 0x1c54400897d0042 0x1522010c8110d7e 0x246a35fc54d06e6 0xd5c232471585ea)))) (q (q (q (w 0x2a6e05b82b492fb 0x860108a591005 0x13ba52cc2f712b5 0x16542e54ab1828e) (w 0x2ad6302862e9567 0xf4455bc59d0b69 0xfc41f587369573 0xd4c5524abb8a26)) (q (w 0x153c5594abd8666 0xcc42b387509567 0x2afe1fd85d88acf 0xaca560c5190ba9) (w 0x190439a4ac384f6 0x138c270833c958b 0x18bc2f3860e89c3 0xf3428386f31276))) (q (q (w 0x19dc0e944e393f2 0x3bc4be49f98cca 0x2b261b98614958f 0x2512271c56509c5) (w 0x2a5a362c0550d8a 0x258e509893b12c6 0xbf428389130c61 0x5143d44acb89aa)) (q (w 0x2b361ee876509aa 0x10d4234814512c5 0xf743b28021159a 0x2b36162864092c7) (w 0xc4435e81b3048a 0x1d943c482f708fe 0x13443d481450286 0x141c28484d5099a))))))) (q (q (q (q (q (q (w 0x18cc48c86af12c6 0x201431087f911f2 0x200c40087c50ff6 0x151c02081a292c7) (w 0x68415b4acf8a92 0x12442324ad181da 0x11a43084ad386a6 0x29a256bc43515ab)) (q (w 0x29a60a0846500ea 0xcf256cc56f0679 0x25f2244c4910912 0xdc4523497d81e6) (w 0x159430a4adb8a8e 0x10fc1d888ca95bb 0x2b7e2b786149197 0xc42570c5a30b85))) (q (q (w 0x18f43394ae385ee 0x2aec3504673831e 0x2b7c3504ae592c6 0x200457284dd0e6e) (w 0x742572c02112c6 0x1752573c63b0cea 0x145c574c7570e56 0x271628b89c495d7)) (q (w 0xf641a080470cd5 0x241432086bd0a9e 0x91412482c509ae 0xc0c4ae8a7f0472) (w 0x5343d487650d42 0x1f143fd8805028e 0x11a428888f90732 0x1e243fe880713a6)))) (q (q (q (w 0x8424687ff093a 0xae2023c96315ca 0xa7c2fd466b84f2 0x258e26088e08d43) (w 0x258c1ee81450ec9 0x130440788550f52 0x200c30f87f9008e 0x1fe45138aba8ecb)) (q (w 0x1cdc47c86eb0c3e 0x100c010876515be 0x1cda4b1c047101e 0x2aba39bc333066e) (w 0x1ae41a08455014a 0x19ca37fc6fd0dfe 0x6ac01582ab0712 0x11542a083c3014a))) (q (q (w 0x176437f85190692 0x16ec2da86250baa 0x131426587a914aa 0x100c3e287fb100a) (w 0x215451a40a59572 0x1cac052861f0ff2 0x1b3436f87570c8a 0x153c326871b11f2)) (q (w 0x844b1880d0c2a 0x203c02385790eca 0xd6c00689f0814b 0x1cdc3fe8565149a) (w 0xeac51941ab86e6 0x54c3f843898752 0x187c3fc88550f52 0x6ac407864d0d4a))))) (q (q (q (q (w 0x129c5528615146e 0x8405287ff0e6e 0x17ea052c0470eca 0x18da0d5c57302ee) (w 0x1d4c1ed85970b9e 0x13043f48387101a 0xeae405880f008e 0xd0c02b8599130d)) (q (w 0x14f42c48583069a 0xeac2b288090a2e 0x1bac32289b7140a 0x1d5c50984010812) (w 0x1fec40287e911f2 0xe1c40780210f8a 0x153c02384c11016 0xeac30a80208757))) (q (q (w 0x28721d5c0a51006 0x173c31546378996 0x1d142da86370fd2 0x203c32687530e36) (w 0x165c1d58047070e 0x1594052880b101a 0x18de01086150a9e 0xcfc1a48aa50ffd)) (q (w 0x1bfe4eb853c8ce7 0x145c3ab86450ce6 0x203c25386371012 0x8402380a51016) (w 0x29e2052c3ab0e6e 0x11a450343ab8802 0x246a31bc047014a 0x18dc401467385ee)))) (q (q (q (w 0x1d4e2018a3a8c6f 0x1d962348a071005 0x176428c85ed0d65 0x1fdc15a825d0bb6) (w 0x113c06480cf0682 0x1b7c395875308a2 0x1fec40288f90eae 0x201c4e9839908d2)) (q (w 0x100c24e87890ffa 0x8431b848d0ffe 0x1ace023880f014a 0x1aca3f8c9e315c1) (w 0x1d6c3a946b38af2 0x41c26389868ea7 0x32c1a081470f52 0x2aa4228844f0962))) (q (q (w 0x23e436686df0dd6 0x1acc40583870fd2 0xe643ff87890806 0x18dc4e9848d093a) (w 0x203c02380a508d2 0x1fec40288070ffa 0x1842023c0210f8a 0xbdc27140a58bee)) (q (w 0x138e1bb8566898f 0x27ca31bc617008d 0xf6c3a146b38eca 0x1ace35980468e87) (w 0x140c31583cd1381 0x140e26086f10e8a 0x159452485e70c9a 0x1acc01088dd101a)))))) (q (q (q (q (q (w 0x230a3adc8030982 0x203438d87658e86 0x842a785650c9a 0xf0a3d4c803008e) (w 0x2ac4e183d506c2 0x1fa42cc8a05084e 0x18ac30b880b070e 0x1b34375860d0bce)) (q (w 0x201432688f90e8a 0x8402385cd0ff6 0x1d6c40184c10d66 0xfec511475b8f52) (w 0x2032403c80b0fd2 0x193438d88030eca 0x201a3b2c0470a9e 0x1ff43b2856f0c2e))) (q (q (w 0x13043598021008e 0x18543ad87ff1006 0x261a3adc6b30042 0xf541e78051004e) (w 0x28141e583fd080a 0x13041c387e90e7e 0xd2447c86eb0d9a 0x19141a485411186)) (q (w 0x153c3d487571012 0x11c3e287fb100a 0x183401043fd9006 0x112c51044058d66) (w 0x18ac2ca85030b86 0x165c40684c10e8a 0x18dc40583870fd2 0x1b3420285e70c56)))) (q (q (q (w 0x130432688f90e8a 0x27cc3ad83fd1006 0x2ac428943fd808e 0x1cdc25381bb0662) (w 0xff40dd849906f2 0x11c4f98021008e 0x165c31b880a880b 0x179c32687450c56)) (q (w 0x6ec24c84050c1a 0x101601083fd008e 0x12642028adf1019 0x841fe80470376) (w 0x12641bc8512880b 0x841fe80470376 0x126420284bb0c2a 0x8402383fd0376))) (q (q (w 0x11e17e85d28043 0x1a220ddc5a30679 0xcf2127c24f0cc6 0x15940d243fd8876) (w 0x179c30944058ae2 0x17bc13085d68897 0x140e2f4862e84c3 0x174e123824b0c81)) (q (w 0x15662ac81870a7d 0x17ca309c28904dd 0x17ca31bc6b90e66 0x10bc31b4689958a) (w 0x1ace318862b052e 0x1f42399c3ad0b85 0x1ccc3a8475b875a 0x1d6e3ad89ce8ea3))))) (q (q (q (q (w 0x14223b2c0e10569 0xd9c29e47a988e2 0x1f4621b84228f8b 0x1ff62a3837d11d1) (w 0x1762396c6df0e59 0x13b42dd48038bce 0x201e2018450900b 0xb7242ac403089d)) (q (w 0x1a3c35e46498c92 0x15942a3468f84da 0x237622085fa9187 0xa0a4b1c29f0c1d) (w 0x270615982b701ce 0x14224f8c38b0c79 0xf6c2dd4805900a 0x287608484ac93e7))) (q (q (w 0x2d601e80b502c5 0x19d631d867503a9 0xa4a339c4c10ce5 0x6cc0fe83a30862) (w 0x1f220fec1350266 0xb3441542938226 0x10c610b808c8747 0x2b8a510c0e30f15)) (q (w 0x288248ec4c1123a 0x13fc41589370902 0x289e17e86309443 0x141a51ac387095d) (w 0x15745474a3787ba 0x13f440c455d8ab6 0xa4e08a82929477 0x18ba323c6470c85)))) (q (q (q (w 0x18ea52ac2ff052a 0x2b8a53cc23b047a 0xcf2484c2f71212 0x144c272c4e709ca) (w 0x1c56261871494ff 0x2a3e11d823d02d9 0x208400c80150f91 0x2ac61ee87669553)) (q (w 0xfda554c00f1551 0x95c1194ab984ae 0x2b1612982329577 0x2b8611a8903046d) (w 0x274a572c1ed0461 0x8d2576c4950fe2 0x6542a44aef84ae 0x2bce2c685c695e3))) (q (q (w 0x162220fc437083d 0x249c2554af5870e 0x208455449278a0a 0x2bde0de81a69553) (w 0x273a57cc1950461 0x21c5584afb876a 0x4244c14ab18fee 0x250c249879695fb)) (q (w 0x6ac3084aff857e 0xa6c14041ab8c2a 0x117c05a84649603 0x2c0e3438220816b) (w 0x25ec582c24d0c85 0xf7c3a6c9cb0e9a 0x262c25d80870ee6 0x188441a82fd0c3a))))))))) (q (q (q (q (q (q (q (q (w 0x49c25c84e10f6e 0x3a4230846706e2 0x22c04489b90832 0x213c44789851262) (w 0x151415b894289c3 0x138444a85c314ba 0x1c4421f833d076a 0x213c09384b90c3a)) (q (w 0x11841b8835b111e 0x26e420c80e908ce 0x22c49889850112 0xd6c2b2894089c3) (w 0x3a4230846706e2 0x22c04489b90832 0xfda388c9851262 0x18741cb49418752))) (q (q (w 0x1c4415b89a2960f 0x25041ad87330a8a 0x119c1b88b07010e 0x26e420c80e908c2) (w 0x2244c289310116 0x1c6c582471189c2 0x22541ef83c512a2 0x2c1c1c7898b0e22)) (q (w 0x119c19f84e10702 0x1dcc4c280e90832 0x21c04589311372 0x241a1c7c0750112) (w 0x187457043c581d2 0x4ac4dc812d0d02 0xe3c4988985078a 0x1e5a1e2c985096e)))) (q (q (q (w 0x268c07184e1857e 0xf140a0893101e2 0x1f44232438f871e 0x1c4607787dc878b) (w 0x2b82399c0b302cd 0x18b2483c23700ce 0xdc41ad4b058b36 0x2c2e23384611613)) (q (w 0x7d44c44b0d8832 0x4ac09389b8961f 0x191c57149b9930a 0x67415b4647849a) (w 0xe3e27b838e9623 0x2c4e0b28163046d 0x2c5607780e90fb1 0x151c2a681bd0345))) (q (q (w 0x2c6617a8310962f 0x153257fcaff1039 0x60c0c4889106ae 0x26664cc82d89637) (w 0x2c763c980e90f0d 0x6940bb82830569 0x6144c44b1f856e 0x13b428541858316)) (q (w 0x145c2ea418b8c86 0x142e39485d889db 0x87a590c687043d 0x149c4c4467d8cfa) (w 0xdcc23249898636 0xefc4de4b2386fa 0x148c2338b1b06ae 0x186425b898b1342))))) (q (q (q (q (w 0x27bc4d7807b0c3a 0x4b441a89b9071e 0x52427043bf930a 0xefe0a083bf0ee6) (w 0x26be25b8681056d 0x268a58dc07b0445 0x5044dc83bf135e 0x1e5a1dfc4f7130a)) (q (w 0x13dc44a49af89ee 0x38c15f89ae9373 0xefe1df80f11346 0x1a7449687410449) (w 0xefc09f807505b2 0xbdc1c789ef0396 0x1a761df813f14e6 0x268c4d382671331))) (q (q (w 0x1d40e582f70d3a 0x26f41c789ef077e 0x118401d8b088d3b 0x18844df49a388ce) (w 0x26144d0869d134f 0x1a7430e898a8d3b 0xefc09f89a3082e 0xe415b469d930a)) (q (w 0x266411249a1963e 0x26f627b87729333 0x2c2601c803b0a99 0x8fc4c28ae3134d) (w 0xe3c4f78081137a 0x8840e589a6964b 0x8fc59286a511b2 0x27bc03a8081137a)))) (q (q (q (w 0x262c1df8985071e 0x119c20b8522934f 0x26f64a7803b1612 0x17242b282cd1349) (w 0x2640a48097135e 0xe3c4d389bd011a 0xefc4c2869d027e 0x263a34ec9850c3a)) (q (w 0x262c17b81cb0482 0x1d4310861d137e 0xe3c4f78985077e 0x26421c7c69d1372) (w 0x1ca42ed43bf8396 0x261611f8ae28d3b 0x1df440683bf1169 0x39c48a43bf907e))) (q (q (w 0x4c07a480d81da 0x20340a0498b8016 0xe3e1c789309323 0xadc15980ed0e65) (w 0x26960c488909263 0xb624d3c5650a91 0x222212fc25f05f2 0x25e40dd49af8bd2)) (q (w 0x264e0c189928377 0xf224dcc5170bad 0xf7c2dd49bd8692 0x1a0e3418224937f) (w 0x2072499c1891265 0xf7c3b949a5934a 0x2c9618187b693df 0x1412593c3db0a11)))))) (q (q (q (q (q (w 0x26ec3194b2989aa 0x19e2596c2f71657 0x1b0233cc1d10c7a 0x2cbe4538015001e) (w 0x5400781650461 0x5400781630302 0x5400787cc9663 0x6045984b339072)) (q (w 0x2cd631087d89663 0x2cde0f080890465 0x8cc1188061143d 0x2cce00c8b32943f) (w 0xa06176861b0501 0x108a598c0191661 0x235259cc4b50872 0x2cee2e285c90766))) (q (q (w 0x2cf606c81250281 0x5ca175c2eb046d 0x59259fc0890116 0x8c411a81d90116) (w 0x1afc1ac4b4184a6 0x2d1619f854c9687 0x5025a3c00d14cd 0x66c11b4b498116)) (q (w 0x4a409287dc9697 0x6740464b4d906a 0xfda5a8c9a3169f 0x12043c14b53866e) (w 0x12043ca4b558f86 0x278c2e44b579116 0x20d426187ac96b3 0x2d764a883c696b7)))) (q (q (q (w 0x2c2a5afc3870785 0x22400e4b618836 0xf125b1c08b010e 0x2d221e2c6810082) (w 0x1cec3744b6581de 0x25aa374c4ab067e 0x66c15c473b81e2 0x2da61ee850896cf)) (q (w 0x3c4040808512d5 0x2db630d842296d7 0x2dbe077803b0281 0x119c232843716d9) (w 0x130426a87b496db 0x2dce1ee878096e3 0x1dfa5bac5e9116d 0x2cc1404b778bd2))) (q (q (w 0x145c4114b7985da 0x2df6045823696f7 0x2dfe198833309dd 0x8d24bfcb7112fd) (w 0x15225c0cb09033e 0x2e0e30f861b0a46 0x2e1601b803d0469 0x14862c986170a41)) (q (w 0x183c308837d149d 0x11041998a50970f 0x1d72528cb870bf6 0x7ec0d98291073e) (w 0x16dc316862b0b6a 0xdac011804883f7 0x8c327816c8047 0x8e049809503ee))))) (q (q (q (q (w 0xaca024c33316a5 0x15442db436b844e 0xcac4f185668b6b 0xe1c36545678666) (w 0x278c289464f89f6 0x284c4db85848d97 0x28d25a9c1cb0ebb 0xd6a5c4ca130dce)) (q (w 0x2e2e2118aa5001a 0x19ca24bc597092d 0x15da339c4ff071e 0x15b42a44b8d86fa) (w 0xc240bd830a971f 0x145c47387588613 0x5f410889728617 0x3b40cd804291cf))) (q (q (w 0x58c49840438116 0x11c423b87969723 0x1e9423988989727 0x12043c94b939726) (w 0xd242a04b9590da 0xccc19b83f8972f 0x58a5cdc5131733 0x21ea5cec1270256)) (q (w 0xaca5cacb93172a 0x25ac48a4b9f8536 0x13741c884b89743 0x117c1b98a228723) (w 0x224c239879e9747 0x1e8c2398896974b 0x2ea60318230974f 0x118a5d5c35b08c9)))) (q (q (q (w 0x2ea411a446386b6 0x183c22081ba9753 0x176a0ddc6151676 0x1cb620188070e5a) (w 0x2eb60df81bd0469 0x1a2c09481251741 0x15c459d4baf81e2 0x2b26564845e9763)) (q (w 0x2e525d9c0e712ed 0x21725dac4690c2a 0xf6c4134bb78c3e 0x148e19185229773) (w 0x107a5ddc4491255 0x1114350441f88b2 0x2ce605c8b3888b3 0x293a2d5c5330b55))) (q (q (w 0x3c44064a4f8a62 0x1d8e00c8762901b 0x2d9a403c4f9100d 0x13ec39f4b6781e6) (w 0x264634589908e7f 0x2b224c4c1611311 0xc644e14ac98922 0x18de29686369387)) (q (w 0x19e23a9c4fb0ea5 0x25d45c3467982ba 0x2ec60ba8bb0970f 0x2472501c17d1405) (w 0x14a42ae491d89e6 0x6160ad81848abb 0x2d423fac5290fe9 0x13dc5934b518072))))))) (q (q (q (q (q (q (w 0x1d8e0c08762964f 0x2db242ac4f910a9 0x13dc5044b6d8c42 0x1c5627987149413) (w 0xe523f4c4fb0fd1 0xbd44ad4395960e 0xf7403d83c8960f 0x2cca5dec4f50692)) (q (w 0x66c15b4b339072 0x2f0603a89a8977f 0x29b25e1c5170a7d 0x151457b4a6d8016) (w 0xf743b04bc58082 0x2f2610481ec978f 0x2f225e5c3fb0971 0x23525e4c2311752))) (q (q (w 0x39c1d34bcd8662 0x2a4e2a78a92874f 0x6925e7c0b70505 0x17125e8c283001a) (w 0x148a5e9c5310a66 0x64c4b94bd58bc2 0x2f342ba4bd7833a 0x2f360ce8b868aeb)) (q (w 0x2f66073827d0571 0x50415a829b179d 0x2f6e0338a1e979f 0x15da2c8c5910a45) (w 0x5922bbc5490d7e 0xe9c00c4bdd81ce 0x2f86261877097bf 0xccc19b84391519)))) (q (q (q (w 0x11403c8094951b 0x2f8e1c68560808b 0x1a2a5f2c5650c1d 0x58a5f3c0f11342) (w 0xad25f4c9310336 0xaca5f5c60f0536 0x2fb613a85f7179a 0x2fbe4588551117d)) (q (w 0x1bba5f8c0191625 0x22ac00780150032 0x2d0e5a1854c97e7 0x253a54dc0e71535) (w 0x2fd60088915101a 0x2fde43e880710d9 0x22c25fcc5e910f1 0x76c1184bfb8692))) (q (q (w 0x2ffe07282b497fb 0x2742600c4030ba9 0xf7c3214c0389ce 0x5400c8168980b) (w 0x1d8a603c52f001e 0x640b14c0984e2 0x303621d85fa9817 0x22ea607c3df0efd)) (q (w 0x132c4454c118bd2 0x132c4444c138f86 0x7d45734c158f82 0x30660ae8059182f) (w 0xa8260dc0c30541 0x20aa21ec43d0876 0x105c5124c1d8bd2 0x308648c8a08983f))))) (q (q (q (q (w 0x9ec561803d0569 0x65c60482b49587 0x174c35e4197807a 0x309630f85229847) (w 0x119c4a783710e09 0xddc30a437188c2 0x9c42fd437786f2 0x169c2e3437984f6)) (q (w 0x274c24a89e30bf7 0xbb405882b48e0b 0x15d459d4c2784f2 0x30a607582b48aeb) (w 0x3022615c19d0565 0x30b615a82b70332 0x140a3a3c7470a05 0x150a617c5051226))) (q (q (w 0x237430a4c318692 0x2c4261ac60f1867 0x6745a14c3781e2 0x30ee2918c3995a2) (w 0x2a66181824d1531 0x1e9418889210a05 0x1e2430a8303047e 0x50404080890ebe)) (q (w 0xd541b9845d0f0e 0xcf426f87830976 0x1e6c26e89d109b6 0x106425a838f0f22) (w 0x1e4c4f384170f46 0xf7c54c445d89fa 0x185456f854f0f42 0x1e2c0a6875f1336)))) (q (q (q (w 0x1e0c22e846501e2 0x274426d833d09be 0xe3c3cd89e709ba 0x117627e87930f22) (w 0x3c43c586151335 0x117422f846106e6 0x13743c9833d13a2 0xe3c4f384fd09b6)) (q (w 0x2c7222ec7910f36 0x1e1a25ac44901de 0x1bda490c0e701da 0x227c00c8015001e) (w 0x640078164963b 0x30fe13982b2987b 0x158a620c565159d 0x145c4414a899512))) (q (q (w 0x31161c3887c9887 0x1f621fbc3b107ed 0x311e36a87dd0986 0x2c01c81ed0465) (w 0x2d7e27d8b5e9893 0x1aea50dc4fb1435 0x226c00a8019001e 0x2cbe00c8b2e9137)) (q (w 0xf1a4eec9dd05b9 0x28e2342c2210d0a 0x2c843194c4b84ba 0x20ac0c488b29643) (w 0xdcc1be88c0989b 0x87c0298b0e989f 0x9041884b0f8446 0x314e13282ac98a3)))))) (q (q (q (q (q (w 0x39c5f44c558146 0x31662f38ad498af 0x316e29a85310c19 0xf1c1a483871159) (w 0x6244564c5d8792 0x317e11188fd104a 0x2fa2630c14b071d 0x24c2631cb371766)) (q (w 0x21c55d4c659752 0x31a61ef820298cf 0x1ae2324c649095d 0xbfc4f64c6b899a) (w 0x2ade1f08ab693db 0x190a636c5d30e69 0x133435e4c6f87b6 0x31b42f94c7189a2))) (q (q (w 0x27b43164c6d852a 0x283e23e8a0e98e7 0x2702635c4d118d5 0x9c0c84c758b9a) (w 0x31ba63bc21f0442 0x31be18886ab12f6 0xee64fd83b90c85 0x31da63cc0ab1385)) (q (w 0x8ca63bc63b0cde 0x2c241ac4c7b83ca 0x25ba35fc6bf0a9a 0x1c4c2c2496f8106) (w 0x31fe26a87b298fb 0x19343a28ab50869 0x283c3208c71156b 0x320632686f1058e)))) (q (q (q (w 0x2e3a641c49d0c21 0x19942d04b8f832a 0x242c1048b3a8b43 0x1d762cb875c990b) (w 0x27aa643c3f50b8d 0x9344df49eb828e 0x13541ee88e09913 0x52c0a1886d0f66)) (q (w 0x322e043876f18c2 0x29640e082390465 0xf743b74c8d965a 0x3246495864c991f) (w 0x281c649cc590c5d 0x1e4c0a5886d0982 0x1d1440c8935057e 0x186443582f71922))) (q (q (w 0x18c42bf84ae992b 0x325664a8830992f 0x52c1c78c8b1919 0x21e413382bf0f26) (w 0x322e4188c951032 0x294a646ca7513c5 0x8e41884c958976 0xdfc1bd85c89933)) (q (w 0xdfe01c8af686f7 0x18ea50ec4c31439 0x179c55f4af78cde 0x2d662b78b58957f) (w 0x1ab264dc2670d35 0x130c4704c219842 0x18542208a02993b 0x25544858be50376))))) (q (q (q (q (w 0x21cc423887110ee 0x280e1208a588883 0x158a38ec5950e39 0x21ac29f8a0706d2) (w 0x18042e686190a36 0x32861ea8562993f 0x35c01685410792 0x2cb41568c550436)) (q (w 0x327c43c82671366 0x190435886550e1a 0x8ec15d82bf14f2 0x1f4c4378a59047a) (w 0x1b340c4860105ee 0x18cc325869311f2 0x296412087570c8a 0x18d206bc8730af2))) (q (q (w 0x99453c805100fe 0x2cb412f82dd044a 0x35c43a81cb043e 0xbdc3e9886f108a) (w 0x18cc32586870312 0xd8c2b140d790e6 0x110262ac53f0a86 0x14dc52c82390482)) (q (w 0xe3c436893501ae 0x322c3ff88191062 0x8fc0a6876e81af 0x25e41da833c9917) (w 0x52c3c949798b8e 0x206406b82bf193f 0x328e260862e81af 0x24aa595c1cb1655)))) (q (q (q (w 0x1adc2054ca58c3a 0x17ac2eb4ca78852 0x146637e816d0a32 0x25e22f5c1c3043d) (w 0x51c3d946fd887e 0x31fe0a18c7e92f3 0x2a3a654c51d1685 0x31fc55a4cab98d6)) (q (w 0x20c417b886d071e 0x2ad643d82cd0f26 0x1b9449d8c9705b9 0x31fe35286a70d32) (w 0x1dbc656c2570b8d 0x21dc1e683dd0b2a 0x24ec50485070c62 0x1ab635689190d4e))) (q (q (w 0x120e33486e30905 0x19a617b824118dd 0x171c2e485a715b1 0x183c38e85ca8dc7) (w 0x2fa40448c7a8e3b 0x1ab457182391452 0x20c417b838f108e 0x35c30c886b0982)) (q (w 0x11a40524ad990da 0x94c12a86730faa 0x1792637c8310472 0xad2657c2af083e) (w 0x19b42fb8caf04ea 0x19b611981d90faa 0x2246378c651762 0x2b6437d8a2917d2)))))))) (q (q (q (q (q (q (q (w 0x21ac26084c7108e 0xe3c43680d70c32 0xb6256cc831156a 0xa3c38b8c6f8396) (w 0xe84217863702d6 0x1a6449d86310c5e 0x19cc35286a706ca 0x130417b8311123a)) (q (w 0x1f5413a8a388ce7 0x171c2e485a50ae2 0x18bc52a8688995f 0xcf437984251276) (w 0xf341f783f30a0e 0x1d3c12e89ba87df 0x21d43188a390396 0x172465785950ae2))) (q (q (w 0x8ec3b783ef0b8e 0x19cc11c823f047a 0x13042638ad90ffe 0x21bc422861910d6) (w 0xe3c42387d310e2 0x180441882f710da 0x16b406b85cd156a 0xfce1c78a5887df)) (q (w 0xb7416c80a90c25 0x8cc0ec87d48153 0x31945f48b630326 0x8e41268bed1452) (w 0xe3c42386ad15c6 0xfbc43b883105ee 0x2ad430c886b0982 0x2472309c86d01ae)))) (q (q (q (w 0x184c3ff824107b6 0x21b4418861910d6 0x2aaa1f7c3ef10ee 0x184e41882f7071e) (w 0x1c2a344ca5315ad 0x14fc62a836318d6 0x1482379c5170616 0x242c2e38a9f1282)) (q (w 0x76e0ed85a518ce 0x2f7c59f8c7b17d1 0x76c63281930faa 0x2ad442388710c26) (w 0x6cc37941db81ae 0x1d5c3a286450d12 0x11040c18a590c9a 0x76c43a861318ca))) (q (q (w 0x211c43788450b5a 0x20c417b886d071e 0x21e406b8ab50c02 0xc420edc7ff07de) (w 0x20c417b838f0d5a 0x21b430e886b0982 0x2f342f38a7a8a43 0x1304290823918ca)) (q (w 0xe3c423861d10d6 0x2ad441882f710da 0x14860ed87ff01ae 0x1cca309c3f31061) (w 0x2c441598ba9170a 0x145c3ae46ad833a 0x8cc0ce81c110e6 0x9343b78087046a))))) (q (q (q (q (w 0x148443a86130472 0x35c3ff81db10ee 0x76e1f78879071e 0x2caa1f7c4c11411) (w 0x2ec422085371896 0xe3c43b83f30472 0x85c06b8ab505ee 0x1d1434443f390ea)) (q (w 0x21ac26082f70c9a 0x2ad41c7886d0c3a 0x20c41f985219062 0x148443a866903b6) (w 0x76e436883103b6 0xfce5c3829b14a1 0x2b92290c5170bb5 0x36c48a46139752))) (q (q (w 0xd6601f835881b7 0x23ba334c07b0edd 0x26dc2c446898aa2 0x3152379c5171426) (w 0x327a477c6410e1a 0x250643d81db059a 0x26ee57182390d59 0x294e29e83610c11)) (q (w 0x27aa54fc6191875 0x2aae41881db0c32 0x192c375804712f1 0x324431988f90e8a) (w 0x185c43c861d10d6 0x2ad6652883103b6 0x20c256bc59710ed 0x132c4bc49eb93d6)))) (q (q (q (w 0x19b24bcc2f718fe 0x31945f481930112 0x26ec11c86fb1452 0x188c4f5897915c6) (w 0x250441881db108e 0x21ac55a887501ae 0x242455586228cdb 0x19b43ff81cb1916)) (q (w 0x2ad443a81db1062 0x2f242a78a648cdb 0x18b238ec5c70e3a 0x274c2f3890515ae) (w 0x14fc2a786150c1e 0x60c3ab87450c8a 0x21cc63285170c9a 0xfb457189bb0472))) (q (q (w 0x21c43ff861910f2 0x20c417b81db108e 0x2ad443a80d71282 0x16545a949798cda) (w 0xfd422085c70a2e 0x8e4120876f10ee 0x21e41f68ae3130a 0x21d44a0883103b6)) (q (w 0x19b44bc8619156a 0x144a220c92b07db 0xe42336c611192a 0x21c44e984950842) (w 0x17043364979908e 0x2f7c5f489790c2a 0x211c438825304aa 0x1a944c083b88b83)))))) (q (q (q (q (q (w 0x275a1dcc6ab12f6 0x60c4f1853f092a 0x1704336cc650e3a 0x211c43883b910ee) (w 0x1a9c49d86a50e02 0x21e443a88730a2e 0x24521dcc0d70c32 0x49c095880d177e)) (q (w 0x21c433645c181ae 0x24ec3528701108e 0x21d443985170d4e 0x19b606b861910f2) (w 0x704355c0870465 0x9342c2876f0e03 0x8e433688770b2e 0x76c43983b90a2e))) (q (q (w 0x21e443a883105ee 0x1a944c086190b82 0x19b654f80d68773 0x18bc0b6826b194d) (w 0x24ec12289b909da 0x534381876f0e52 0x18442a785e70a7e 0x76c3e9886f0c2a)) (q (w 0x13b628b883105ee 0x1c0e423897917d1 0xe9c5ef870514a1 0x1e4c16284ed0e06) (w 0x31940a581830326 0xee457182390366 0x21e42e0866d10e6 0x21c422084a70c32)))) (q (q (q (w 0x250441881db108e 0xfb455a887501ae 0x263c0a68668874f 0xe9c3ff81cb1916) (w 0x20c417b8ab510ea 0x50c3c941db83b6 0xee61c389b4874f 0x27721f6c1931381)) (q (w 0x6ec2e244418396 0x129e2f487c08377 0x206a276c07b0441 0x130444545c1940e) (w 0x19b653e88bc8cd3 0x1152381ca091179 0x82382c3150632 0x1d40c1821d046a))) (q (q (w 0x100c32e421d8472 0x844105890a8e3b 0x11bc1ea893890e3 0x11c43c049398682) (w 0x1ea24a0ca370a0a 0x250426a87c3178e 0xf741ed877c8f53 0x25e61ee87789283)) (q (w 0xde22a5c56d0a95 0x11643084445888a 0x10fc1be84a088b3 0x1d7a4c0c6110c1e) (w 0x26ee3b389b5857e 0x8ca4eec4c114f5 0x1e2a128c1d704a2 0x1dc21d1c99b0746))))) (q (q (q (q (w 0x9044ad49eb87ba 0x60400a8c3c946f 0x6241a4830a94cb 0x2a7e4538b2e94f7) (w 0x263a555c07b0efd 0x1d9a4c7c23f00f6 0x8fc55ac7810582 0x163c1b64ad78622)) (q (w 0x13043b8436d80d2 0x2b6618187be8b1f 0x2b9626984cf0d79 0x1d1a597c2cb13d9) (w 0x6644e04b538606 0x2fb61af80a6970f 0x30ee29685290c11 0x2ffa61ec7410445))) (q (q (w 0xe845454bff84ba 0x151a315c62b0c5e 0x31c2545c323063a 0x267445c4c4b93da) (w 0x4418e8b16933b 0xd9c31b4c7f8646 0x32461bc86109917 0x43e31c8659021d)) (q (w 0x2ef445946398156 0x22fc261871c8cb3 0x290238ec87b0f86 0xeac2564a418692) (w 0xb045f943ab895e 0x72c57a4aa99552 0x11bc1ea88e2992b 0x99c20185da993f)))) (q (q (q (w 0x1f5c4248924994b 0x217c4924ca790fe 0x2cea657c7eb1142 0x2212658c5c50422) (w 0x17dc5f24cb38982 0x42c086863c996b 0x32e61ff8986996f 0x18543078beb11b9)) (q (w 0x32f60c48bc29977 0x32fe42181cb1171 0x22e43e18afd1115 0xfec3f44cc19086) (w 0x20fc0e588b49987 0x1d9612e8764998b 0x22ba4ccc1cb1331 0xd244574bbd977a))) (q (q (w 0x33262408842998f 0xf743c084810ebd 0x2f1a665c5050a0e 0x1e325f0c3dd17c2) (w 0x13543e14cc99992 0x333e2608cca999b 0x21ea668c4730f39 0x18ba32cc7810cb2)) (q (w 0x2c2a669c87b17f2 0x335615b84670082 0x333c2c78b5716d1 0xec42744ccf9996) (w 0x336619b84a499af 0x27266dc3db1175 0x48425c4cdd806a 0x33861ee877e99bf))))))) (q (q (q (q (q (q (w 0x151a5c3c177170d 0x2ddc46d4ce38a62 0x23963c088e50efa 0x2d7637883dd16b9) (w 0x540c0800f1815 0x2d6e5ad883296ef 0x265a605c5691675 0x26fa4cbc03f08b6)) (q (w 0x692121c24311da 0x2f444e048ed8082 0x30444dc4bd19472 0x2dd2672c8bb116a) (w 0xfa43214b758b2e 0x33a626a8bc699cf 0x33ae3d0847310ed 0x20c2676cba510e9))) (q (q (w 0x1eca677c78d08e6 0x24c2678c78308e6 0x237a679cb910342 0x1ec3c04cf58bd2) (w 0x12d607184b499ef 0x159a490c0e11241 0x5c5fa4567866a 0x2ebe2248bae97eb)) (q (w 0x28724dec4fd1379 0xce43f84a1d89e6 0x13de27b8a0e8fe3 0x2f8a4b9cbd312e5) (w 0x10dc5464a0f8a52 0x2b9e0ae8ae6951b 0x1c5a5f1c15d182d 0x14ac2d047178a56)))) (q (q (q (w 0x2d661998b588b43 0x1b8a60bc4f918b9 0x13f453d46e382fa 0x29464ba8a5094f7) (w 0xfca390c4fb0e41 0x13d43d443f392ea 0x6ee5e981ba89eb 0x2fd2011c15d0045)) (q (w 0xcb43f847a98036 0x28d627d8a348fe3 0x1cb25acc32b16b1 0x2f4c37e44f989f2) (w 0x13ce27989dc8dfb 0xf1a1d5c4fb0755 0xf744de472d87ba 0x2f760768bdc93bb))) (q (q (w 0x2fd645e8ce5115d 0x2112472c3e911c9 0x317618a886310aa 0x4f409683c5175d) (w 0x82453243c581e2 0x33e608487bc99cb 0x2a0a67dc5971125 0x13e2541c6e70e52)) (q (w 0x25fc3a34cfd8a2e 0x220a67fc899112e 0x340622988070692 0x16d2681c3cd1379) (w 0xf7c4de4d058b2e 0x1c1638288449a0f 0x34263dd81091105 0x15da685c27902cd))))) (q (q (q (q (w 0x11c441a4577833a 0x11dc3d048319062 0x6744b386ac9a1b 0x15d62ba89729a1f) (w 0x129a025c37b0095 0x26bc318862d0996 0x239c2ba437b8c5a 0x239e0de8612894f)) (q (w 0x295a4b9cb3b0aea 0xad24d7c31d065e 0x17bc4924d1181e2 0x289c31683510866) (w 0x2d543db4d1385fa 0x8cc0e082dc96ab 0xfb60bb83ec9a2b 0xcf2548c4691521))) (q (q (w 0x187426d84dd0ace 0x345e0e582de8acf 0x2252520c5171481 0x346645e887708e2) (w 0x222a418c8311085 0x264c2a14d1b8986 0x11941fd833f0bb6 0x60c5e14d1d88c2)) (q (w 0x348613c8c289a3f 0x26be1958321135d 0x1d5c39e88e511c5 0x20ec67a884091cb) (w 0x64c5d44cf5907e 0x9f613e8c289a47 0x24fa63dc08318f5 0xf6c4de493f81d6)))) (q (q (q (w 0x349e16687869a4b 0x1e743d185e911b5 0x193416687390f42 0x34a613d82b491b7) (w 0xaa4695c2cd0f41 0x1e7c2cb81fa9a5b 0x235c46388c90f32 0x1814240847911a2)) (q (w 0x1c6c3a286450c0e 0x13fc326875711b6 0x174a0fdc61b0c3e 0x2adc35e8a59058e) (w 0x1e143c7875912f6 0x332446b88d30f32 0x34b4240847908fa 0x23920fdc4ff03f6))) (q (q (w 0x221a469c1fb0292 0x234e4698a070c42 0x31ac4f68a8f12b5 0x3f246bc43518e2) (w 0x3945d040bf817e 0x16d661185b481fb 0x2adc3f788631162 0x14b430185e916ea)) (q (w 0x1e9a46dc47d08f2 0x21d42a888e58b2e 0x239445b4ab790e6 0x2ffc2ec48e597de) (w 0x11841fd88e516eb 0xb1c46d8ab701ca 0x193438d847108d2 0x187c46dca130e52)))))) (q (q (q (q (q (w 0x22d41fd8aea91cb 0x346430f80e508c2 0x23944578c111176 0x7ec27f88d308d2) (w 0x155c46b48d38c36 0x17a42d8862c91cb 0x2ade45882f714b2 0x5b42e982f312b5)) (q (w 0x237c21986b90d7a 0x2adc2a888c71192 0xb1c1f083e51876 0x1ce43a286450596) (w 0x19343ab88e3086a 0x256a1f2c8d319ea 0x182431687f503fe 0x1d1416384d1099a))) (q (q (w 0x1fac32687470e72 0x22ec60888af10be 0x29c46514ab785ee 0xf9455b4a718982) (w 0x21021f2c8d319ea 0x13446534ab796ea 0xbdc12384f30c5e 0x181455b8a590596)) (q (w 0x11e446d82c70c3a 0x11a423083fb08fa 0x1d1423881db01ca 0x7ec50987290c9a) (w 0x221a46dc8d307ca 0xc2c45a861d09e6 0x20fc60888bb05ee 0xadc0c188db115e)))) (q (q (q (w 0x76c0728465067e 0x7ec1f2846908e2 0x186444343e591a6 0x236e1f282a9140e) (w 0x272a55bc74112d1 0x220c45682f70982 0x1d143228ab71076 0x119419f864d0eae)) (q (w 0x11c40ed80e508d2 0x39423084170c2e 0x236c234847103b6 0x2ade0fd88d307ca) (w 0x180c318857b0a79 0x1d5c27987450c8a 0x185c45a89f50c9a 0x20fc44382f70982))) (q (q (w 0x105c19f8ab7115e 0x394230846507f6 0x236c234847103b6 0x7ee0fd88d307ca) (w 0x5021f2c08702ad 0x39406d457b8102 0x49408b86d481b7 0x19f418848d38252)) (q (w 0x4a409286c28cfb 0x2ade16687a291b7 0x11a4238846103b5 0x49c406896a95d7) (w 0x2c406d878692d7 0x2ffe0a487a096eb 0x2e4207ec0fd0f0d 0x192c68a49af935e))))) (q (q (q (q (w 0x308e0a287809823 0x22f432686f107dd 0x18844454cf583f6 0x308a67ac1fb19ea) (w 0x28246668a59049a 0x210c45e864d0de2 0x1a2a0fdc1fb19ea 0x2a442564cf58112)) (q (w 0x2a4647c86eb086a 0x4a43774d1581e2 0x5246474d2d824a 0x238421a8471172a) (w 0x3840ab4c8f89fe 0x323e5b88c8e9a5f 0x285a698c4470271 0x13fc6478143172a))) (q (q (w 0x34ce1668794942f 0x285e6478143142e 0x108c19984371755 0x3c469489a31757) (w 0x285c647c0130d16 0x57c0b085da942f 0x10241d0868e9a53 0xbfc54187550bae)) (q (w 0x1cac5098cd317f2 0x211432687450eae 0x2aea541c87910de 0x25fc5a940838106) (w 0x34844d74b538f6a 0x145c54188e097f3 0x21cc43c88750982 0x281c238847908fa)))) (q (q (q (w 0x1482669c2a31507 0xb4466945218806 0x187c50b84ff17f2 0xb2c4724bf98c36) (w 0x1cf42f482c70c12 0x155c34748e58eae 0xb1c26686090bae 0xa8c21a83510bd2)) (q (w 0x27c43f884905a2 0x1d5c395873d0a2e 0x1a3e4418a13136e 0x2d5c43580db1a39) (w 0x1cac347846908e2 0x221428b87570c8a 0x1f6444188890c3e 0x36e30d8bf9142e))) (q (q (w 0x1a3e4038bfb08a5 0x1b7c0098b1f0192 0x36c0ed847111f2 0x4c0788b1e942f) (w 0x27f250bc0db142e 0x11443f7834f06be 0x201c458880708a6 0x2eae5d58b0a97f3)) (q (w 0x3244a54bfb81e2 0x12fc61d8bf919a7 0x10d447186df0e7a 0x11c402788f90eae) (w 0x285c06d8cf503b6 0x2fe62388a06942f 0x178c15a4d1d83b6 0x34740788aeb1a6b)))))))))) (q (q (q (q (w 0x285e50380db142e 0x2c2a691c2551a45 0x34e60758d379246 0x35269dc2cd0f05) (w 0xd7c4a28655059a 0x3564038855005a 0x26ba32acd39135d 0xbdc538427d84fa)) (q (w 0x1d4c3604a718bd2 0x35269cc4710d76 0x35604f8c3b0546 0xb3469ec1430f45) (w 0x317469c80d50f82 0x1b7c25e84c3097e 0x23e421a88e30e72 0x285c0ed84710c9a))) (q (q (w 0x29c436040d581b6 0x13fc32a4a718f9a 0x347206aca1701aa 0x13fc50b80d504fa) (w 0x7fc3fa40d581b6 0x296416386090c5a 0x1ce426685e905ee 0x10d41cf864d0e8a)) (q (w 0x1f5c424865591c6 0x285e44488331106 0x8c262ec1db08e2 0x32aa68ec2550326) (w 0x2964163874708fa 0x329a655c2f711ca 0x11e423e84d10596 0xb1c3a3862d03fe)))) (q (q (q (w 0x17a417b8a590caa 0x19343a287d71092 0x35444488331106 0x1adc5f6465581b6) (w 0xb1c11e8a8f11ae 0x238c21a8a59099a 0x212447c86df08e2 0x173441987d710fe)) (q (w 0x329c1af85408d6f 0x2fb63eb88490fea 0x2fb4122814f0ee1 0x329e11c8ba90306) (w 0x1e5465388f10fb1 0x133416382cd0596 0x2964322897f09a2 0x13fc3ab843511c6))) (q (q (w 0x76c23886b70042 0x2fb235bc8331106 0x8ec11e80a90432 0xbdc52c82c7099a) (w 0x192c3ab864510fe 0x10d4471839f0c66 0x23c644185cd0546 0x2a3c3028c6b0c5d)) (w 0x1d1417b8a59058e 0x84478847d0c9a 0x20cc3eb887f1092 0xfaf)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,11677712430),(17,3033037474736217297269997036726999103628779534),(25,109962371203209),(26,109412682498185),(33,891813343278465159),(34,10035389090458142646279),(35,940939013525358918276846411805),(36,123159598211216),(37,8892123369431062618246),(42,827043686533885362014318592070),(65,1085463728873414795),(82,136905506881717),(83,6937420966373282454330931436748870),(84,6368958896100940945218756199923752),(86,916177787583101432530488442964),(90,7969961822627082592394),(95,7969808675497787416712),(106,41210733363338403111089419456820789339),(107,117660227911766),(109,41210733363339613106910269502133117022),(126,64986514970218716728049688),(135,163425615864559321056148537350),(141,707150362641645626),(145,4280068013498871275549),(172,80273610948643),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(182,14905419600110310195234),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(192,107214464712872),(194,2089335797133173826439968242941962),(197,34156102444244795325546544),(199,10846928735012546469894),(200,10847144912192706764806),(203,8412557571358731853959),(209,819750800968704134),(210,1035923583082487942),(211,1035927981128999046),(212,1035927981531652230),(213,75264561576132710451806408),(215,247613398103517356857493880866),(221,9187564043773922377900),(230,2170465435547780508135207559380998),(232,10994520702001000833034),(233,10994736874783114616842),(234,10994736881380184383498),(237,14362820694),(244,1053944579064430763),(245,1053937981860438154),(246,1053944578930204810),(247,1053944579064422538),(253,9150666050926625431646),(254,3166841946426044148032764345845681046144917530),(257,508965588073840688),(259,103915594293390),(270,51680335159311),(289,508963938806128657),(295,2271877479334687806636249575604240),(296,842269349196734606),(303,1414162722278776874),(304,1666395090622799925),(310,11289668611578937106450),(311,282280554095039643588122443794),(318,74962366942651357986898054),(319,837769598330101906),(320,56826413423925238221193362),(321,1089973376486105234),(322,1089973376620322962),(329,819741454247182390),(340,62128917299288),(367,423370803921633306),(373,842269348727054478),(388,12685099164),(389,4243233078744483151910),(404,1504253958830006342),(424,1630361895557636173),(428,117661167575191),(429,126457260597382),(437,824256600223375531),(438,15906463915),(440,8412710711340798935190),(442,1121528813870252208),(443,16711819465),(444,1103498469489172659),(445,114856882069391935814860860),(447,1049465169229701263),(449,247615514018863101733507317766),(452,1121520016703463627),(454,13318999609771288756258),(455,1835103),(456,8302021236950171861131),(457,128657491853515),(458,13691871370),(459,128656552321162),(465,16644489368),(467,117658280968216),(469,7017998479299053705291418459914246),(476,13355929156955450859567),(479,72544183090869444419649550),(482,73147945028910507017592978),(498,1008902534268649615),(502,1089973376687399081),(503,193521630584923),(505,9187568551774012203175),(507,1008927826593251472),(510,9039931532844889342146),(514,9187564044322335940742),(517,12470404365078758055954),(518,12470512451469814947858),(519,1040449725516931207),(526,1089990970954121427),(527,119861331779735),(528,1089988771796639890),(529,1089990970819895442),(536,648596970684858415),(538,53332622934104),(542,959382731724595378),(544,32340979549718945017839630),(546,1103503417291497651),(549,136904768684149),(556,1121529362955043005),(558,121506236194840),(561,69521204589670402100478086),(577,2434136767347830231678982132613144),(580,9187505488733838868674),(587,508965588745044048),(589,8412728726838417309849),(593,74961702841849758124474568),(595,74962293200719306162569384),(602,118207634554904),(611,75264524642039040674857019),(624,123155503644727),(625,1085496168560664777),(626,8412728729037172129949),(629,123160135155868),(630,1360113478899417105),(633,63778184716348),(634,12987624806370683658327),(635,193522167455817),(636,34760233285634986286137366),(641,1711434386572542012),(645,1878064824006098994),(652,549957784193497929607120731413282958934050),(653,194621209395299),(655,136355885498580),(656,111829881547431942942285874),(657,16242262243),(677,1121523314097201318),(684,13208413748962376736809),(686,299615645683329272013247643682),(687,208914994790459),(688,13282196222757367775272),(689,13282196226605859799080),(691,72846304054487886520344770),(697,1080992019110232232),(698,74962293200719305290121384),(699,74962256293718160435437736),(701,84672462856331),(711,981863890114289680),(712,16242204843),(720,277331515939561726010775109666),(724,131957302050988),(725,130307833176236),(730,4103501831972760588003893858323376422833782818),(736,981884780835176502),(745,15089945614031377539106),(757,11142099159290017587238),(761,13724918087124272185396),(765,1085481873164337325),(766,136355079839911),(767,136355885252788),(777,8633913992795529773222),(789,63140682836628136580608174587552268354),(793,3539038),(794,14351864145614343323654),(795,297140974714950986839901093940),(796,205517995937372217347250667526),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,1657386792460615728),(802,3449191),(803,508965587134144529),(804,232760536037143348928926007322),(805,3547451),(806,3383390),(807,58829979648014),(809,3514641),(810,41210976781974787044906496842831503454),(811,3186971),(812,827018908129916254040988852271),(813,3318043),(814,423388948615282714),(815,3514653),(816,3547421),(817,14499591230488700059682),(818,14647165183078376472610),(819,14794739135668052885538),(820,1117012562409168989),(821,842273746773524627),(822,9150521906047507890285),(823,3186983),(824,3285287),(825,19940732408797349908479197351210516527),(826,2150183023526277184971203076702218),(828,163425616307353245215308726278),(829,3350827),(830,270242369075757094),(831,8412728729038447247554),(832,118211594215559),(833,423364206314962958),(834,28412708573288342992797710),(835,3547439),(836,4464621029226762076208),(837,118209782169742),(839,846824135369212455401122619414),(840,3449143),(841,3547447),(842,74957828277907669257617432),(843,3350841),(844,3383611),(845,423371354281492506),(846,1878064273109434418),(848,134706416484541),(849,80273610948709),(852,3088705),(853,96768768688273),(854,1040438178832842927),(855,3547457),(856,3187043),(857,63140763971218915807341201539184787522),(858,14647165200672710262850),(859,330792680374126190972427122014930718146650),(860,14942313105852063088706),(861,1035908187906162790),(862,15052993570294320398402),(863,1040455773099180175),(864,1089951383434608754),(865,1080944184179867760),(866,454634856505791657618867499522093308493890),(868,3023183),(869,72846193360509896266252482),(870,3514703),(872,3187027),(874,702641815480746012),(876,3023191),(877,3449175),(879,3514711),(881,75264524556531677361733805),(882,3383643),(883,3416411),(884,60147527928094857838018574),(885,3514715),(887,1116972981198831736),(889,4243233078744483184682),(890,13577312604388663763017),(891,1053922586415644778),(893,15705358563),(894,8892326058356624605360),(895,13208990271837423026246),(896,96768768483371),(897,12987624852548561412188),(898,1540348726613663766),(899,3481959),(903,2974017),(904,8265109701964690702432),(905,3481963),(906,3579078226248215167005),(907,277331515939597768003812868140),(908,122408203798455938494070850),(910,5030636809367915663210915629326362),(911,16644595767),(912,50032745693198),(913,1094495120471548054),(915,3383667),(916,3416435),(917,3449203),(918,12322861942083848118286),(921,873796744135131270),(923,123709353738286),(925,968374534997622918),(926,3449209),(927,12322906983029065572432),(928,12282150951),(929,1657386792460812385),(931,544998783139414076),(932,423371354281426970),(934,4169446096401391386641),(936,1085496168627699915),(937,517970588104065111),(938,63778922938460),(939,3440734),(940,3473502),(941,614091105900292577526392905928),(942,508965588342390826),(945,1026919683100868776),(946,12282175539),(963,684627416971264024),(979,522479686430556254),(980,13087727702),(994,13208332681419164295238),(996,819735405792378934),(998,837749804301860922),(1000,1089990971155439762),(1002,963869287847886934),(1003,40379965865973738454980551276275417178),(1004,981864992377716826),(1006,1008886590141939808),(1008,1414180314733232157),(1010,2842718),(1012,58830046847058),(1014,1441283833832013884),(1016,8892389116998885998797),(1018,2454431560583041301546289728946210),(1022,74962256293719262833090758),(1025,1666466560019677234),(1026,34155991763781452579864624),(1027,12618090910408166268950),(1030,100615448510550),(1048,9150593984536695742522),(1066,12618090910408166268998),(1080,1121528813870096557),(1101,1035926881885814886),(1120,1094495120471548102),(1121,1121528813870399686),(1122,1504264404458881094),(1123,196819561537603),(1124,196819561537571),(1125,1026942225639678146),(1126,797203662216323101),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,102814740168732),(1130,130307833036972),(1131,16617317573802329033640137439796592674),(1132,3383599),(1133,1080966725309087856),(1134,134706416525492),(1135,4464634545523806421080),(1136,53332622934096),(1137,53332622901328),(1138,20106906168397147337139275126792380450),(1139,70730757467960454830981289),(1140,74962256293719262832951494),(1141,13651108582383788974135),(1142,1035937327380496551),(1143,487304290122605574901487157182466651111458),(1145,1058448728514674830),(1146,11142297321521979711530),(1147,8855419025868775497821),(1148,3506270),(1149,1080949679992578107),(1150,11142315338119512449038),(1151,13577348635933522133040),(1152,124523824041332733221929008),(1153,1053944579265749130),(1154,132506722082992),(1155,8633913992245169840270),(1156,32438814588954),(1157,1121528814205984944),(1158,1044962122311065775),(1159,136904768675993),(1160,136904768757913),(1161,3121505),(1162,963850593868234838),(1163,6715272446999947296814),(1164,3514721),(1165,3579091739248066789424),(1166,436899197003194416),(1167,3481935),(1168,100615448510488),(1169,14161469587),(1170,2028448957264014187371642338213922),(1171,29319919527921814285729866),(1172,3416379),(1173,14631485535),(1174,3481903),(1175,270242369075724302),(1176,106664910176394),(1177,3800452647788931833870),(1178,136353804632150),(1179,9150593984536427307062),(1180,53332153016342),(1181,3416445),(1182,136905573982361),(1183,986407080079843475),(1184,131951059804241),(1185,136354475720800),(1186,14315123807345938333762),(1187,7158160941804285935750),(1188,102814740168794),(1189,96217603424395),(1190,102816082477195),(1191,14430003350),(1192,3383631),(1193,2892111),(1194,9187528005075795230806),(1195,1040432130981970062),(1196,8929260079443331440723),(1197,6308724784),(1198,6308626461),(1199,1035930179346415677),(1200,1089973374874959933),(1201,136904768463029),(1202,128653330300989),(1203,15503745190),(1204,13208413754460270542886),(1205,66196621548096595644432470),(1206,8634085096041432768608),(1207,842269899086766219),(1208,972895731307430035),(1209,614091105900292554434501009580),(1210,2040037),(1211,102816619348115),(1212,1035907085978312785),(1213,3481969),(1214,1040450275608289415),(1215,123159933321309),(1216,9187577550176570228888),(1217,11585037195888474431514),(1218,175925820252177),(1219,2028448957264014187361744988487686),(1220,29922832695026112912244742),(1221,963870386017198219),(1222,11142315338119445266446),(1223,32988503293969),(1224,824243403734728790),(1225,100615380688935),(1226,1666398390298755122),(1227,14564253847),(1228,32340979549720044529565710),(1229,16644243511),(1230,9150639005139001606187),(1231,2028456387322249135360833805762570),(1232,599232499111764944048062873743),(1233,1035946125889290383),(1234,8486511180284925698087),(1235,1121528813870399654),(1236,10335928343),(1237,13208332681418425950255),(1238,8892393616199057277072),(1239,74961665925826565708529798),(1240,96218677321870),(1241,11585073225236054728730),(1242,83572547837968),(1243,3416427),(1244,13651113095330943262770),(1245,100065759854608),(1246,1504258906229702670),(1247,1657386792259026961),(1248,1089973376687440038),(1249,282280555275775397087943393298),(1250,13208918158718316372038),(1251,131953073455153),(1252,131951059410991),(1253,1711429987989159996),(1254,1080963428250878096),(1255,74962293209726508034818248),(1256,8412728726839155589314),(1257,9187505493132019597506),(1258,995415928669397142),(1259,16711876713),(1260,129204361674891),(1261,1914089222441615402),(1262,12322888965331752198158),(1263,15369715807),(1264,136354072559711),(1265,8892357587952331268290),(1266,119858982019126),(1267,119856968753176),(1268,2069053393575331976329668780900358),(1269,981863890114265169),(1270,1842027227269890082),(1271,1008885488952279121),(1272,122407687177019236001398790),(1273,1657386792259428400),(1274,53332421525578),(1275,1121520016703504534),(1276,2150183021712667094620374800023562),(1277,1630365194696540234),(1278,2028466291749516060052333485178886),(1279,132505110650929),(1280,8892384613399460028624),(1281,62128715685935),(1282,1558298803491651610),(1283,6510305368),(1284,193521630584924),(1285,1657386792527921249),(1286,1085494518957400233),(1287,297137347494716228791800496162),(1288,121502545199192),(1289,3407966),(1290,53332622901277),(1291,4908912642395095420303285917794392),(1292,226507180834876),(1293,1558304301049856026),(1294,12765583798204147130397),(1295,7158129430352400441490),(1296,9150404798711757217846),(1297,8486475169637500256450),(1298,118761685926023),(1299,1711427238203187229),(1300,16308953235),(1301,282280554095039643588458020882),(1302,109413689245831),(1303,13356163207),(1304,136905574064343),(1305,1121520017039089872),(1306,1558304301117038618),(1307,62128715694127),(1308,1035928531555958952),(1309,117659958763574),(1310,130307229155533),(1311,3984920108318981578781),(1312,108203325485551235583762519),(1313,118761684885575),(1314,136904701575337),(1315,8560329705974331408578),(1316,1121530463808970968),(1317,1855536379099578448),(1318,75264118786712700272050370),(1319,1080992019110232231),(1320,9187568551774012211367),(1321,931039112868096016611281748041),(1322,25502122037),(1323,614085967264501865862003212471),(1324,6308716592),(1325,7302553858654636807934968194465862),(1326,75264524655623515829674192),(1327,9187573055923462799573),(1328,12322934004627232448586),(1329,1121528814205984976),(1330,1026919682631098536),(1331,6420160574466575908998),(1332,100953275899619970961358928),(1333,1657386792527462417),(1334,981886983818403975),(1335,145657470096019569166547312004427082432546),(1336,40212919762200188722419163380985847896),(1337,12282150963),(1338,9187573055923462873301),(1339,12322888963682014994439),(1340,14315123789751940145186),(1341,4243233078744013266991),(1342,132505111232621),(1343,68917073725758914401157277),(1344,2028466291749552949036331521163270),(1345,337600321879096813815381003215343511355446),(1346,247615514129584100224161562642),(1347,1666466560019808338),(1348,2434166482744992868098160277864488),(1349,15571148995),(1350,1080987619922960528),(1351,14905419600110645796898),(1352,64985297264409278082146330),(1353,1085496714625130601),(1354,16711876725),(1355,1711504762094714940),(1356,508963937866457105),(1357,12282192019),(1358,118761685926041),(1359,1089970077414260850),(1360,1711431637659377756),(1361,856719797112265680849350508615),(1362,8929206035155875692742),(1363,132505110683753),(1364,1116992775227015336),(1365,1089950282311655439),(1366,972895730301067417),(1367,8296332500252484392701897606357010),(1368,6715258910908740976686),(1369,1085481871217631337),(1370,136351656837136),(1371,133051108499570),(1372,72846045714490915384860847),(1373,1085463728873414798),(1374,8929264583050610270409),(1375,1666466566462398514),(1376,111838699131638170830815314),(1377,133603213631623),(1378,1085463729074946190),(1379,127008090284167),(1380,136903627784393),(1381,3984933620767533785117),(1382,15089887036449090715673),(1383,8560329705972183711912),(1384,15503646855),(1385,1121523315238314134),(1386,16712106073),(1387,11807033199946923212847),(1388,131951865233469),(1389,8560329705974532849858),(1390,136905372786904),(1391,136905372664009),(1392,8633913992245169733770),(1393,21475319856),(1394,123314123386407213708361757),(1395,247605539200129040543652315146),(1396,522480785271013458),(1397,7748470262960195641433),(1398,616566986015765833424005963970),(1399,1085463728604979342),(1400,1044962122311000233),(1401,1085496716772638891),(1402,1630361895557619754),(1403,10884029392041627942946),(1404,1040428282691272873),(1405,614091105752709613889171071176),(1406,11585037213481465929757),(1407,1008925627972501600),(1408,1103514961828012178),(1409,1950085030084952078),(1410,1711431637256339501),(1411,51681006321693),(1412,127008760782983),(1413,1035946125889290374),(1414,8486488680432355401862),(1415,3367548648892260790728930442054176270729756678),(1416,127005875363990),(1417,7158124910807975280774),(1418,981902926401323098),(1419,8523413684433464967302),(1420,175925820260381),(1421,1360113478899384337),(1422,1053941280395296874),(1423,599232499111764944048062873734),(1424,423364756406353958),(1425,128107534688406),(1426,123155772080189),(1427,193521630584920),(1428,1585320401457315869),(1429,3948026603128125538351),(1430,51681006338090),(1431,1842038774759399458),(1432,8412526042313250930856),(1433,837768498281513018),(1434,842253403929231450),(1435,102816149790859),(1436,133055739748507),(1437,1085496168627437740),(1438,102814606057614),(1439,873797845257437327),(1440,8892204438074592379026),(1441,1040455773099180166),(1442,127008760971335),(1443,6420160574466777284746),(1444,96217603424391),(1445,824254950485901447),(1446,1008891537675518010),(1447,69822218343256124740944006),(1448,532377692250503800826799186058),(1449,67707889381463441189617754),(1450,9150593952648576835612),(1451,9150566928848098377817),(1452,9187564041576979701936),(1453,8265123232005697019962),(1454,13023838216884811079694),(1455,1504261105521393734),(1456,8966153565944704819334),(1457,96217066496016),(1458,118209245298823),(1459,968374537145409671),(1460,1585320401457315857),(1461,968374534997680271),(1462,968382784086392978),(1463,118210855911559),(1464,119857237205085),(1465,1116971880478941265),(1466,55314075418151553732362264),(1467,1026919682631073959),(1468,56826413423925238221193367),(1469,8486321992267675230262),(1470,96218677297287),(1471,121510666248348),(1472,1040455770549117063),(1473,1044962120163614886),(1474,96768768532615),(1475,1089998115900416169),(1476,481936843349909530),(1477,599232500292505206097327055048),(1478,1117024664621359272),(1479,1121523315976298665),(1480,873798942822842502),(1481,1117015863091470423),(1482,1117015867252736089),(1483,1612345848116207654),(1484,131955691233424),(1485,8855450586257519452304),(1486,986394982230483078),(1487,134702456807590),(1488,6752183951195412414550),(1489,8597218685024632193218),(1490,8634085116382599127127),(1491,8929233021562488823895),(1492,96768768655499),(1493,73148498570861897797746822),(1494,128104850071694),(1495,968376736503939206),(1496,1121528814071316649),(1497,12550856851),(1498,1044958273214808153),(1499,13087760490),(1500,1080963972637270070),(1501,14630510679),(1502,827016490277817631779909394449),(1503,100617059221639),(1504,10334953487),(1505,13208386729564038815782),(1506,128106460790951),(1507,702640713217220636),(1508,8744810635517526139046),(1509,990912328102002771),(1510,9187577558970112794791),(1511,9039994569494367486094),(1512,73148498426729119549341864),(1513,16175112368),(1514,15705333939),(1515,614091105974070521880817033383),(1516,133602945056915),(1517,7158129430351393734795),(1518,873798944500670602),(1519,1026921331898515603),(1520,8043483056850581823569),(1521,247606446115881703097323814922),(1522,136905574195431),(1523,599232500181689616071511982226),(1524,873798944769065098),(1525,1121523862846480534),(1527,9150675058121249792105),(1528,4624869764775942602002249773301894),(1529,1116991675178483832),(1530,916150591401302634678472015922),(1531,846818694760842776950768074774),(1532,66526963785815),(1533,73148498570861900012339334),(1534,1058442681200779430),(1535,131951127035928),(1536,13651113095330339184727),(1537,68917073748281861346967709),(1538,1657386792460353553),(1539,124806650757288),(1540,8412557571359201657000),(1541,8892384612846214152361),(1542,134706416476340),(1543,1089950282312196177),(1544,130872714015405558066536474),(1545,1117012564825276509),(1546,1089990967061004381),(1547,100953940049925980071526414),(1548,247610677466957843638193053736),(1549,604178819176496170611382616210),(1550,1116992770998689846),(1551,1094495120471548039),(1552,176479200354396),(1553,136349978918928),(1554,16242204859),(1555,846779546565165203),(1556,118209782366355),(1557,127005875388591),(1558,8523422685585472848022),(1559,36574249231380332807913532),(1560,1612345298024849446),(1561,1121531013631901876),(1562,136905439903924),(1563,127008022913199),(1564,1040455773099319471),(1565,206716307021912),(1566,11142657661718971670542),(1567,100617462005907),(1568,75264524642109965081100456),(1569,8486484121854260568154),(1570,1008926170479853643),(1571,67707889381477186628796509),(1572,70729023428980979902242951),(1573,247617327739620402908436430882),(1574,9150620988537844391975),(1575,1094502817254269129),(1576,175929444237359),(1577,11437247068317056942099),(1578,891425031574052344718489354278),(1579,873798944769106058),(1580,16711065689),(1581,16711983320),(1582,4908912642396128730718583772659802),(1583,747786514375139103323181146126),(1584,1253471),(1585,873801144329437359),(1586,873798944836411558),(1587,132502896590993),(1588,508965588073578513),(1589,14942313113000029519938),(1590,297140974715081604424039538722),(1591,11585037196439035723823),(1592,15052993577442286829634),(1593,123626685103568789487026210),(1594,837770148085809267),(1595,411078048925814595148352666896638757109794),(1596,282280555275775397087943393307),(1597,1058442681200550027),(1598,1914089222441812010),(1599,127006680727726),(1600,2454419179369628608163775821185058),(1601,136905574064281),(1602,75264524655624065786445995),(1603,1085497267669303441),(1604,202317723664401),(1605,2434178864865653283477311055216692),(1606,616567590700032066023480500418),(1607,569518312461386149184693952646),(1608,9187451442787652133043),(1609,1711504753773191228),(1610,13355924648408021164079),(1611,7708172336237054321208571025776666),(1612,21476286524),(1613,4243174508307478405146),(1614,436900847009005597),(1615,53332622893129),(1616,108807751488355205152120872),(1617,1711431636585504828),(1618,111829881506892948957519927),(1620,8966176092743229816966),(1621,20106906168397147337139263031694712866),(1622,1085497266528444561),(1623,594245071879327059109264850984),(1624,1085496168627544240),(1625,1053962166686457949),(1626,1121529914053157045),(1627,122407096840672632358789126),(1628,156546505898354161178027518096747805097990),(1629,1121529363692970134),(1630,108203104088588605979025455),(1631,9150639005135377129515),(1632,777501306706093033125370069039),(1633,116005658132571),(1634,8855491099955487432747),(1635,1080990361923018823),(1636,9150422813660022513722),(1637,106394622395774242019590236),(1638,1116978477548707933),(1639,106394622693016218626695262),(1640,8486186877131357364311),(1641,96217603334167),(1642,1035946125889560726),(1643,1008927827197329617),(1644,9150593986187239162008),(1645,1090003058870198353),(1646,515043206896254624415253381260),(1647,8117553796212875042955),(1648,1089950282312065105),(1649,127008962789574),(1650,1067478468093370536),(1651,13577312603838504894481),(1652,702640713217318993),(1653,8855401009271242760281),(1654,8634085150470546735193),(1655,7896044216647773003834),(1656,7895909108658951888924),(1657,1040438178832597130),(1658,968374536943911051),(1659,1116971880478531599),(1660,8633778846318163615771),(1661,1053965465691201632),(1662,284758551601751309691830812694),(1663,614091407762758516924031418428),(1664,846820508149126330986011484182),(1665,1504317181419773966),(1666,13577348635934730281008),(1667,12322934004626560786446),(1668,8486484144393913065499),(1669,7158178974346951868550),(1670,8855121769051915493463),(1671,127005875372207),(1672,14429905074),(1673,284382826316084952122706882718765975769634922863804445),(1674,64986514749518142912552986),(1675,3948026602577765720090),(1676,9150666047630171045977),(1677,9150566911255912357917),(1678,1085468127255675049),(1679,13208620921142909927527),(1680,118210050842771),(1681,1085468127255666827),(1682,12322934004627232448526),(1683,684627416971264121),(1684,203417369329699),(1685,131951596871792),(1686,1116995522328051832),(1687,1008906932315152528),(1688,74054823978158554413744268),(1689,119856968966234),(1690,133604824244374),(1691,8486470648441659875462),(1693,85772108505116),(1694,133051443986456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577050,get4 s2577050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc3eb8cf504f9 0x13fc06d80d50caa 0x1f4c472887881ab 0x36e228870510e6) (w 0x17a443187ef1901 0x218c3f788d68cab 0x1824559862c91af 0x24fc67a89ae91cb)) (q (w 0x2ace31080d491e3 0x1e8c3c787851955 0x32407880da97db 0x12e41fd8923163e) (w 0x30ec47c86df0042 0x10d425d864d0e72 0x17a41ae88d681b7 0x14c4304875b0596))) (q (q (w 0x36c16387510a9e 0x7ec4718c3b079a 0x35430e864d0e72 0x2fb206dcab30042) (w 0x39466488d10f32 0x12040ed893f163e 0x8406d846908e2 0x36e55980d509fe)) (q (w 0x170c638859518e5 0x57c2a783670636 0x26543048ae90596 0x1d5c39587450bd2) (w 0x193439c8c3b079a 0x23940f8865491a3 0x296411c82cb12e6 0xfec468884105ee)))) (q (q (q (w 0x10d425d87450972 0x1ce461d88e3079a 0x71c32046558c9a 0x1fbc45b8c710b0e) (w 0x17a41ae884110c6 0x18243ad82cb0c4a 0xe043a8854f0a62 0xf341638c3b0caa)) (q (w 0x10d44718739136e 0x36c30e864d1426 0x19560fd80d51566 0x2acc23888f103b5) (w 0x36c27f865508d2 0xbd416e40db81aa 0x35430c80da8cab 0x5f412c8bd281ab))) (q (q (w 0x1d6e09480d481b7 0x2a0c444811b16a5 0x26ba08dc2d109fe 0xa8c3ad811b024a) (w 0x317208dc0d509fe 0x4c5fd811b140e 0x11c45fd81da8eb7 0x1d6e08d80130eb6)) (q (w 0x285a468ca710fb1 0x2baa46bc11b140e 0x76c07e8b750172 0x1d6c46b84710902) (w 0x1b5207ec0d50236 0x4ac0938119142a 0x1d6e095896a8237 0x4b408d847103b6))))) (q (q (q (q (w 0x187c07ec0d501fa 0x76c5fc8c5c8237 0x235e0098bfb0236 0x13fc21a811312fd) (w 0x35408d88d711a2 0x2bac05c89ae91a3 0x11c424081db16ea 0x35427f88d711a2)) (q (w 0x3f607e861d0236 0x3f208dc4490eb5 0x345c3de475b8c36 0x234612e811516b6) (w 0x76c2388a070d6d 0xad235bc75b01fa 0x3fc078827d11a2 0x3c454884c30042))) (q (q (w 0x13fc35b80d501fe 0x9f63ad80fd0fae 0x20ca3ebc4c11521 0x8e407887d714b2) (w 0x26bc03080670466 0x13fc35b80d501fe 0x30a2030c75b04fa 0x35435b8061016e)) (q (w 0x3f430b80fd0c32 0x35621f8a2280c3 0x2f9a07ec51715e9 0x1d6448f8659191e) (w 0x9f603088110dde 0x173430d86731085 0x16b43c0823f04fa 0x222c454886703f6)))) (q (q (q (w 0x10d213ec0611022 0x1a2c3e18b950986 0x9f404081450292 0x184377888b09fe) (w 0x3845ca8a0684fb 0x1bbc13e8cf51296 0x9f6030888b09fe 0x196642189851021)) (q (w 0x130c0848d150e39 0x19643c081450f86 0x193435289771086 0x18413e80e71116) (w 0xe0a339c27d1452 0x1cb453b83c906c2 0x238447186cd097a 0x27c45487f311f2))) (q (q (w 0x1e041ee80611166 0x50403a8673010e 0x184445827d01ce 0x19ce32c878084fb) (w 0x29e41a784070c69 0x2c1c162845308a2 0x1e945ca80c910f6 0x5240a0868b0f86)) (q (w 0x1b7c3398081028a 0x210c32688f90d4a 0x1fcc27f88bf0c42 0x13c13e88a910ce) (w 0x18445988110dde 0x32e2339c27d0c32 0xd3c1a38407880e 0x1b7c1cf845308a2)))))) (q (q (q (q (q (w 0x22fc47c88e3086a 0x22cc45488670fe6 0x2e54064887b009e 0x33d427f894b01c2) (w 0x18437786730c32 0x2b9421a434784fa 0x13fc43d8b95193e 0x268a1a7c8a910ce)) (q (w 0x8f4320834f0832 0x1e9458382c50476 0x1e040a281490f86 0x210c32686a50cb2) (w 0x9f445487f31766 0x20441a380e70282 0x24fc0ed434f80c2 0x238c3668469137a))) (q (q (w 0x1d413e862111f2 0x21c3c083dd1166 0xd1c1a780e70282 0x29cc16d427d80c2) (w 0x12344be43478d3e 0x72c484434f871e 0x13f627e81da8cb3 0x12dc2304673825a)) (q (w 0xe3c33980f3091a 0x4ba34fc92b0ce7 0x34005838f028e 0x1c7617482b88d6f) (w 0x123423280410d6e 0xe3c339869f01e6 0x1a6412e8c6e8ce7 0xc440c186a50572)))) (q (q (q (w 0x13f233ec1cb0cfa 0x1b2c0d544fd8c42 0x10441aa833d09ba 0x118460f846518b6) (w 0x13f4079848d069e 0x24ac0d5c38f0022 0x119401d8990869f 0x2eec1a780f3091a)) (q (w 0x2c1c786730356 0xd3e17a867c8357 0x1a2a1aac0f3177d 0x2684339c681096e) (w 0xd54079800d056e 0x3ce30c862109fa 0x19f617b83030f59 0xd5c20b85230a99))) (q (q (w 0x13f407981a1081e 0xb344f340f38c3a 0x105e2a88c88881f 0x221a1e2c3c50e39) (w 0x52c207468189f6 0x3cc0d589e1071e 0x6ae27d877081e7 0x24aa34fc2f718dd)) (q (w 0x4e235bc61901e2 0xd3c3e140c5818a 0x2c2a1a7c8431172 0x186449586b71a6a) (w 0x3ac58646b781e6 0xc8418e845e8e3b 0x33d43108b1e8eb7 0x1ea458584191722))))) (q (q (q (q (w 0x13f422480f10236 0x20423ebc6b701e6 0x248c5d5434f869e 0x1f5c49580f11616) (w 0x170a35bc0f30d6e 0x24aa3ebc5310a66 0x14441c748d189fa 0x23961b9835a91af)) (q (w 0x144c4f0848f081d 0x103e468838f1466 0x16da3fecce30ff9 0x30dc04648f18482) (w 0x115c25c80651213 0x186430e85230ffa 0x1a2c1c7814d0a26 0x3cc35b88d10236))) (q (q (w 0x19428689d480cb 0x196468838f01e2 0xcf422bc56b0c29 0x28cc3ad84dd09b6) (w 0xe3c032848d18b6 0x20ca032c8d10d6e 0x13ec1ef88850c8e 0x13ee032840e89b7)) (q (w 0x1a2c3fecb4f0571 0x136e26d868092d7 0x1a2c00980bb0ff9 0x118459c84390846) (w 0x3cc1c7814d0a1a 0x234403280f10d6e 0x186c26d44fb89f6 0x185c1c7814d0356)))) (q (q (q (w 0x2662032c06509f6 0x1e7c3c4825d0606 0xb3415a87830f1a 0x8fc1a744fb81e2) (w 0x60c27d87811022 0x28cc0788089056e 0x18840a58147029a 0x1a2c03a838f0c3a)) (q (w 0x2344079840f0236 0x103c08d868b1212 0x1adc46880f3029a 0xb344f0440f871e) (w 0x143422e8add09f7 0x103c2b3838f0296 0x1ea4032838f0fae 0x19635b88d10892))) (q (q (w 0x11942f185450571 0x36c365440f88c2 0x88c3fc40db871e 0x1a06357868715c6) (w 0x190c3fcc2cd0f3d 0x271c1a786810e4a 0x151430a80db077e 0x187415b81830332)) (q (w 0x2e842088cf50c42 0x52c49f846508c2 0x264288850f028e 0xe3c08d868b00ea) (w 0x3c403283cd01e6 0x36e35b84490f52 0x279c21d8a4909f5 0x278c4e8814b08c2))))))) (q (q (q (q (q (q (w 0x3c4032838f07d6 0x277c35b84490f52 0x235c032434f81b6 0x2e405d896a877f) (w 0x5345cc84230026 0x194079838f069e 0x3c406d83bf08c2 0x186406dc8d10d6e)) (q (w 0x6ac4f184da81e7 0x3c4230814d0826 0xe3c4ef892b077e 0x3cc5dd87a900ca) (w 0x19606d861b0c2e 0x122c45588690679 0xf7c32340db891a 0x20943b3881301e7))) (q (q (w 0xbd422041ab904e 0x1d9c3fb881300f6 0xe8a1a7c7ab104a 0x1941c783bf8296) (w 0x136e1268a6a8883 0x279a27dc3031395 0x1944f2814b057e 0x19451d4681871e)) (q (w 0x1c961268c048d6f 0x1943fbc2bf13c9 0x1ff61c7814b08ba 0x2e8a408cc890ef5) (w 0x1d6c33f856b0966 0x14343fe89750c2a 0xafc35b44b3871e 0xe3c0a5845d0966)))) (q (q (q (w 0x1d9c644882688bb 0x117622e84408967 0x23422b5c56515b5 0xe3c220845d1466) (w 0x1ade0dc8bb088bb 0x1ff662085650a92 0x2932468c14b1335 0x235e2468a5f0826)) (q (w 0x1da21b7c36f08bd 0xddc33f4909849a 0x12343ad8c5b08ba 0x2b741fc492b871e) (w 0x118409d84b90712 0x5343ad845d149a 0xe261c7848d1256 0x209c1fcc2bf0f41))) (q (q (w 0x1d6c4f18c6100ca 0xddc1c4841118b6 0x1104246868108ba 0xafc3c1492b871e) (w 0x18840d589b51532 0x51c63083cd00ca 0x153c3ad89e3029a 0xddc1c484110c2a)) (q (w 0xe3c2468c5b08ba 0xe2649584410d02 0x13f21c7c3030e99 0x279a1c4c6810712) (w 0xe22032c0650fee 0x19663080650c3a 0x2f1411c8237069d 0x185c50085c7081e))))) (q (q (q (q (w 0x6aa1a7c4650c36 0x185c4cd834f056a 0x13bc19c85e30c36 0xd6c30884610872) (w 0x13bc0058067147a 0x106c21c85df025e 0x4ec5bf846108ca 0x51c0a5814d027a)) (q (w 0x1922097c0ff0c36 0x1da41c381cb05ee 0x8411f877b0ee2 0x4f603282390466) (w 0x4ba1a7c0650c99 0x4f432c412f8a1e 0x2c4c37b81090042 0x2c543e681650daa))) (q (q (w 0x19409f80e901de 0x1f643f486f6827b 0x5041fd841b0076 0x185c09e846108ca) (w 0x4bc25d814d0c36 0x3c41d1412f828e 0x27221c4c14b027b 0xe8a20dc2390b8e)) (q (w 0xe2423085e3056a 0x19452c43898296 0x11044ae87ac8883 0x13bc51e85c70472) (w 0xe242878b7f11ae 0x1e3222ec0650c36 0x1e7c3d0875f01e6 0x186c22e81ab057e)))) (q (q (q (w 0x3ce0a5814d0c2e 0x177c1ad840f0c19 0x3cc078846108ca 0x2dfc097800b0712) (w 0xdc23240f3828e 0x17f415c412f8076 0x3c423084650bc6 0xf7448e41ab8746)) (q (w 0xd6a1c4c8930ef6 0x3c43458465025e 0x171c11c8a5886b7 0x288c21c84e9076a) (w 0x28040d58a5d0ade 0x13ac0a186170fae 0x335a0d5c06501e6 0x13ac0a281ab0092))) (q (q (w 0x2a8c5af41ab81e6 0x1941c389510dca 0x1dcc4f78646876b 0xed4525440f912a) (w 0x1942078941076b 0x1dec126838888bb 0x191a1c4c45d116a 0x22143b888871282)) (q (w 0x12ec0a2838910fa 0x3cc0d584eb0c2e 0xf7403283b48357 0xed60a287688713) (w 0x20cc27584bb0712 0x3cc41a8617107a 0x1434079c61b0356 0xf640a287728357)))))) (q (q (q (q (q (w 0x1b4c004834516be 0x42c215840d1386 0x28d4255862f021a 0x1a9c4a886e51276) (w 0x1bf411c8ae30d4a 0x1f6c1cc83b105ee 0x13ac274888d109a 0x12ec22483870356)) (q (w 0x194079843f0b9a 0x24286887c8013 0x1fe445c400981e6 0x185c449848d091e) (w 0x2b8a004c0f30012 0x103a086c2390d5e 0x6ac2758893028a 0x1f92004c0090c2e))) (q (q (w 0xe2651a81ab80ca 0x19408482fd0c91 0x2842207c387081b 0x24079806508d2) (w 0x11760a184a48013 0x1cb453b8077021d 0x20ec1da806507ba 0x12bc055845d14ba)) (q (w 0x249c37889510dca 0x10fc23484bb0a0a 0x20d41c3882d0f96 0x185c098883d0a1a) (w 0x19430d88391196 0x62c0a28908821f 0xcc4087883f07b6 0x143427584e9106a)))) (q (q (q (w 0x3cc21f84690976 0x2430b883d1066 0xb0c3e440098c36 0x36c247879101e2) (w 0xcb43ad894f09d2 0x4419780170036 0x72c20740098012 0x1ec5ae850681e7)) (q (w 0x2922087c06507ba 0x8e422041318bee 0x1940c486828317 0x1945c48892887f) (w 0xec61d88afa88bb 0x2ce00680b308c5 0x2382231c5710c29 0x33ec44a44a580ca))) (q (q (w 0x13ae15f80a889d3 0x221a277c07b0039 0xe1c4fd44fd87b6 0x178e163863a8bbf) (w 0x141221ac0650869 0x1944ad450580ca 0x192628a85de8bfb 0x1d9a1c7c3df071d)) (q (w 0x302a326c7790312 0x1e431c465982ea 0xf1c2558a3500a2 0x141c37889510dca) (w 0x18e6032838707ba 0x118423283fb0dd1 0x6542a5468180ca 0xd5c0cf854c8a97))))) (q (q (q (q (w 0x1a9e0f081648d07 0x209a06ac43901a9 0x1d5a369c8af0312 0x19432e46e980ca) (w 0xf961f281408cbb 0x2e2a20fc41f0569 0x3560048a2301aa 0x1d362728c031579)) (q (w 0xae45b380eb02c9 0x113e032844e8eaf 0x12ba284c0650a11 0x19425644af80ca) (w 0x12ae03284aa895b 0x114a283c0650a0d 0x19422a445380ca 0x1146032845088ab))) (q (q (w 0x2402258c0650961 0x1941e347e580ca 0xf2603283c8878f 0xf2a1e1c0650785) (w 0x1944ae43cb80ca 0x235e032891a8fef 0x1e9a091c0650245 0x19431947a780ca)) (q (w 0x23860328a128c67 0x1d6247cc06511f1 0x19402a475980ca 0x24060328aae80ab) (w 0x29a16fc06505bd 0x19402340a780ca 0x24260328a3e808f 0xca248dc06514ed)))) (q (q (q (w 0x194263432980ca 0x249e0328a68898f 0x1b12495c0651595 0x19401046c580ca) (w 0x238e03288e28043 0x125a49fc0651659 0x194185449780ca 0x256e0328ae88617)) (q (w 0x237a4aec065160d 0x19434248df80ca 0x1d5603287548d0b 0x1a6a3a3c0650e8d) (w 0x194634469b80ca 0x1d76032875c92d7 0x2caa4b9c065192d 0x194101497780ca))) (q (q (w 0x25f60328a028407 0x1bca4c8c0651939 0x19459046f380ca 0x24ce03289329333) (w 0x8724d7c06516d1 0x1943a4421d80ca 0x26d60328cca8e93 0x326a4eac065146d)) (q (w 0x19412149df80ca 0x27860328cfe8487 0x1cb24f2c0651a01 0x194594472d80ca) (w 0x28060328cce93cf 0x1c12501c0651429 0x194402470580ca 0x28460328c2e900b)))))))) (q (q (q (q (q (q (q (w 0x1a3a030c06500c1 0x1940fd468f80ca 0xaa603282a883f7 0x9f2344c0650d11) (w 0x1594619406580ca 0xdc5a5427d97ca 0x284e07f84b0806f 0xf4c03b807913f9)) (q (w 0xd241c3873f0796 0x35633f80d487a7 0x1ec50ac2330041 0x1b7c2294a1780ea) (w 0x84610885c6946f 0x15aa20fc41f0bc9 0x69a2b5c8c3063a 0x14443084a3b8072))) (q (q (w 0x8c41bf8232947f 0xe1c60b887486ff 0x220c4de886a9497 0x116622c8512949b) (w 0x1d3252cc4c11111 0x11fc35e474d89be 0x72c3424a5d88f6 0x1adc5c14a5f870e)) (q (w 0x8235bc5650c3e 0xc4462882390d5a 0x29ae5cf861094d3 0x152c24c83591621) (w 0x30945a14359948a 0x1ab44e08205006e 0x30a2102c19d1622 0x3ac4b8427384e6)))) (q (q (q (w 0x141c1d285b88a97 0xf861f086f10e36 0xff2356c9d70b6d 0xff630a86110ade) (w 0x12fe1e784bf0a0d 0x1f024b8c45b0c29 0x2c8c2b949c18606 0x29de126877e94e3)) (q (w 0x2f92109c2130271 0x2ac4c34a83973e 0x6b410f4a918852 0x298c10783749533) (w 0x2a8e0068d36841f 0x283a557c4c10c71 0x2a6463b4ab3836e 0x2b2e3438c3c9533))) (q (q (w 0x18541b98a4f056d 0x1b02572c49308ca 0x2102574c0df01b2 0x2245624afb8c3e) (w 0x2c361a78744960f 0x187c45b4b218c62 0x2ca60098bda9647 0x1f02595c30318a1)) (q (w 0xf742834b2d828a 0x66c13c81629673 0x96a5a5c2b7056a 0x254c3964b4f829a) (w 0x2d0a4a9c3dd0a0e 0x6742a64b53845a 0xbae175814096bb 0x2d9e20e80c70179))))) (q (q (q (q (w 0x3bc0928ac30789 0x2b0e201865c878b 0x825b4c4030961 0x3c5f84b7597d2) (w 0x3fc256400f802a 0x2dfe15f881c895b 0x2e264428c6f19f1 0x1e025cfc5651515)) (q (w 0x2c444134bbb847e 0x2e2c20e4bdb915e 0x2f9e02886349717 0x1594523ca8b148d) (w 0x5c00d801c97d3 0x20ec499881297db 0x100c22a4bf198be 0x2fee4bd875897f3))) (q (q (w 0x23fe3ac897b11fd 0xf1a601c6df08a9 0x142c4704a4b9496 0x301648f87588a17) (w 0x8fc2fe4c0b878e 0x307e30f8874982f 0x14124edc9db0eb1 0x1c4c3ac4c2f8982)) (q (w 0x28661a78a189867 0xf6c1014c3d8b2e 0x8cc51d82309883 0x316e38387589477) (w 0xafc1d34c5d8a7e 0x20643fb83a78f66 0x318603d893298bf 0x11a424e8b2710d9)))) (q (q (q (w 0x31be30f80d698d3 0x179c316830f0d59 0x31bc43a85970c22 0xd3c3a2871b126a) (w 0xafc3c9893518d2 0x1e4e1a786f11032 0x339a49ac4c3095d 0x9344b54c69849a)) (q (w 0x31ce043823492d7 0x15944238adb15b9 0x31de3c9887710f6 0x31dc640c2c11031) (w 0x1c341528c5498ef 0x1cac15e89ed0bae 0x1d6437485fd0e0e 0x1f4c43788750a2e))) (q (q (w 0x323e11c861f10e6 0x35c51d861f1761 0x5b264bc79310ee 0x61c2cd826913e2) (w 0x14fc2c285d7005e 0x1c4c395853d050e 0x1ba42a787d50e0e 0x2ec428b86f30eb2)) (q (w 0x78c0eb88751676 0x21bc6478c970382 0x21e440c88450fa6 0x21cc3c9887701ae) (w 0x1bce640887b18ee 0x166432083430d79 0x14fc2c281870b36 0x153c38387130a7a)))))) (q (q (q (q (q (w 0x21d459d85170eb2 0x325c0e081e303ae 0x21143e9886f01ae 0x21cc3c988771032) (w 0x17a443d85ed0bde 0x160c60c8584830f 0x17f438982bd0c4e 0x187c43a85170eb2)) (q (w 0x1bcc2f781870472 0x20644378c7710e6 0x85c43c80d705a2 0xe9a0c3c0d7184a) (w 0xfd4436881909aa 0x21b4252879310ee 0xf343c9887707ea 0x21ac1c38c1e874f))) (q (q (w 0x1dbc03d83c70c42 0xe9c1e688f90d9a 0xe9e0c387ff01ae 0x320465e895510f5) (w 0x21e43c988190a9e 0x61c3ac87070ffe 0x172411c8c5e830f 0x21dc6378875030e)) (q (w 0x35c30d83a70f26 0x61e1c389da81af 0x2cc21d3c4c10949 0x286a2f6c307060a) (w 0x189e40d88250806 0x1bce235846f0d79 0x1af23c9cc050e7d 0x12921e8c3d707a2)))) (q (q (q (w 0x42449a47d389aa 0x8dc4d881a69033 0x26c612685fc926b 0x23e2091c5e90245) (w 0x27c61a489db946e 0x110251bcaf51035 0xbdc5904c19849a 0x307e2f487549643)) (q (w 0xc4412282490bc5 0x30964fe844e8bc7 0x317e519848d01a9 0xad412e83f317e9) (w 0x186c30f86e90e56 0x1b0a5fac2b7033a 0x2fd407380ed166e 0xabc46d82ec98df))) (q (q (w 0x2245fa8037046e 0x2fd401b8c270d86 0x31bc1058b4e984f 0x6740c98061112a) (w 0xdc61382e10566 0x2f7201bc8bd17ea 0x2fd4430803703c2 0x191423486fe806f)) (q (w 0xd2428b86e913e2 0x2fd44308c568417 0x294414f8bcc8dff 0xdc5fa82af05da) (w 0x255c00588db0c36 0x8dc37f81e10112 0xde37f81e10112 0x162237fc4cb0f79))))) (q (q (q (q (w 0xb044214bcd9866 0x309e1d285a097eb 0x87a16fc26705bd 0x6b40c84c6f8482) (w 0xc6c2c1885a8323 0xdf42b941ad862e 0x320621985f298ef 0x1d1417b8b210c5a)) (q (w 0x232c37e4c8f869e 0xccc1be8c908dfb 0x9c413d8c350ae6 0xdf612987628667) (w 0x15ce1388d1d0462 0x18442228b9b06f1 0x1d8c1998205091a 0x15cc00b827104f6))) (q (q (w 0x81615781e112ea 0x1f641bc8ad509f1 0x1b04064825d0c42 0x9e40b3832f04f6) (w 0xabc4b386bb0a2e 0x9ec13c86c102ce 0x187c37b4333901a 0xcce13c8333101b)) (q (w 0x2242465cb030c65 0x11144c0496d92da 0x21b427c887c9303 0x10dc30844f9912e) (w 0x1d7a5cdcc0d0842 0xd245fc4c9188e6 0x2fee5fd85ba97f3 0x15ca199c0ed0665)))) (q (q (q (w 0x169c10a4c9783c2 0x22244dc8884842b 0x111469883788b4f 0x260422181389937) (w 0xc1c03881470942 0xccc09480e101e2 0x30d42b887630ade 0x2606138897504f6)) (q (w 0x188409f839300d5 0x77430f83370252 0x30d42b887630666 0x327613d827112ea) (w 0x202c4048cfd1001 0x1dba400c80f0ffe 0x1142404c77913e2 0x1fda405c9f112b2))) (q (q (w 0x202440587b3047e 0xe4440086e90db6 0x5c19e84a1029a 0x1bc0ab439188d2) (w 0x26041c88495193a 0x4a407080c904ba 0x325c2b782791736 0xccc30f80f1055e)) (q (w 0x25d461a85710ec6 0xe4613d827104fa 0x326a2b7c9590bb1 0xe4a038c30700e2) (w 0x204037806b0c42 0x9c43b181dd0252 0x11542018aaa80df 0x7761a485a7137a))))))) (q (q (q (q (q (q (w 0x7760ee856f1161 0x255443c89b910e9 0x1b6c39586cd03ba 0xf3431086e911f2) (w 0x1bc69785130e6e 0x11141bc833700e2 0x187c1c886110bce 0x30d413e85710ec6)) (q (w 0x324138827b04ba 0xabc4ba8c970b5a 0x1be199812901e2 0x1c644b896d09f1) (w 0x77644a84e911e1 0x21da1bccceb1129 0x23e436f880b0552 0x1d0c0ee407180e2))) (q (q (w 0x2ed42a7837919da 0x1c4010834f0e36 0x2c06485231686 0xccc03780e101e2) (w 0x1c612e827b055e 0x1c40f08089046d 0x3222038c333055e 0x1de440383918db2)) (q (w 0x1dea1c9c8b11106 0x1c1c644853d0a2e 0x27941a486dd12f6 0x1dfc1c8868e888b) (w 0xe461c984451112 0x11162ec84030b4d 0x200a27cc6df13c9 0x11a438d86110e4e)))) (q (q (q (w 0x1de44ac83931912 0x8121c9c8af1162 0xabc0f0822f037e 0x2382102c333029a) (w 0x179c222822f8e52 0xe422b7c27b04ba 0xe4c2b7861108d2 0x5341388c350a9e)) (q (w 0x9ec064806f00e2 0x82c45a439184ba 0x30d42a783930722 0x1bc038814d04e2) (w 0x82e12e827b0192 0x303c64486c90e7d 0x22dc44488bb0efe 0x153c0a683930416))) (q (q (w 0x3240378071186a 0x2d0c12e827b04e2 0xccc07885230016 0x1ffa105c27b055e) (w 0xf1c03a807b040a 0x32241ef871b12a2 0x21dc435876f070e 0x30d42a7820b10ea)) (q (w 0x9c413d8071029a 0x188430f80f100de 0x184421d842280df 0x27bc44a40718fa2) (w 0x1cf437442059282 0xcce1ed83788417 0x21f444980f30f6d 0x170a079c97f106a))))) (q (q (q (q (w 0x3234107439193c6 0xf7c1e4439382fa 0x16dc1b38ab28877 0x17dc20f80a48adf) (w 0x2e7c430441f84ea 0x2cc40c986128b4f 0x15162a28a4e8d1f 0x1412364c06f056d)) (q (w 0x1b2415946d988e2 0x15c62b885c88d93 0x331236ec53319c9 0xcdc3f847278482) (w 0x36e24380da8e6f 0x1c7239fc33516b1 0x5c594471d801a 0x1dbe0ec8b068ec7))) (q (q (w 0x2d21c9cb9f0725 0x132c20740b58eb6 0x1bf65e986fc881f 0x288a3ebc7d7139d) (w 0x2a2c56d47f18eb6 0x20063ad8ba28fff 0x3a1d8c3310761 0x5744fc400f8302)) (q (w 0x2ce05d80b29007 0x2a421fec32107f9 0xc64203480b8632 0x3563ad80d4880f) (w 0x1824a8c1e30465 0x2e7c35b40618c02 0xec619c83b08d6f 0x2a8a13ec17b04f9)))) (q (q (q (w 0x39457240eb81d6 0x25d606f8b4892ab 0x1eda17dc2fb1609 0x17ec4e849818212) (w 0x292c52645fb82fa 0x221c68388829373 0x1b224e7c86b0ee2 0xdcc2a249ef8306)) (q (w 0x15162c8854c86e7 0x183a4fcc07b0ef9 0x165c4954a2398ee 0x1f4c678492b87b6) (w 0x30146834a4b91c6 0x293e4f386d4949b 0x3172548c23f0ee5 0x2a8e448889712da))) (q (q (w 0x2b6e4718ce90869 0x142c394844512b1 0x11cc2608794888b 0x210a4acc5090a0e) (w 0x1962572c78d059a 0x2be20dcc1a30372 0x1dc20dfcaf1037e 0x61a32cc769123a)) (q (w 0x2be643e889309d2 0x109e05584271385 0x22f24e1cbf51025 0x22f2582c8270582) (w 0x1962583c8990552 0xdf232cc7731282 0x53c01a437d84aa 0x122c2894035813a)))))) (q (q (q (q (q (w 0x274c30a49418fae 0x2cc61ed883e9653 0x1b122b8c2550ae1 0x1b161e1839d062e) (w 0x31c24e3c9c70bf9 0x2d26282850907aa 0x18c452a81ff0c75 0x200a52ac3110366)) (q (w 0xb6c16c805703e6 0x7f61b281fc83e7 0xf223a0c7410a81 0xb0445c46cf8d9e) (w 0x303a5cdc82516b3 0xe1c1e34ba3829a 0x317611f895c976b 0x1e5263bc1cb0e91))) (q (q (w 0x290435d4c8d857e 0x326e699888a992f 0x160a64ecc511609 0x9042dc4c9f8e26) (w 0x2841468a2a994f 0x4d4099831103ee 0x1d22050c6610d5e 0xc2a099c10905ea)) (q (w 0x21ec0c188bf0692 0x39c68882b11452 0x7de0068b60826b 0xa3621a8be111c5) (w 0x18ea330cc230f85 0xaec15e8a790bd6 0x72403e843e8bd7 0x2d860688c529457)))) (q (q (q (w 0xe6e1cd83a10b05 0xe8648583b306e9 0x2f8641e85171075 0x238a5bdcb7b1049) (w 0x72c47a4c2388e2 0x15c1a6898698a7 0xd7c204840115ea 0x145c51a83cb0736)) (q (w 0x247c1c38bb50fd2 0x23e437587590e26 0x2f5e5eb82348737 0x27ea655c3dd11c5) (w 0x32e644a889312da 0x21ba665c3030f75 0x149c43f88a51802 0x1fdc3da486f8a5a))) (q (q (w 0x1114470487f96d2 0x22fc68288b6888b 0x30241584c019162 0x20d44be88948563) (w 0x333e126895c9813 0x8c2402c2411009 0x335e0cd81d704a6 0x110425285b11641)) (q (w 0x27360bb89cc99c7 0x23fe12088ff11c5 0x13ca672c0e51621 0x1462302c4350c0a) (w 0x44c37742898512 0x28cc1024519822a 0x9343bd4ce7879a 0x2ddc60389a699d3))))) (q (q (q (q (w 0xdbe1b787f099d7 0x16442a28a2d1685 0x164666888908a8b 0x1f72516c48d1039) (w 0xf345534cd1828e 0x20d459c8768954f 0x1f9a59cc14b0292 0x33b60ae816115ea)) (q (w 0x1744647c735191d 0x97c2c2893f0ba6 0x192c3ac87130b2e 0x33c617b8c3d0c66) (w 0x16da647c5d3191d 0x24fc67885d11916 0x1c4c4bd825f0b0a 0x10cc319864b0eb2))) (q (q (w 0x2c841cf82f7187a 0xd9c537425f8b2e 0x16dc15e839f04be 0x10cc3ac897b0406) (w 0x165c59082f7187a 0x1b342c083c284bf 0xf24012845286cf 0x12a4055840b0c7a)) (q (w 0xda41b385db13f6 0x219c3f986bd06c6 0x23e436f86cd1152 0x238439487590e26) (w 0x2c8417b8c3d0866 0x1b5c42181cf0b2e 0xd4428b8a0e804b 0x1c4c2d98025064a)))) (q (q (q (w 0x323c2e98b210eb2 0x91c0b688430b2e 0x96454824b0fe6 0x26cc01283d1092d) (w 0x33c42e98c8f04ce 0x22a443387f304be 0x30f421986330c96 0x22e42cb8b2105ee)) (q (w 0x76a012c2bb1086 0x22fc5a8830b0692 0x39c09a8a290176 0x66c04488b30dde) (w 0x8c41198183033a 0x70411c88b90d56 0x52c44c4135933a 0x18f401683c907ba))) (q (q (w 0x1fcc1d182bb02da 0x28c41588a910ce 0x285c0c182ad0366 0x1a4c41582390462) (w 0x97e3ac891f0c66 0x1c04192c2390bf9 0x267442182d50f02 0x17f409a825e86cf)) (q (w 0x26740e781c106ce 0xb5416b88b9038e 0x2aac46541359086 0xb56160882884bf) (w 0x153c5f7880f121a 0x148c10184970482 0x29da16bc8bf0af2 0x15f462a436782a6))))))))) (q (q (q (q (q (q (q (q (w 0x22c431681830152 0x343c2f98c651082 0x203c386873518c6 0x1dfc122823f0c82) (w 0xb1415f8829029a 0x135c18182c9059a 0x22943f781470f82 0x18cc325823910ca)) (q (w 0x238449d87590e0e 0x28fc2e343d18f46 0xb342ca85e7117e 0xf4449d86310c5e) (w 0xc0c3d1823911c2 0x93445d81470f82 0x17ca205c14d0efe 0x19042d08735064e))) (q (q (w 0xb3416286310c5e 0x22943f788e11276 0xc9c30e8c14864f 0xc9e45b87c10606) (w 0x9bc33b800503a5 0xafc0f986650152 0x18cc2fe864b058a 0x85c45287ef1082)) (q (w 0x2df2002c7a30606 0x2f7415c41d3833e 0x12a60a587a284df 0x229426bc30f0151) (w 0x8f417b84ea8b03 0x22940e584410476 0x203c319864b116e 0x18f6310884089d7)))) (q (q (q (w 0x13ae30e87a309d6 0xa0a332c2bf0f45 0x694059829b0d92 0x2ce56e8a390c22) (w 0x7d442089ef043d 0x1af210fc80f05e6 0x10d447184bd07aa 0x23e448c84bf14ba)) (q (w 0x8ec10f85fc8d57 0x87e3ac892d101e 0x229435587ef1599 0x22fc444821f10c6) (w 0x13ac3328829156e 0x13ae3d182c90f46 0x19bc43c89bd0321 0x18ec022822301e2))) (q (q (w 0x194c366892d1596 0x23e43ac8633043e 0xb341628829117e 0x1fbc55582bf0592) (w 0x1dfc407823f114a 0x51c19340458f46 0x20a41648579043e 0x303c2758897057e)) (q (w 0x1e8c16688bf008a 0x1162758897029a 0x72c26b814d04bd 0x18cc32588a51082) (w 0xafc414821f0592 0x11445b82cd117e 0x1e8c2758897101e 0x88c0a68aaa808b))))) (q (q (q (q (w 0x225c40786330d0e 0x114364818309d6 0xb3445f82bf1052 0x5343bf40458f46) (w 0x225c4078045047e 0x6460a5804589d6 0x2bea022c1490089 0x305c3bf421f85ee)) (q (w 0x222212fc80f008a 0x114310877f155e 0xc0c10f8841116e 0x225c43187ef05ee) (w 0x7f2022c25f0322 0x23e450187d30cbe 0x181c544419189aa 0x225a10fc1b706d2))) (q (q (w 0x2bbc3bf425f828e 0x1141548cab1176 0x3bc01e8879174e 0x2ba427f80450116) (w 0x1dfc2618b2c864f 0x188421a8cab1112 0x3a443c8ba709d7 0x13fc57483270d82)) (q (w 0x2cdc11c8202864f 0xc9c45d83db008a 0x188452c84a48407 0x22dc101808319c2) (w 0x187c022832703c2 0xc9e1138b3a8407 0x1f02332cb370089 0x199411c81470fee)))) (q (q (q (w 0x20a2101c203112e 0x39c332c7a3057e 0x80e10186c115d2 0x11457480430cc9) (w 0x80c018803f0016 0xb0468788288063 0x210402284410472 0x53426d877e8087)) (q (w 0x165c4e584d5112e 0x52c20583108407 0x33842ca8cac8817 0x13543e98631079a) (w 0x80c45d840b112e 0xd3c357871b0e8a 0x80e02288b70c66 0x120438b816b0c6d))) (q (q (w 0x18c41ea83cf085e 0x1d1428389e70c5e 0x218c1a784d50de2 0x5ae3d187c1112e) (w 0x1f4a205c3db0fa5 0x102c0b5814919c2 0x5ae3e082fd112e 0x11412282490009)) (q (w 0x52c0a6877f0bfa 0x210417e82030af2 0x80c2bc816b0f82 0x1642087c105fa) (w 0x47608e81210d81 0xf22090c17511cd 0x5ae15483db089a 0x30f2332c0e11621)))))) (q (q (q (q (q (w 0x1b062e989ed052a 0x1294471836918e2 0x190c24b81b510c6 0x229445b834f0e36) (w 0x120469e46d78fde 0x187436b4717917e 0x222236bc3a71112 0x1ca625284c10c3a)) (q (w 0x21e2407c5651909 0x150419f80b50692 0x8240ec85c50a9e 0x8cc11a818308d2) (w 0x135a473c04500ea 0x18dc22082fb0366 0x69c2a082a306c2 0x2a7c624854f050e))) (q (q (w 0x203c45888e71676 0x8cc11a81c10306 0x1914452886300ea 0x2384494834f0e8a) (w 0x18844208601116e 0x10b426887291762 0x22ec02286e911c6 0x129426088890dae)) (q (w 0x6cc0ff84d68c6f 0xbdc22085e70c5a 0x2ea40d382a30c22 0x11445281ed0016) (w 0x2384494834f0e8a 0x2e9a473c1c11082 0xcfc05a88790286 0x191427f81830a82)))) (q (q (q (w 0x119205ac4690dd2 0xcfc1a48879027e 0x8d41e488b108d2 0x7642e2854f016a) (w 0x1d6448f88e70412 0x1ca45d8862108d2 0x11447187d30f82 0x130444486d71176)) (q (w 0x2d64588637094a 0xbec316857d0b01 0x6cc308853f0bce 0xa8c17b8441043e) (w 0x2d41188a3b0306 0x191445288631162 0x2384494834f0e8a 0x188442088b708d2))) (q (q (w 0x10b426887291762 0x22ec02286e911c6 0x129426088890dae 0x2cec2238212816b) (w 0x292419e811d1962 0xe845c085651216 0x21944538adf016a 0x22ec47184bb08d2)) (q (w 0x1ca429180450dae 0x130444487d30f82 0x1f4c3e08717094a 0x10403040b591c6) (w 0x4762328b11056e 0x1304571863d1111 0x1a9425280b50472 0x95c67040b5869e))))) (q (q (q (q (w 0x2c8a109c0b5008a 0x22ec1f086b30b2e 0x21043a288a510c6 0xd941a786a515c6) (w 0x1d52223c0b50a02 0x18442e385e70b2a 0x140423483cd0426 0x84e3008447016a)) (q (w 0xb0443c811d1051 0x11a410988bf08e2 0x2b8c4208031008a 0x2104275834f0d4a) (w 0x4761a786a515c6 0x22da109c0870089 0x8cc0e08af30b0e 0x1d6438983b70426))) (q (q (w 0x8e402285c70b2a 0x2d467083cd023a 0x15040c18c72888f 0x22c42a78ce1088e) (w 0x1ba432283750b92 0x47411c80b5079a 0x11e421a4447808a 0xf8c0b68c6b0d72)) (q (w 0xb1c165824507ce 0x66c0ce806087c7 0x8e4109823505aa 0x22fc1f1877f008a) (w 0x229405a811d088e 0x2d466d87ef10c6 0x4760a38004816b 0x1e8a109c0b5112e)))) (q (q (q (w 0xb04166882919ca 0x123456e42d5808a 0x2d444b82d5117e 0x30145af42d590f2) (w 0x111e2468b8c87c7 0x472275c33f07c5 0x47605a88970c3e 0x143e05a850f112d)) (q (w 0x14340028abd14fd 0x2194453861f0c3a 0x143c43c80b5112e 0x272c3a689c08a1b) (w 0x143445b88e11276 0x225c43288a70976 0xb5445d8879016a 0x118466188b68a1b))) (q (q (w 0x21e400280310c3e 0x12287cc151112 0x190a287c50f0c42 0x225c51983cd06ce) (w 0x54c607457d816a 0x1d644bd857d05ae 0x22ec43c80b5112e 0x1436287850d05aa)) (q (w 0x21041b3c3670881 0x225c28688b70c3e 0x143c16a88bb016a 0x22dc5d182d68a1b) (w 0x143424682d51176 0x187c05a889710f2 0x143424688bf0086 0x10e05a889710f2))))))) (q (q (q (q (q (q (w 0x97a16ac3670009 0xafc254425f816a 0x20a216bc0b5112e 0x112402282d71872) (w 0x10e08e85230086 0x219445384e51381 0x29f208ec0b5112e 0x4741b3c6311932)) (q (w 0xb5442044a98976 0x22ec05a88970c3e 0x229c24d8ab685ab 0x143605a889710ca) (w 0x274c24d8ab7117d 0x2d444b8865114e 0x4cc05082da8937 0x229442089610212))) (q (q (w 0x1f0416b86330c96 0x1dfc0aa87a28143 0x22fc600824d059a 0xd3c38d80b5112e) (w 0x30f2287c0431176 0xc3c39a89cb1902 0x1d1445287ef0d82 0xc465d457d869e)) (q (w 0x11042db88410a9e 0x1c6c16282c90afa 0x165c16b8829069e 0x143c24e87a30c02) (w 0x225c45d82d5116e 0x62c2e342d5816a 0x143e30f85a31082 0x171c2ca83d10c61)))) (q (q (q (w 0x12742d68239061e 0x143c45b834f0e8a 0xb5443288a713a6 0x3121e8c0b5112e) (w 0x4c08f807304e2 0xc45a587c1056a 0x17f442082ef0606 0x125424e83d10882)) (q (w 0x11443288a713a6 0x2d444b82d71052 0xc0c310837a80e7 0x5442ca87c1000a) (w 0xb3419887a30fae 0xb5402187450a1a 0x1cc45f80b5112e 0xcc408e4005869e))) (q (q (w 0x8e445f85fd0a1a 0x1ce43280050dfa 0x1cc24c811d0bf9 0x1443286fd0472) (w 0x282039c0b5112e 0x47444489cb1646 0xcc427384dd0e8a 0x1cc45d849b069e)) (q (w 0x2d444b80050976 0x1605a88970a22 0x11943108a2f1755 0x254410140739a42) (w 0x1cc43c89bd00ea 0x97c3e083031932 0x11400280431162 0x23e4366834f0d4a))))) (q (q (q (q (w 0xc41e682d71052 0x1a941b340a18426 0x144c25d834f0e8a 0x2d444b80050142) (w 0xb3456f88be823b 0xc0c3e081510f46 0x28428984a9023a 0x141a786a50e8a)) (q (w 0x1ab2050c0b5112e 0x187c45b8c010b2e 0x1c6c00284411082 0x10c05088bb069e) (w 0x1144328b4a800b 0x25bc01882d71052 0x9343bf8239008a 0xc605088bb000a))) (q (q (w 0xc4420870109ad 0x934123824b0efe 0x11445280050472 0x28445d86330c96) (w 0x9d41be400585ae 0x1e52018cc2b1a1e 0x17a446f40438c3a 0x11a430b87a5000a)) (q (w 0x2502022c48d0f3a 0x1e844f183b10b46 0x1e444e8848d008a 0x1822022c4870f36) (w 0x185c00285e90416 0x153c24687a508d2 0x1e6c3c889d10e6e 0x10043588ac08143)))) (q (q (q (w 0x17a4100855d0c76 0x307c26281ae816b 0x1e3c3c28291016a 0x6dc374872b0f32) (w 0x1ae414440b58ab6 0x18b4262859f0aba 0x1e3c3c280b50c5e 0xd3c3a285e90f32)) (q (w 0x156c0db86e90e56 0xd3c39c86090086 0xe6423480050bd2 0x15e43cd879113a2) (w 0x12343d280450a6e 0x10e30b80a10f42 0x1ec022c14d0ebd 0x8448683a28143))) (q (q (w 0x151c19f87210142 0xd3c39c86090a9e 0x148c3ca85e9070e 0x11a430d8621000a) (w 0x10c3cf848d0f4a 0x1e842ca83908143 0x182461e862d0a9e 0x1205ac7910f36)) (q (w 0x2d42f4811d8c32 0x12343d2848708d2 0x1e7c1a787450e72 0x2843c682f70086) (w 0xf7c27588e8816b 0x54c3af411f8b5a 0x72c207898f0f06 0x6be17b80430f3e)))))) (q (q (q (q (q (w 0x1bb42e386af1931 0x242408484af0b2a 0x1e0a101c2f70996 0x1e34101820b828e) (w 0x2d43ca83870142 0x121c4f180430f3e 0x1d1a101c79b0f22 0x1c4c324421385fa)) (q (w 0x54c3af8759023e 0x1e842cb89090f06 0x2d43ca83870406 0x122c3cd80a10f1a) (w 0x286021879f091a 0x1c6c14a85f10b69 0x125c1a788df07ae 0x1e643c787850b2e))) (q (q (w 0x1e444e8839908d2 0x1544021879f0f36 0x2843ce848d0f4a 0x10a431740b58f42) (w 0x175c13187f505ee 0x1d14395860905f6 0xd3c374895b0e72 0x1e1400285170bd2)) (q (w 0x1e943ce83990f1e 0x15d409085c8823f 0x6bc11c80210bf6 0x1abc30c879515c6) (w 0x278c3c6811f0c66 0x1e7c05080b5090e 0x1e6c3c889d10086 0x327a08fc469091a)))) (q (q (q (w 0x1d642ca8517070e 0x18843eb80050f2a 0x122c3cf879d0c36 0x121c05a89e30142) (w 0x10c08f879b0f22 0x186c0024043891a 0x2d611f875e8143 0xe8c078861b00e5)) (q (w 0x104c1b740738086 0x172a08fc5130d96 0x17f40048239189e 0x2c843a38595000a) (w 0x1e6c25d80d507e2 0x1e3417b87a50086 0x1684316412180e6 0x1d141638517035f))) (q (q (w 0x914124895b0992 0x17a41a787470bfa 0x143af83fb0f2a 0x47c1fa836f0822) (w 0xbdc09085130d96 0x1e143d280730f1a 0x16b402187910f36 0xff41b740738f3a)) (q (w 0x10c3cd8a3307d6 0x2b7c06a411f80e6 0x1cc021879b023e 0x356460800880e7) (w 0x10e406a85671549 0x307a06ac51308be 0x1e9446685c70b2a 0x1e54004800515ba))))) (q (q (q (q (w 0xd4c272867f0f06 0x1e6c28984bb01aa 0x263c8804300e6 0x1e9426583030e8d) (w 0x1cc56e820b000a 0x2b7409e411f8086 0x47c3ca841108c2 0x1cc3c8800913c6)) (q (w 0x1e52039c79b0086 0x185c3cf861907c6 0x1cc209845f067e 0x1e6c00483cd13c6) (w 0x2d2a004c0430f22 0x1e2c078894d0f22 0x153c30a83a280e7 0x11208fc5970b6e))) (q (q (w 0xd3c38d811f049a 0x1e84021861f0f3e 0x1ce03982a30012 0xf7c47c86cd124d) (w 0x1e2c1208c60823f 0x2b1c3ce80090f42 0x1cc3c483c50086 0x2d1c090c1250f0e)) (q (w 0x4f603984b5011e 0x50409e812f0f0d 0x11425a80430242 0x4a409f811e808b) (w 0x24c1a78650823f 0x1b403d824107be 0x1b600487a100d6 0xe041ef807b1815)))) (q (q (q (w 0x1b600487a100da 0x1a141c386210f29 0x243d083df00f6 0x1b40e081e70f3e) (w 0x4a40a6875f023e 0x1cc3c48241008a 0x10e00487a10086 0x51c3af8ccf0f05)) (q (w 0x1e3400487a1029a 0x9343af40438086 0x1b617b8a96808b 0x12039c5170bbd) (w 0x99c49f40938c2e 0x1e5423b888a823f 0x48622984550806 0x188a097c9a30281))) (q (q (w 0x2dec51b413d8b9a 0x12343f841e7904a 0x35a101c3210656 0x82e234848d100e) (w 0x97e0e7838b0b11 0xa2645c864f1115 0x160c3f4862512b5 0xa561c387590e26)) (q (w 0xd3435a87c507c5 0x2f340e886790cee 0xb563748645070e 0x12ec44c83cd1281) (w 0x14c51a8a050512 0x100443d82d500ae 0x166c14a84090806 0x160c45e85950b32)))))))) (q (q (q (q (q (q (w 0x2f34375871300e6 0x222c1c388f90eb2 0x187c45c86210a2e 0x219c459861b000a) (w 0x85c16ac2d11152 0xf2c1af89e885af 0x219c00080530512 0x222c1c385791152)) (q (w 0x1d455d87808003 0xd141f183cb07b2 0x74433c86770d6a 0x177c2cc88bd0002) (w 0x1b3410b88a910ce 0xe1c2c181f911f2 0x222c3ac871315ea 0xc1c1828bf286a7))) (q (q (w 0xd7e177862f1826 0x285c1b3c3cd0511 0x22f42ca837d0b8e 0x1d144558c3d0c5a) (w 0xf2a1b7c579069e 0x19dc03c86b5068a 0x61c00081d10cf2 0x54c3c0836f0c52)) (q (w 0x304c26084c91132 0x1b3410b88a910ce 0x7c4445838711f2 0x629b81bf17e6) (w 0x2b142e3807506cd 0x1d5445e859506fa 0x22ac5f980011542 0x6fc2bc834f0e8a)))) (q (q (q (w 0x35424783a28003 0x1cb41e6833f1132 0x21a445582890796 0x1e415e898881ab) (w 0x22f4041878101aa 0xe1c2bc85970b36 0x13c41582871116 0x13040a3889881ab)) (q (w 0x1bbc06a87551826 0xbb4000827104ee 0x1a0c1a985cf06be 0xb442bc8523037e) (w 0x1d1447c86cd0b9a 0x21ec2008409069e 0xb5c29b888b0806 0x35604381408003))) (q (q (w 0x19b20e8c08b1a59 0xa240c383cd07be 0x70445c86211116 0x1e0430f80750452) (w 0x51c60942d7810e 0xa243f483dd1132 0x14310888b0002 0x22e403a82d70c36)) (q (w 0x21c3c0861f03a2 0x7460fb80048003 0x4c6107813119d5 0x7ca0fbca85078d) (w 0x7ce0d982670576 0x1932144c25317f9 0x173414142d780f6 0x9d613a80048507))))) (q (q (q (q (w 0x121a2c5f70009 0x147400243538bca 0xd9e2e6851e86bf 0x121b7c5cd0a45) (w 0x1774002437b8bc2 0xe462e6842286fb 0x10821d8c5cd0839 0x173414243d18b9a)) (q (w 0x9ee13d8004850b 0x2a921ebc5f50009 0x29d400243f18b9a 0x1006514800487eb) (w 0x1a82204c5cd163d 0x17344d0440f8b9a 0x10762e68a508827 0x2372210c5cd179d))) (q (q (w 0x17341f944238b9a 0x10e62e68bd087e7 0xfb222fc5cd13c1 0x17345d543ed8b9a) (w 0x122e2e68b86890f 0x116213ec5cd04f9 0x17345c544598b9a 0x126e2e68b668933)) (q (w 0x3032254c5cd1601 0x32d400244b58b9a 0x13262e68c34898b 0x12038c5cd00e1) (w 0x17343e843938726 0x13962e68aa289af 0x111220fc41f0009 0x173443744458b9a)))) (q (q (q (w 0x2ce2e680b289cf 0x1512286c7230009 0x2f64002450f8b9a 0xc601880048a23) (w 0x1228ecca90009 0x29400241318262 0x15840fc88f4800b 0xda435c870b02da)) (q (w 0x24b465385bb074a 0x22a443387f312f6 0x23ec41f40a58482 0x147e4678c88874b) (w 0xc2c2a08a931125 0x29341a48707112a 0x2f7c5a881db0eb2 0x248c44881830456))) (q (q (w 0x2ecc20082b707da 0x1d43b9888f1622 0x22c04487dd01ce 0x39c54d81408a47) (w 0x151404385228a8b 0x151634886e88a47 0x1045b6455b855a 0xbae077800d05d6)) (q (w 0xe422aec3870dfd 0x153c2594561951a 0xbae04582ea8acf 0x2dda2becd1b1131) (w 0xcee1c8833b087a 0xe222c0cc451971 0x234c07f83898996 0x4a430f86f71292)))))) (q (q (q (q (q (w 0x1b522ccc12505d6 0xe1c1c48a0519a2 0x2d8c3968cd08b6b 0x26ba2e2c2eb00ea) (w 0x1d6c3ee801d08d2 0x17145898147028a 0xaf457345c585d6 0x166c2f785cf179a)) (q (w 0x41c31887e90c5e 0x171436a83030996 0x1a8c16882170b6a 0x1b341a787450de2) (w 0xbac1c388f90dd6 0x203405082eb166a 0xa7406345b585d6 0x2f407d8443026e))) (q (q (w 0x111c0ab40c788c2 0x2f94307893d0c22 0x50404382c11172 0xb840638415081e) (w 0xdbc0df859901d2 0x31e17180a10c3e 0x31c18283071639 0x28430f836f037e)) (q (w 0x2ec445a40c785c6 0x8e467488b91476 0xb8c06385fd0582 0x50404382a305de) (w 0x187c2cc85b501d2 0x11a45938892818f 0x2ec43088a31116a 0x4de160800081f7)))) (q (q (q (w 0x3ee0bb84b501f5 0x33a44df85390875 0x182c1f841bf8ef6 0x6fc45a8b3b11ca) (w 0x1c6c45685e712b6 0xa8447c86cd069e 0x8a409b80fb14ca 0x2ec37882ed03ae)) (q (w 0xd3c1fd8415015e 0x21c03a82eb025e 0x1664074889f0282 0x22d44d38136815f) (w 0x1dec5c1854f1912 0x187c050836f010e 0x183c45c40fb8e36 0x11845e282c10846))) (q (q (w 0xbb413b80bb08ce 0xa8c1a780fb045a 0x166407481410036 0x1884050861f015e) (w 0x221a057c5b5018e 0x2ee1028497176a 0x12ec44384fb0f69 0x249c1e58ce7070e)) (q (w 0x119419f814100ea 0x1d405d8147091a 0xd3c3a286210282 0xa5205dc8f90d9a) (w 0x31e2bc887d12da 0x10d447183dd0b1d 0xfc4234848d018e 0x4bc47283fb082a))))) (q (q (q (q (w 0x188407480bb0aca 0xbac09b854f0142 0x16640748141010e 0x323450387968177) (w 0x18544878469091a 0x2ec16082bf0002 0x166407481410c42 0x1f22057c5b5015e)) (q (w 0x254c51640bb8e76 0x132c3d540c78d02 0x207207dc81b028e 0x1d406380fb0982) (w 0x5041c380870ece 0x193a063c81b0b32 0x206c10b80751562 0x4de1df881c81f7))) (q (q (w 0x16640a080c701f6 0x3a430f88250c42 0xbac05780bb1a42 0x31e2348a02815f) (w 0x3ee0578325166d 0x5344e68be50745 0xbac49a894d01c6 0x2842548089166e)) (q (w 0xbb40098cf50502 0x2bc0f080fb05de 0x18e43b341bf8b32 0xc0c26087ab028a) (w 0x1f1c412881b103a 0x187c31082d1102a 0x2bc2cc8cf501f6 0xbb412e855b037e)))) (q (q (q (w 0x8dc0c180fb05de 0x784044894d0192 0xb7207dc599015e 0x42426582fd12e6) (w 0x2240f28934837f 0xf3428342eb8016 0xfc608a894a860b 0x2b72211c14b0085)) (q (w 0x1be2221c94315fe 0x235c28282391822 0x253c4a58162888f 0x5143d5453996ca) (w 0x3ec40984b312ba 0xf6c5fd459999ea 0xafc02187a10f2e 0x38c1a7871b0b32))) (w 0x2ccc54f1296 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116995523670302840),(2,136903694655602),(4,1085491219684065304),(7,8412526041763293757582),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,1425454),(17,3033037474736217297269997036726999103628779534),(18,9150639005135377670199),(24,8892371100398534385778),(25,109962371203209),(26,515043206896254627164032450700),(27,1080966727188471920),(33,123709487775768),(34,684626315781218328),(35,114860719424482289627127837),(36,123159598211216),(37,8892123369431062618246),(42,100957481266341228285886534),(48,1035928528602734689),(50,9150620989089882620001),(54,1711504762094714939),(55,1121499123834839191),(56,1121516168143847539),(57,13355960685452451438683),(65,1085463728873414795),(73,1925234),(80,1532018),(82,4739245934736455067874795538843840301515530280),(83,846853145309220565352855535686),(84,6368958896100940945218756199923752),(86,916177787583101432530488442964),(87,118210050777226),(89,41377109964375070710313614997764227187),(90,684626311486234648),(93,968354193495605302),(95,7969808675497787416712),(98,4462655056206179551408873255616652),(99,14563418141),(106,96217603424401),(107,14362787926),(109,1013429227600052344),(117,126458267099283),(121,70730425570687812417355823),(125,14429937839),(126,13355960682153648021546),(134,29059588155),(135,436899746356256785),(141,986406528176316550),(142,1794162),(143,63225878470698),(144,846825948315481241548315213846),(145,4464630029828141572125),(151,1035946125889323158),(152,616566985868173859837609050226),(153,50031738830877),(154,9150639005135377096731),(155,136351656443958),(158,128657491705971),(172,80273610948643),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,12322934001328025952270),(182,14905419600110310195234),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(192,107214464712872),(194,2089335797133173826439968242941962),(195,59380809293866),(197,1450043),(199,10846928735012546469894),(200,247617326743442170384931332122),(203,8412557571358731853959),(209,819750800968704134),(210,1035923583082487942),(211,1035927981128999046),(212,1035927981531652230),(213,347),(214,199027308986435),(215,63140682836628135695020326266748600354),(220,72846414748439485005226118),(221,9187564043773922377900),(223,114860719424477891580616733),(230,2170465435547780508135207559380998),(232,1035946121862733938),(233,127005338452103),(234,10994736881380184383498),(237,14362820694),(238,111230030895666729744859183),(243,896339319089546933522122850346),(244,1053944579064430763),(245,1053937981860438154),(246,1053944578930204810),(247,1053944579064422538),(249,6368961373795883989433495669055534),(251,55497297290311987246705499096362401806),(253,1117024664419754081),(254,386577386038335467288934415979709762609178),(257,1121522766153703619),(258,131956428898385),(259,103915594293390),(261,846826250805483333048840445974),(263,1121528813870252205),(264,1085481872090595501),(265,544998783004925981),(266,72845344643625127272333452),(270,3288653839),(271,33853797215873992539865154),(279,371),(289,62129386676241),(295,2271877479334687806636249575604240),(296,842269349196734606),(303,1630361895557357579),(304,1666395090622799925),(310,11289668611578937106450),(311,7158160957199126675594),(313,118209782390931),(314,100617462112370),(317,102816619585650),(318,1121528813869965427),(319,837769598330101906),(320,56826413423925238221193362),(321,837768498751094899),(322,837769598262722675),(324,1085496714558021798),(326,981870490338205784),(329,819741454247182390),(330,517972787597107282),(340,7584096344),(344,68915671624570731414995094),(362,1117019163975417902),(363,8486322008206566809615),(367,517946396431958042),(373,1058472368484507787),(381,1711431637256331309),(386,193528073035868),(388,12685099164),(389,517972787932479526),(402,1450044),(403,72846414752939236207714471),(404,183624683593798),(409,72543814282076662012780625),(413,4422087761118723920385826115174515),(418,136905640812658),(419,15791237168294584082458),(423,413),(424,1630361895557636173),(425,1099002567986659442),(426,118209782341767),(428,75264155680200296123195561),(429,8486475169636829028506),(431,129208120270962),(435,136355885252723),(437,824256600223375531),(438,15906463915),(439,15705333875),(440,8412710711340798935190),(441,131957033328807),(442,1121528813870252208),(443,16711819465),(444,8855446079355061403737),(445,15235178610),(446,16443531378),(447,8597218666330316988586),(449,247615514018863101733507317766),(452,58829979230234),(454,13318999609771288756258),(455,508965587939205137),(456,981901281160478835),(457,9187564043226246914162),(458,13691871370),(459,128656552321162),(461,2332742054721878788405403396096014),(464,1121528813870227632),(465,16644489368),(466,1080966175620202557),(467,6510305360),(469,7017998479299053705291418459914246),(472,981902380739747955),(474,102265117949968),(476,13355929156955450859567),(479,16644841654),(481,183623811153990),(482,968376736504045703),(483,183623811153934),(484,183623811121166),(485,183623408467982),(488,963886882650996851),(489,55497439296893703018447289698463531025),(491,136905641074802),(496,1855545175393804336),(497,58829979648070),(498,8264929560728911937686),(502,837770147750289523),(503,193521630584923),(504,96217804750987),(505,9187559539073776672883),(506,9187564043226247241842),(507,1008927826593251472),(508,131951596798007),(510,9187564041576375804108),(512,12282126450),(514,9187564044322335940742),(515,2332724718724998253256490438705158),(516,569508639874179046496250413171),(517,7584096285),(518,3394610777814538207261),(519,134704403030131),(521,569508639874179046496250486899),(523,1657391190909968401),(525,1062963870932803631),(526,9187559539073843781747),(527,9187496482082192269426),(528,9039742366263752638579),(529,15101255704),(531,282280555386464868729455443995),(536,648596970684858415),(538,6510313560),(540,69520097640894297032425587),(541,1504264402646474766),(542,959382731724595378),(543,463901001343385614),(544,483376),(545,8892371098201658671200),(546,70730646931578211273465906),(547,433321934195562145398305284122),(549,136904768684149),(551,1540279456911474758),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(555,136904701575369),(556,9187491977384731058291),(558,8634085085595334041626),(559,74961665939322519102947388),(561,136905372663977),(577,2434136767347830231678982132613144),(579,69521278376613707965841523),(580,9187505488733838868674),(581,1040433780786274419),(587,62129588469840),(588,69521278381151396816289907),(589,296761785104262134830914751935056557793395),(593,74961702841849758124474568),(594,6510313552),(595,74962293200719306162569384),(596,1103481976277581939),(597,1558296054712647754),(598,1558330689396105298),(599,1558296054712582170),(600,1558295504352788506),(601,13577884602226021564470),(602,134704335847539),(607,193520556793933),(610,1121528813870030962),(611,9187564043217656315963),(612,136904768389235),(619,981904029939548275),(621,202317723697169),(624,123155503644727),(625,1085496168560664777),(626,70730646958599258543751206),(627,1666451723256750181),(628,1080992568462647392),(629,109408588357712),(630,1360113478899417105),(631,5387097863744825712655),(633,63778184716348),(634,12987624806370683658327),(635,193522167455817),(636,129665780637790831972638742),(637,1711429987989159965),(638,1080983763846643793),(641,1711434386572542012),(642,193520556802136),(643,193520556802128),(644,193520556769360),(645,63779392602162),(646,986407080079573106),(647,8523359632990861049971),(648,100616455217266),(652,1116979029653635192),(653,194621209395299),(654,8671010163816297185394),(655,111230326025557511192182801),(656,111829881547431942942285874),(657,1008906933590188128),(668,7932888173449453944978),(674,311),(677,972895731307700371),(684,13208413748962376736809),(685,30239925518358),(686,1053928080953532491),(687,208914994790459),(688,72543851193611646823170163),(689,13282196226605859799080),(691,13577884630266118537270),(693,9187564043226314383574),(695,61146921975065661993152146755058761762),(696,1121528812326477993),(697,596756014607177867081553363110),(698,74962293200719305290121384),(699,74962256293718160435437736),(701,84672462856331),(702,9150593986731289845789),(704,7342826558471408634656740676034656),(711,981863890114289680),(712,8486511163792654278743),(716,72544146327986236621414448),(720,277331515939561726010775109666),(723,136904701403248),(724,131957302050988),(725,130307833176236),(736,981884780835176502),(745,15089945614031377539106),(753,117277610963816738579562513),(757,960732748074450555184060088354),(758,68915745429563624255717533),(761,13724918087124272185396),(766,491568),(767,136355885252788),(770,544988887400538172),(777,8633913992795529773222),(787,856725237389530740534217719834),(789,63140682836628136580608174587552268354),(793,432),(794,14351864145614343323654),(797,14315123789751604543522),(799,15089733908562725388294),(800,15089887040847405711394),(801,1657386792460615728),(802,3449191),(803,508965587134144529),(805,3547451),(809,3514641),(810,1414162721406165018),(811,3186971),(812,72543814300109755373715472),(813,3318043),(814,50583642456090),(815,3514653),(816,136347495137296),(817,14499591230488700059682),(818,127005875363993),(819,14794739135668052885538),(820,1117012562409168989),(821,842273746773524627),(823,3186983),(824,3285287),(825,8080642278821190549639),(826,2150183023526277184971203076702218),(829,3350827),(830,12483526717),(831,8412728729038447247554),(833,1040455773166362759),(835,3547439),(836,544997684231667760),(837,118209782169742),(839,579424854020289055635369484460),(840,3449143),(841,3547447),(842,74957828277907669257617432),(843,3350841),(844,3383611),(845,32989308665882),(846,1878064273109434418),(847,1414189110826254383),(849,80273610948709),(851,7158178969948368552070),(852,3088705),(853,15052993577442152562713),(855,3547457),(856,3187043),(859,1121528813870080169),(860,14942313105852063088706),(861,1035908187906162790),(862,15052993570294320398402),(863,1040455773099180175),(864,123616834501696630471065634),(865,1080944184179867760),(866,6774587281134563412350251209130054),(868,136901748514982),(870,3514703),(871,237499880882190),(872,3187027),(873,8855473083357954695207),(874,702641815480746012),(876,1585333595798208599),(877,3449175),(878,130304208887976),(879,3514711),(881,75264524556531677361733805),(882,3383643),(883,3416411),(884,420),(885,3514715),(887,1116972981198831736),(889,123314123386405015691821122),(890,13577312604388663763017),(891,1053922586415644778),(893,15705358563),(895,1053928081825964123),(897,12987624852548561412188),(898,188030850195478),(899,3481959),(903,2974017),(904,8265109701964690702432),(905,3481963),(906,3579078226248215167005),(908,122408203798455938494070850),(910,1035948325248360595),(911,16644595767),(912,50032745693198),(914,202317723688977),(915,8855491099951259574315),(917,3449203),(918,1504255606821888014),(921,873796744135131270),(925,968374534997622918),(926,3449209),(927,1121528813467541680),(928,13208692997978200006726),(929,1657386792460812385),(931,66528171753532),(932,32989308600346),(936,1085496168627699915),(937,517970588104065111),(938,7785513052),(939,532372856547274895651708911754),(940,424),(942,62129588420650),(945,96768768565387),(946,12282175539),(951,132502896615563),(963,684627416971264024),(969,481941791085092944),(979,63779258597480),(980,13087727702),(996,819735405792378934),(998,837749804301860922),(1001,6510215197),(1002,963869287847886934),(1004,981864992377716826),(1006,1008886590141939808),(1008,1414180314733232157),(1010,15200662114420499546160),(1012,58830046847058),(1014,1441283833832013884),(1016,1035946675981140168),(1018,2454431560583041301546289728946210),(1019,393245),(1020,128653061988458),(1022,75264524655623515695136942),(1023,1044962122311344342),(1024,1049465171511795922),(1025,262473513392659557448776220682),(1026,4169432588351825379375),(1027,12618090910408166268950),(1028,8486466123397393989648),(1029,2028471242300489109506482273075206),(1031,9187564044875917033643),(1032,13577857559735456055400),(1036,12765583798203610259485),(1048,9150593984536695742522),(1066,12618090910408166268998),(1080,1121528813870096557),(1087,856720399398554260308465418266),(1101,1035926881885814886),(1121,1121528813870399686),(1122,1504264404458881094),(1123,196819561537603),(1124,196819561537571),(1125,26391433527310),(1128,16644841527),(1129,102814740168732),(1130,130307833036972),(1132,3383599),(1133,1080966725309087856),(1135,544999334170386520),(1136,416),(1137,6510280784),(1141,13651108582383788974135),(1142,1035937327380496551),(1143,487304290122605574901487157182466651111458),(1144,1657386792527921199),(1145,1058448728514674830),(1146,11142297321521979711530),(1147,8855419025868775497821),(1148,428),(1149,1080949679992578107),(1150,11142315338119512449038),(1151,544997683829014575),(1152,1012735900393173226457181380626),(1153,1053944579265749130),(1154,132506722082992),(1155,8633913992245169840270),(1157,1121528814205984944),(1158,1044962122311065775),(1159,136904768675993),(1160,136904768757913),(1161,3121505),(1162,963850593868234838),(1163,6715272446999947296814),(1164,3514721),(1165,1504258905759424519),(1166,436899197003194416),(1167,3481935),(1168,100615448510488),(1169,14161469587),(1170,2028448957264014187371642338213922),(1171,12323397936965328486480),(1172,3416379),(1173,508965588274995229),(1174,3481903),(1175,270242369075724302),(1176,106664910176394),(1177,463901001410535438),(1178,8486322025257252274310),(1179,9150593984536427307062),(1180,53332153016342),(1181,3416445),(1183,3959832618),(1185,136354475720800),(1186,14315123807345938333762),(1187,7158160941804285935750),(1188,102814740168794),(1189,96217603424395),(1190,102816082477195),(1194,9187559539076192723097),(1195,1040432130981970062),(1196,12987489696179685089360),(1197,63779392733266),(1198,3959816221),(1199,1035930179346415677),(1201,136904768463029),(1202,128653330300989),(1203,15503745190),(1204,13208413754460270542886),(1205,7584178193),(1206,8634112177563386011744),(1208,1121523864994111639),(1210,96217603448967),(1211,481918149437308975),(1212,1035907085978312785),(1213,3481969),(1214,7583785007),(1215,123159933321309),(1216,8264843959346414444571),(1217,11585037195888474431514),(1218,175925820252177),(1219,2028448957264014187361744988487686),(1220,29922832695026112912244742),(1221,963870386017198219),(1222,11142315338119445266446),(1224,53332421509149),(1225,100615380688935),(1226,1666398390298755122),(1227,14564253847),(1228,26391433527334),(1229,16644243511),(1231,2028456387322249135360833805762570),(1234,8486511180284925698087),(1235,1121528813870399654),(1236,10335928343),(1237,13208332681418425950255),(1238,8892393616199057277072),(1239,193520556769297),(1240,7583793169),(1241,11585073225236054728730),(1242,12987624804171660402780),(1243,3416427),(1244,100953940049995807582715918),(1245,100065759854608),(1246,1504258906229702670),(1249,136351925583930),(1250,13208918158718316372038),(1251,131953073455164),(1252,131951059410991),(1253,1711429987989159996),(1255,827016490278295077665666449422),(1257,9187505493132019597506),(1258,7583793199),(1259,16711876713),(1260,129204361674891),(1261,48384350666774),(1262,12322888965331752198158),(1263,517946946456313882),(1265,8892357587952331268290),(1266,103371644061172647422779414),(1269,981863890114265169),(1272,56630755123222),(1273,1657386792259428400),(1274,53332421525578),(1275,1121520016703504534),(1276,1080943082922696719),(1277,1630365194696540234),(1278,2028466291749516060052333485178886),(1279,132505110650929),(1280,12987624840456081375329),(1281,6510280733),(1283,6510305368),(1284,193521630584924),(1285,1657386792527921249),(1286,1085494518957400233),(1288,4464630033127347781692),(1289,1558330689328922698),(1290,96768432914478),(1291,96768431890447),(1292,7785513020),(1293,1558304301049856026),(1294,12765583798204147130397),(1295,7158129430352400441490),(1296,9150404798711757217846),(1297,9187577558973267255464),(1298,118761685926023),(1299,1711427238203187229),(1301,463903200903553035),(1306,1558304301117038618),(1308,1035928531555958952),(1309,8486322025807343861928),(1310,130307229155533),(1312,108203325485551235583762519),(1313,118761684885575),(1314,136904701575337),(1315,1044962122311319752),(1316,1121530463808970968),(1317,963856092365594704),(1318,508963388580306958),(1319,106391228167839785646039128),(1321,931039112868096016611281748041),(1322,117279825469321911720181794),(1323,614085967264501865862003212471),(1325,7302553858654636807934968194465862),(1326,123314123386405014953541657),(1327,32342123342433154566053902),(1328,12322934004627232448586),(1329,1121528814205984976),(1330,1026919682631098536),(1331,6420160574466575908998),(1332,11806956645352945360956),(1333,1121515066753458342),(1334,981886983818403975),(1336,8855486620552029077654),(1337,12282150963),(1340,14315123789751940145186),(1341,4243233078744013266991),(1344,2028466291749552949036331521163270),(1345,9187564043223428407462),(1347,1666466560019808338),(1349,15571148995),(1351,14905419600110645796898),(1352,1008885487811043375),(1354,16711876725),(1356,50180425894264476946820393908281098274),(1357,12282192019),(1358,118761685926041),(1363,132498466873425),(1364,1116992775227015336),(1366,972895730301067417),(1369,36271648864101102147436578),(1370,136351656837136),(1372,72846045714490915384860847),(1375,1666466566462398514),(1377,517964540790104090),(1378,1085463729074946190),(1380,136903627784393),(1381,15975704609030874193934),(1383,8560329705972183711912),(1384,15503646855),(1385,1121523315238314134),(1386,16712106073),(1387,11807033199946923212847),(1388,131951865233469),(1389,85771571437656),(1390,136905372786904),(1391,136905372664009),(1392,8633913992245169733770),(1393,21475319856),(1394,136351925338170),(1395,247605539200129040543652315146),(1397,7748470262960195641433),(1398,616566986015765833424005963970),(1399,1085463728604979342),(1400,1044962122311000233),(1401,1085496716772638891),(1403,10884029392041627942946),(1404,8855491120853322301482),(1406,11585037213481465929757),(1407,1008925627972501600),(1409,1950085030084952078),(1410,136355549462640),(1411,1117024664016584792),(1412,127008760782983),(1413,1035946125889290374),(1414,381),(1415,3367548648892260790728930442054176270729756678),(1416,127005875363990),(1417,7158124910807975280774),(1418,981902926401323098),(1419,8523413684433464967302),(1420,175925820260381),(1421,1360113478899384337),(1422,1053941280395296874),(1424,7248511035),(1426,123155772080189),(1427,193521630584920),(1428,9187523509180333392066),(1429,175929444130845),(1431,1842038774759399458),(1432,1080966171660525626),(1433,837768498281513018),(1435,102816149790859),(1436,1585369333684207674),(1437,1085496168627437740),(1438,102814606057614),(1439,873797845257437327),(1440,8892204438074592379026),(1441,1040455773099180166),(1442,127008760971335),(1444,15054128486197920202818),(1446,1008891537675518010),(1447,1080987617506721960),(1449,69823804974932690558115974),(1450,9150593952648576835612),(1451,9150566928848098377817),(1452,136355146186807),(1453,8265123232005697019962),(1454,1040455772025577647),(1455,1504261105521393734),(1456,11437373171306787553299),(1457,96217066496016),(1458,118209245298823),(1460,12765664862997775466522),(1461,968374534997680271),(1462,968382784086392978),(1463,118210855911559),(1464,119857237205085),(1465,1116971880478941265),(1466,873798942822842414),(1467,1026919682631073959),(1468,56826413423925238221193367),(1469,8634112154473641828406),(1471,123157516910617),(1472,1040455770549117063),(1474,96768768532615),(1476,52176945458194211648724393209652174875),(1479,1121523315976298665),(1480,873798942822842502),(1481,1117015863091470423),(1482,1117015867252736089),(1483,1612345848116207654),(1484,131955691233424),(1485,136355146809450),(1486,986394982230483078),(1487,136905372786883),(1488,6752183951195412414550),(1490,8634085116382599127127),(1492,96768768655499),(1494,128104850071694),(1495,968376736503939206),(1496,1121528814071316649),(1497,12550856851),(1498,1504261105521393678),(1499,13087760490),(1500,1080963972637270070),(1501,1116971880478548015),(1502,827016490277817631779909394449),(1503,100617059221639),(1504,10334953487),(1505,13208386729564038815782),(1507,702640713217220636),(1508,8744810635517526139046),(1509,990912328102002771),(1510,58830449360938),(1513,16175112368),(1514,15705333939),(1515,614091105974070521880817033358),(1517,8855225367786263724086),(1518,873798944500670602),(1519,1026921331898515603),(1520,8634112156672665083962),(1521,247606446115881703097323814922),(1522,136905574195431),(1523,117570471080877648846643206),(1524,9187564043226314358984),(1525,1121523862846480534),(1526,107212048482320),(1528,747786514375157185341655736334),(1530,136351924568119),(1531,846818694760842776950768074774),(1532,12618090917005437362198),(1533,62129386946608),(1535,131951127035928),(1537,1932092074401251350),(1538,335),(1539,124806650757288),(1540,1080987068354265135),(1548,7583784977),(1549,604178819176496170611382616210),(1550,1116992770998689846),(1551,66528171884636),(1552,176479200354396),(1553,66526963753040),(1554,465522895143708307142464802077541291606022),(1555,277331515939638287204440408098),(1556,118209782366355),(1557,127005875388591),(1558,8523422685585472848022),(1559,193520556793944),(1560,1612345298024849446),(1561,363),(1563,127008022913199),(1564,1040455773099319471),(1565,206716307021912),(1566,63779258589244),(1567,100617462005907),(1568,62129588412464),(1569,8486484121854260568154),(1570,1008926170479853643),(1571,67707889381477186628796509),(1573,247617327739620402908436430882),(1574,9150620988537844391975),(1576,175929444237359),(1577,91277847448039477437923375),(1578,891425031574052344718489354278),(1579,873798944769106058),(1580,16711065689),(1581,359),(1582,32438747373585),(1583,616563661211475943816483635394),(1586,873798944836411558),(1587,132502896590993),(1588,1657386792460754961),(1589,14942313113000029519938),(1590,297140974715081604424039538722),(1591,1360149213027319846),(1592,15052993577442286829634),(1594,837770148085809267),(1595,481918149437284378),(1596,282280555275775397087943393307),(1597,1058442681200550027),(1598,1914089222441812010),(1599,127006680727726),(1601,136905574064281),(1603,1085497267669303441),(1604,202317723664401),(1606,119856968712247),(1607,2434171436923296868801944423374882),(1608,5608458770086332391440),(1609,1711504753773191228),(1610,13355924648408021164079),(1611,59487618127104029553023029330987278423),(1613,136354072821850),(1614,11807033231835310555183),(1616,108807751488355205152120872),(1617,1711431636585504828),(1618,111829881506892948957519927),(1621,6510280721),(1623,594245071879327059109264850984),(1625,1053962166686457949),(1627,122407096840672632358789126),(1628,896341132625904374340834295882),(1630,108203104088588605979025455),(1631,9150639005135377129515),(1632,777501306706093033125370069039),(1634,8855491099955487432747),(1635,1080990361923018823),(1636,9150422813660022513722),(1637,126454307012669),(1638,1116978477548707933),(1639,62126366629905),(1641,96217603334167),(1642,1035946125889560726),(1643,8892172917275381571719),(1644,9150593986187239162008),(1646,515043206896254624415253381260),(1647,8117553796212875042955),(1649,62128917282875),(1650,1040449723704926361),(1652,1053921485226065969),(1653,75264524642111064458494120),(1654,199027308847139),(1655,7896044216647773003834),(1657,1040438178832597130),(1658,968374536943911051),(1659,1116971880478531599),(1665,1504317181419773966),(1668,8486484144393913065499),(1669,7158178974346951868550),(1670,8855121769051915493463),(1671,127005875372207),(1672,14429905074),(1673,284382826316084952122706882718765975769634922863804445),(1676,9150666047630171045977),(1678,1085468127255675049),(1679,13208620921142909927527),(1680,118210050842771),(1681,1085468127255666827),(1682,12322934004627232448526),(1683,684627416971264121),(1684,203417369329699),(1685,131951596871792),(1686,1116995522328051832),(1691,8486470648441659875462),(1693,85772108505116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c3c682670ab5 0x25743c1455b8192 0xf8c3da45b58f1a 0x171616f82f51006) (w 0x14a42e28b5b1671 0x246438d83a50b76 0x7c447c834f0bfa 0x16d40a4820504b6)) (q (w 0x7c611c80fb042e 0xbbc234833b08c1 0x20c22185fd051a 0x1d8c11c81f10ede) (w 0x108c07f812b00ce 0x60c2ad814107e2 0xafc15d82bd067e 0x13c2a38af10a92))) (q (q (w 0x4c15182850112 0x19c2cc408381f6 0x60c5d482370472 0x99c2b28545055a) (w 0x1e1c3c680890106 0x32434182bf0746 0x3ec07880e301d2 0x206c02387aa8107)) (q (w 0x143a0f8c12b022a 0x145c63e4285833a 0x310c2c2433b8eb2 0x110e3ac8713030e) (w 0x143e43e84711115 0x110e0e085950885 0x24fc17b85d10c59 0x1d14389858517c2)))) (q (q (q (w 0x110c310834f0eb2 0x110e2c681c10b2a 0x11a42a2c4990fe1 0x217462f8893140e) (w 0xb34021455b910a 0x130437f889302a2 0x14cc2ad88b9183e 0x156e31088850b2a)) (q (w 0x224c0a882c30085 0x221460f84c10dfe 0x110c2ad41518c42 0x23541d983370662) (w 0x22e22adc58d0412 0x32cc2388755152a 0x1d4c2348a3d1126 0x2354442855b10ea))) (q (q (w 0x22b42ca82090c42 0x2fe22adc58d0886 0xf422ccc88519a6 0x16ac46a84b9066e) (w 0x19c00982090b1a 0x7a40ed859907a3 0x1b7c10481ed00ce 0x20922ccc58d11f2)) (q (w 0x7a449f826719ea 0x20f410481ed00ce 0x704456855b0b32 0x110e2c6844306da) (w 0x1b742df8a6b0aed 0x122c11a82b708b6 0xdbc0ce890d16ba 0x163410481e900c6))))) (q (q (q (q (w 0x22e40a88b4288b7 0xdbc41287fd0372 0xdbc5d78b4282a3 0x156e34386328917) (w 0x1cf454787190c11 0x153c37489990bd2 0x21d45f48a471172 0xa1c2458183175e)) (q (w 0x840a88a0d0dba 0x16a40f083310732 0x2c031813d11aa 0xdbc10481c10b2a) (w 0x1f9c42d889d0886 0x1d5c14241518b1a 0x2bc5a14285833a 0xdbc2a485bf1702))) (q (q (w 0x8240f581ed0b52 0x2be2c6844302a2 0x2bc113880f16b1 0xb9c2d48285104a) (w 0x8240a881ed03d6 0x2be2c6885d0886 0xf4422d811f1049 0x2bc31081ed107a)) (q (w 0xdb4104858d0382 0x89c40740af8886 0x47c4154151934e 0xbdc50c42279086) (w 0xc9c2a4448b9386 0x89c2f4848a864f 0x16a41e8845b02a2 0xdb40e08595027a)))) (q (q (q (w 0x8240f4844306de 0x51c62242278b1a 0x30401a836d9402 0x123c28940358272) (w 0x116e4cb814087a3 0x116c54e8cdd02ad 0x55c1e88c1a82af 0x188401a83670722)) (q (w 0x1c4c2c388f91232 0x15a42df86dd0eb2 0x6e458b85491686 0xdbc0e085950ffa) (w 0x4c00580af0886 0xb8c031805f00ce 0xcdc2d581e105ce 0x89c2d488d50766))) (q (q (w 0x30b201ac2090b1a 0x110c01a853301c2 0xa820abc209044e 0x265c5f542a186ce) (w 0x15944618be90166 0x30c15040b3941a 0xcdc17382e302ae 0x283436e80b30026)) (q (w 0x16a446a8331006a 0x2c11381e10412 0x30e2c6836f0886 0x1c4c04e836d0b0d) (w 0x24644cc87590472 0x1884010818311f2 0x4e4060804d0566 0x283436e80b30186)))))) (q (q (q (q (q (w 0x16a419883b3006a 0xb9c0f085ab11aa 0x17c031822705c6 0x7042ca800b00ce) (w 0x110c2c6836f0412 0x2d4c59e4035815e 0xa140a883a301f6 0x16fc5c0816505ce)) (q (w 0xdbc0f58327065a 0x7b446a85a90886 0xd6104858d006a 0xdaa026c1871115) (w 0xc436e857504ea 0x7a40f685331a46 0x8242c685a90142 0xb040c3882480bf))) (q (q (w 0x17c2c681c10b2a 0xb0440d4063806a 0x47402f806300cf 0x13445c405f806a) (w 0x16340e0859500be 0x107a026c035023a 0x1a9202fc4c50df6 0x131436e4063869e)) (q (w 0x23541d981e90ae2 0x28410485a9009a 0x183a057c58d006a 0x2bc0d38bc90b7e) (w 0x17c1a281ed0016 0x2840f485710dba 0x16a402688d50766 0x163401a811d0412)))) (q (q (q (w 0x1ef418587ba806b 0x20f4185883a809b 0x226450e87c2815f 0x3062b785b88167) (w 0x23e2061c1490ee1 0x1d4c41141398dbe 0x20fc154883482af 0x20d45ad843483d3)) (q (w 0x209c154881c8413 0x9d66558766844f 0x280c1d1848f1039 0x1eaa142c7ab08d2) (w 0x123414240c7818e 0x3362142c0c7103a 0x135410942a18662 0xc9e1a786f085cf))) (q (q (w 0x208c53185670a8d 0x274c23483a913e2 0x101a198c821102e 0x1f240e7801f0682) (w 0x3fc0f8812705ba 0xfec3e3881f0972 0x1eac40982fd104a 0x7c1d68330803f)) (q (w 0x18741b78621029a 0x20844e9839909ba 0xd3c3a2871b102e 0x1144319864b0dd6) (w 0x23e436f88071036 0x35c23489db067e 0x280c40e401f850a 0x1eac234801f039f))))) (q (q (q (q (w 0x1eac23481ce803f 0x2dec0c78c54839f 0xdd433787091046 0x209c31d866307d6) (w 0x92411f8245058a 0x1d9c3fb8239049a 0x1f1c40f861d029a 0x180437486450f56)) (q (w 0x18d41818a5483e3 0x206c2658ac3020e 0x1e2c06580cd03e2 0x7c0e789d3093a) (w 0x208440a87c7103e 0x1d1435287ab102e 0x7e14280d7069e 0x7e00f80c7026d))) (q (q (w 0x7a063c139100d 0x159425940cb828e 0x4d416c40cd8a9e 0x4d64bb8b88820f) (w 0x222a09bc4030a15 0x8fc11040b38166 0x308c2be87c2839f 0x75c51d41f1894a)) (q (w 0x8e4485422182ea 0xb764c0887c850b 0xcc63e181091115 0x256a19bc0e90e21) (w 0x9d21a0c3ff0866 0x32c40e8469028a 0x10dc1d8401f803e 0x8142528af88197)))) (q (q (q (w 0x14c4523427592fe 0xccc21a4367866a 0xb0c445436b894a 0x142a161c0cf018e) (w 0x100c06385e9054e 0xa9e3c587950f4a 0x1f221b6c0c908a5 0xdba1c8c1730e3e)) (q (w 0x14bc1b343a991e6 0x2e7c1d0833c86cf 0x32443b943ad893e 0xece03d8aca8763) (w 0x2be21e8cb7f0f2d 0x22621b5c97f06d6 0xe1c37b43ff8cd2 0x4944a4841f96d2))) (q (q (w 0x5040d5c1ab01fe 0x110e30f836e886f 0x4da13ac14304e9 0x114e31087d90bd2) (w 0x116e04584431685 0xbb412e827708a5 0x25ac2d344538356 0x9dc5b181630dee)) (q (w 0x6ac22982ed0002 0x8b4044808b0c3e 0x1db2229c19d01ae 0x122e5db85a70e4a) (w 0x32406c80c71919 0x32c2458163017a 0x258c30880cd08d2 0x35c0d5875912f6))))))) (q (q (q (q (q (q (w 0xa7c14c8621053a 0x132c0a58d3a817b 0x326a065c74712fe 0x1d1c065897f0296) (w 0x188430f80bd0002 0x2ddc22982ef0bda 0x6540ce822b06ce 0x22c044808708b6)) (q (w 0xe8c59e8390817b 0xc9417182328197 0x67c065419585de 0xab427a881c8197) (w 0x1ba41a786910de2 0x50c0a5814904ba 0x4a44c582ed0192 0x60c06581e1129a))) (q (q (w 0x37c1c840cb81ae 0x2d144ed422b967a 0xdbc06b822b172a 0x8ae11b81e10c3e) (w 0x1b6c3108b450241 0x8ac0a580d70dd2 0x222a090c61f06de 0x2e6c160887f070e)) (q (w 0x3fc09681170c4e 0x8ae47086e70282 0x35c11580c90241 0x32c11a82390c3e) (w 0x2aa45d68af08197 0x65430f836f0196 0x4b41b540cb817a 0x5240a2814d0282)))) (q (q (q (w 0x15340e0825b007e 0x8dc11a89a71686 0x10da090c36f171e 0x1fa20cac19f129a) (w 0x206a115c1870c52 0x51c5d24233991a 0x100c063822b12ca 0x8ae06480d70466)) (q (w 0x8ac0a5814904e9 0x9d407c8adc84eb 0x35c0ca86210456 0x9dc15687c88457) (w 0x8ac0e082ed04ba 0x60c37486910356 0x35c0ca80c9033e 0x3e456e825a8357))) (q (q (w 0x8ae59b898b0292 0x9d65f4856b15bd 0x10b41b0815f1249 0x18bc22a85d903fe) (w 0x8cc20180c70c5a 0x58c19e8b3d0732 0x24ec374872b0db6 0x30f42d3429991c2)) (q (w 0x179c2fc8299176e 0xa1c2fe81b30c22 0x3e40638232850f 0x6aa063c0c908d2) (w 0x115c14340f985de 0x188427380c701f2 0x65406487050456 0x1cac0078121033e))))) (q (q (q (q (w 0xdbc3748b8f0db6 0x32c30f836701ae 0xea461c40c7817a 0x8405e80c7033a) (w 0x31e58689ca817b 0xa5207cc5970675 0x2204201889b0a2e 0x5e40bf817d0faa)) (q (w 0x227a090c3670142 0x1852090c1210c3e 0x14c419c88ab01b6 0x1ee426583030e8e) (w 0x2844408121028e 0x5344d8877681b7 0xc945e9412185ee 0x20e417b81211146))) (q (q (w 0x75206dc0db0243 0x188406d419583f2 0x97434d40db8242 0x170c55c8bd28243) (w 0x14cc2988339066a 0x26c12c419f81b6 0x14cc29885c317a6 0x26e0cf817d02f2)) (q (w 0x67e06d8a09111d 0x165c36086f518e1 0x223c42887df0a4a 0x26c451824b01b6) (w 0x6ac30e889e8357 0x338c57184c11102 0x228c41c80db111e 0xd3c352871b0136)))) (q (q (q (w 0x5fc0be81791136 0x228c4be80208357 0x2aa20eac8390136 0x5f40bc85350c1e) (w 0x754486853102fe 0x5e60d585310a5e 0x228c1a786f1033d 0x1884440409b8136)) (q (w 0x5e406d888f0982 0x300c47c409b8136 0x1dcc2c7850681b7 0x2ce059884282f3) (w 0x266431982d71605 0xb0c2e0881c82fb 0x26c19e417f854e 0x6ae04d89e2833f))) (q (q (w 0x620eac09b13a5 0x26c00a40198136 0x7e604d8488802b 0x2f7a115c09b15d9) (w 0x26c0cb42338136 0x96604d8370832f 0x19fa143c09b14c9 0x26c00742998136)) (q (w 0xa7604d83fc801f 0x317a14fc09b0bd9 0x26c34742a78136 0xb5e04d8b768587) (w 0x2ca2171c09b0ae5 0x26c67543358136 0xcee04d8bd68673 0xc2158c09b0561)))))) (q (q (q (q (q (w 0x26c09840318136 0x26e04d83ac8263 0x31c2fe843318d9 0x7dc1e440c7987a) (w 0x5ec0cb86c883ef 0xcf661989fa832f 0xc6418d85e912b5 0xb04531886686cf)) (q (w 0xf0c0d683cd0b2a 0x23e447086cd136e 0x6b62bc8317062a 0xdae17b81f315c5) (w 0xdc618c831b11d5 0x6b41c8c09310b5 0x8be11783708753 0x187c41643718752))) (q (q (w 0x6b442d83710753 0xea41178092835b 0xf0c5538582845f 0x191448f87130a7a) (w 0xc5c18a86e90eb2 0x6b442b83718636 0x19d20d6c22f10b6 0x301446243a983ea)) (q (w 0x5343b543ad909a 0x4240a387ae87fb 0x10ce18c83170962 0xc5c117833d10b5) (w 0x6b60d6885f0636 0xc6418a8139089d 0xc6c18b8bcc8273 0x1fec0e5809310b6)))) (q (q (q (w 0x284416809310b6 0x8be0d688150062 0x8bc42b83710721 0xdc6234806c845f) (w 0x1bb412686af1631 0x53425887af0ed6 0xc5c34580ff028e 0x20b4117885f0632)) (q (w 0x205408e88490142 0x284c0a04391835a 0x36c47080c90dce 0xc5c18a8391108a) (w 0xeb408e88490632 0x8bc42f8317062a 0xe4660283ca845f 0xc5c18a822f00ea))) (q (q (w 0xc6c34e88e0845f 0x9741d6c22f0632 0x1e3c0708437856a 0x6b440a813908e6) (w 0x211407884368273 0x21340d688150272 0xc5c18a83908273 0x10dc03d83fc886f)) (q (w 0x8ba1fec7fb0272 0x217a1b3c86706ce 0x216c1b789a7067a 0x674117831b062e) (w 0xc5e0d6881507fa 0x29a435286e50865 0x6b440a81390626 0x159454184c88627))))) (q (q (q (q (w 0x1874424831310be 0xd9c11782f7062e 0x6b440a819d105a 0x1234382431387fa) (w 0x153c15c860d0192 0x19142a188c70306 0x1ba436f825d0bce 0x215c47c83ad12b6)) (q (w 0xc6418d83150626 0x20541b38139045e 0x6c40c74139835a 0xc6c18a8543118e) (w 0xff410b81ad0006 0xc61588568007 0x1914136868d0ce2 0x256c374825d051e))) (q (q (w 0xc64003831b075a 0xff411781ad102a 0x282001c13905a2 0xdc41f40078886) (w 0x21604281408273 0x299a0d6c7ff1489 0x44c009800d028a 0x1a9464e41b181ce)) (q (w 0x5544d2422f869e 0x1a242a883db0966 0x88c62682c11046 0x9043ac892d12f6) (w 0x55440e426d8746 0x20ac411868907b6 0xe8a147c3a30482 0x10b4052415582aa)))) (q (q (q (w 0x250c58383db1412 0xa3c16082bd02aa 0xa44136807b156a 0x8bc47c89190eb2) (w 0x1fc03e8634814b 0x294582422f8006 0x1aac1648640814b 0x1e843f588a10006)) (q (w 0x4dc050426d912a 0xbc41458297107e 0x21dc27f830104da 0xa2e2ab8a5284db) (w 0x82147c14d0ed1 0x14041e1429781f6 0x50c27a43138956 0x1441948986862b))) (q (q (w 0xe0c39084ab0962 0xc201847508da 0x12c45f386e0862f 0xc1c184850796) (w 0x58461887e28633 0x1644439431b82b6 0x2b6c1ee83b0867b 0x11c428443679496)) (q (w 0xf0e2398508875b 0x31d21fec003133d 0x6cc0544433987e 0x10de357864b0622) (w 0x1efc44a82050fa5 0x110e0a1814b0292 0x113e44a83790a09 0x24fc6628bdb0041)))))))) (q (q (q (q (q (q (q (w 0xa8c38e85370c3a 0x6c399883f04ba 0x141a229c00d0026 0xaac22a4457840a) (w 0x156c47e42ab8616 0x22541bc8caa88ab 0x11b628b88b488b7 0x114e31084531851)) (q (w 0x134c11d83d5195d 0x113c4ae83c3099e 0xb240a687bf112a 0x34010808d0362) (w 0x49c0a086f10026 0x20fc1a782c501ce 0x21dc22187a10c42 0xfcc498408d88a6))) (q (q (w 0x8e468788bd056a 0x6c3df8b19059a 0x20fc1a786a50026 0x110c3d0811d0c42) (w 0xf0a23ac0e7011a 0x11d40a38895040a 0x114c43b808d01aa 0xd3c378812701ce)) (q (w 0x249a046c4430f42 0xafc41340d588d2 0x23622187a1011a 0x50c44a88f708ad) (w 0xc9c046814b0292 0xc9e0ce8510824f 0x1a6a221c8f70a09 0xe94229c10914e6)))) (q (q (q (w 0x110a1d2c2d10f7e 0xfe222bc89506f2 0x116c3be43f9824e 0x116e0938145028e) (w 0x81444a80d511c5 0x1b3422d8145028e 0xfe441380e711f2 0x39c1d240d58226)) (q (w 0x356046888701aa 0x35606a83f9104d 0x20fc1fc8d21104d 0x281c44343a581aa) (w 0xe941bc8895011a 0x5343f6408d824e 0xafc35288270272 0x49c3d08ad9069e))) (q (q (w 0x2340a3808d01aa 0x35600181cc811b 0x18fa093c0030e31 0xc35c41398006) (w 0xe960018944839b 0x18d21fcc0030d79 0xc480445b8006 0x616001818488eb)) (q (w 0x31aa242c0030fe9 0xc58744898006 0x123e0018c708917 0x32da24fc0030c55) (w 0xc68944b38006 0x13760018a5c898b 0x1bca241c0030905 0xc0fe45118006))))) (q (q (q (q (w 0x14960018b4883fb 0x1aaa1cdc0030735 0xc10f452f8006 0x6460018190843f) (w 0x87a001c0031895 0x80c153421f8a52 0x6a60dc81a8854f 0x1102065c0fb0195)) (q (w 0x25c45f541b9847e 0x14ce0ba81a68a63 0x14d62fe824d1569 0x209440986470ecd) (w 0x8340354547904e 0x2694272406b83b2 0x7411f831083b3 0x10cc2a78d1e841b))) (q (q (w 0x8fc27644e58c2a 0x15260ce8a8289db 0x14422abcc5b1785 0x34422684750652) (w 0x4a408a867c889b 0x156e07381d088eb 0x2efa2b3c2390445 0x15c16d456981da)) (q (w 0x165c0c3405785b2 0x9fc1a985ff0b4e 0x7b437b87d902f6 0x5a40e08093023a) (w 0x61e0b2832f0642 0x3fc34889a90559 0x99c0e082df0dd2 0x153411681830f9a)))) (q (q (q (w 0x2c5c0b48165063a 0x59418e81690546 0x1b540a18d2684ff 0x25f42d388690246) (w 0x18743ec87a90806 0x205c5ae802103de 0x59418e816904fe 0x24c0f741238f9a)) (q (w 0x5a4091818716ba 0x32aa091c165063a 0x1e1c3ee876d08e6 0x61e0a18147028a) (w 0x8360a683030419 0x1b541068c470fd1 0x18843ec8403030e 0x843d4834f0d4a))) (q (q (w 0x1bdc0b4831d16ba 0x59409180a103be 0x7ac30f8122830f 0x5940b4831d16ba) (w 0x6f416b4187830e 0x2c5c545854d03ae 0x3ec05e41bd863a 0x6f458b817b042e)) (q (w 0x59418e81690142 0x1f62091c1870246 0x187c31086f701fa 0x10240648bf8830f) (w 0x47c3e441bd8f52 0x1f643e686bb037a 0x1c4c0c381ef0c3a 0x70447c87590dbe)))))) (q (q (q (q (q (w 0x47e09186bb02ca 0x47c04980a103dd 0x61e2358382823f 0x6f60f6853315c1) (w 0x48c08f82a30126 0x2c840ff843683bf 0x77c26082f70882 0x18cc3e686a30382)) (q (w 0x77e05080750fb2 0x1f3409981470da9 0x77c42780a103d7 0x77e0b287d90382) (w 0x1f7418983bb074d 0x1d4c20186d5028e 0x1cec48a81330692 0x7b647c86eb0d9a))) (q (q (w 0x50c09c852f0f0d 0x1f744d482ad031a 0x42c08486d5028e 0xb7c13380ff00a2) (w 0x78c3e681ed0f92 0x1c4c34880fd10ba 0x7040ef87590dd2 0x48c35d86a302b2)) (q (w 0x59408f87d900ea 0xc0c0c885fc80a3 0x60c61887a881fb 0x2b840de87070a2e) (w 0x47430e87590dee 0x14431080750d76 0x1460b28123023e 0x4643a482fd0da9)))) (q (q (q (w 0x26f448a410b81fe 0x21a42e38203079a 0x1b5407c821310c2 0x12ec26f86f71206) (w 0x12e408e80350c3a 0x70447c86cd0216 0x18843e680510d76 0x594091831f0642)) (q (w 0x26b40a284f0831b 0x3e408588610972 0xd430e86f71206 0xcb419781c1023a) (w 0xc8431087cd0d76 0x6340b28123063e 0x6361a483908217 0xe1c0c680fb1229))) (q (q (w 0x1bdc02881230d76 0x42c3ec811f0c3e 0xe1c049885c81f7 0x1f6402887a9031a) (w 0x48c35d81650216 0xe1c3968b628323 0x64404986f7037a 0x3ec47c86cd00a2)) (q (w 0x48c08f810b0fb2 0x5141ee876c823f 0x99c05d8915137a 0x47c09986d5127e) (w 0x3ec3e688f90d9a 0x14409186bb0382 0x1460b2810b0fb2 0x14442780fb03d5))))) (q (q (q (q (w 0x7040b2810b0fb2 0x2aca07dc01b00a3 0x2c9c148810b86d2 0x47e35286f10622) (w 0x2922091c9130a0d 0x6ea0b2c3a103f2 0x6465cf856504fa 0x16ec2dc8201023d)) (q (w 0x6f668780208377 0x77e44984551069 0x78e23284d708cd 0x820f5c67d13bd) (w 0x23436141ed98ce 0x80e2f4855e83df 0x742106c64107f1 0x95c01040dd81ba))) (q (q (w 0x143423482a883a3 0x1064074846084af 0x9c014830a84fb 0xa61298020804f) (w 0x820ebc1d70041 0x8bc53c427f99ae 0xb6e3a9889085af 0x2a620abc1571035)) (q (w 0xbcc18842df85e6 0xcb617b8a688627 0xf5405386d10749 0x1b6c48f8329099a) (w 0x1ba43ac843511c6 0x33c36d89e4814f 0x820abc1570dd2 0x15c40104353958a)))) (q (q (q (w 0x7ce18781f286d3 0x27aa16dc2db10f9 0x94c11043838ea6 0x94e15488ae8443) (w 0xdaa14ac4030529 0x2384494834f0d4a 0x8921c8c97d06d7 0x89a22ac15d02b6)) (q (w 0x101c06d4467926e 0x31e17b80c6880f 0x1f6c44688951126 0x2094495882689af) (w 0x10da278c8130f56 0x72c31984378476 0x88a286c2f70882 0x12ba112c2250e4e))) (q (q (w 0x26ca1ddc4a50776 0x30ba299c82b05ee 0x18222afc8351062 0x8e42a78ae30d52) (w 0x15ae2f485c70b86 0x1cf457189ff0c11 0x18b43a7874b0d5e 0x17a417b856b0b2a)) (q (w 0x18cc21b84408ad7 0x8467281da886f 0xaa447f8c2316ae 0x222c443887d07b6) (w 0x9341f487e48adf 0xf6c08f85ba8ae3 0x15ce5218b5e823f 0x15de294852b0b6d))))))) (q (q (q (q (q (q (w 0x15f61e784d10a0d 0xb1432084dd0a49 0x13543a344dd8afa 0x47a2c1c7ad0cfa) (w 0x1a94189811f8e36 0xbd40aa85348627 0x5560a387ab104e 0x1c0a29acb5d0041)) (q (w 0x1a457045878db2 0x14ac505458d92ae 0x11e429245998a52 0x16a62be84f707f2) (w 0x10ce0ce84331721 0x1faa0dec2390379 0x822d5c15b18de 0xb04012433b8676))) (q (q (w 0x117443e4025960a 0x21f46228b6888bb 0x19405c84868b6b 0x16d444945b79616) (w 0x16fe10e85428b77 0x121a206c4c30819 0xd542e0cb0b1246 0x11e423e849e8b87)) (q (w 0x1d1426083a7140e 0x166c2c24479869e 0x7fc2c2449f838e 0xac4f841c7838e) (w 0xc2c29e818f0c0e 0x26520ffc5170692 0xcfc1fd89691326 0x76c0728aad08c2)))) (q (q (q (w 0x16742cf816d024e 0xb1c4e18ae50596 0x11a4322872b0f4e 0x20fc46f86e90aa2) (w 0x17a441b87cb1076 0x1bac26183ba81cb 0x286c412412791f2 0x14ac31643bb9036)) (q (w 0xbdc497459b8a5a 0x4c623181308b3f 0x29a22e2c3a71065 0x153c22545cb80c6) (w 0xbdc24b8c3d0897 0x173e01a85c68b9b 0x5940fc84b508c1 0x8e40c841658742))) (q (q (w 0x12462488ade896b 0x110424f81b309b9 0x12d422045d18a2e 0x176600f8adc896b) (w 0x17f22eec89d06d5 0x6ee1a7871b0376 0x1fc430883fb150d 0x5843ae87e68bbf)) (q (w 0x30bc27e416182ba 0xe7440544fd8a12 0x98c17c8976873b 0x20ec5fc883285f3) (w 0x11e62f484788a13 0x1b122afc55f1065 0xf6c50483490b32 0x17122f0c46f08d6))))) (q (q (q (q (w 0x3440c345e59662 0xf5450389f501a6 0x23e436f85c50a12 0x1ba439584031a52) (w 0xffc23884fc8a13 0x153c24b45ed8b0e 0x15cc05644978c1a 0x1b4424b85e712b6)) (q (w 0xd442ef835d074a 0x2cc45048469085a 0x20dc41f8be103d2 0x1cac47c89190d9a) (w 0x112447089b70dd2 0xe2c0138406815b 0x2824237844d0652 0x2cc41a48a611a4a))) (q (q (w 0x20dc41d883f03d2 0xc6c47c89190d9a 0x1efa013c6e90c8a 0x332410441e9837e) (w 0xd761d3881a8653 0x281c053438b8c3a 0xe9626a8a26814f 0x135417e8c931405)) (q (w 0x1e5217ec34f0e8a 0x1f0a203c783008e 0x3324501444d9a76 0x6fc3b844978f5a) (w 0x332465541bf8ec2 0x2d5465545738ed2 0xf743e945ef8ec2 0x26d22f8c7690f5a)))) (q (q (q (w 0x1e022f7c5ef09aa 0x3fc56143d387a6 0x210c023888a8beb 0x64e0c98020808f) (w 0x820d1c2170345 0x66c01041e583ca 0x22e04580208337 0x82118c2310041)) (q (w 0x9540104235846a 0x8de11b802084ab 0x820f0c1e10041 0x224010419d833a) (w 0x21e04380208113 0x82116c22d0041 0x85c0d242298452 0x81e1038020834b))) (q (q (w 0x2b3a2fbc9d90041 0x85c20445f9842e 0x17ee58980208813 0x104a2ffc217162d) (w 0x287c0104413842e 0x18265a080208c0f 0x82305c8f30041 0x2ea4010460d96c6)) (q (w 0x101610b84048c2f 0x8230ccb850041 0x2cdc010461b967e 0x18964ab80208c47) (w 0x82315c90d0041 0x31940104635986e 0x18e610b8a388c6f 0x10e2128c2510041)))))) (q (q (q (q (q (w 0x34740104439842e 0x18fe67a80208c7b 0x82323c94b0041 0x348c010464998ae) (w 0x193e63d80208c9b 0x1ff2328c94d0041 0xf940104669842e 0x19b6341802087cb)) (q (w 0x821acc3590041 0x85c476437f86fe 0x3e00780208ce3 0x8233ac76f0041) (w 0xdc010429f853e 0x19de51d8020806f 0x82161c2c30041 0xb8c01046799856))) (q (q (w 0x19fe4ba802085c7 0x6a2340c217138d 0x2e0401041a9842e 0x1a1661c80208d07) (w 0x82344caef0041 0x2d94010468d926a 0x600080208d1f 0x82144c2890041)) (q (w 0x14e401046918d4e 0x111e22380208a73 0x82041c0830041 0x54401042218442) (w 0xbae175802082a3 0x820e9c1d30041 0x32c01045238a46 0xfc61f880208197)))) (q (q (q (w 0x8234ec9070041 0x85c0d846138c26 0xc9e19380208363 0x822a4c5490041) (w 0x1994010406b80d6 0x15a62b480208ccb 0x8210bc21718fd 0xfb401040318062)) (q (w 0x170e2e1802087db 0x822c6c58d0041 0x10cc01046a19622 0x861aa80208867) (w 0x3ee008801701f5 0xd7a1aac4c31469 0x1da21afc515194a 0xbbc2fe46a78292))) (q (q (w 0x15e41c880928d53 0xb0442188bd1152 0x15e41b580928d57 0x1ab616088431152) (w 0x280c359c1430f85 0x150465083c88d6b 0x28c10d8989005a 0x277c49f82ad00ae)) (q (w 0x1c2462a851b04ce 0x17ac11d86b10cc6 0x1fcc22082bd0576 0x1a4c34382f71152) (w 0x23e436686330c96 0x1ab462686e90c8a 0xb0442188991166 0x15e415186ab0b5a))))) (q (q (q (q (w 0x2afc400402d91a2 0x1e321e4c6150c22 0x34c245451b8292 0x23d41568b6102ba) (w 0xea2169c2d30312 0x20ec49988f500a6 0x149c2eb40538f96 0x124c1e443a98a5a)) (q (w 0x2d84069845a8917 0xf2624683c88a4f 0x275415e82bb00a5 0x1a1c41b883f0482) (w 0x112c28540538c66 0x118419f83fb0a82 0x1a4c15680c908ca 0x112e37486450c66))) (q (q (w 0x1792212c4250905 0xdaa241c8350c3a 0x1ba4395836b8752 0x150613385790a17) (w 0x124c22544838906 0xe9426081108897 0x195c2d080a31642 0x277c11d823d0576)) (q (w 0x17ac156857d1456 0x22bc36982f70882 0x1cac1d4897d0fd6 0x1bc43a286870d26) (w 0xd3c31986e904ce 0xa8c2418c0900a6 0xafc02143a58af2 0x52c3c646578296)))) (q (q (q (w 0x1aae1d28663857e 0x1aac285c2670a15 0x15c22d46ab8af2 0x17ac1568b6101a6) (w 0x1fac36980d705ee 0x1a1c151897d0cae 0xea4319864b0d26 0x1ba4395805304ce)) (q (w 0x24c35583a50af2 0xe962d08b2080a7 0x4420a7c14f0f7d 0x281a32bc87d05fa) (w 0xd3c3a284c106e2 0xa4415e82d286e3 0x1a4c34385fd11ea 0x5242f842d38c66))) (q (q (w 0x2bcc0f645f18286 0xf341ee876903a2 0x14c30e88350b8a 0x142e04985790a16) (w 0x149e2f585270559 0x1fc424c82bf0849 0xf5406b84690922 0x17142be8509140e)) (q (w 0x180415188371066 0x195a212c34f0de2 0xab4051865b06e2 0x72410c89df151e) (w 0xbdc22082bb02ba 0x109413383a9127e 0x1ba439586330d26 0x12cc06980d68393))))))))) (q (q (q (q (q (q (q (q (w 0xaec4ef8a8f0916 0xbdc22082ad0f2e 0x21f44d28267057e 0x72441a87db111a) (w 0x18cc34982a30c3a 0x14c01686e90e56 0x198c029c0930a16 0x724133836a8393)) (q (w 0xdae2bc86e90e56 0xf26374872b0791 0x15c0ae82190a4d 0x35c17b8441127e) (w 0x72413383a90792 0x1a1c349864b0e56 0xa8c1b586330dd2 0xb60498053005a))) (q (q (w 0xcc2029c54117e9 0x26143c081450c3a 0x1a9432582c10a66 0xa8c5fa834f0c66) (w 0x262a029c09300a6 0x15b40d641c98292 0x2cc412081ba835b 0x164a10cc7cb107e)) (q (w 0xcc6191831f01f6 0x1a6a1b5c5e51069 0xe4444343c981fe 0x99c374872b0752) (w 0x8f415d83a4884b 0x110426087eb0386 0x10944be84bf127e 0x15e4604836b04ce)))) (q (q (q (w 0x1874241834f0de2 0x281c2348adc8387 0x70c30e88351066 0x131a1b5c02d00a6) (w 0x50c3ca43a58982 0x131c1d2897f057e 0x13842498adc874b 0x242c086872e8907)) (q (w 0x35c13a858b06be 0xdac1d2887d0906 0x70c30e802d0546 0xd8402a410d80a6) (w 0x43202ac6c707f2 0x53c3d041c38cc6 0x25f415f87e10d02 0x18cc212864b05ee))) (q (q (w 0x18740e182670a82 0x8ac56e414f8af2 0xb40a78b9f0aca 0xb60498053021a) (w 0xa8c01380ad01ad 0x2fd441a802d107a 0x3fc08c81ea804f 0xe0425d8bca80a7)) (q (w 0xa8c01240ad8bb6 0x2b545934025805a 0x175c2f3834f0de2 0x99c374872b0a2e) (w 0x1d0c123810a821b 0x43412983130576 0x17741a7871b02c2 0xd9448d410b8c02))))) (q (q (q (q (w 0x32bc127845b0a4a 0x18ec320842b0156 0x97c4ef82bb057a 0x71c2be85db0bae) (w 0x22bc220851705ee 0x1bc4012810b0fd6 0x26dc47c86cd069e 0x1ba439583a911c2)) (q (w 0x9c01682670bba 0x32e40568b208157 0x14c05584e912da 0x23844db86e90e56) (w 0x14e0138267005a 0x1602056c14512fd 0x9c02985dd0156 0x9e01688e1136e))) (q (q (w 0x2b9a029c2ff17c5 0x14c2fe82bb048e 0xaf407c89fb00b2 0x20ec5f0883d107e) (w 0xb447089b7106e 0x16623688ae80a7 0x1de2055c2bf0f39 0x11422040f99832)) (q (w 0x9c0a6814b057e 0x52c3d0405380a6 0x9c02982bf0217 0xb0408389de804f) (w 0x99c01686330c96 0x22b4526877a80a7 0x25dc1878c52820f 0xf04112410d84ce)))) (q (q (q (w 0x20fc0c489ab13f6 0x1a1c41d8be1107a 0x26dc37486450c66 0x53e013802d11c2) (w 0x9c016897d1169 0x72c49f41c3829e 0x70c0f5c267038f 0x1aca013c027029e)) (q (w 0xb04029899b05ea 0x7cc275846480a7 0xf6c593831308d2 0x1dca0a7c2c10de2) (w 0x1da20e1c7970292 0x20d463482bf0a36 0xb441e834f0e36 0x4420f9c663107e))) (q (q (w 0x27c3b9840b029e 0x285429c865b010e 0x70407f823102da 0x15c11c8247049a) (w 0xbdc220893f13be 0x18cc325834f02c2 0x1ba439582670752 0x2852088c2bd0576)) (q (w 0x24fc04482390382 0x44404686c30882 0x14dc133866d0106 0x5ac3b9408386de) (w 0x60c03a8087055a 0x9340e08231142a 0x1a4c220893f0472 0x99c47c86cd0c66)))))) (q (q (q (q (q (w 0x285404486c28223 0x24fc11c81c10d06 0x35c088808d0882 0x9c1b782a30106) (w 0x20e0f98267005a 0x9342f38c830ebd 0x2240f74111987a 0x7043418a150222)) (q (w 0xbdc220893f0472 0x177402982bf029a 0xdbc0f982670106 0x16aa041c027005a) (w 0x14dc10c414f82ba 0x5740a5883482bb 0x165c18080c082bb 0xafc0ae878c82d7))) (q (q (w 0x9e04180270582 0x99c1d483911169 0x99c0e386e90e56 0x9e0168083004e) (w 0xf1a041c42f0be5 0x136c03d83df0afe 0x8141d3415d89da 0x1e8408e8149110e)) (q (w 0x16c402a88e282db 0x31c26684c109a2 0x5846718c8f0ba6 0x23e436684410c02) (w 0xbdc1a787450b36 0x9c15f82bb02da 0x135c0f98025005a 0x180401681f3004e)))) (q (q (q (w 0x1e140634055804a 0xafc2cd879f0f42 0x52c1a7874505ee 0x1804016805503e6) (w 0x2632012c027004a 0x29e413282a5045e 0x18cc34385fd12ee 0x51c3e140278576)) (q (w 0x5861c6856280ab 0x5b60e2823b11e9 0xb4c22d830f00ad 0x112c06b80d316c2) (w 0xab43f3879f0bd6 0x1a1c1518189021a 0xea4319864b0d26 0xafc374872b04ce))) (q (q (w 0x4361e689b880af 0x1e320e3c05317e9 0x20d415f81ef8be2 0x7045d8867683e7) (w 0x866220893f0472 0x9415181f304ce 0x23ba0f9c1c7005a 0x6240b682bb057a)) (q (w 0x20dc41e8be11076 0x1a1c01285ad0f96 0xb437486450c66 0x15e02b88ac844b) (w 0x18040f9822503d6 0x71e331802d038e 0x71c133821900a5 0x7ce012802d0546))))) (q (q (q (q (w 0x71c0f580571735 0x15e0f9802d0546 0x19da0e3c0290dc5 0x2cca0f5c3690b9e) (w 0xda40f58029000a 0xe9c50383cd08d2 0x20d45fa811d1066 0x1601280570546)) (q (w 0x120f9c3cd0f25 0x13cc41940058cc6 0x11a430885e7023a 0xaf432086f10a4a) (w 0x18cc343816d0576 0x1f2c41b883b107a 0x1441a8bf500ae 0xed20b6c02d069e))) (q (q (w 0x19f41878bf100f6 0x1a1c00282a302da 0x1e340a5802d0c66 0x4744454005857e) (w 0x199c398808309e6 0x52435a8781048a 0x22644cd82bb057a 0x166c16084410fe6)) (q (w 0x1d1402b808385ee 0x26e20b6c005069e 0x8d4304807501ba 0x1b3433f81a70c26) (w 0x7ac1e6811d11f2 0x1d2407f80fb00ae 0x5b45d886770382 0xa8c2208239004a)))) (q (q (q (w 0x37600282f7005a 0x3743cb83710f29 0x15c0b6811d057e 0x15c08e40dd800a) (w 0x69e0a587a482db 0x1e743cf81f30f29 0x52c08e81eb01ae 0x110411c81a70846)) (q (w 0xa8c06e82c1057e 0x140168057004a 0x25dc0af802680af 0x2b5c0a28cc0804f) (w 0xa8c0b682f70582 0x18cc325834f0d4a 0x37602b8005005a 0x57e44983711109))) (q (q (w 0xbdc2cd816d004e 0xb41a7874501ba 0x1dea06ec057000a 0x166c4c28027029a) (w 0x1402b80dd05ee 0xb41a787450d4a 0xd3c3a28082800b 0x9e4688bf500a6)) (q (w 0x17f43b483e70005 0x8e40e888e3086a 0xaf456e819108d2 0x943e58837106a) (w 0x9425a8005004e 0x2cca001c027000a 0x243c04d802904aa 0x1e3427183d7068a))))))) (q (q (q (q (q (q (w 0xb415f8add17ca 0x9400280270aca 0x62c1d040538006 0x2f9427183d7033e) (w 0x169c016805315ba 0x1401285ad004e 0xdf45f240038006 0x94001866906de)) (q (w 0xb401382a3000a 0xafc220878c8007 0x8e456e8053893a 0x1400180270322) (w 0x14c0984057804a 0xfd459d81ab0472 0x169c01680570726 0x1401385650b5a))) (q (q (w 0x269a001c003004a 0x1102002c16902c6 0xfa42a3402599d2 0x9e00188270ece) (w 0x3b4042814514d9 0x14e0708aca805b 0x4244c881fd0a09 0x197c17a895d0986)) (q (w 0x1f0c02bc8f91232 0x1fcc44585190107 0x26e03080651152 0x1d1c165823b184d) (w 0xbdc57182c70406 0x1f6c44c85790b5a 0x4c654881de81bb 0x5a665f81cf0f01)))) (q (q (q (w 0x275434382f105bd 0xd1a0b6c2410c66 0x72c0b6418b8dd6 0x22343ed8893112a) (w 0x29cc09b416d8006 0xa440b541918bd2 0x67e17b843682d7 0xc409897d104d)) (q (w 0x73e11f8aca834f 0x1e2a002cb9f0009 0x15c424087670292 0x209c415834f044e) (w 0x18d40fd41df8006 0x7f660c878083e7 0x308c5ca88310292 0x7cc0ed83db0552))) (q (q (w 0x3b415b421983be 0x8141668bfe844b 0x86445e82279846 0x77e0ef81f303b6) (w 0x77a0f9c0030715 0x209400f88130b9a 0xc4138bb903e6 0x9c0a284f083e7)) (q (w 0x11a430a40278006 0x29c4117c8e30457 0x7cc07881df07da 0xf6c0f980f10d42) (w 0x1eec0a185908463 0x238c1d387d30bc2 0x1b341a7871b0de2 0xcb4677424f91f2))))) (q (q (q (q (w 0x93c0ce866512ce 0xd3c35283db11c6 0x7cc2bc823103b6 0x1c7408d85388463) (w 0x814117425381e2 0x121c05c868b010e 0x2c2c53882b704a6 0x3c401081df07da)) (q (w 0x77e0f9863503e6 0x3104247824b0d81 0x28242cc846f049e 0x19141ed831b0552) (w 0xd3c37486f10e36 0xdbc0ef81db0d0a 0x121a0efc1f30462 0x3c415b819d04a6))) (q (q (w 0x79450a422f8042 0x8c611c8b750112 0x94e04688610882 0x324070837913e1) (w 0xc2c0c182b704bf 0x22bc6638253116a 0x23411781db107e 0xdba132c1f303be)) (q (w 0x2b4434286c30bee 0x2341178265033a 0x170a0efc1f303be 0x18d4001881d0e3a) (w 0xc40e80f1045e 0x996166879683e7 0x99e28f87730292 0xc40e832d1132)))) (q (q (q (w 0x1c6c352884f106a 0xa960ef8895069e 0x9343b9864f16e9 0x148c42784410472) (w 0x11042d985cc855b 0xadc06489f108d2 0x25b4185853d0306 0x191441a88910692)) (q (w 0x224c001881d0dd2 0xaec1b786848577 0x7cc0ed82a5055a 0x77c40e8835112a) (w 0x275c5fd41df8006 0x23fc415801f0482 0xc41381df1772 0x11a44ca8b0683e7))) (q (q (w 0x335433883fb08ca 0x344412e86e90e56 0x33ca152c0f1056e 0xa0c0bb82a508ea) (w 0x2b2c03a868b1536 0x3c44ea86331a22 0x9040f984490f52 0x46433e42a583be)) (q (w 0x5dc078867103c6 0xaec29b811e8577 0x2dc637828303ea 0xadc15a868b0306) (w 0x2754565814f00ea 0xd3c31986870482 0x18040f980f103be 0x2b2c36740b7854a)))))) (q (q (q (q (q (w 0x19f46108c50823f 0xbcc34a41f592fe 0x6dc148883108e6 0x275415488ff17f6) (w 0x2dc0ed800307b6 0x6ea0dbc1df0482 0xf6c12088ff0fe6 0xb3a152c5370507)) (q (w 0x6ec28885550d2e 0xf6c1548bfb0786 0x15dc4ea829107c2 0x53c120834f0e36) (w 0x23e431989190d0e 0x76c0db86010577 0x2de0ef8003016e 0x2b2a0dbc1fb03e5))) (q (q (w 0x3c403a8b6b1392 0x15bc02b87be857b 0xaf4345811b022a 0x7cc0db8ad10d86) (w 0x23441f88a10fd6 0x6de0ef80b70c66 0x22f40db822703b5 0x8ec65741b7816e)) (q (w 0x1efc1ea85fd099e 0x238c21a839911f6 0x78c23481f90232 0x1a2c16482c508ca) (w 0x102420987a10082 0x20fc43081df12aa 0x2dc04680f1056e 0x167a0fcc1f3036e)))) (q (q (q (w 0x1a2c03a8b6b1392 0x89e046883f0236 0xd1c04e89190609 0x23ec47b80ff00ba) (w 0x27245b581450d16 0x176078808d0472 0x27610289f9023d 0x1fc375847f0755)) (q (w 0x3fc49783470e2a 0x1a2c47d87bf11ee 0x17404e8b6b028a 0xdcc48787a10066) (w 0x89c44381e3067e 0x7e45688ad30d86 0x77c07882b70306 0x23441f88a10fd6))) (q (q (w 0xce0f981b7016e 0xc2c45a861d14d9 0x10240c18145010a 0x2ef43be825f056e) (w 0x1b3404688af198e 0x32ba02ec1db11f2 0x8ec13184d3099e 0x25dc0d9844f1272)) (q (w 0x1efc0a480c90bfa 0x2040a2814111f6 0x22d466284ed0efa 0xd3c378861d0256) (w 0x76c3198687107e 0xcc02e8ad10d86 0x2dc04681f303be 0x50c136868080bb))))) (q (q (q (q (w 0x221c02b87bf028a 0x228441f803300ba 0x30240ef80b70fd6 0x24c013403383be) (w 0x3c412b40278066 0x1cea02ec033004e 0x12944bf83f10042 0x156c078805d07b6)) (q (w 0x18fa02ec033004e 0x2c2c5d083fb095a 0x17204ec0f10892 0x9e01380f10d42) (w 0x308c40f87c7018d 0x204c5dc8093104a 0x9c0ed80330006 0x11a42e681ee80bb))) (q (q (w 0x1bc4471824f0786 0x8640ed834f07b6 0xdec33c40b7804e 0x67435080ed1686) (w 0xcc013805d016e 0x90448e881a804f 0xc4098bb9023a 0x19641d9863280bb)) (q (w 0x47407881f5028a 0x9c120803300ba 0x7ec0d3802680bb 0x180400182ba816f) (w 0x1740ed80b7034f 0x23fc41540b7804e 0x6de01380031772 0x1be4565807b0d4d)))) (q (q (q (w 0x76c4218ae5075a 0x1740db83db0482 0x3fc32a41df804e 0x13b403a81410cc2) (w 0xc4c46c869911fa 0x308c3f98cbf1172 0x14dc04983db0482 0x2dc02e81db0066)) (q (w 0x22e20efc1df004e 0x2a640e580931846 0x31440a7829105e6 0x1be429486af0d0e) (w 0x2e4c593880515ca 0x6dc1ed81df01c2 0x2dc29b80330006 0x9c120805d03b6))) (q (q (w 0x9c02e81db034e 0x209c129883e804f 0x27202ec003004e 0x1bc45ba86e50016) (w 0x2062005c4c10a0e 0x1a2c3df80ff0316 0x2c1028087028a 0x474443838705ee)) (q (w 0x2e046886101e2 0x11ac2be821f0e81 0xd3c05387070de2 0x76c663825f0eb2) (w 0x20fc45088af0016 0x22d40198003104e 0x19e2005c02700ba 0x3b40788b4317aa)))))))) (q (q (q (q (q (q (w 0x174005819d0d42 0x2e0018027104e 0x8144e489f914bd 0xe1c20687bf028a) (w 0x24c44388b5198a 0x15ea02ec83f023a 0x2b2c319409d8256 0x9c02e800a814f)) (q (w 0x25ec133400b8066 0x224a013c8990eb2 0x223441a80c7055a 0xcc01386010fb6) (w 0x2c44a8003103a 0x9c0058c08804f 0x2b8c3878584804f 0x189411c81c109d2))) (q (q (w 0x22430b88930a2a 0x3c43ee851d1686 0xc9c0ce86a101da 0xc005881d106a) (w 0x20d202ec0270066 0x9c29b800b02da 0x2e019809300ba 0x2c00181551025)) (q (w 0xce38e822e804f 0x1f0a02ec0e51085 0x1c1c52040b792ba 0x3e401281fd0eb2) (w 0xcc0ed805d0c3a 0x176005814d004e 0x9c01080f10b81 0x105c3b440c780ba)))) (q (q (q (w 0x72072c8431076 0x60c18b85f7013e 0x2fe43a989690056 0x110412687710692) (w 0x1bac36f891f0ad2 0x1c1c2a888c911f2 0x2904408402b8eb2 0x1c1c4bd85510056)) (q (w 0x257402a402b8eb2 0x5340158781049a 0x257c0a1879c8057 0x1de412685fd059a) (w 0x534072802b1166 0x76c273875912f6 0x174374872b018e 0x1b0a015c0270016))) (q (q (w 0x23430b82350116 0x38468689f080ab 0xc2c0c182b70192 0x76c663861d116a) (w 0x22f445780270066 0x11dc085405d8056 0x221c11781db0ea6 0x23445788bd00ba)) (q (w 0xae00580270056 0x12342ef83770a25 0x1b202ec6e90e56 0xd3c02e87450976) (w 0xcc30e881316f6 0x2c0158003091a 0x8041628af680bb 0x246c26d85fd031e))))) (q (q (q (q (w 0x1e343b4824d07be 0x153c2aa8911029a 0x18740578be10a7a 0xc3e588370692) (w 0x1d64383891f12f6 0x154c2d784c4815f 0x93429e87750ec2 0x17f428b824b048e)) (q (w 0xd240a3867d004a 0x2bc30e814d0636 0x1c4c38381db0016 0x1741a787450eb2) (w 0x257c2fe405d8056 0x5343bc8147049a 0x176005805d015f 0x17f4126814d0ecd))) (q (q (w 0x31e0a387ab05ea 0x1f62072c0031026 0x53400540f997f2 0x3c453886148217) (w 0x275a095c3ed091a 0x1da43a98c8908d2 0x5561a7871b1066 0x1dc43b082f508a5)) (q (w 0x153c210860e82db 0x5b45268c8900ea 0x62e0aa834f0e36 0x2fe43da8ccf0ee1) (w 0x5540a3818b0192 0x394085812b03b6 0x2c01588f90dbe 0x17600580af00ba)))) (q (q (q (w 0xadc064822b13b5 0xc2c29e81830a9e 0x94c66388b500b2 0x8bc3ac81db0e0e) (w 0x209c41f808d115e 0xae001802b00ba 0x9340df4059823a 0x1abc33e80250622)) (q (w 0xd3c3a286330c96 0x2a012c8f90dd6 0x943b4405d828e 0x7a445a4025849a) (w 0x534012883f110e 0x24c02e867d0bfa 0x192c02c802b0016 0x1bac1a787450c66))) (q (q (w 0x10415b402591f2 0x3c407581e3090e 0x166220883e8057 0x88a02ec53b0485) (w 0x322403d843b0a76 0x257a057c83b0ed2 0x1ec21d822300ba 0x2bc17a81470ec2)) (q (w 0x1a044e4897b0016 0x42c3ac892d123e 0x42c4e48059004a 0x51c3d84025804a) (w 0x51c33e85ca80b3 0x2c013802500bb 0x1a840708d2a815f 0x9401380af117a)))))) (q (q (q (q (q (w 0x204c0638826804f 0x2a057c00b0006 0x17601280af00ba 0x1a742c6806b169d) (w 0x1b0c1ac80890bee 0x15435080ed01e2 0x2bc0ce805d011a 0x9e012800b004e)) (q (w 0x53441f89c90881 0x2e005802700ba 0xc8c18e897d0a69 0x2c40b882f10c2) (w 0x12e2005c003004a 0x2a3a012c11909be 0xbdc28180278912 0x17f202ac441058e))) (q (q (w 0x2e5c41d405d837a 0x2be2de851280d7 0x10440d58adf054d 0x1372063c48d0016) (w 0xcd2072c4410476 0xa24603410b920a 0x15240ce83ed06de 0xc2ec412b8c56)) (q (w 0x159409581558016 0xd419d412b8016 0x19d42ba418b8016 0x21c0e8818a831f) (w 0x5241d1800b03da 0x206c2bc84788317 0x3fc1fd84b70776 0x76c510892708c2)))) (q (q (q (w 0x247c3758c2311c6 0x1d9c3ac88f907ba 0x207c40e882b003e 0x69e00585ad0006) (w 0xb1c1658245035d 0xc4410984d90bd2 0x1f6c44c87b70ee6 0x1bc43a284f5106a)) (q (w 0x2c2d6834f0d4a 0x50c0ed81af8cfa 0x1f720dbc1a70066 0x842db41bd80c2) (w 0x6bc22f81db0043 0x3840db81430cfa 0x99444c41af834e 0x6fe3788a01036f))) (q (q (w 0x15e40d7861d069e 0xf7461141af8316 0x2ca0efc8b90ef6 0x143c3f988b307a6) (w 0x139c0ef847108de 0x247c146802103b6 0x1cac47c86eb0eb2 0x15ac5b940218dd2)) (q (w 0x2e542b988e3079a 0x1bc400584f50286 0x69c01981db069e 0xd04242853c83d3) (w 0xd24281849f06a2 0x25b444982f7058e 0x20d43ed88991122 0x69c01981db03d2))))) (q (q (q (w 0x1c4c383834f0e8a 0x8422f41e98eb2 0x6fc07081430cfa 0x69c0d7834f03d2) (w 0x13dc02a40218316 0x1561a786f10e8a 0x1f1c40f881d1056 0x3920c5c0031026)) (q (w 0x1fcc3d280e58592 0x5020d3c8431152 0x31dc3fc41af8826 0x21433e849701fe) (w 0x69c03080ed028a 0x69e47c89190292 0xa2c54784290399 0x110417b862f0baa))) (q (w 0x16241c282f90bd2 0x22444b688930396 0x20d444687db1132 0x1c1c1a787450e72) (w 0x1ba439587590e26 0x39b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995521522630702),(1,1523767),(2,9187564043220945027206),(3,1859771),(4,1085491219684065304),(5,1966266),(7,810742502202130478),(10,98967590600843),(12,98967590600851),(14,657604719695413264),(15,119309226369078),(16,9150621011632018317358),(17,3033037474736217297269997036726999103628779534),(18,1013430326776119453),(19,247617327739620395211049787426),(20,132503030833198),(21,1035947775492546675),(22,981886985630261383),(24,1085494516071153710),(25,8486488680434569732142),(26,1941675),(27,1080966727187955758),(33,123709487775768),(34,684626315781218328),(35,7708172398804647650946117236842525),(36,123159598211216),(37,8892123369431062618246),(38,70730646652354481600380956),(40,94018043199622),(41,15975704610680141635598),(42,36574249244892778742538274),(43,3689785713937504026653),(44,15101091868),(46,127005874421806),(47,75264524655616365983866994),(48,1035928528602734689),(49,321),(50,9150620989089882620001),(51,119858982232154),(53,108207347195509928664449062),(54,1711504762094714939),(55,1121499123834839191),(56,1121516168143847539),(57,13355960685452451438683),(65,614065412020182577873229930530),(66,84672462856327),(67,9731956782),(68,9597706286),(69,9597673518),(70,16107331696),(73,1925234),(77,74961887300266248299618363),(78,120406590759051),(80,1532018),(82,1117024664419745839),(83,824241198402494478),(84,6368958896100940945218756199923752),(85,126454038577207),(86,123159933231197),(87,8892398124747896619224),(89,856729468851422489244722987090),(90,684626311486234648),(91,1116978477548396592),(93,968354193495605302),(94,8523359635189950996526),(95,7969808675497787416712),(96,7464223873909382567507512227364898),(97,119857035821072),(98,4462655056206179551408873255616652),(99,616563661100768457776663380154),(101,74961924054142260064706606),(102,111230362932560310414999606),(106,264949393471234821048244518918),(107,14362787926),(109,47834259308566),(110,63144820784947778434625480429851336751),(114,106389161911783711886819353),(117,126458267099283),(121,70730425570687812417355823),(124,6937123870436884031633703570169878),(125,1597611),(126,450413291332935706),(131,70730646598310188976627726),(133,9187564043776002900144),(134,100953940049995807583772686),(135,436899746356256785),(136,616562146954643958604983836696),(141,986406528176316550),(142,1794162),(143,55313890630917853926514702),(144,98410317701146),(145,209463475404880),(147,436899193580371983),(149,1121523313291452462),(151,1035946125889323158),(152,70730425426549530570383374),(153,50031738830877),(154,6369256037377222894484793686614043),(155,522480784801194034),(156,1841990940500246534),(158,128657491705971),(167,166042362306595),(168,75264524655623515695046702),(170,1121523313292001395),(171,69521278227975674916429849),(172,80273610948643),(174,111233499189736339107340305),(175,9187532514180094312507),(176,2434166482744992814041768730624034),(177,873790146729820294),(178,5050916748231600545349192463335539),(179,873796743799586950),(180,747790745763099768247554531342),(181,911160140858074423098670972962),(182,65893209379972282623418384),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(188,12987516754064487088144),(190,8486322008206633984042),(191,614085967375047190423897047127),(192,107214464712872),(194,255045873156951779398740230154),(195,16617317566374991582825625049872089094),(197,9150593969143264731183),(198,56630687907854),(199,614091105900292548936405704750),(200,6752183937449973211223),(201,100616656707630),(202,10994750418568285085706),(203,1121499123834855559),(205,100616522227758),(206,127005875298350),(207,4206308041207732101162),(209,819747502366441519),(210,1035920284480225327),(211,614088990132336116208816103471),(212,8892384585907574980655),(213,1085491219483205826),(214,1121523315976618153),(215,569508639874088974503702847535),(216,100615851237423),(219,136354475475040),(220,3959808017),(221,36271944012020027274690594),(222,69521499593425204844478585),(223,15201234132604191703184),(225,123151744958480),(227,75264524556531677361709102),(228,963870385950040203),(230,614088990132507254641910349871),(231,15975704609030806839310),(232,132503030603822),(233,127005002620974),(234,1121520016837673154),(235,102815948431406),(236,579425459885146873213295001647),(237,14362820694),(238,111230030895666729744859183),(239,9150638982044693831767),(240,102815813951534),(241,8043748798918967836787),(242,129204093018158),(243,896339319089546933522122850346),(245,75264524637596469849096238),(246,132502560841774),(248,74961665939322517894914128),(251,6774572423133787505701352387002382),(253,1117024664419754081),(255,59488916139414708975993103921627643944),(257,1711434386572673083),(258,131956428898385),(259,103915459821614),(260,8265123232005696979002),(261,846826250805483333048840445974),(262,247613398103517349159771635746),(263,1121528813870252205),(264,1085481872090595501),(265,544998783004925981),(266,72845344643625127272333452),(267,127006680727599),(270,3288653839),(272,8892366574258851520558),(274,12282282119),(276,97318255845422),(278,94019452526638),(279,968374534997434414),(280,8670843513586311372846),(281,100616858042515),(282,96768164479022),(283,93469629595694),(296,842268247806033966),(298,132503030800430),(300,995413729243398294),(304,1666395090622799925),(311,7158160957199126675594),(313,118209782390931),(314,1121528813870399702),(317,102816619585650),(318,120411020517523),(319,8892172917275247042606),(320,56826413423925238221193362),(321,1116954836840751151),(322,1121528814205984817),(323,98967590625448),(326,981870490338205784),(327,123707540848656),(329,819741454247182390),(330,517972787597107287),(331,14429937710),(332,1013431426891710658),(334,1121528812863643852),(335,6973711529760827613230),(336,1117015867454496920),(338,1117019708764987439),(339,9187514500331140153544),(340,7584096344),(341,6936868843000473018281953585455155),(344,6899906536868456743062),(350,130875075378813523744383023),(353,70729023460508926341382190),(362,1117019163975417902),(363,30225064172451617707278351),(365,69521499751034146553266263),(366,8265123215508995792923),(369,72844680538322124657705006),(371,544998783340470301),(373,1058472368484212782),(380,517972784979550255),(381,1711431637256331309),(382,136895707701277),(388,12685099164),(389,517972787932479526),(394,12987624804721416216663),(396,2121223767992764310939437550431490912765405526086788464646),(397,196828017123363),(402,1450044),(404,614085967375065207023912886330),(408,15839617219),(409,72543814282076662012780625),(411,1008924524165546080),(412,9187564043223227007144),(414,8486511197880870289497),(416,517967839459205205),(423,413),(424,1630361895557636173),(425,1085462629361762350),(426,12765628837499559452698),(429,8486475169636829028506),(430,981884780835110966),(435,67707741807527895889616983),(436,1121528812326428718),(438,1540314091594899526),(439,15705333875),(440,136895707963451),(442,1121528813870252208),(443,16711819465),(447,8597218666330316947502),(449,539785382701146987553343856721),(452,58829979230234),(455,508965587939205137),(458,13691871370),(459,128656552321162),(461,284758551601791844287768707086),(462,2028471242300452216018334853971974),(465,16644489368),(467,6510305360),(468,203417369485362),(472,8264825971336050040848),(476,13355929156955450859567),(479,16644841654),(481,1585320400987488281),(482,968376736504045703),(484,85216178167858),(485,183623408467982),(488,123157517369440),(497,58829979648070),(498,8264843991236346036270),(502,837770147347193902),(503,193521630584923),(504,86321730248750),(505,9187559539073776672883),(507,1008927826593251472),(508,1837523629186318408),(510,247614305093047990154204168202),(511,1117015867520909405),(512,12282126450),(514,9187564044321865908271),(515,7708172398803540567059825733099544),(516,569508639874070957905364803631),(519,134704403030131),(521,569508639874070957905968783407),(525,1062963870932803631),(526,9187559539073843781747),(527,7018293122932747845498288541982746),(531,282280555386464868729455443995),(536,648596970684858415),(537,571986937915110026545426489390),(538,6510313560),(540,69520097640894296629338159),(542,959382731724595378),(543,463901001343385614),(544,483376),(545,106394327545113236149641304),(546,70730646931578211273465906),(547,351604291002770912147912638490),(550,136349912072220),(552,1540279456911474710),(554,166029410197518),(555,871582331471207838678326116464),(556,9187491977384731058291),(558,8634085152665811779610),(559,74961665939322519102947388),(561,136905372663977),(563,9150666047630171619382),(572,36574249298940924825182299),(579,69521278376613707965841523),(584,136905372655817),(587,9150422815862736822330),(589,296761785104262134830914751935056557793395),(591,1630361895557357613),(593,74961702841849758124474568),(594,6510313552),(595,74962293200719306162569384),(596,1103481976277581939),(597,1558296054712647754),(599,1558296054712582170),(600,1558295504352788506),(607,193520556793933),(612,136904768389235),(622,106389161911775465079848985),(626,7261719197535719403374964743430247),(627,1666451723256750181),(628,1080992568462647392),(630,166029410254865),(631,5387097863744825712655),(633,63778184716348),(634,12987624806370683658327),(635,193522167455817),(636,129665780637790831972638742),(637,1711429987989159965),(638,1585399024860274776),(642,193520556802136),(643,193520556802128),(646,4206339588945447665711),(648,15052993577442018517068),(656,111829881547431942942285874),(657,1008906931710722094),(663,1837523630058856473),(664,9187523502031762809013),(666,1040455772025577518),(674,69521278381153046150840435),(677,972895731307700371),(683,517972787999858726),(684,13208413748962376736809),(686,1053928080953532491),(687,106394622720074104972984378),(688,72543851193611646823170163),(691,1360184397399375886),(692,12282028078),(697,9150422813663176695866),(705,6862891423489994793018),(707,12987624852547017867351),(711,981863890114289680),(717,25502195772),(720,277331515939561726010775109666),(724,1837662170134642785),(730,856722215074679958388804870170),(733,856725237611053799005921927194),(735,13208332681418425901071),(743,132505111232683),(744,60154706502206480238678345944538562585),(753,117277610963816738579562513),(758,106394622792134997813502039),(759,106394622720040015951429729),(760,102264849834042),(762,698121170335785047),(763,129203757473838),(764,8560329705972183662639),(765,7157994304219489812526),(766,491568),(767,8523413684433464639535),(770,544988887400538172),(771,7158129427602614665262),(773,1058448727910498350),(774,80273945772048),(777,8633913992795328397358),(780,96767157788718),(781,873797843311255598),(785,102816149495854),(786,1040432130646196270),(787,856725237389530740534217719834),(793,432),(794,127008022913070),(795,873798944836337710),(796,1035928531555909679),(798,1085468126920122414),(800,15089887040847405711394),(801,1657386792460615728),(802,3449191),(803,84672462807086),(804,873798943158386734),(805,3547451),(806,1085468126852767790),(808,102814404665390),(809,3514641),(814,50583642456090),(818,127005875183662),(820,75264524655623515695136815),(821,842273746773524627),(823,3186983),(825,8080642278821190549639),(826,132502762119214),(829,3350827),(830,12483526717),(831,84672664100910),(832,131951059501103),(834,1040455773099319342),(835,3547439),(836,1085458779393343534),(837,118209782169742),(838,8486322022506594091054),(839,118207835856942),(840,7158178967747667476526),(845,32989308665882),(847,1414189110826254383),(849,80273610948709),(852,1548336),(855,3547457),(859,1121528813870080169),(861,1035908187906162790),(863,1040455773099180175),(865,1080944184179867760),(868,136901748514982),(870,3514703),(874,702641815480746012),(876,1585333595798208599),(877,3449175),(879,3514711),(884,420),(885,3514715),(887,1116972981198831736),(891,1053922586415644778),(899,3481959),(905,3481963),(912,50032745693198),(917,3449203),(918,1504255606821888014),(921,873796744135131270),(925,968374534997622918),(927,1121528813467541680),(931,66528171753532),(932,32989308600346),(936,1085496168627699915),(937,517970588104065111),(938,7785513052),(940,424),(946,12282175539),(963,684627416971264024),(969,481941791085092944),(980,13087727702),(996,819735405792378934),(1004,981864992377716826),(1006,1008886590141939808),(1012,58830046847058),(1016,1035946675981140168),(1019,393245),(1027,12618090910408166268950),(1028,8486466123397393989648),(1066,12618090910408166268998),(1080,1121528813870096557),(1121,1121528813870399686),(1125,26391433527310),(1129,102814740168732),(1133,1080966725309087856),(1136,416),(1137,6510280784),(1144,1657386792527921199),(1148,428),(1162,963850593868234838),(1163,6715272446999947296814),(1164,3514721),(1165,1504258905759424519),(1167,3481935),(1168,100615448510488),(1169,14161469587),(1171,12323397936965328486480),(1177,463901001410535438),(1179,9150593984536427307062),(1183,3959832618),(1185,136354475720800),(1187,7158160941804285935750),(1188,102814740168794),(1196,12987489696179685089360),(1197,63779392733266),(1198,3959816221),(1202,128653330300989),(1206,8634112177563386011744),(1212,1035907085978312785),(1213,3481969),(1215,123159933321309),(1217,11585037195888474431514),(1221,963870386017198219),(1222,11142315338119445266446),(1226,1666398390298755122),(1227,14564253847),(1228,26391433527334),(1234,8486511180284925698087),(1235,1121528813870399654),(1239,193520556769297),(1240,7583793169),(1243,3416427),(1245,100065759854608),(1246,1504258906229702670),(1250,13208918158718316372038),(1252,131951059410991),(1255,827016490278295077665666449422),(1258,7583793199),(1262,12322888965331752198158),(1272,56630755123222),(1273,1657386792259428400),(1274,53332421525578),(1275,1121520016703504534),(1276,1080943082922696719),(1278,2028466291749516060052333485178886),(1280,12987624840456081375329),(1281,6510280733),(1283,6510305368),(1284,193521630584924),(1288,4464630033127347781692),(1290,96768432914478),(1291,96768431890447),(1297,9187577558973267255464),(1298,118761685926023),(1317,963856092365594704),(1318,508963388580306958),(1319,106391228167839785646039128),(1323,614085967264501865862003212471),(1325,7302553858654636807934968194465862),(1329,1121528814205984976),(1334,981886983818403975),(1337,12282150963),(1341,4243233078744013266991),(1344,2028466291749552949036331521163270),(1352,1008885487811043375),(1356,50180425894264476946820393908281098274),(1366,972895730301067417),(1377,517964540790104090),(1380,136903627784393),(1381,15975704609030874193934),(1384,15503646855),(1385,1121523315238314134),(1389,85771571437656),(1390,136905372786904),(1391,136905372664009),(1394,136351925338170),(1397,7748470262960195641433),(1406,11585037213481465929757),(1407,1008925627972501600),(1410,136355549462640),(1412,127008760782983),(1413,1035946125889290374),(1418,981902926401323098),(1421,1360113478899384337),(1422,1053941280395296874),(1424,7248511035),(1426,123155772080189),(1429,175929444130845),(1431,1842038774759399458),(1437,1085496168627437740),(1438,102814606057614),(1441,1040455773099180166),(1446,1008891537675518010),(1450,9150593952648576835612),(1451,9150566928848098377817),(1460,12765664862997775466522),(1461,968374534997680271),(1462,968382784086392978),(1463,118210855911559),(1464,119857237205085),(1466,873798942822842414),(1468,56826413423925238221193367),(1469,8634112154473641828406),(1471,123157516910617),(1480,873798942822842502),(1482,1117015867252736089),(1483,1612345848116207654),(1484,131955691233424),(1486,986394982230483078),(1487,136905372786883),(1497,12550856851),(1498,1504261105521393678),(1500,1080963972637270070),(1501,1116971880478548015),(1504,10334953487),(1507,702640713217220636),(1518,873798944500670602),(1524,9187564043226314358984),(1525,1121523862846480534),(1526,107212048482320),(1531,846818694760842776950768074774),(1532,12618090917005437362198),(1550,1116992770998689846),(1553,66526963753040),(1554,465522895143708307142464802077541291606022),(1560,1612345298024849446),(1565,206716307021912),(1570,1008926170479853643),(1571,67707889381477186628796509),(1576,175929444237359),(1580,16711065689),(1582,32438747373585),(1596,282280555275775397087943393307),(1603,1085497267669303441),(1606,119856968712247),(1610,13355924648408021164079),(1611,59487618127104029553023029330987278423),(1617,1711431636585504828),(1621,6510280721),(1625,1053962166686457949),(1630,108203104088588605979025455),(1632,777501306706093033125370069039),(1637,126454307012669),(1638,1116978477548707933),(1647,8117553796212875042955),(1654,199027308847139),(1657,1040438178832597130),(1659,1116971880478531599),(1665,1504317181419773966),(1668,8486484144393913065499),(1669,7158178974346951868550),(1672,14429905074),(1676,9150666047630171045977),(1680,118210050842771),(1683,684627416971264121),(1684,203417369329699),(1686,1116995522328051832),(1691,8486470648441659875462),(1693,85772108505116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c47182c70045 0x8fc1ee82cb09da 0x194c41b876900f6 0x8e319868711f2) (w 0x7a63bd8c5d0f79 0x1d8417a8a7305b1 0x1a1c0f481cb09da 0x5a20f7c6330c96)) (q (w 0x50c2b9416999ee 0x4640d741f38b06 0x3407681f303de 0x7340d3816900c2) (w 0x62c30e86330d0e 0x2b436c41a78042 0x11c0a287c2815b 0xd3c3a281db015a))) (q (q (w 0x1bac01586330c96 0x2b60c588f91232 0x3744b68c951125 0x1a94005883510fa) (w 0x1d64389834f0e8a 0x76c18a81be81bb 0x24641a7818b0056 0x2b606e80ad11f2)) (q (w 0x2b206ec38312f1 0xe8a010c021034e 0x21c0a48689033a 0x11f410640ad8016) (w 0x91426882c7099a 0x110447184a50492 0x2074415876707ba 0xc40987c7103e)))) (q (q (q (w 0xdbc31a86848317 0x2b40c5861d034f 0x42422340ad8042 0x1eac24082f50986) (w 0x2074415881b0f16 0x514344819d1026 0x2c00180870292 0x13040918ca28317)) (q (w 0x206c1ee8c1d05ee 0xc409881d0ece 0x2b442fb84328247 0x62c09181a7033a) (w 0x154056c021015a 0x204c3e3881f103a 0x34ea02ac0031056 0xe5425c412385ce))) (q (q (w 0x9f420c82a104b2 0x3c408d809d1722 0x48c666409d8292 0x2e540db8497086a) (w 0x2b440a28149013a 0x1d9a010c02100aa 0x27600188130372 0x34441fd825d1329)) (q (w 0x13d456d81db15d6 0xd3c37880e10286 0x1dea08dc6e90e56 0x60c565898d047e) (w 0x3c434582b700ea 0xb343af41238d0e 0x48c0ed8c2307ba 0x46c2f781190c3a))))) (q (q (q (q (w 0x7cc1a786330de2 0x6e43c0409d813a 0x2b4010809d1086 0x20d40dc8772813b) (w 0x2b4010809d0237 0x2760a483288043 0x2d543c2879900ad 0x1e0a091c48116ae)) (q (w 0xb343c2879500ae 0x1ce40a481231876 0x840a2809d069e 0x1fcc041888a80af) (w 0x27402b80839152 0x117a02bc021028a 0x15c41a87b705ea 0x6fa02bc021028a))) (q (q (w 0xd3c02b818b8286 0x120401141a78042 0xf7408f40239086 0x5b419f807b047e) (w 0x48c0ed80e1155a 0xa34011846908e2 0xa340118083023f 0x15401080ad034e)) (q (w 0x2b402b811b00ae 0xada011c14d0043 0x3c420484130ce6 0x13640ff85a080ab) (w 0x17a4109866f0c5a 0x1d7c0ed85e3048a 0xcc3cc879d0f0a 0xb2c1668ae51a76)))) (q (q (q (w 0x19f42fe805d058e 0x1d6435287450e0e 0x8c2d68003069e 0x2c0a583a3028e) (w 0xb3405a40578042 0x51c011867d0bfa 0x15e010814b00ae 0x296c10e83d91379)) (q (w 0x187445c85170616 0x19040ed83490e1a 0x91416280331166 0x17448f87070492) (w 0x22a42d6875912ba 0x1e9401187810fe6 0xe8c0a387c305ea 0x210c010800b0296))) (q (q (w 0x8fc05b405d80ae 0x210c3c0805d028e 0x8e010802300ae 0x2b9202bc1470041) (w 0x192c166814b080e 0x23e437580570c66 0x84011834f0e8a 0x192c37580468043)) (q (w 0x18cc47c87c30e8a 0x840118057069e 0x1ec11f80528043 0x1d82011c76915ca) (w 0x1a1c27687710266 0x9ac49f40478c66 0x7041a883f90272 0xbac3468b7b104a)))))) (q (q (q (q (q (w 0x3a43e48917009e 0xf0c23f81db124e 0x246c21681430f16 0x1d9c1ee88e3094a) (w 0x207c3e38293028a 0xd3c3788823003e 0x1c4c48f80031026 0x46403840538eb2)) (q (w 0xf0c0ed868f144a 0x1e2c0a2876707ba 0x1bc4029800d0286 0xc40e801f069e) (w 0x27743ce40538256 0x17443bd40578ebe 0x32ac3b487750ef2 0x148c02b84730636))) (q (q (w 0x19240a08075128e 0x1c1c48f85690256 0xd3c37887590e26 0x145c2df405d8042) (w 0x1e7c02b84410692 0x76c3cb878d0f3a 0x60c220806a8107 0x285411b854f0472)) (q (w 0xfec66f80690ea2 0x10d422883cd0976 0x1bc400584730786 0x1b7c3ac8707069e) (w 0xfc4064808911f2 0x150c0c18612815b 0x25b422083490472 0x20c05688351122)))) (q (q (q (w 0x247c383805d0cea 0x46401981db0eb2 0x14c0a1812b0c3a 0x514010800b028e) (w 0x3c469b822e8067 0x51c02985690256 0x3741e1405d8042 0x50403a805708e6)) (q (w 0x19244a385230226 0x14c2b48143028a 0x247c1a786f103b6 0x51c09580330eb2) (w 0x1e72029c05d0042 0x23e2041c79517f2 0x2fe443e40ad89f2 0x20c056833d08e6))) (q (q (w 0x1b7c02983f10192 0xcc02e81db11f2 0x840a3812b0286 0x50c072878a8067) (w 0x1f1c409834f0de2 0xc0a3881d103e 0xfdc06240538066 0xce410788710092)) (q (w 0x6640a08beb00b6 0xadc08a856515a6 0x514078873b0812 0x27c202dc1b10016) (w 0x1763c386bb08e6 0x15a05ac3b11011 0x2d403d83dd0786 0x247c1a786f1028a))))) (q (q (q (q (w 0x4c205ac1db0eb2 0xec443e807b0c3a 0x22444f88bf9028a 0x23e406486df016a) (w 0x16c0ed81b10812 0x1242508614816b 0xdbc2c58a6306ee 0x2d42b2814504ea)) (q (w 0x2c0a3814300b6 0x12601980530042 0x1de41d887530ee1 0x16c03d81ce80b7) (w 0x464015863303b6 0x51420981410286 0x6c40248ad101da 0xce0a3803300a6))) (q (q (w 0x1b401783430739 0x14fc2ea853d0b12 0x41430e8b7b104a 0x70409987491036) (w 0x18542f3854f06fe 0x1c1c389872b0c22 0x1d6437482390e8a 0xbd441185fd069e)) (q (w 0x207c00f87ab0256 0x7e00188130f8e 0x59c3dd84e50f79 0x2b6c32382fd08d2) (w 0x15a430e8b9d0be2 0x38415a82b70292 0x7c33287590e0e 0x18ba017c0210066)))) (q (q (q (w 0x18442f3897f0cfa 0x1d14017828d08d2 0xcc0a58149069e 0xf24323402f8042) (w 0x20d43db87dd05ea 0xad412e802f0a46 0x7c2b480e10296 0xf92017c0210066)) (q (w 0x3c41178b0b0172 0x2e7415b40498ad2 0x84019801f0ad2 0x7b40e885ce80a7) (w 0x2c5258367079a 0x13fc02481db09fe 0xbc0108033003e 0x7944b6854280b7))) (q (q (w 0x8e431b8a150306 0x1d6404485fd0e0e 0x76c3ee82f50692 0x148c41a87b71122) (w 0xcc00f85690092 0xbe02d802f0042 0x152c00c81ab038d 0x2c117848d04e6)) (q (w 0x84019801f07da 0xe5c1d782148093 0x8cc49182990972 0xadc11c822d0e7e) (w 0x191c0a089470bfa 0xbc2b483ed00a6 0x2c33e83090c3a 0x14e0198021003e))))))) (q (q (q (q (q (q (w 0x171c25c843d0355 0xabc14c803500d2 0x8e431b873f142a 0x4fc33a800f0bfa) (w 0x19f402986490276 0x7c1f6800b0612 0x3e01780210066 0x1ac34d8b971a11)) (q (w 0xad40c1854f04ba 0x17f411c86370216 0x2c019801f0cfa 0x843ac870703b6) (w 0xbe007802f0092 0x39c33e82310bf9 0x84019801f005e 0x84095800f027a))) (q (q (w 0xcc17e87aa801f 0x7e00180211026 0x1d9c00f814d1039 0x1eac17a85fd047e) (w 0x3c01980031026 0x18e414d8438803f 0xbe00584630c22 0xbc234843505b5)) (q (w 0x18744bf802b03b6 0x7c0758054806b 0x25b46184049801e 0x137444840539122) (w 0x9744f8879d0752 0xadc15980c901c2 0x1eec1a4804c80ab 0x1345018052809b)))) (q (q (q (w 0x11a418d80550306 0x17f411e823b005e 0x1bc402481db0cfa 0x1cac3ac8707069e) (w 0x3c00f80350dd2 0x2b2024c0210066 0xbc15b84690192 0x97409a869a80a7)) (q (w 0x13406482f5056a 0x11a40c18209015a 0x18cc325802f00a6 0xd4024802b03b6) (w 0x7c010800f0066 0x3c406389f6806b 0xdb2024c01f0042 0xbc1a481ef08d2))) (q (q (w 0x17f411f87790ed2 0x187402481db0cfa 0xd400f8033029a 0x3c01088f90dbe) (w 0x1362d185c68093 0x1014035802d03dd 0x11142f3860f0a9e 0x32415a825d009a)) (q (w 0x7540c180ad0356 0xbc0298469092a 0x76c33e85fd0472 0x1d6438380490056) (w 0x8400780330016 0x159a00fc035003e 0x1a1c345816500ea 0x60c5ce853101e2))))) (q (q (q (q (w 0x269c46182750c66 0x1594007861d06de 0x2c00f802115a2 0x19f41928164801f) (w 0x2c2b280f117d6 0x84019801f02aa 0x17f42c582848057 0x2c33e813d04ea)) (q (w 0x7c0aa800f0056 0x1812007c0210066 0x47440d84c105ee 0x20740018813001e) (w 0xefc00fc0031056 0xae007811c8043 0xac0a2834f0315 0x1a1c08f8168805f))) (q (q (w 0x26c04e40338c66 0x29b45b74035805a 0x11941fd80b300c2 0xd4146846908c2) (w 0x12607888f90dd6 0xb7417a81211a21 0xbc02488350f6e 0x62a024c0210056)) (q (w 0xac2af809b005a 0x124010834f0de2 0xb401a84f4805b 0x841a786f10056) (w 0x1e5a016c04903b6 0xbd4166869b0eca 0x20d401787b705ba 0xac010802d1132)))) (q (q (q (w 0x63a01ac147005b 0x18dc2008b750326 0x24c33e85fd0472 0x3c01080350016) (w 0x7a40e580468093 0x8e0a686330046 0x24c01580350092 0xb60078021005a)) (q (w 0x2c016800f0061 0x24a018c01f005b 0x5240914035801e 0xcc6608435013a) (w 0x18cc325803501e6 0xac00f802f12fe 0x1304087401f8062 0x20cc41e8769070e))) (q (q (w 0x1eac0848388805f 0x51c00f4031828e 0x8c01680208067 0x8408e80930066) (w 0xdc400fc00f003e 0xac40d881d1026 0xc440d40218006 0x209401088130056)) (q (w 0x31e2010c003006a 0x11fc23d8473079e 0xe9c4fa86eb095e 0xe1c3c684c1140e) (w 0x20cc0a1883d11f2 0xac0498837106a 0x19d45ba4023801e 0x110411c82c30802)))))) (q (q (q (q (q (w 0x3c049802b00be 0xb600f800b0042 0x51401740238046 0x20d4007802b0126) (w 0xbdc2cd819e805f 0x57c0e5834f0e8a 0xac0498003005e 0x8e011800f003e)) (q (w 0x20cc1048c5909e5 0x19f4015801f106a 0xb6016802f8046 0x19f40af859b0a19) (w 0xb41a78745005e 0x3c04980030046 0x52011c02b003e 0x2dd200ac6750c9a))) (q (q (w 0x24c02f80150802 0x7c0078021023a 0x1dd4054401f8016 0x8ec11f864b0396) (w 0x17f431981e90366 0x17f411f828e8043 0x8c0a3867d003e 0xac0a680208057)) (q (w 0x3c00f80930006 0x3e01181470cfa 0x8e41ee8a171379 0x7b43d485fd17da) (w 0x21643ac891f05ee 0x44191800b0a6a 0xc40b80fb063a 0x7e007884f105e)))) (q (q (q (w 0x76c06480e100b9 0x4400b801b0e76 0x860078003102e 0x4401084090239) (w 0x205c00f884f0036 0x293a00fc003001e 0xd3c69386f10286 0x7c5cf886908e2)) (q (w 0x44005873b03b6 0xc40b801b002e 0x20ba00fc00f109e 0x21a400f884b06e2) (w 0x205c427801100c2 0x24a010c003001e 0xb34490884b0322 0x845cf8869003e))) (q (q (w 0x4439d81db0016 0x3c40b80170036 0x52402340238006 0x8c42e81cb0286) (w 0x2e7c29a88691a4e 0xc8c005801f0042 0x6c00b831d0022 0x3c4178003102e)) (q (w 0x172450b8d02803f 0x1d644ae891f0472 0xc7c19080250f62 0x7c005882f01f6) (w 0x4439d81db10b2 0x3c40b80170036 0x52c69340218006 0x5c00d8011003e))))) (q (q (q (q (w 0x2172011c00f10d2 0x187408e8021138a 0x205c39d81db0692 0x6c3ac87070006) (w 0x7b45f68859002e 0x3c008800b01f6 0x12ec0578bea8043 0x60459080c908d2)) (q (w 0x16942ca8bf90ea6 0x76c41783310126 0x8c47c86df0e76 0x5c008801b003e) (w 0xc40b863d10b2 0x8442580fb0016 0x2442204023801e 0x21741c38793031a))) (q (q (w 0x2fb4010884b0046 0x20bc07d800b03da 0xc40b873b03b6 0x216400b80110036) (w 0x127c0c24021801e 0x47413185170616 0x260c34f81050202 0x1874012885d0f62)) (q (w 0x20bc429831f0642 0x205c39d81db0692 0x1c4c319864b0006 0x4400d801f0eb2) (w 0x840078859002e 0x2fe406484088047 0xc40b873b03b6 0x4400d88f90dbe)))) (q (q (q (w 0x212c0108859002e 0x162015c00f0046 0xac049885d15fa 0x192c01080231096) (w 0x7c007882f0c66 0x2a6408082d68043 0x260c0e5898d05f6 0x1ec442e85e905f2)) (q (w 0xc84012861d023a 0x20bc42987cf063e 0x1d142a681830a6e 0x18cc3258687069e) (w 0xc741918535003e 0x2e7c4348003102e 0x8e007800b0042 0xcc404985950405))) (q (q (w 0x21a41a78745105e 0x3c0058021173e 0x13bc11c8c86804b 0xee44c689990b2a) (w 0x212c012885d0396 0x1d6434387130046 0x14d42a681830c66 0x205c417801f0042)) (q (w 0x4418e80170036 0xc005800f0646 0xa005c2d10007 0x9c4001400f8c42) (w 0x8613b8002803f 0xa011c61f0005 0x4b4001402585d2 0xb609480028057)))))))) (q (q (q (q (q (q (q (w 0xa017c2e50005 0x4940014031822e 0xd617680028067 0xa023c0a10005) (w 0x75c001404984f6 0x14e0f08002809b 0xa02ac2790005 0xc1c001405985c2)) (q (w 0x1764a4800280b7 0x2d3202fc66b0005 0x2db400140618016 0x1ae59e800280d3) (w 0xa036cb790005 0x182c00140918502 0x26e31180028127 0xa04ec2510005))) (q (q (w 0x194400140a19a42 0x2b65d980028153 0xa057cd2d0005 0x236c00140b391a6) (w 0x2de35b8002816b 0xa05cc3c50005 0xdc00140c5853e 0x31e3648002806f)) (q (w 0xa037c06f0005 0xac400140dd85c6 0x39e13f800281cb 0xa075c2d50005) (w 0x1a4400140018002 0x2e005819481e7 0xa07dc2210005 0x32c0014101852e)))) (q (q (q (w 0x2f605e80028197 0xa082c1970005 0x1c00141099a16 0x209c4d887668007) (w 0x225407e87be800f 0x31a085c7eb1142 0x6f4377410f87e6 0x4565dc835c8227)) (q (w 0x45e07d837f1675 0x466296852b0ea9 0x46e40d82c11115 0x31a08ec1df10e9) (w 0x11e445c411f845a 0x4841c389f48243 0x17b42d6811b0806 0x139c1a786f101ae))) (q (q (w 0x46e01186e90e56 0x100c15541218202 0x21f444983490a42 0x1cac090881d1122) (w 0x8c06b86e90db6 0x4860238101001e 0x172091cb950869 0x49607f80b30712)) (q (w 0x4a6076808b0281 0xd543d9412b80ca 0x392096c87510d6 0xdc073823504aa) (w 0x1bac09681f107b6 0x22c0cd809311f2 0xb4019811301da 0x40409580ff0062))))) (q (q (q (q (w 0x14f4301895a8127 0x145c38384030ea6 0x21f44498759008e 0x39643688910692) (w 0x3c04988990046 0x55a049c1210202 0x12c05f40e788e6 0x12e0798229050e)) (q (w 0x12c08b82390fed 0x8145e380fb06d2 0x25fc23484a5079a 0x21c02b814315b6) (w 0x1b34049814100ea 0x3c01180e711f2 0x1aea025c10101ae 0x3cc346808901f2))) (q (q (w 0x12c064808301b2 0x23e436f80d701ce 0x12e023800f0202 0x11c02bc0e70105) (w 0x22c33f81410192 0x35c47c804b0dbe 0x15a025c00f0202 0x1e5205fc0c901be)) (q (w 0x2b0c061c3dd0186 0x35c073897f094a 0x12c01880ff001e 0xc62025c0470202) (w 0x33c06883650682 0x1fa436686eb01a6 0x23e44b680db07c6 0x8c20187531126)))) (q (q (q (w 0x21f43ed888d103a 0x12c02388910692 0x35c0498601001e 0x2f740a0404b8202) (w 0x2dd2067c053023e 0x1aa401a40d1815a 0x26c037823901b3 0x26e06780d10152)) (q (w 0x342049c0930096 0x12c04980cf805a 0x1eac18183108097 0x18e0318093828e) (w 0x1bda068c3bf0095 0x293436140db992e 0x1d4045860d0d76 0x44e15f804481f3))) (q (q (w 0x45e080898b0151 0x20c11c82bf00c5 0x5042fd80c90c32 0x3c47c86df01ae) (w 0x47e02581170202 0x35c0a5811701f2 0x79a07cc1010096 0x3240e08083057e)) (q (w 0x1b7c08bc1410d1a 0x52c3ac871311f2 0xc42090c10101ae 0x18cc35782bf0222) (w 0x332c03989ce8223 0x1cc088800680e7 0x48403a8107028e 0x53407c800d011a)))))) (q (q (q (q (q (w 0x1d6438988f90d9a 0x35c0688023001e 0x1ce023804b0202 0x3e6079830d0121) (w 0x12c0a5811f008d 0x22c30d80f8820f 0x3ec0258147020e 0x45c06b408b80e6)) (q (w 0x1d6438988f90dbe 0x8406c40f98202 0x7ac00c82390452 0x1d408680fb06d2) (w 0x52c045800d01f2 0x23e43668073008e 0x344080804b001e 0x15745b440198046))) (q (q (w 0x1bac64680219586 0x189c0a5807391f2 0xc407f804b01ae 0x6401588f90dd6) (w 0x6602381010046 0x22e062805b04b5 0x129a068c19b02c5 0x36617785fd0472)) (q (w 0x3cc0a0822d00bd 0x64094805317ba 0xc44166804480a7 0x52c01b803505de) (w 0x18cc357804b029a 0x11602980eb0032 0x2a404482af046d 0x4a402980450212)))) (q (q (q (w 0xbc13740458032 0xbe016803301a2 0x2452025c0ed0571 0xcc01680af01b6) (w 0x8c3ac8707044a 0x2e4201bc0370202 0x34401b80490096 0x64022802d0066)) (q (w 0x8c06c8034806f 0x6401b80530c7a 0x7c00a8108808b 0xdc00c8129008a) (w 0x7e00c802f002b 0x12c02e841f1229 0x23e4375801f01ba 0xb4019802301a2))) (q (q (w 0xdc023801501fe 0x6404d81010032 0x284200ac019019e 0x1eac49b881d09aa) (w 0xa410840199056 0xbbc19280c4803f 0x2c4303402f8122 0xddc5f4816500da)) (q (w 0xce410788710052 0x11c1b78151016e 0x11a014c0150046 0x5402680378196) (w 0x1260bd8036808b 0x50423382c10001 0x514045806d028e 0x117a025c1750202))))) (q (q (q (q (w 0x24642f68053964a 0x12c06b800f11f2 0x1141df8101017a 0x540248047002a) (w 0x1340e98170808b 0x126019802d002a 0xde00a8045006e 0x50c2dc895909d1)) (q (w 0x8140468179049a 0x23e448c8145005e 0x40406b834f0e36 0x21c04e402f801e) (w 0x225427d87b6808b 0x8144bf84a51126 0xd3c3a2800f005e 0x2e6424a8458805f))) (q (q (w 0x3241058c8c8097 0x12c207849b0c22 0x1c04481710296 0x3c1778059040e) (w 0xbc0a388f90dbe 0x11401b81d30046 0x5ec0ba804d0092 0x12e00a8101017a)) (q (w 0x1e00381130bf9 0x24c6468ced02d5 0x52c0038965061e 0x51c0258091011a) (w 0x1a9438d8713005e 0x8c007834f0eb2 0x5d401b86010a6e 0x1140bd804d0092)))) (q (q (q (w 0x11c00a8101017a 0x16c1608018800f 0x4dc033401985de 0x17a400c803504ba) (w 0x400783bf01ae 0x40405e804d06a6 0x2f40bd80490052 0x11c0038101002a)) (q (w 0x8c1b786be8003 0x40405e804d0c4a 0x11c00a8001033a 0x1e0b588ac8003) (w 0x10fc0da81c502c1 0x9a406a40159266 0x542f485590bae 0x1ba43958261087e))) (q (q (w 0x32f40c4830b06c6 0x9a00ac7590e0e 0x13dc18787470b36 0xd3c3a288f91232) (w 0x2cbc2fe4019858e 0x23e448c85a90032 0x14ac47888a08033 0x19ec28840278a52)) (q (w 0x18a400584e9086a 0x30454c81530b3a 0xc044b2877b10ea 0x2754120829102d6) (w 0x9c31986870c02 0x2e000834f0e36 0x31c0d281770839 0x5dc26440278002))))))) (q (q (q (q (q (q (w 0xa60638405034a 0xffc44585f500c9 0x12aa017c87b1132 0xff454081f7073e) (w 0x3bc04240378696 0x1261ab81e2808b 0x421887330281 0x2fc5bf80828097)) (q (w 0x13647c86df0192 0x1663618b2b0da9 0x25941e58a091889 0x2340a08c5100ea) (w 0x17fc19f805901d2 0xdbc000800f12fe 0x1abc47c89190d9a 0xf6c3d040598c66))) (q (q (w 0x77408a84a5057e 0x17fc4cb86150a9e 0x5040a4800f12fe 0xd3c38d80590102) (w 0xdbc02281450002 0x68a02cc0d70046 0x50202dcb43035a 0x202fc0810392)) (q (w 0x1124011836f00b6 0xfc2a6405980b2 0xdbc02c8085007a 0xe9c58a403d8046) (w 0x10c40a0800f066e 0x56c0dd403f8002 0x232c4cc83d113f2 0xd202cc2051392)))) (q (q (q (w 0x16430881c10952 0x16630080e3132e 0x118423489af15fd 0x5e4177807100b2) (w 0x81447c89190d02 0xfc009800f0bfe 0xf410280010a6e 0x1a201fc02306de)) (q (w 0xfc006835701de 0xfc1b7805a807f 0x1e8202cc0010046 0xafc06f81dd13e6) (w 0x17e40a0854f019a 0x1c6c02c81ad1612 0x8c1b7803f069e 0xf6000803d1392))) (q (q (w 0x1d450489a50445 0x23407482410282 0x18cc34388f91232 0x2bfc1548442807f) (w 0x1c456487f108d2 0x24640a2897f007e 0xfbc3ee403f91f2 0x13f202cc7d90d86)) (q (w 0x35c48c89590666 0x1a653d889280cf 0x27540038067103a 0x16404681490482) (w 0x3c01f80d700be 0x1c6c47c89190c02 0x18cc343814f069e 0x1e000803d0046))))) (q (q (q (q (w 0x11406b800f0099 0xf400380850292 0x5dc5118610800f 0x4c01fc0910952) (w 0x70417780350096 0x272401e817d0d02 0xd2022c001000e 0x1a040e082ef007e)) (q (w 0x2724022800d02fa 0x1e000803d000e 0x24644ea8a091649 0xf64bf88f90216) (w 0xfe07f802b0062 0x232003c001000e 0x3c456582bd0482 0x116319868b00ea))) (q (q (w 0x5140a4800b08ad 0x23e448c82a3011e 0x2c6c0bc400b809e 0x60c00589c9040a) (w 0x8c00780031686 0x23e448c853719e6 0x1143198687029e 0x2b2a005c001000e)) (q (w 0x2140a089c900ea 0x2b4005804b81da 0x9c00380010c66 0x4319804b000e) (w 0x1e000803f000e 0xafc3d08b2b0f05 0x14dc14189428017 0x40038b05014a)))) (q (q (q (w 0x524218806a804f 0xa940fd403f8026 0xb340ae81c28097 0x8c02588991126) (w 0xd3c36686870e36 0x1c00088f90c66 0xef401b404b804e 0x12f41db84b10146)) (q (w 0x308c201880710aa 0x11443b8d190b0e 0x1b3436f86eb1232 0x1b0c44388f9009e) (w 0x22843f58895117a 0x4007804b011a 0x29a003c027000e 0x50404289c900ea))) (q (q (w 0x9c000800701da 0x3fc01e8000800f 0x1e003802b0062 0x1fc2013c6690001) (w 0x124421a846900e2 0x2ed407b8794806f 0xf7403d809511c6 0x32cc0a2858f047e)) (q (w 0x23e4366865316e2 0x38c1e88023006e 0x8c1b78027090e 0xde00780070002) (w 0x1aec0118a7b1639 0x5cc0b781710f92 0x106a002c001000a 0xc0c3fb86310b2a)))))) (q (q (q (q (q (w 0x25fc25283cd178e 0x1dea01ec34f0e8a 0x5f411f877914f6 0xf744ac404583ce) (w 0x12e01e81430ebe 0x35c47c891901ce 0x17c011836f04ea 0x25b414a8892809b)) (q (w 0xdbc13a804d10fa 0xdc06b80050046 0x160038001001e 0x153c234843503b1) (w 0x12444bf85c90a8a 0x4bc20c84150046 0x25c0a2809906ea 0x4c07481410862))) (q (q (w 0x13040c384aa806f 0x34c1ea87530806 0x1e143c5879d0f2a 0x1b7c073805712b2) (w 0x13647c89190dd6 0x13440e80691121 0x139c011836f004e 0x35c00786e90e56)) (q (w 0x1404f803f006e 0xf2002c0070002 0x41d181430292 0x144a18005001e) (w 0xde0d48b42800b 0x340778b6f03c5 0x35c5ca817e807f 0xfe007803e809b)))) (q (q (q (w 0x39c05f80850095 0x9c47c86df1232 0x35c007836f000e 0x140008023007e) (w 0x14007803f0236 0x13406f81408097 0x29ec44882751612 0x224c007803f01ae)) (q (w 0x12c40e802306de 0x160038001000a 0x5140a4897f0245 0x13618a8a008097) (w 0x1322027c0e51131 0x3c4243856517d6 0x15c02a82b480af 0x1e0202ac0f1000e))) (q (q (w 0x115411f87750032 0x6631986871596 0x224c43e8c450e41 0x78c5b5833f0032) (w 0x154050807501e2 0x8c00780010d16 0x9d40144019800a 0x8c1b780010053)) (q (w 0x15600c8007000a 0x2e545fb804b1401 0x246436f80c901c2 0x50c01e404b91f2) (w 0x60c1118a911402 0x394017403d9686 0xdbc01e402f80ca 0x18cc34388f91232))))) (q (q (q (q (w 0x48c029402f805e 0xbc0a2814912fe 0x154025814100ea 0x8c00780010032) (w 0x25fc1cd4019800a 0x4740a1886b10e6 0x23e448c8a01009a 0x139c319868708aa)) (q (w 0x2c2402786e90e56 0xec01c81e3018e 0x3b4042814100ea 0xdbc0078019001a) (w 0x1600080050046 0x184351815901f9 0xcc01680ff0166 0xcc0158048801b))) (q (q (w 0xbe07e87b48033 0x13d200cc0ef0031 0x189c03980530292 0x1bac48c801901ae) (w 0xc407f802711f2 0x1c002800d0056 0xba003c02306de 0x1ba43958d290cba)) (q (w 0xfec51240198232 0x117421a84690032 0xac018800d12fe 0x84017400d81fe) (w 0x35c27385bb0636 0x1bac322872b001a 0x8c00388f90dd2 0x14015803101fe)))) (q (q (q (w 0x10401282b8800f 0xb405d802b03c6 0x1407880330546 0x11cc0614007800e) (w 0x141c282812d1586 0x23e448c86eb08ba 0x224c2da886c801b 0x23e4375800d16e2)) (q (w 0xc407f8023000e 0x502002c0050056 0x53400240078862 0x18c357800a801b) (w 0x400cc9c90c66 0xfac14e4025800a 0x269c56f82a70fe2 0x1424680250352))) (q (q (w 0x34000802306de 0x9600281470746 0x2e4e4800b0125 0x8fc04989330155) (w 0x9e31986af1376 0x1abc01380370015 0x51c3198075029a 0x1401280f50282)) (q (w 0x96000802306de 0x4c074814d000d 0x86c15f8092800f 0x1b7c0138083008a) (w 0x26dc31986af11f2 0xe8a017c0d711c2 0x504064802f00b6 0x3c003800d0862))))))))) (q (q (q (q (q (w 0xdbc00280250026 0x1582009c0010046 0x12441ad4025801e 0x12344fb802515ba) (w 0x963458b6b01e2 0x18cc56582cd1775 0x1c03a8b6b004a 0x1e02180f10d16)) (q (w 0x7040a0806f0069 0x60c111899900ea 0x1a0434382ef018e 0xdbc01489c90c66) (w 0xb343c040258002 0x11343fb823f0ebe 0x53401281470053 0x140118013000e))) (q (q (w 0x4e01f80078002 0x9d40138bc1005d 0x3c1b781470032 0x140a680010046) (w 0x31a009c3a30026 0xa407681410072 0x1c0a68013028e 0x12003c0050002)) (q (w 0xad2003c0070296 0x49437b4013821e 0xafc00480d68033 0x26ec11f806300e6) (w 0x1431986af0016 0x4011802b01fe 0x260038031001a 0x7405a84cb071d)))) (q (q (q (w 0xb402e80b30dee 0x33cc009400b8066 0x3b40038033005a 0x62005c0070016) (w 0x8c0038033005a 0x660d089a68027 0x7643a855710e5 0x8444285571105)) (q (w 0x13240c1854f003a 0x23e437580c70172 0xc401580ff020a 0x2400580130032) (w 0x8c1b78007001a 0x3401880288013 0x52c00380010012 0x44000c047000a))) (q (q (w 0x1e1958000800b 0x2004c3210001 0xcbc000400b863a 0x4600b8000801b) (w 0x2009c01b0001 0x214c00040178f9e 0x1400980508033 0x246402c401b8022)) (q (w 0x14008800f11f2 0x8e4321401d8026 0x2fb41ef8bb5142e 0x1b344bd801d029a) (w 0x8c42e88f90eb2 0x4361800f1096 0x4c00880050036 0x860a684ee803b))))) (q (q (q (q (w 0x45cf8a57042d 0x2400680070016 0x12bc21384348013 0x2164623839b0fd2) (w 0x1bac4238009028a 0x2fb45da83cf07aa 0xe1c47c86cd0e5a 0x8c42e800f1096)) (q (w 0x5c00c884f003a 0x400980050022 0x3c503884a8013 0x96000884f08e2) (w 0x63442c8b9f10d2 0x3c42583870012 0x400e802310ba 0x49c08181388013))) (q (q (w 0x5143c887b10a5e 0x213c007884b0292 0x9e0008019002e 0x27f461285010fd1) (w 0x21641a4879307aa 0x12fc0128869173e 0x246436f800f1096 0x74011885d11f2)) (q (w 0x400b8019109e 0x1f403f8026804b 0x14008800909de 0x142ff40098026) (w 0x52013c00b0006 0xf2c1a685ad0a2e 0x1b34007884b070e 0x1cec013885911f2)))) (q (q (q (w 0x74011885d0176 0x440008019002e 0x5602380050026 0x100c3f484bb0945) (w 0x63442c8b9f008e 0x2ed41e68015108e 0x1b34007884b070e 0x24011885d11f2)) (q (w 0x40068007003a 0x1400880090042 0x1dc01240078026 0xe1c427872d00f2) (w 0x7b45f6800f1096 0x40442388f90d9a 0x74011885d000e 0x26002801b0002))) (q (q (w 0x5ec00f80ff0121 0x14d402380cb16d2 0x6341e68859173e 0x3c4258387176a) (w 0x211c47c86eb0d9a 0x8c42e80070202 0x2c009801b003a 0x1ec2001c0010006)) (q (w 0x285c0a382390fee 0x7b45f680090006 0x400d801d000e 0xa) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  intro h28 h31 h32 h39 h55 h59 h61 h62 h79 h80 h95 h96 h123 h125 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577050 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4024,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),Z2070,Z3071⟩,⟨⟨(R u79 Z328 79),Z4126,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1285,Z2242,Z3539⟩,⟨Z624,(R u62 (R u32 Z1515 32) 62),Z2446,Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2719,Z3916⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),Z2114,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1337 u92 92),Z2271,Z3596⟩,⟨Z653,(R u98 (R u65 Z1694 65) 98),Z2538,Z3830⟩,⟨Z963,(R u34 Z1917 34),Z2776,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1191 32),(R u98 Z2157 98),Z3328⟩,⟨Z497,(R u32 (R u28 Z1401 28) 32),(R u62 Z2332 62),Z3654⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z1751 39),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z1023,(R u39 Z1971 39),Z2904,Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4096,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,(R (R Z2219 u111 111) u123 123),Z3458⟩,⟨(R u79 Z544 79),(R u125 Z1480 125),Z2362,Z3725⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2671,Z3896⟩,⟨Z1063,Z2025,(R u125 Z2956 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),Z2083,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z340 79),Z4130,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u28 (R u18 Z1290 18) 28),Z2252,Z3546⟩,⟨Z628,(R (R Z1549 u96 96) u126 126),(R (R Z2460 u16 16) u64 64),Z3794⟩,⟨Z935,(R u39 Z1867 39),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,(R u34 Z2122 34),(R u62 Z3197 62)⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u28 Z1349 28),Z2281,Z3616⟩,⟨(R u79 Z658 79),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z969,(R u98 Z1932 98),(R Z2801 u126 126),Z3943⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4083,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1199 32),Z2170,Z3337⟩,⟨Z512,(R u32 (R u28 Z1411 28) 32),(R u62 Z2337 62),Z3680⟩,⟨(R u80 (R u79 Z808 79) 80),(R u39 Z1763 39),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨Z1037,(R (R u39 Z1983 39) u55 55),(R (R Z2910 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,Z2223,Z3493⟩,⟨(R u79 Z551 79),(R u125 Z1492 125),(R Z2376 u126 126),Z3738⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2680,Z3902⟩,⟨Z1071,Z2031,(R u62 Z2966 62),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),Z2091,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z363,Z4135,Z363,Z363⟩,(R u28 (R u18 Z1299 18) 28),Z2257,Z3575⟩,⟨(R Z640 u15 15),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u80 Z2479 80),Z3803⟩,⟨Z941,Z1887,(R u125 Z2744 125),Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1388 u92 92) u95 95),(R Z2302 u61 61),Z3620⟩,⟨Z671,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),Z2875,Z3948⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R Z2193 u59 59),Z3392⟩,⟨Z528,Z1447,(R u62 Z2343 62),Z3697⟩,⟨(R u80 Z816 80),Z1770,Z2652,Z3880⟩,⟨Z1044,(R u39 Z2014 39),Z2921,Z3992⟩⟩,⟨⟨⟨Z281,Z4117,Z281,Z281⟩,Z1262,Z2229,Z3503⟩,⟨(R u79 Z557 79),(R u32 Z1501 32),(R Z2381 u126 126),Z3758⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2691,Z3908⟩,⟨Z1076,Z2054,(R u62 Z2977 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1130,Z2103,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u80 Z388 80),Z4139,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u82 Z1319 82),Z2266,Z3589⟩,⟨(R u79 Z648 79),(R u34 (R u1 Z1668 1) 34),Z2511,Z3823⟩,⟨Z952,Z1905,(R u62 Z2761 62),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u98 Z2148 98),Z3321⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3637⟩,⟨Z722,(R u98 Z1740 98),Z2597,Z3858⟩,⟨(R u82 Z997 82),(R u39 Z1960 39),(R (R Z2883 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4092,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1229 u96 96),Z2200,Z3445⟩,⟨(R u79 Z539 79),(R (R Z1469 u31 31) u61 61),(R u62 Z2349 62),Z3716⟩,⟨Z830,(R Z1794 u103 103),Z2656,Z3884⟩,⟨Z1052,(R u39 Z2018 39),(R (R Z2935 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4121,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1273,Z2235,Z3524⟩,⟨(R u80 Z598 80),(R u62 Z1507 62),(R u63 Z2394 63),Z3764⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2700,Z3912⟩,⟨(R u18 Z1083 18),(R Z2060 u103 103),Z3007,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4025,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1095 18),Z2076,Z3085⟩,⟨⟨Z329,Z4127,Z329,Z329⟩,Z1286,Z2247,Z3540⟩,⟨Z625,(R u62 (R u32 Z1516 32) 62),(R Z2456 u64 64),Z3786⟩,⟨Z917,(R u39 Z1854 39),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1154 u31 31) u55 55),Z2115,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2273,Z3613⟩,⟨Z654,(R u98 (R u65 Z1695 65) 98),Z2539,Z3831⟩,⟨Z964,(R u34 Z1918 34),Z2782,Z3937⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1192,(R u98 Z2158 98),Z3331⟩,⟨(R Z507 u66 66),(R u28 Z1404 28),Z2333,Z3658⟩,⟨(R u80 (R u79 Z804 79) 80),(R u39 Z1752 39),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z1025,(R (R u39 Z1979 39) u55 55),(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1242,(R Z2220 u123 123),Z3488⟩,⟨(R u79 Z545 79),(R u125 Z1482 125),Z2364,Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2673,Z3899⟩,⟨Z1064,Z2026,(R u125 Z2957 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2086,Z3111⟩,⟨⟨(R u79 Z343 79),Z4131,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1293 18),Z2254,Z3553⟩,⟨Z637,(R (R Z1550 u96 96) u126 126),(R (R Z2461 u16 16) u64 64),Z3799⟩,⟨Z936,(R u39 Z1868 39),(R u125 Z2731 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u34 Z2125 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1355,(R Z2297 u61 61),Z3617⟩,⟨(R u79 Z659 79),(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R Z2804 u126 126),Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4084,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1200 32),Z2172,Z3339⟩,⟨Z516,(R u32 (R u28 Z1412 28) 32),(R u62 Z2339 62),Z3684⟩,⟨(R u80 (R u79 Z810 79) 80),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨Z1038,(R (R u39 Z1984 39) u55 55),(R Z2911 u128 128),Z3985⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,Z1254,Z2224,Z3495⟩,⟨Z554,(R u125 Z1493 125),(R Z2378 u126 126),Z3739⟩,⟨(R u18 Z894 18),(R u34 Z1814 34),Z2681,Z3904⟩,⟨Z1072,Z2051,Z2969,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2093,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R Z377 u16 16),Z4136,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u28 (R u18 Z1302 18) 28),Z2259,Z3579⟩,⟨(R u79 Z645 79),Z1659,(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨Z948,(R Z1899 u103 103),(R Z2749 u119 119),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u125 Z2308 125),Z3632⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u28 (R u18 Z981 18) 28),(R u98 Z1943 98),Z2878,Z3950⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4089,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R Z2195 u59 59),Z3397⟩,⟨Z532,Z1452,Z2344,Z3703⟩,⟨(R u80 Z818 80),Z1780,Z2653,Z3881⟩,⟨Z1046,(R u39 Z2015 39),Z2922,Z3995⟩⟩,⟨⟨⟨Z282,Z4118,Z282,Z282⟩,Z1264,Z2230,Z3505⟩,⟨Z558,(R u32 Z1502 32),(R u63 Z2385 63),Z3759⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2696,Z3909⟩,⟨(R u18 Z1077 18),Z2056,Z2989,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1132,Z2106,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u80 Z399 80),Z4142,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1323 82),Z2267,Z3591⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z2513,Z3826⟩,⟨Z960,(R u34 Z1906 34),(R u62 Z2762 62),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1184 32),(R u98 Z2151 98),Z3323⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 (R u28 Z1395 28) 32),Z2329,Z3639⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1742 98),Z2604,Z3859⟩,⟨(R u82 Z999 82),(R u39 Z1962 39),(R (R Z2884 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4093,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1234 u96 96),Z2205,Z3447⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),Z2356,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u103 103),Z2664,Z3885⟩,⟨Z1053,(R u39 Z2019 39),(R (R Z2938 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4122,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1274,Z2236,Z3525⟩,⟨(R u80 Z604 80),(R u62 Z1509 62),(R u63 (R u39 Z2396 39) 63),Z3765⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2706,Z3913⟩,⟨(R u18 Z1087 18),Z2064,(R Z3012 u126 126),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1103 82),Z2077,(R u28 Z3087 28)⟩,⟨⟨(R u79 Z331 79),Z4128,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1287,Z2249,Z3542⟩,⟨Z626,Z1532,(R (R Z2458 u16 16) u64 64),Z3787⟩,⟨Z924,(R u39 Z1855 39),(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),Z2117,(R u62 Z3194 62)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1343 28),Z2275,Z3614⟩,⟨(R u79 Z656 79),(R u34 Z1719 34),Z2541,Z3832⟩,⟨Z966,(R u34 Z1922 34),Z2783,Z3938⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,(R u32 Z1196 32),(R u98 Z2160 98),Z3333⟩,⟨(R Z509 u66 66),(R u32 (R u28 Z1406 28) 32),(R u62 Z2335 62),Z3661⟩,⟨(R u80 (R u79 Z805 79) 80),(R u39 Z1753 39),Z2630,Z3873⟩,⟨Z1027,(R (R u39 Z1981 39) u55 55),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4098,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z548,Z1490,Z2368,Z3733⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2678,Z3900⟩,⟨Z1065,Z2028,(R Z2962 u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z349 u103 103),Z4133,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1296 18),Z2255,Z3559⟩,⟨Z638,(R (R Z1552 u96 96) u126 126),(R u80 Z2474 80),Z3800⟩,⟨Z937,Z1877,(R u125 Z2735 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u34 Z2128 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3618⟩,⟨(R u79 Z660 79),(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨(R u28 (R u18 Z972 18) 28),(R u98 Z1937 98),Z2859,Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4085,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1202 32),Z2179,Z3341⟩,⟨Z521,(R u32 (R u28 Z1413 28) 32),(R u62 Z2341 62),Z3686⟩,⟨(R u80 (R u79 Z812 79) 80),(R u39 Z1765 39),(R (R Z2646 u119 119) u123 123),Z3877⟩,⟨Z1039,Z2011,Z2912,Z3986⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,Z1256,Z2226,Z3496⟩,⟨(R u79 Z555 79),(R Z1494 u95 95),(R Z2379 u126 126),Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2682,Z3905⟩,⟨Z1074,Z2052,(R u62 Z2971 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,Z2094,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4137,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u28 (R u18 Z1303 18) 28),Z2261,Z3582⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1663 1) 34),Z2488,Z3813⟩,⟨Z950,(R Z1900 u103 103),Z2753,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),Z3317⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2309,Z3633⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4090,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R Z2196 u59 59),Z3422⟩,⟨(R Z533 u15 15),Z1455,(R u62 Z2345 62),Z3704⟩,⟨(R u80 Z821 80),Z1781,Z2654,Z3882⟩,⟨Z1048,(R u39 Z2016 39),(R (R Z2933 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1265,Z2231,Z3517⟩,⟨Z562,(R u32 Z1503 32),(R u63 Z2388 63),Z3762⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2697,Z3910⟩,⟨(R u18 Z1081 18),Z2057,Z2994,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4041,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1135,Z2111,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R u82 Z1331 82),Z2268,Z3594⟩,⟨Z651,(R u98 (R u65 Z1689 65) 98),Z2525,Z3827⟩,⟨Z961,(R u34 Z1910 34),(R u62 Z2767 62),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1187 32),(R u98 Z2152 98),Z3325⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u32 (R u28 Z1399 28) 32),Z2330,Z3641⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u82 Z1000 82),(R u39 Z1965 39),Z2897,Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4094,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1235,Z2211,Z3451⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2357,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2665,Z3886⟩,⟨Z1057,(R u39 Z2020 39),(R u125 Z2943 125),Z4000⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4124,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1277,Z2240,Z3536⟩,⟨(R Z615 u92 92),(R u62 Z1510 62),(R u63 (R u39 Z2399 39) 63),Z3773⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2707,Z3914⟩,⟨(R u18 Z1088 18),Z2065,(R Z3016 u126 126),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1107 82),Z2080,(R u28 Z3091 28)⟩,⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2250,Z3543⟩,⟨Z627,Z1534,(R (R Z2459 u16 16) u64 64),Z3789⟩,⟨Z926,(R u39 Z1866 39),(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,(R u34 Z2119 34),(R u62 Z3195 62)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u28 Z1344 28),Z2276,Z3615⟩,⟨(R u79 Z657 79),(R u34 Z1723 34),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z967,(R u34 Z1924 34),Z2795,Z3942⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,(R u32 Z1197 32),(R u98 Z2163 98),Z3335⟩,⟨(R Z511 u66 66),(R u32 (R u28 Z1407 28) 32),Z2336,Z3670⟩,⟨(R u80 (R u79 Z807 79) 80),Z1754,(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨Z1032,(R (R u39 Z1982 39) u55 55),(R (R Z2909 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨(R u79 Z550 79),(R u125 Z1491 125),Z2370,Z3735⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2679,Z3901⟩,⟨Z1069,Z2029,Z2965,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2089,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u18 Z1297 18),Z2256,Z3561⟩,⟨(R Z639 u15 15),(R u32 (R u28 Z1617 28) 32),(R u80 Z2476 80),Z3801⟩,⟨Z938,Z1886,Z2736,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),(R u34 Z2131 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1381,(R Z2300 u61 61),Z3619⟩,⟨Z669,(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨(R u18 Z973 18),(R u98 Z1938 98),Z2872,Z3947⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,Z1205,(R Z2191 u59 59),Z3357⟩,⟨Z522,(R u28 Z1418 28),Z2342,Z3688⟩,⟨(R u80 Z814 80),Z1766,Z2647,Z3879⟩,⟨Z1043,(R u39 Z2013 39),Z2920,Z3990⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,Z1259,Z2228,Z3498⟩,⟨(R u79 Z556 79),Z1500,(R Z2380 u126 126),Z3756⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2690,Z3907⟩,⟨Z1075,Z2053,(R u62 Z2972 62),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4037,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2102,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u80 Z387 80),Z4138,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1306 18),Z2262,Z3587⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1666 1) 34),Z2499,Z3816⟩,⟨Z951,(R Z1901 u103 103),(R u62 Z2755 62),Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3318⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u125 Z2321 125),Z3635⟩,⟨(R u80 Z709 80),(R u98 Z1739 98),Z2594,Z3854⟩,⟨(R u28 (R u18 Z985 18) 28),(R u39 Z1959 39),(R (R Z2881 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1218,Z2198,Z3441⟩,⟨(R Z534 u15 15),Z1464,(R u62 Z2348 62),Z3706⟩,⟨(R (R u80 Z829 80) u96 96),Z1792,Z2655,Z3883⟩,⟨Z1051,(R u39 Z2017 39),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4120,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1267,Z2233,Z3521⟩,⟨(R u28 Z585 28),(R u62 (R u32 Z1504 32) 62),(R u63 (R u39 Z2390 39) 63),Z3763⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2699,Z3911⟩,⟨(R u18 Z1082 18),(R Z2059 u103 103),Z2995,Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2112,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,(R u82 Z1332 82),Z2270,Z3595⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),Z2537,Z3829⟩,⟨Z962,(R u34 Z1916 34),(R u62 Z2768 62),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1190 32),(R u98 Z2154 98),Z3327⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,(R u32 (R u28 Z1400 28) 32),Z2331,Z3644⟩,⟨(R u80 (R u79 Z755 79) 80),Z1746,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u82 Z1009 82),(R u39 Z1969 39),Z2898,Z3957⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4095,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨(R u79 Z543 79),(R (R Z1473 u31 31) u61 61),Z2359,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2670,Z3895⟩,⟨Z1058,(R u39 Z2021 39),(R u125 Z2944 125),Z4002⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4125,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1282,Z2241,Z3538⟩,⟨Z618,(R u62 (R u32 Z1513 32) 62),Z2435,Z3774⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2710,Z3915⟩,⟨(R u18 Z1089 18),Z2067,(R Z3017 u126 126),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
