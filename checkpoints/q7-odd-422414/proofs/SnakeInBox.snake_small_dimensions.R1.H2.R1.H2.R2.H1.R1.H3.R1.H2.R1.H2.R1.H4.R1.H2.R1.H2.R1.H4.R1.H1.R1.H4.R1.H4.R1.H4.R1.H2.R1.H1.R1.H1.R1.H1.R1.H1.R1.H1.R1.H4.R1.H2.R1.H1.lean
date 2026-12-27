import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577228 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 1941645) (lf 102158438002440724053245970) (lf 134706483716275)) (node (node (lf 43433863536647) (lf 119860592590926) (lf 43433863536647) (lf 43433863536647)) (lf 101717107957911) (lf 66526426882073) (lf 8658067521)) (node (lf 963853893275631750) (lf 8657575997) (lf 794719) (lf 3350935)) (node (lf 532497) (lf 99740291179273090748661770) (lf 136355080093896) (lf 3408241))) (node (node (node (lf 10134560903) (lf 102266795671606) (lf 10134560903) (lf 10134560903)) (lf 1071953480082833550) (lf 5973385299) (lf 112434676557187076642734132)) (node (node (lf 97316511015049) (lf 14630518874) (lf 97316511015049) (lf 97316511015049)) (lf 31339772715033) (lf 51133398278219) (lf 3449251)) (node (lf 972878684850667656) (lf 1679561) (lf 1859683) (lf 3342667)) (node (lf 56628540153895) (lf 1679437) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 9003002018649834406036) (lf 13872528070709319761976)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 32439015923739) (lf 8191345281055680184474) (lf 3162407)) (node (lf 102814874558603) (lf 127007486189767) (lf 1612345848116297798) (lf 3391835)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 16980517101) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 16912449600) (lf 86321394720907) (lf 86321394720907)) (lf 133053390676114) (lf 122609976631447) (lf 14020102025498824769596)) (node (lf 3691175955) (lf 68723839311931) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 990895282651873428) (lf 860233) (lf 66528037642343) (lf 3408231)) (node (lf 12550758539) (lf 7584096335) (lf 62129722695729) (lf 113259898847256)))) (node (node (node (node (lf 1597575) (lf 524323) (lf 1597575) (lf 1597575)) (lf 25841409253391) (lf 118211795902611) (lf 134156727894194)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 101167352135846) (lf 103972048137830297449857048) (lf 8657969249)) (node (lf 84122774184073) (lf 581699) (lf 6376054863) (lf 3178821)) (node (lf 6510092317) (lf 113813212455051) (lf 59930565173291) (lf 3359091))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 7852466261) (lf 139104933028053)) (node (node (lf 792713258540826760) (lf 136354072559706) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524816023593) (lf 12765570287955625000986) (lf 3383707)) (node (lf 6107144219) (lf 1630279) (lf 106994141370980030466244642) (lf 3244369)) (node (lf 56628540137479) (lf 761933) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 5033517067) (lf 548928) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 47834326425623) (lf 136904835801273)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 1414162721943142426) (lf 999919527894007962) (lf 3326251)) (node (lf 120409073868939) (lf 127008023109831) (lf 128108608643271) (lf 3539291)) (node (lf 7046832169) (lf 131405532717199) (lf 16175194343) (lf 9664200720))) (node (node (node (lf 13758472331) (lf 14630469699) (lf 13758472331) (lf 13758472331)) (lf 4094107701) (lf 8191327264458147414166) (lf 139104597409980)) (node (lf 5838659591) (lf 68723839311925) (lf 139103053766861) (lf 3473719)) (node (lf 221207) (lf 15638143177) (lf 66527500754985) (lf 3309929)) (node (lf 129205167055019) (lf 7584096329) (lf 1085498367919587504) (lf 126454038577176)))) (node (node (node (node (lf 106662426919046) (lf 15435874339) (lf 106662426919046) (lf 106662426919046)) (lf 1360112928808026126) (lf 120410953375891) (lf 68727597867123)) (node (node (lf 113811198697607) (lf 119861129461846) (lf 113811198697607) (lf 113811198697607)) (lf 100617260679318) (lf 119311441666201) (lf 3187075)) (node (lf 119307280507017) (lf 1630403) (lf 14967070927) (lf 3293509)) (node (lf 319523) (lf 129207314800843) (lf 1630362445917470762) (lf 3506547))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 16443416787) (lf 138555110105300)) (node (node (lf 1204243) (lf 15704342624) (lf 1204243) (lf 1204243)) (lf 136901614297241) (lf 121510733439179) (lf 3522847)) (node (lf 3959644171) (lf 56630687948871) (lf 133056612294850) (lf 3342675)) (node (lf 127005875364007) (lf 15906480331) (lf 13429788193594314358860) (lf 3473789))) (node (node (node (lf 13624254603) (lf 14630469696) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 1121530463204868280)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 103366643826858) (lf 68725987057755) (lf 3457327)) (node (lf 981886983818403978) (lf 7896134315035445444742) (lf 127008828350631) (lf 3342685)) (node (lf 58827831894059) (lf 1071978770998050958) (lf 16040943823) (lf 126453501706256))) (node (node (node (lf 13758603405) (lf 15436636262) (lf 13758603405) (lf 13758603405)) (lf 31339772796967) (lf 999917328870719638) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 12685107357) (lf 139103053652125) (lf 3277113)) (node (lf 1288081172219478030) (lf 1663051) (lf 108807751456828358694338600) (lf 3441003)) (node (lf 1548459) (lf 1728595) (lf 1990771) (lf 102265050841116)))) (node (node (node (node (lf 4764852231) (lf 11677466670) (lf 4764852231) (lf 4764852231)) (lf 131403384971431) (lf 8043744303020015894674) (lf 68727597867093)) (node (node (lf 927837190414786694) (lf 131955757547606) (lf 927837190414786694) (lf 927837190414786694)) (lf 66524279136309) (lf 1117012018962530504) (lf 3285391)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 794717) (lf 3293511)) (node (lf 1315106070263562274) (lf 8043708269824413548682) (lf 131407411962027) (lf 3277173))) (node (node (node (lf 109960827576454) (lf 113262180548666) (lf 109960827576454) (lf 109960827576454)) (lf 16174686383) (lf 14564368533) (lf 66527500640313)) (node (node (lf 5570453523) (lf 16912449632) (lf 5570453523) (lf 5570453523)) (lf 1531963) (lf 122610245066907) (lf 3227941)) (node (lf 50031738707979) (lf 98530627489893313900199942) (lf 958565) (lf 3539287)) (node (lf 126456052433063) (lf 1695823) (lf 139104127639757) (lf 3441023))) (node (node (node (lf 11476885643) (lf 15704342592) (lf 11476885643) (lf 11476885643)) (lf 133602945163411) (lf 122610110881991) (lf 68727329366077)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 102816283967642) (lf 68725718605853) (lf 3244337)) (node (lf 121508719730843) (lf 598087) (lf 1044962122311188646) (lf 3260771)) (node (lf 10994736881380117200906) (lf 7583948877) (lf 16040714415) (lf 85772107743256))) (node (node (node (lf 5301723147) (lf 16241942642) (lf 5301723147) (lf 5301723147)) (lf 1396146674501828630) (lf 53332287348809) (lf 1949918)) (node (lf 118209782161559) (lf 138551150198940) (lf 1135028616763637916) (lf 3506491)) (node (lf 794653) (lf 58829979639883) (lf 136904835915977) (lf 3309933)) (node (lf 1450125) (lf 63228026216531) (lf 1666395641519816754) (lf 119857237147676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349911810076) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1062952877965000844) (lf 102158438020455122562727954) (lf 134706483585203)) (node (node (lf 5301985295) (lf 13825212494) (lf 5301985295) (lf 5301985295)) (lf 101717107859607) (lf 66526963769429) (lf 8658034801)) (node (lf 963870386017198226) (lf 4362543153) (lf 6376087639) (lf 3375425)) (node (lf 794641) (lf 99740291233316286277107722) (lf 136355549880520) (lf 3457393))) (node (node (node (lf 11208302727) (lf 12214337590) (lf 11208302727) (lf 11208302727)) (lf 1071952929991475342) (lf 6241820755) (lf 139104933028083)) (node (node (lf 97316510998665) (lf 14630559834) (lf 97316510998665) (lf 97316510998665)) (lf 66524279136297) (lf 51133398278171) (lf 3482023)) (node (lf 972878684850651272) (lf 1745097) (lf 63229100089443) (lf 3457359)) (node (lf 30239724199943) (lf 630859) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 32439284441139) (lf 1761367) (lf 136905641238745)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 1414163272303001642) (lf 999920078253867162) (lf 3211559)) (node (lf 120407060603019) (lf 113812943986823) (lf 1612345848116297766) (lf 3440987)) (node (lf 3825541159) (lf 131405532717255) (lf 16175177933) (lf 85771570872336))) (node (node (node (lf 9731940491) (lf 13825065027) (lf 9731940491) (lf 9731940491)) (lf 3825639475) (lf 118211661586583) (lf 14020102025498287898684)) (node (lf 5838659603) (lf 33539064504349) (lf 105181121531399715324264476) (lf 3359031)) (node (lf 990895282651873420) (lf 14564270279) (lf 62129454243913) (lf 3424615)) (node (lf 15772115115) (lf 6510206993) (lf 7584194609) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 1360113478899417126) (lf 133605361361107) (lf 134156727763122)) (node (node (lf 113809185431687) (lf 131955220676686) (lf 113809185431687) (lf 113809185431687)) (lf 101167352135830) (lf 136903762043093) (lf 8657969217)) (node (lf 101715094462613) (lf 614467) (lf 778327) (lf 3195205)) (node (lf 6510092313) (lf 129207314784459) (lf 59930564976683) (lf 3391859))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 7852499029) (lf 138555110105330)) (node (node (lf 96766755192972) (lf 138553095848026) (lf 96766755192972) (lf 96766755192972)) (lf 66524816023577) (lf 12765570287955624935450) (lf 3211543)) (node (lf 50031738724379) (lf 47834058006599) (lf 133606435250403) (lf 3342673)) (node (lf 88859811084653856798556166) (lf 893005) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 9597722763) (lf 1597504) (lf 9597722763) (lf 9597722763)) (lf 63225878470707) (lf 12617996333166656897094) (lf 136905574121688)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 103916399648939) (lf 1810525) (lf 3359023)) (node (lf 837755303000948874) (lf 118211393151111) (lf 128108608643239) (lf 3178845)) (node (lf 7046897705) (lf 1071978770998051014) (lf 16175194319) (lf 13087408144))) (node (node (node (lf 10537279629) (lf 14631329882) (lf 10537279629) (lf 10537279629)) (lf 7852204085) (lf 999917878962176150) (lf 139104597278908)) (node (lf 5838921751) (lf 68723839311901) (lf 121510733389981) (lf 3506487)) (node (lf 221199) (lf 14564270217) (lf 66528037642313) (lf 3342697)) (node (lf 129204361715851) (lf 7584096273) (lf 132507124990128) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 133605092909203) (lf 66528306159701)) (node (node (lf 783705509597364358) (lf 14362083414) (lf 783705509597364358) (lf 783705509597364358)) (lf 1515577) (lf 136903762043033) (lf 3195139)) (node (lf 101715094446217) (lf 1663171) (lf 14967038159) (lf 3342661)) (node (lf 352291) (lf 120410416439435) (lf 1630362445917274154) (lf 3539315))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795094032) (lf 14295916693) (lf 2039929)) (node (node (lf 3422740499) (lf 16107044960) (lf 3422740499) (lf 3422740499)) (lf 12416630936) (lf 121510733439131) (lf 3277089)) (node (lf 6107127819) (lf 47834057990151) (lf 827491) (lf 3424599)) (node (lf 127005338427527) (lf 13758980237) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 10403045515) (lf 786496) (lf 10403045515) (lf 10403045515)) (lf 92487031319405306755432466) (lf 122610110882003) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 103366643826842) (lf 53332555816989) (lf 3522863)) (node (lf 981886983751221386) (lf 8486430125394151096454) (lf 1071984270166999238) (lf 3318163)) (node (lf 58827026554891) (lf 1071978770998018190) (lf 16040943791) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 31339772698647) (lf 1777753) (lf 1056863)) (node (lf 118207768879251) (lf 16980091067) (lf 1135028616763703500) (lf 3359035)) (node (lf 237593) (lf 50033081294923) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1400973) (lf 50033618231379) (lf 64329148424243) (lf 10469507100)))) (node (node (node (node (lf 2617434119) (lf 113261375242286) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 8929188018558074372242) (lf 68727597867061)) (node (node (lf 927837190347636870) (lf 133055269191766) (lf 927837190347636870) (lf 927837190347636870)) (lf 35737953558569) (lf 977398781112287384) (lf 3293443)) (node (lf 972861642219094152) (lf 1646787) (lf 794713) (lf 3342663)) (node (lf 1368103) (lf 8634004080183119200394) (lf 1071986469458690250) (lf 3309941))) (node (node (node (lf 109961364447366) (lf 117660227125306) (lf 109961364447366) (lf 109961364447366)) (lf 132503030849681) (lf 16443482325) (lf 13872528070710125199448)) (node (node (lf 10134659219) (lf 15435874405) (lf 10134659219) (lf 10134659219)) (lf 33539064487979) (lf 122610245001371) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 98531217785703672605851654) (lf 1892455) (lf 3211609)) (node (lf 126455515504774) (lf 5302214727) (lf 16980484331) (lf 3473791))) (node (node (node (lf 13624369291) (lf 16107044928) (lf 13624369291) (lf 13624369291)) (lf 133603213598867) (lf 122610110881943) (lf 68727329235005)) (node (lf 3691192343) (lf 1548349) (lf 68725987057749) (lf 3309873)) (node (lf 121508719730829) (lf 5973286983) (lf 1071984270166769830) (lf 3309923)) (node (lf 12550791339) (lf 6510207049) (lf 8855513644349823500462) (lf 100065759117336))) (node (node (node (lf 43433863536651) (lf 16644595832) (lf 43433863536651) (lf 43433863536651)) (lf 1396146674501730326) (lf 66526963769431) (lf 8658067577)) (node (lf 118209782145171) (lf 35738222010417) (lf 1135028616360984732) (lf 3522875)) (node (lf 204817) (lf 50033081278475) (lf 136905372803273) (lf 3342701)) (node (lf 1941681) (lf 50033618214931) (lf 1666395641519685682) (lf 10469769244))))) (node (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 96216999387275) (lf 13825253454) (lf 96216999387275) (lf 96216999387275)) (lf 100617327796375) (lf 66526963769369) (lf 8658034785)) (node (lf 963870385950048390) (lf 8657575993) (lf 6376087631) (lf 3522881)) (node (lf 794689) (lf 120410416455883) (lf 1925227) (lf 3482023))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 7852433491) (lf 136905641320661)) (node (node (lf 792713258540826760) (lf 128657491050586) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136281) (lf 50033349713947) (lf 3514795)) (node (lf 1269787) (lf 1745101) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 56628540203047) (lf 6241755211) (lf 1941613) (lf 3449251))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 48934106587207) (lf 136905641238713)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 1414163272303001626) (lf 999920078253801626) (lf 3162411)) (node (lf 120409073885339) (lf 127008023060679) (lf 1612345848116068390) (lf 3473755)) (node (lf 7046766631) (lf 113813078204559) (lf 16980484301) (lf 100065222246416))) (node (node (node (lf 112709673787531) (lf 13826023502) (lf 112709673787531) (lf 112709673787531)) (lf 4094074931) (lf 122609976533143) (lf 139104664527069)) (node (lf 47832446984211) (lf 68723570860085) (lf 139103053766869) (lf 3408183)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 62129454243881) (lf 3457383)) (node (lf 15771984011) (lf 7583948817) (lf 13577380161132188991536) (lf 119856968712216)))) (node (node (node (node (lf 1597579) (lf 14630469667) (lf 1597579) (lf 1597579)) (lf 1360113478899417102) (lf 120410819158163) (lf 133605831098546)) (node (node (lf 113811198713999) (lf 136353267253326) (lf 113811198713999) (lf 113811198713999)) (lf 828762948696850582) (lf 119311441764505) (lf 8657838145)) (node (lf 119307280507029) (lf 680003) (lf 778319) (lf 3227973)) (node (lf 6510092305) (lf 120410282221707) (lf 58830516477995) (lf 3424627))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 14564368595) (lf 136355885498580)) (node (node (lf 96766755192968) (lf 827488) (lf 96766755192968) (lf 96766755192968)) (lf 94298575369917379513745432) (lf 12765570287405265141786) (lf 3244315)) (node (lf 3959644179) (lf 56630151028807) (lf 128658297348290) (lf 3162451)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 10403029131) (lf 13825065024) (lf 10403029131) (lf 10403029131)) (lf 63225610002451) (lf 12617996333166656897046) (lf 136905574121656)) (node (node (lf 14161436819) (lf 136355146301546) (lf 14161436819) (lf 14161436819)) (lf 103916399648923) (lf 53332555817045) (lf 3408175)) (node (lf 981870491076804746) (lf 127007486173319) (lf 128108608413863) (lf 3244381)) (node (lf 1400875) (lf 999912930287337614) (lf 16175194287) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 786499) (lf 112710479126669) (lf 112710479126669)) (lf 7852236853) (lf 972895731106496662) (lf 139104060407996)) (node (lf 47832446984199) (lf 11658900734477227950108) (lf 139103053766813) (lf 3522871)) (node (lf 188431) (lf 15638012041) (lf 66528037642281) (lf 3359083)) (node (lf 129205167022219) (lf 12396644405983100600336) (lf 132507124957360) (lf 136349643374616)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 133605361344659) (lf 66528306159669)) (node (node (lf 927820697673220230) (lf 14362124374) (lf 927820697673220230) (lf 927820697673220230)) (lf 35737953558581) (lf 136903762026649) (lf 3227907)) (node (lf 119307280490633) (lf 1728707) (lf 122610177982670) (lf 3162439)) (node (lf 417827) (lf 129206509461643) (lf 1630361895557480490) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 12482773050) (lf 84122371432583) (lf 84122371432583)) (lf 11216124835161333628944) (lf 14832836821) (lf 66528306077753)) (node (node (lf 3422773267) (lf 16241279072) (lf 3422773267) (lf 3422773267)) (lf 16644513974) (lf 121510733373595) (lf 3178789)) (node (lf 6107389979) (lf 56630151012359) (lf 860261) (lf 3473751)) (node (lf 127005875298439) (lf 15906611405) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 11476787339) (lf 827456) (lf 11476787339) (lf 11476787339)) (lf 102816619585683) (lf 119311441748167) (lf 2072701)) (node (node (lf 116558434312338) (lf 138554572243056) (lf 116558434312338) (lf 116558434312338)) (lf 103366643761306) (lf 68725718605909) (lf 3178801)) (node (lf 1286173) (lf 8486466154191170060422) (lf 1071984270166999206) (lf 3514795)) (node (lf 58827831861259) (lf 8781650092016033906830) (lf 16040911055) (lf 131951059927056))) (node (node (node (lf 3154255887) (lf 15705071722) (lf 3154255887) (lf 3154255887)) (lf 30239992635415) (lf 53332287348821) (lf 25636634718)) (node (lf 100615582834823) (lf 139100906021021) (lf 995415378645057692) (lf 3391803)) (node (lf 237585) (lf 58829174317131) (lf 136905372803303) (lf 3506539)) (node (lf 1941675) (lf 63227757764691) (lf 63228563054643) (lf 13087506460)))) (node (node (node (node (lf 4764917767) (lf 11677728814) (lf 4764917767) (lf 4764917767)) (lf 1071953480082866342) (lf 8929206032956583854226) (lf 112434528969722038816768052)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 35737953558553) (lf 1117012018828214424) (lf 3326211)) (node (lf 972878684850667668) (lf 1679555) (lf 8657838169) (lf 3162443)) (node (lf 30239724216359) (lf 8634058123378647646346) (lf 1071986469458690218) (lf 3342709))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 16174686353) (lf 14832803989) (lf 13872528070710125199416)) (node (node (lf 10403094675) (lf 15704342629) (lf 10403094675) (lf 10403094675)) (lf 33539064487963) (lf 120410684874907) (lf 3309861)) (node (lf 102814874558611) (lf 98531217821732469624815622) (lf 57731273482311) (lf 3293529)) (node (lf 126456052375686) (lf 5302214671) (lf 15906726093) (lf 3506559))) (node (node (node (lf 13624500363) (lf 16241279040) (lf 13624500363) (lf 13624500363)) (lf 102266796662930) (lf 119311441649815) (lf 14020102025498824900700)) (node (lf 5838675991) (lf 35738222026805) (lf 68725987057741) (lf 3162419)) (node (lf 846763051944411276) (lf 7047028807) (lf 1071983720075411622) (lf 3342691)) (node (lf 11745452171) (lf 7583948873) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 3154239495) (lf 16913031292) (lf 3154239495) (lf 3154239495)) (lf 1396146124410372118) (lf 53332287348761) (lf 8658067569)) (node (lf 118209782145159) (lf 4362575929) (lf 1826911) (lf 3244349)) (node (lf 532505) (lf 58829174300683) (lf 136355549880550) (lf 3285391)) (node (lf 1548429) (lf 63227757748243) (lf 1666395090623021106) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 133605092925651) (lf 134156727894226)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 828762948696850582) (lf 103971162662587912732344344) (lf 8658034753)) (node (lf 1253401) (lf 11806492703664571351088) (lf 778331) (lf 3547567)) (node (lf 4362313745) (lf 129206509478091) (lf 59930565173323) (lf 3539313))) (node (node (node (lf 10134610055) (lf 113261912113206) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 6241853525) (lf 139104664576213)) (node (node (lf 79724123619464) (lf 131956025983066) (lf 79724123619464) (lf 79724123619464)) (lf 66524816023605) (lf 12765570287955625001034) (lf 3547567)) (node (lf 3959660571) (lf 116561924391106) (lf 106994141352965631956762658) (lf 3211601)) (node (lf 56628003266567) (lf 7315497035) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 48934106587159) (lf 136905641107641)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 1414163272302936090) (lf 990912328639266970) (lf 3309867)) (node (lf 120409073868947) (lf 118210990497927) (lf 1612345298024710182) (lf 3490139)) (node (lf 3825606697) (lf 122609439694991) (lf 16175194347) (lf 102264245534736))) (node (node (node (lf 10537246859) (lf 14362894422) (lf 10537246859) (lf 10537246859)) (lf 7852171315) (lf 999917878962176198) (lf 139104597410012)) (node (lf 3691175943) (lf 68723570860061) (lf 121510733455517) (lf 3424567)) (node (lf 990895282651824268) (lf 13490512009) (lf 66527500755017) (lf 3539303)) (node (lf 102816082649227) (lf 7584096333) (lf 132507124990184) (lf 10201333784)))) (node (node (node (node (lf 1597587) (lf 786467) (lf 1597587) (lf 1597587)) (lf 1360113478899384334) (lf 133605361377491) (lf 2007157)) (node (node (lf 113811198697611) (lf 138552290541646) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 136903762043081) (lf 3162371)) (node (lf 101715094462601) (lf 811075) (lf 14967070935) (lf 3260741)) (node (lf 10625756967207180632080) (lf 129206375243915) (lf 1630362445917470794) (lf 3473779))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 14832804051) (lf 138554908754132)) (node (node (lf 96766755176584) (lf 15435874400) (lf 96766755176584) (lf 96766755176584)) (lf 94300641436780481642561560) (lf 122610379350219) (lf 3490079)) (node (lf 6107127827) (lf 56630687899719) (lf 133056343859394) (lf 3293523)) (node (lf 100617059360903) (lf 14832738507) (lf 13429734148749317144652) (lf 3416479))) (node (node (node (lf 11476770955) (lf 14362001472) (lf 11476770955) (lf 11476770955)) (lf 63225878437907) (lf 12617996333166656798742) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 138554169589866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399583387) (lf 53332555817037) (lf 3440943)) (node (lf 981886983818403986) (lf 127008023044231) (lf 131407143526567) (lf 3277149)) (node (lf 32438747488267) (lf 1071970524325265550) (lf 16040943847) (lf 9664462864))) (node (node (node (lf 13758505101) (lf 1597536) (lf 13758505101) (lf 13758505101)) (lf 1499191) (lf 999917878962077846) (lf 1139544861982818492)) (node (lf 84023517546404981246148614) (lf 11658900736126696718364) (lf 139103053717661) (lf 3211577)) (node (lf 1812127759) (lf 1044953874296258696) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 1450155) (lf 12396716473472743178256) (lf 132506990739632) (lf 138548666662936)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 96218744414351) (lf 8929206034056162730178) (lf 68727329415221)) (node (node (lf 927837190414786698) (lf 126458199326806) (lf 927837190414786698) (lf 927837190414786698)) (lf 31339772813337) (lf 136903761928345) (lf 3260675)) (node (lf 119309428007049) (lf 1859779) (lf 6510321753) (lf 3211591)) (node (lf 811043) (lf 129207314768011) (lf 131407546245323) (lf 3228021))) (node (node (node (lf 110511187435657) (lf 13087752250) (lf 110511187435657) (lf 110511187435657)) (lf 11879702673) (lf 16443449557) (lf 66528305946681)) (node (node (lf 5570256915) (lf 16643981408) (lf 5570256915) (lf 5570256915)) (lf 16644513944) (lf 122610245066955) (lf 3195173)) (node (lf 50031738707987) (lf 56630687883271) (lf 893029) (lf 3490135)) (node (lf 100067236438150) (lf 1062970472097464460) (lf 16175177963) (lf 3408255))) (node (node (node (lf 13624270987) (lf 15435874368) (lf 13624270987) (lf 13624270987)) (lf 133603213631667) (lf 119311441748119) (lf 68727329366109)) (node (node (lf 116558702747794) (lf 136355683172466) (lf 116558702747794) (lf 116558702747794)) (lf 846779546229620890) (lf 68725718605901) (lf 3211569)) (node (lf 121506572230797) (lf 1646665) (lf 8781695141208057757862) (lf 3162467)) (node (lf 10994736874783047434250) (lf 6510207053) (lf 16040911023) (lf 136349106503696))) (node (node (node (lf 3154239499) (lf 16107724912) (lf 3154239499) (lf 3154239499)) (lf 1396146674501828646) (lf 66526426882133) (lf 1958111)) (node (lf 118207768879239) (lf 16980091037) (lf 1135028616763703452) (lf 3473723)) (node (lf 532509) (lf 58829979623499) (lf 132506789404873) (lf 3539307)) (node (lf 1548465) (lf 63228026200147) (lf 1666395641519816786) (lf 113260167282716)))) (node (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (lf 1071953480082866318) (lf 1744981) (lf 112434676543674628493180980)) (node (node (lf 79724190736521) (lf 138552827412566) (lf 79724190736521) (lf 79724190736521)) (lf 66524816023607) (lf 1794139) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1745091) (lf 1056865) (lf 3293515)) (node (lf 56628003282983) (lf 8634058124478159274122) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 1812062219) (lf 12483035194) (lf 1812062219) (lf 1812062219)) (lf 131953275027600) (lf 16443416725) (lf 13872528070710125068344)) (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 33539064422427) (lf 999920078253867210) (lf 3326245)) (node (lf 120407060603027) (lf 118211393167559) (lf 57731273482279) (lf 3359067)) (node (lf 1035927981531652230) (lf 43435743043599) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 16643981376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133053122240658) (lf 122609976631495) (lf 14020102025498824900668)) (node (lf 47832447000599) (lf 35738222026781) (lf 68725987057693) (lf 3277107)) (node (lf 990878240020267148) (lf 729161) (lf 1908841) (lf 3359079)) (node (lf 15772016811) (lf 5302198289) (lf 7584194665) (lf 10201071640))) (node (node (node (lf 5301723143) (lf 117661569302606) (lf 5301723143) (lf 5301723143)) (lf 101717107957927) (lf 66526426882121) (lf 8658067553)) (node (lf 819738705199775878) (lf 4362575921) (lf 6510338139) (lf 3277117)) (node (lf 794649) (lf 58829979607051) (lf 131957033582792) (lf 3375473)) (node (lf 1941693) (lf 63228026183699) (lf 134706483716307) (lf 128653330300956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207246dc40f08cd 0x223246ec7cf045e 0x234c46fc8b707c2 0xc24187854091c3) (w 0x6440cb854291c7 0x239e3d286ce91cb 0x22da474c05507a1 0x1c12475c8af0ac2)) (q (w 0x49416947058d4e 0x1e8e3d287a291db 0x20fa477c02707a5 0x14ac2a948f1826a) (w 0x23d6248832691e7 0x18ea365c7b50d95 0x1ecc33a48f78ac2 0x1ed43d048f98d52))) (q (q (w 0x1ece3da87b291f7 0x1af2379c7b50de5 0xc640cc87110ea6 0x23fe351876491fb) (w 0x96400849018a8e 0x1ece3d987a09207 0x241e47b89058cea 0x166a47dc8fb0dc5)) (q (w 0xa2a484c313062e 0xd241e5490b8526 0x243e3da877e921b 0xf42488c3b7064d) (w 0xe1c1e8491380a6 0x1ac635386b0922b 0x82a48bc1e90445 0x73416a4919834a)))) (q (q (q (w 0x3d40d7828e9237 0x247e2ff859a923b 0xf4a365c6cb0efd 0x95c16849218052) (w 0x24963de86749247 0x11ba493c0d90515 0x14c262492981ee 0x140428388a09257)) (q (w 0x24be0e8820c925b 0x24c60c281810f9d 0x1b72499c25b0021 0x94435a86dd8f4e) (w 0xa7c13b49358332 0x24e61708306926f 0x24ee114856d0bc9 0x17a23afc90f0ebd))) (q (q (w 0x169c45385cd0472 0x15c2cf490f8b4a 0xb6c476493d843e 0x7c40fa866891db) (w 0x1b3e367820e927f 0x1c324a0c5b30bcd 0xc643a689438f3e 0x6c42aa44e189c2)) (q (w 0x215c2e48575128b 0x217c42d88191046 0x25262498652928f 0x20d24a5c6230c15) (w 0xb4a4a6c86105ea 0x219c008494f85ea 0x1c8e3c2872292a3 0x1c924a9c2c104f9))))) (q (q (q (q (w 0x1a8437347258eaa 0x4fc0a180108d43 0x255e3da873e92ab 0x1bd24acc6a50df1) (w 0x25643a3495b8f5e 0x20fc17a88b892b3 0x20d4346883e92bb 0x258634088b892bf)) (q (w 0x258e450868d10a1 0x259641b89551079 0x5044b3c86b0021 0x25964b28145027a) (w 0x424b4c9570f55 0x212c008487d90fa 0x25b6437801092d7 0x19d24b7c8370021))) (q (q (w 0xe1426247b98f72 0x123447a497189d2 0x25ce0d8821c91eb 0x9ea4bac6a30da1) (w 0x2c0a749778526 0x176440c414f82a2 0x3c0a54151909a 0xc5425f414b801a)) (q (w 0x1ed437149798626 0x23ee47d827a8dc7 0x1baa4bdc2410589 0x1e94399497d8d4a) (w 0x209641280108e67 0x19d436887850f75 0x1b4a4bfc20f0da3 0x77410f46d38d4e)))) (q (q (q (w 0x260e0d882909303 0x20ca4c2c4e9064d 0x20a6416882908f6 0x1aba4c3c7af0f59) (w 0x124c32746a58d4a 0x214c14f88b68d5f 0x1ea435b4989905a 0xa2a4c5c1990dde)) (q (w 0x1a6436f498d8562 0xc6234cc6bb04a6 0x1a7c35f46df8e12 0x14c111469f8332) (w 0x263e311864e8d7f 0x2646169805905a1 0x8724c9c41108d5 0xc54238499583d2))) (q (q (w 0x7a42cf49978622 0x266e2ec86789333 0x16724cec6230c11 0x1ebc3a0499f8a56) (w 0x1a0433d885e8e83 0x23242ba88d49343 0x268e311864a9193 0x26963418689116d)) (q (w 0x269e429868510bd 0x269c3468687116d 0x26a647f8734934f 0x1b9e10788e70dcd) (w 0xd52473c2930c9d 0xe4c25f49ab8622 0x6c42eb855a935b 0x26c60d88222935f)))))) (q (q (q (q (q (w 0x26ce42f856110b5 0x26d642883f910b9 0x26de18883170ab9 0xb524dcc5610a89) (w 0x1afe33b81e70d7e 0x224a4ddc8650021 0x22ba4dec50b0a02 0x148c45849bf8a02)) (q (w 0x270e28088b51383 0x2716246840908d5 0x234a3dec7550f79 0x26964d288b30d0a) (w 0x271e07882550515 0x1e0a4e4c3690bd9 0x136445047838d46 0x167a4e5c7fb1172))) (q (q (w 0x1db24e6c1f103fe 0xd341e9476d8f6a 0x27462af85ec939f 0x274e17381d1058d) (w 0x1e32365c6cb0bc9 0x15405249d58f4a 0x1ed43c4404f809e 0x1ed62d285ea8f13)) (q (w 0xf4a4ebc5a50bd1 0xc4c1e549d98696 0x90416849db8622 0x1e8432049dd839a) (w 0x27863d3868e93bf 0x278e0cc80030d6a 0x140445849e583a6 0x1e2e3d7878a93cf)))) (q (q (q (w 0x8424f4c2250bd5 0xdc42c749eb83a2 0x1a44347800293db 0x1a464c387808d1f) (w 0x1bd43c0c7af0d99 0x13ee21784fa8deb 0x27be14e829f0fd9 0x207e42381d1103d)) (q (w 0x84248dc2db1235 0x1a9c37d49f1834a 0x1bee30886608d4f 0x21324f9c1a50a8d) (w 0x1bcc3d549f585c2 0x1a8e35186e893ef 0x27e602c805b0b45 0x168a4fdc50d1105))) (q (q (w 0x222a4fec05500ae 0x15844ef49ff87d6 0x28062b0864093bf 0x27ea501c5b30b39) (w 0x24b41c889fb8a02 0x281e3078666940b 0x282630782db0cd5 0x1f9a505c5b30ccd)) (q (w 0x14044164a0d8a02 0x212c14f887a941f 0x261627289849423 0x1b2c1064a13897e) (w 0x1b2e339881d11ba 0x18b250ac50112d9 0x16945034a17886e 0x140440e4a078bee))))) (q (q (q (q (w 0x132c307866a9433 0x28763c287729437 0x7dc10f46f78dee 0x1a8c3b24a1f83e2) (w 0x1d9612582c48d47 0x1dba510c1d10b25 0x28963728a238f5e 0x289e2d2860f0cd1)) (q (w 0x28a616386f70b21 0x1e363c687a50ee1 0xb0a515c5f70b1e 0x15dc2f34a2d8d4e) (w 0x1dbe3c0876e945f 0x19b23c0c1a504ed 0xc542644a318876 0x1e9c3964a338626))) (q (q (w 0x157c2a0472d8e12 0x1c763d3871c946b 0x198a500c6731401 0xa9442f4a378b4e) (w 0x17642ea81be9473 0x28ee1f2885a837f 0x1d8a51ec40f0991 0x17641e847638f4a)) (q (w 0x24362ea890c8f4b 0xf3251fc435064d 0x217a520c0290062 0x290e30786110c96) (w 0x179a522c3e50f91 0x172c33c4a478b02 0x292e1a584709493 0x20d2526c2410521)))) (q (q (q (w 0x10bc1934a4f83a2 0x294e317864a94a3 0xb6252ac4810c7d 0x148c42c4a578482) (w 0x281c2c74a5990ae 0x1514351827a940f 0x29762bf864a94b7 0xf3252fca1d0b25)) (q (w 0x172c1e54a61804e 0x29964ba820c94c7 0x198a533c1bb0521 0x1c22354c6a90f56) (w 0x278618c800313c2 0x29a62eb85d30a59 0x29ae121824913c5 0x7445144a6d8346))) (q (q (w 0x29c6290860894df 0xb62539c2570521 0x10dc3334a7584ae 0x19fc346886094ef) (w 0x13dc19284f894f3 0x13e647a892889ef 0x130c494c43b0c0d 0xe441e54a7b8816)) (q (w 0x66253fc5d114fb 0x173c4cf46998d32 0x13241d784c2933f 0x2a0e12b860c9503) (w 0x1ece33a87b30c7d 0x1d043db4a858c22 0x2a2633a84a7150f 0x2a2e27f867f09a2))))))) (q (q (q (q (q (q (w 0x2a361b9837b13c1 0xe6a547c52b0c0d 0x2a4626184bf00b6 0x17f2549c1ff0ccd) (w 0x1cfa160c5950582 0x163a354c4a70d52 0x15d42f6473f8b4e 0x1ca254bc677152b)) (q (w 0xfb61f683191286 0x1ca61fd83f313c1 0x250e1bc81290955 0x2a662f681fb0bcd) (w 0x1dce3b987850e89 0x6cc3c2c1dd0021 0x2ac00f803a9537 0xd242384a9d815e))) (q (q (w 0x13442554a9f8a26 0x244e02d89129543 0x1c82551c2930c7d 0xc1c0869d0e02) (w 0x2a9e12b8608954b 0x9e44bec97d0e6d 0x2aae03983ce9553 0x29d2556c06100bd)) (q (w 0x1840534aaf83da 0xf3e33b83ce9563 0x1ebc3dbc7b70ce9 0x1ef439b47ad8f5a) (w 0x1ef622787af8cea 0x1344559c7ad0cb9 0x1c4e3898318956b 0x168a3dec0eb0f79)))) (q (q (q (w 0x174433c4ab78a42 0x2aee04383d09573 0x1efa39bc7550e6d 0x19d41648abd8d4e) (w 0x1bb638386ec957f 0x1c1e33a82790f7e 0x2b06233802f08d5 0x2b0e1e8802b0795)) (q (w 0x9f2562c2b10c9d 0xd4c2334ac78dda 0x2b0c1aa4ac99582 0x183c55943558796) (w 0xa2c01681ba9597 0x4d455f4acd8512 0x1eee3dd8674959f 0x1c22482c9050c81))) (q (q (w 0x1c2618c87570f4e 0x1484568c5610a81 0x2b562e7867895a7 0xc62549ca930cd5) (w 0x3ac13c470d8e1a 0x1554018835095af 0xd342ae4ad98aa6 0x2b762c1855295b7)) (q (w 0x199a56fc5750c95 0x191c1454ae18c46 0x2b9609a82c895c7 0xd52573c2b1051d) (w 0x1502574c5d1070e 0x4d42554aeb8a42 0x11c407c849c95db 0x1c4418c4aef88ce))))) (q (q (q (q (w 0x2bc629086068e23 0x15ca579c6310c0d 0x2bd62a08547038a 0x17aa57bc5c70cf1) (w 0x2bee2cf8af983de 0x193a396c72d0631 0x1d543a34afd892a 0x1d560a484c88e8f)) (q (w 0x291a55ecabd0ce9 0x34c2204aff8b8e 0x2c0627286668883 0x16742cd805d0731) (w 0x2af655e82c49607 0x2c1619480d908d9 0x2a1e33a8a870951 0xd242334b078256))) (q (q (w 0x2c2e2ba85e69613 0x2c36145802d0511 0x35a297c3170a5d 0xc5420c4b0f817e) (w 0xd4618883508833 0xe6220ec3150839 0xc5420b43998626 0x106e18a841a882f)) (q (w 0xe721a9c31106a5 0xc4c1cd439d8626 0xe7e189839e8737 0x28f24b8c51112e1) (w 0x144c4864a3d8a1e 0x75e0c981d6921b 0x15ba47bc68311ed 0x14e430f456f8a6a)))) (q (q (q (w 0xcf6184833c8c3f 0xe021c1c30b0705 0x64c0ec43818616 0x15c629a857083b3) (w 0x18822b9c5350ae5 0x14e430e46218a72 0x94e0ca82528c3b 0x16c2128c19504a1)) (q (w 0x14dc2d745b18a6e 0x100e18684028b5f 0x6b2200c30d0801 0x6440d541ad8322) (w 0xcee184833a8357 0x149a19cc3090671 0x65c2924527832e 0x14a60cb85288a4b))) (q (q (w 0x26b24e2c0f31389 0x144c52549ad8a22 0x2a8627f8aa09497 0x24d249dc6831275) (w 0xc2c5524935832a 0x27960c989e4954b 0x1ca2546c30b1519 0x1a6c0014729861a)) (q (w 0x1a7634e80028d37 0xa349c6930005 0x1a5c00146958d2a 0x1a5e35a81988007) (w 0x66235ac6b70331 0x1aec0cc46b78d72 0x66635e81988d73 0xc6235dc70b0631)))))) (q (q (q (q (q (w 0x1efc33a43198e1e 0x1af63d387568ceb 0x1b02385c7a70e29 0x1e9c36246c18f4e) (w 0x1a4e3d486928d8b 0x1aea35ac7a90d69 0x1e7c3cb46bb8f52 0x1a563cf86948e1f)) (q (w 0x1c3235bc79f0d6d 0x1df43ac470d8f3e 0xe3be80028e2b 0xc6235cc77d0d71) (w 0x1d4c38c43198efa 0x1c7e3a9871e8e33 0x1cf2397c7530e5d 0x1d4c34d473d8ea6))) (q (q (w 0x1c463a987108d37 0x1a72364c7010d91 0xc3c293469d8e02 0x149618785248a4f) (w 0x149a294c30f0a51 0x14cc29245278a66 0x14a629985288a4b 0x42296c3170a59)) (q (w 0x21c40084701862e 0x1d5e43c80108ea7 0x423acc8770021 0x21d4008477d90f6) (w 0x1e7e3e580108f2f 0x1ef23d3c6811271 0x11dc38847a98a16 0x5bc1e047bd88fe)))) (q (q (q (w 0x1ccc39184ad08a2 0x1edc3dc87bb0e82 0x1f2e140825c8f7f 0x179432f82fb0c79) (w 0x23e43c189870f42 0x6ea17dc7bb0f6e 0x1d043db48798046 0x2a261bc8a889273)) (q (w 0x1822588c3b50bd5 0x23f2589c419019a 0x15a447e4b1586be 0x31c5334b178ace) (w 0x7c41694b19800e 0x32c58ec2d91637 0x2c8647c8702963f 0x1d0433088ed0951))) (q (q (w 0x23b647c87b70f56 0xd52591c69b0dc1 0x16fc5234b25870a 0x24a62178928964f) (w 0x2ca630484310c19 0xe72595c5c90cf1 0x2cb61e983cb00ae 0x2b7a597c5d50cf1)) (q (w 0xcac4f04b318c4a 0x24e44a14b338666 0x2cde26c8942966b 0x1062578c3f115e1) (w 0x18c43054b39818e 0x2cf634e875c9677 0x182a348c6910cbd 0x9045384b3f87e2))))) (q (q (q (q (w 0x19342a5828894e3 0x2d0e2ba8a989683 0x11aa049c0530125 0xfc42614b4581f2) (w 0x183c3034b47824a 0x95c58d8a749693 0x2d2e1ff8a8c9637 0x11425a6c7ad0cc1)) (q (w 0x1aa25a7c32901b2 0x1972354c5a706f2 0x261c25385f70b0e 0x144d583d28b0f) (w 0x16942cd4b5180ae 0x2d56218866a96a7 0x166c5abc1f50b45 0x2d6e06f844c96b3))) (q (q (w 0x249a5aec0290021 0x183c2fb49278482 0x1da6388876896bf 0x1de25b0c69d0ed5) (w 0x1cd25b1c5af0e22 0x148c225858f143a 0x2d961fc83790662 0xcea5b3c5ad11f9)) (q (w 0x2a4a5b4c69d0e36 0x18a43334b6b8c52 0x2dbe1c88b5896db 0x12a25b8c5b70bd1) (w 0x2c625b9c12909b2 0xac2384b19819a 0x2dde316866696eb 0x17aa5bcc2f70cd9)))) (q (q (q (w 0x1cb42004b7b83ee 0x15be0e5856e8e5b 0x2df627784f1064d 0x7dc3364b7f8cda) (w 0x101c2204b818bd6 0x1a7c3bd4b838c4e 0x2e1611e85ea8ef7 0x2ddc53bc43514ed)) (q (w 0x2e262d3865c970f 0x2e2e19483f108cd 0x11bc23380c70839 0x16be2d7865c971b) (w 0x154a5c7c5770aa5 0xd942f34b91868a 0x1004397875a9727 0x173c47944018a4e))) (q (q (w 0x23ce11e85ee8e5f 0xccc22780150781 0x2e5e295859a972b 0x9ac30f4b998b9e) (w 0x101c3034b9b8c82 0x2e6c31d4b9d8c4e 0x2e7e07c846e9737 0x17a25d0c3290aa5)) (q (w 0x15bc31f4ba383ee 0xe2c2cd456f8c76 0xecc0534ba58b6a 0x25062e38940974f) (w 0x163a5d4c32908dd 0x1daa5d5c3ad074a 0xd142334bad8d3e 0x2ec62878678975f)))))))) (q (q (q (q (q (q (q (w 0x16be38887790b5d 0x15523bcc6111711 0x282a5d9c55d06ca 0x247e2e385b3123e) (w 0x14ac5cb83af1605 0x2ed630086689417 0x97c16c4bb785a6 0x2eee5c984669773)) (q (w 0x9e25dec3691281 0x2ef45dd4bbf8482 0x19a25ddc5c70b66 0x50416a4bc18bfe) (w 0x33a5e2c1ed1787 0x2f045814bc781a2 0x1314065841a9607 0x8c415487a69783))) (q (q (w 0x2f2e2d285ee9793 0x112a5e6c0e91519 0x33458f4bcf8662 0xaa41188306963f) (w 0x198430d861916ce 0x78c2d14bd18cc6 0xc8c1a28b8c97a7 0x2f2e2af8bca97ab)) (q (w 0xa225ebc5bf16ed 0x1a7c3ce4bd984ae 0x2f7611289d697b7 0x2f7e27584e7064d) (w 0x2f862e785b31615 0x6da5f1c34708dd 0x16fc3334be58062 0xfc41b88a0697cf)))) (q (q (q (w 0x154a503c4c3098a 0xa425f2c55517ca 0x17245a14be984c2 0x2fae239864e9687) (w 0x38c2284bed8526 0x16d42cd4bef87fa 0x2fce2bd832697e3 0x2fd6247848b064d)) (q (w 0x2e425fbc5790aa5 0xd8c56c4b918af2 0x12541934bf98aa6 0x10ec5294bfb892e) (w 0x2b7e2ba8adf17fb 0xa3a5e0cbc1097d 0x130a5ffc46f0a9a 0xbcc3364c01827e))) (q (q (w 0x6aa602c5bb1807 0x32412f4c078d86 0x302e1688c0985aa 0x17da606c5cf0a5d) (w 0x148c607c7b913aa 0x304e12a82909823 0x11b260ac55f0a89 0x193c14784310a9a)) (q (w 0x305e15880f90ca6 0x2de260cc3f108d9 0xfdc5a54b798b76 0x1ebc1fc8bce9697) (w 0x306e2908c0e979f 0xb42571cae30c11 0x183260ec25703c6 0x170c4794c1f882a))))) (q (q (q (q (w 0x1c2638485269843 0xb4a611c4cb0cc5 0x1ac0524c2584ae 0x19a417a84f4984f) (w 0x19a2614c62315c2 0x2c4c3034c2b8b82 0x30b629085a09627 0x2e42617c2571599)) (q (w 0xf2a618c52b0b9e 0xdc41e54c33870e 0x30de0b484a8986b 0x1b5a61cc3851781) (w 0x11ba119c2330d6a 0x297236bc34b11de 0xe02477c3230c52 0x6ea38ec6df0e3a))) (q (q (w 0x1ac0ae4c3b8aea 0x2e162db8b84987b 0x2d6a61fc3930795 0xac45f24b5b88fa) (w 0x2dac1934c418ca6 0x30e61928c3896d7 0x2db64c28b6d064d 0x16ba621cbdf0989)) (q (w 0x2e322d7c65d0756 0x168a622c323067e 0x311e2e8839511d2 0x2fc2624c3410795) (w 0x11c25f8c5d1070e 0xc8c27a4c4b87e2 0x313e118869e989b 0x31462b481a10a85)))) (q (q (q (w 0x314e388879b0c39 0x28fa62ac07307a5 0xa6c0cc4c57875e 0x316e1ca83d098b3) (w 0x317620980fb08d5 0x101c62fc6250c0d 0xc9c2bd8a9898c3 0xc845744c638b96)) (q (w 0xc84192849895d3 0x301e0e08c068933 0x3196190833f1659 0x3102528c3af14a1) (w 0x2a1a620c6770aea 0x61440c4c6782d2 0x1c443cd481d903a 0x31ae288867898d3))) (q (q (w 0x7542ca4c6d8b96 0x300620a8c0083ab 0x2a7a637c42d0839 0x2b72638c0cb0186) (w 0x1e42639c55306d2 0xc945eb4c758e6e 0x17541a08bf697af 0x31de2888b2e97ef)) (q (w 0x113263cc34307a5 0xfe42254c7b87f2 0x31fe49982d298fb 0xb1a4efc8f913bd) (w 0x9041444c8192b2 0x3216332864a9907 0x106a643c6a7058d 0x7ec3344c89819a)))))) (q (q (q (q (q (w 0x66c29085429917 0x323e09584a8991b 0x42648c9890c79 0x11ba649c02d018e) (w 0x79c16a4c958696 0x32660e6820c992f 0x326e41883e11059 0x168a64ec2ab1065)) (q (w 0x2c843d34c9f8a56 0x328617386629643 0x328e09681310d39 0x1a6a652c2270d2d) (w 0x662653c12f0266 0x8540db4ca9844e 0xdc455542158052 0x10dc21686069557))) (q (q (w 0x32b604482209957 0x87a657c52b1955 0x23c1ea4cb18472 0x32d628883d09967) (w 0x88a65bc42d0831 0x144c33c4cb9837a 0x8840f782229977 0x131406584be997b)) (q (w 0x2ce62168b38997f 0x168c2ce83b10731 0x31a66348b9a9983 0x59a661c68d1249) (w 0x2a72662c163017a 0x19b254ec0af06da 0x2d5a663c1f703f6 0x1cfa5abcb970a56)))) (q (q (q (w 0x3241684af195e2 0x7f40b04b9785aa 0xd041934cc982be 0x28524b8c9711997) (w 0x124c3f34ccd80a6 0xf4a14ec29d1312 0x29345074ccf8bb2 0x1e2410785fd034a)) (q (w 0x1e1e3c3877f0da6 0x292a3c4c2e714dd 0x28da530c34b14c2 0x27de17389d313ee) (w 0x1dc433589d516bd 0x22c1e64a6f85b6 0x13f45244b5f8696 0x26142614cd193f6))) (q (q (w 0x335627e867899a7 0x28640d288fb1401 0x27ec2ea85d9137e 0x3ec07e8a149403) (w 0x1e2c5034cd7937a 0x150a66cc4fd1446 0x24a66dc7710ec6 0x176426483cd14c2)) (q (w 0x2ff65fe864a8127 0x194266ec57f14a5 0x311c50a4cdf8c1e 0x27ec4de84fd0696) (w 0x1044207852f14fa 0x27ec2e889bd09fa 0x295c2fe4a7d925a 0x311e11c85ea94af))))) (q (q (q (q (w 0x20fc0a481471429 0x132c5ef87fb13ee 0x132425f88b9024a 0x292c19f83c31426) (w 0x26f433984fd08e2 0x172c459886f125a 0x279c2ec8a190a02 0x284e4fd8cd50ba2)) (q (w 0x30c0a48a611429 0x27ec4de84fd096a 0x2802525ca13125a 0x280645b8a0d054a) (w 0x283c2398bf511ea 0xe4c1e18cd708ce 0x26f427e8a810992 0x172c459886f125a))) (q (q (w 0x36428089fb19aa 0x21c50a43c39426 0x24c1e68a6119c3 0x27ec4de84fd08ba) (w 0x12d450980c319aa 0x22e2049c3c3125a 0x2f7c4c287fb13ee 0x20fc0498467067e)) (q (w 0x19cc27e84cb1496 0x22cc437892d137a 0x176450c85010b96 0x27ec66a85d113ce) (w 0x2802049c3c3024a 0x2b0407b847317ea 0x335c50a8385141e 0x30c04989ad097e)))) (q (q (q (w 0x22cc50980d90786 0x26f427e8cd50b96 0x1404437892d13f6 0x169c5c388b88127) (w 0x1e1c2f243c38b4a 0x29045af807311ba 0x13f447583c3079a 0x140445a83f10ce6)) (q (w 0x286425e845708aa 0x17444e189e70bb2 0x26f44968093081e 0x11764fd85d5137e) (w 0x13f45af817b0f9d 0x27ec4968093097a 0x11742498a0d0a02 0x5cc3fd445d937a))) (q (q (w 0x150c103859082e7 0x1e0c47f8a1d0bca 0x14c1e644b58ce6 0x27ec27e845d142a) (w 0x12f44de84550822 0x83222ec92d0126 0x11741e547878da6 0x24b44fd84fd097a)) (q (w 0x117604989bd08aa 0x24b427e8a050989 0x2fd41c283ca91bb 0x27ec27e85d518e6) (w 0x1154496850110de 0x26b62ee8093137a 0x13f466a83c90989 0xf2622e892d13f6))))))) (q (q (q (q (q (q (w 0xcc2c7819b19b5 0x28541b588eb0786 0xe141c9832717ea 0x270c1e484c506e2) (w 0x279c29889ad137e 0x27ec27e845d11ba 0x103c208850110de 0x115c22a892d080a)) (q (w 0x22ca1e1c093137a 0xf0e28083c319a2 0x1b5c1e8892b1429 0x24c20889fb09fa) (w 0xf261e189bd125a 0x11761e680271999 0x27ec27e833f08de 0x26f449680930822))) (q (q (w 0x13f4231845c91bb 0x24b4049841113f6 0x29bc45c445d937a 0x7443c485911452) (w 0xedc41f87fb0b4a 0x285402681490286 0xfc422e846f0696 0x49450c88b50822)) (q (w 0x103c4e188dd064e 0x17544df85d113ce 0x27ec2ec84fd098a 0x24c20283c30792) (w 0x1404437892d137a 0x336439f88b88697 0x6942a187611446 0x22cc4df8a191386)))) (q (q (q (w 0x172c2ea85d90abe 0x8450786d706de 0x285419f846f19ae 0xe4c25e89e7064e) (w 0xd2c1b88a05070a 0x21bc4fd84fd0786 0x103c45a84050822 0x14044de892d0126)) (q (w 0x27ec0458ce08697 0x26f449680930822 0xf0c0ba87ce8787 0x13b419f87fb079a) (w 0x140443784fd130a 0x24c1a584b113f6 0x20fa1e4c9bd125a 0x7340e8878f14ae))) (q (q (w 0x22d41f886cb096a 0x270c4f3834b0966 0x24c207850114fa 0x28644df89bd125a) (w 0x283222ec3c300e6 0x23ac5fe849302f6 0x1f3c207845d0abe 0xf2445c85a70786)) (q (w 0x27ec4868a7d13ce 0x26f4496834b0962 0x22ca1e1c5010126 0x13f433c83c30b96) (w 0x1ec21e1c50113f6 0x23ac2d38779096a 0x172c66e88b3116e 0xf341e8833f08aa))))) (q (q (q (q (w 0x19cc27e8a190786 0x279c26588b5080a 0x26fc2078a7d1386 0xd2c25889fb121a) (w 0x22e44de892d0126 0x13f44cd85010792 0x31bc237409393f6 0xf0e06280108697)) (q (w 0xd4a1e4c25d0c19 0x1176238846b06c6 0x183225ac3e50f9d 0x103c1e44673881e) (w 0x1b5e0f38bb88d97 0x15723b0c1b1051d 0x1bd416341b7836e 0x1e26068811c8deb))) (q (q (w 0x273a14ec29d1059 0x1dbc2c947b18baa 0x23761a4855c8edf 0x151a495c3670235) (w 0xd240db492d8652 0x26f60dd8be8935b 0x26fe0d3819f13c5 0x19ac33483b509e9)) (q (w 0x273e12585fa9387 0x279e1b885a50b3d 0x17924fbc5d118b5 0x193c2af860f0d22) (w 0x1b1434b46918ca6 0x28063c585fa93f7 0x9da502c6d30415 0x14cc4f14a0d8496)))) (q (q (q (w 0xd94237430f861e 0x171c5ac4a0f86d2 0x28562398ba89427 0x2866014802b0ab9) (w 0xb4a514c02f0ab9 0x17541e84a4b85e6 0x106c21784c494af 0x66c6414a618eaa)) (q (w 0x1a9c10582c314df 0x10bc20d4a7d8da6 0x2e1e0d288ae96bf 0x334a5d4c5cb18f1) (w 0x28cc19184e516aa 0x90c17282c289cb 0x316e2e2866c96ab 0x31e60e885230b21))) (q (q (w 0x6ea526c19b1499 0x28d43254c838a9a 0x33461b289aa999b 0x17e266ac3631355) (w 0x188c5534cd78a46 0x336e2bd85e699b3 0x12dc33c4ce18b96 0xbcc33445978b2e)) (q (w 0x33412e85bb19c7 0x339631186090c0e 0x339e2ce83b10b45 0x214c674c3e11099) (w 0x33b61f0885299d7 0x33be44181851099 0x15fa678c6d10421 0x6944bf4cf386d2)))))) (q (q (q (q (q (w 0x33d61f0885a92ff 0x11325c3cb871059 0xbac3fd4cf781d6 0x33ee03680ae99f3) (w 0x1f2267ecceb10b5 0x168267fc8530306 0xe2c2de8d0183c6 0xc54066825d064e)) (q (w 0x1cc08180329a07 0x112c39a87230782 0x224a081c4730662 0x40c39ac89907c2) (w 0x37c5548b5a8207 0x22bc41787e91553 0x25f45ad482f912e 0x21fc3f081a504ee))) (q (q (w 0x40c441881b104e 0x442e981b9105e 0x12dc1cb83910cf2 0xfc418a824106e2) (w 0x1f82081c0cd0526 0x21fc55c88831552 0x1e0440e481b904e 0x1ce43768c9b10ff)) (q (w 0x1cd423983310896 0x174c2e8882f1036 0xdac0818bd30cee 0x103c6818363092e) (w 0xa4c65583f10482 0x33cc326825d0126 0x40e3048607019a 0xf8446a867f0f71)))) (q (q (q (w 0x22e433e87b88e6b 0x1a243dc47399166 0x1a8439c87351116 0x326c413473590fe) (w 0x22bc1f088c48e73 0x174c39c8735110e 0x2c4c22986791572 0x193414980930206)) (q (w 0x181c1208ce519e6 0x2d5a081ccab0c12 0x173c2298b13096e 0x40c655860715aa) (w 0x12dc5e9825c8207 0x2bdc2e384531626 0x181c0668cab0206 0x16dc2ce41038c12))) (q (q (w 0x59c0a647358b8e 0x7fc2d182d500b6 0x102c494859d0402 0x78c67383270866) (w 0xc5430480cd04ba 0x24c467f481b8c0e 0x2c4a44bc0af105f 0x23522cbc6070b2e)) (q (w 0x16c1cc497d8d16 0x19e416a85131553 0x206c1918597081e 0x339c2d1859d03fe) (w 0x181c066825d03c6 0xdb444b45978c12 0x78c39a85cf14ba 0x182430380cd04ba))))) (q (q (q (q (w 0x206e2cb81030c96 0x7dc2d08aa905a9 0xe62554c1e303f6 0x206c10085a100a2) (w 0xc842e8840f1552 0x1cd42cb85cf14ba 0x181c066825d03c6 0xb5240dc1030c12)) (q (w 0x8040fe85a1097a 0x7dc44b4aa983c6 0x9740f184bd05aa 0x7ec44b4b5b819a) (w 0x2c4c5548b5b0b42 0x2974191836d1036 0x78c39a85970b9e 0x334081864b04ba))) (q (q (w 0xb52081c6090c0e 0x19d22cbc59d03fe 0x28b6170881b945a 0x1d62554c0831099) (w 0x2d725adc9bb07c2 0x2d7610f821d00a6 0x2d7264dc3e11071 0x76c67fc2d5172e)) (q (w 0x19a421d862c9a07 0x2132683c66d1a0b 0x342e3e48d0987ca 0x34362e6823916b9) (w 0x18c2687c5cd188d 0x872688c6091652 0xde44284d138b9a 0x345e1f187c89a2b)))) (q (q (q (w 0x132268cc27f0569 0xd340194d1b819a 0x347e5d983509a3b 0x213a690c52b0ab9) (w 0x3012691c8570662 0x301617985bb1a0a 0x2172682c3290ab9 0x1062692c3f10c1a)) (q (w 0x28c43164d27885e 0x34a62e08d0e9463 0x77c695c5bb0b39 0x287c16a4d2d8ba6) (w 0x28c43154d2f83b6 0x27fe1f189fe8c57 0x28c626884d31009 0x2204698c3e1114d))) (q (q (w 0x34d62e585ec9a67 0x34de41f84d30fe1 0x17a269cc5d708b9 0x1d742934d3b8b66) (w 0x34fe209845c9a7b 0x1f526a0cce910b5 0x2a041cd4d4387c2 0x6bc148439b8992)) (q (w 0x351e2e98cc09a8b 0x22aa6a4c5cf0ab5 0x28c651887f909be 0x352e2e385c90a59) (w 0x1ca26a6c6230cd1 0x351a6a7c37b06e6 0x174c48b4d4783d2 0x2cfe3078b3e922f))))))))) (q (q (q (q (q (q (q (q (w 0x220c25ac4b51165 0x27fc6a187cc9aa3 0x272a4ffcd510f9b 0x6cc11049cb9462) (w 0xb41104a319432 0xf0c33b8d43804e 0x1cd26a8c28f0512 0x33cc3274d5383be)) (q (w 0x15fc3294d558c9a 0x355431784370646 0x9a41d48b14886f 0x179432f865d038e) (w 0x50c26242698cfa 0x8726abc397162b 0x356633b81f503f6 0x8b46adc5610bc9))) (q (q (w 0x357e01b811a9abb 0x17ba517c5c9145d 0x17242f44d618af6 0x17242c04d638aea) (w 0x17f26b2c5eb0bde 0xde42554d6793aa 0x35ae0a284c29ad3 0x10745c6800706a5)) (q (w 0x35be0e885909adb 0x1cbe1b483630e5d 0x15e45d9827f0ca5 0x1b7636e86969ae3) (w 0xf326b9c05b02a5 0x7fc5bd43cd879e 0x22e434288d8879f 0x258442949a19342)))) (q (q (q (w 0xbdc338496194f2 0x17542bf467196fa 0x24043dd4a798b96 0x7fc2f549018a46) (w 0x11ec24087e696f7 0x1fb423e88b69aeb 0x12143f147ed9aea 0x33413047e39126)) (q (w 0x1f8c44e4d758c06 0x175c4d847e38fda 0x119c1b28ac88fdb 0x35de296860c9363) (w 0x9826bcc0550439 0x35ee1478289018a 0x18f26bec5d30cf1 0x11ec42f4a27944e))) (q (q (w 0x24f60f5893c9aff 0x17f26bccd790441 0x31d61fc8c7b18ea 0x3606190839d07a1) (w 0x1c826c1c5d70cf1 0x3640904d858d92 0x14c618b85309b0f 0x324a534c31714d1)) (q (w 0x115c59c4c93862a 0x236e28788da9673 0x26625d2c5c71749 0x172458549998ba6) (w 0x315e1898c569617 0x2c22528c31514a1 0x189c5804b098a26 0x2bb62838aec9603))))) (q (q (q (q (w 0x1bea619c5d11865 0x19f451b46fb8cf6 0x33de2858cf6946f 0x34ea63dc50318f5) (w 0x175446e4d3b8b8e 0x351607e8d4491bb 0x2e0a4a1c5051285 0x141c5b94b83891a)) (q (w 0x2cde2828b3696e7 0x2fba622c5131889 0x1404661450b8a16 0xc3e0cb830e8a03) (w 0x35725f7c6771a71 0x174c49e4cc38d06 0x13e600484f8927b 0x1cb2548c9791521))) (q (q (w 0x14e4629472d861a 0xc2e185871c98a7 0x32e238ec505179d 0x144c6324bcf8bb2) (w 0x26b62ea89ac98cb 0x241a4b8c31112e1 0x19ec54249078d06 0x2e562848b94950b)) (q (w 0x305a592c3211649 0x14dc5b3448b8916 0x2dbe2e88b6e96cf 0x2c5a4dfc191137d) (w 0x173433c4b178a6a 0x143628687be982f 0x1a4217dc67b05f5 0x1404c46918cfa)))) (q (q (q (w 0x1741cc4097812e 0x29fa04cc59b0b3a 0x13bc5c147bf8a22 0x2e0e2818c7c94ff) (w 0x2fba63ec48f1889 0x1a0c3bc4bef8bb2 0x32e62e78b568ef3 0x2c9236bc00b0dad)) (q (w 0x14145444b258a22 0x282e2e78a0a9513 0x28b24ecc51313b1 0x14245b24a2d8d02) (w 0x2c0e18a8b0296cb 0x34e645c81791009 0x2fa25bac02716e9 0x8ec2f64d5d835e))) (q (q (w 0x362e29185429b13 0x8726c6c3911969 0x3c4b54d8f83ea 0x1d742944d91801a) (w 0x98400381ba9b27 0x365e1a9846e9b2b 0xa3a6ccc5cd0bd5 0x6c46aa4d9b804e)) (q (w 0x364412c87849b3b 0x21842d385908f0b 0x367e6ce828e9b23 0x160a6d0c05916b9) (w 0x22ba2c1c5551766 0x12b26d1c88707c2 0x1bbc1564c35986a 0x144c4cd4da58d6a)))))) (q (q (q (q (q (w 0x15c65d685709b4f 0x425d6c32f0e51 0x347c2ae4da9835e 0x36ae1c98cb49a3f) (w 0x36b64508c7b1125 0x16526d7c3790959 0xe445614db186f2 0x36d62e085ea9b67)) (q (w 0x36de5b989690cc1 0xb4a6dcc36d0075 0x30c1694dbb827a 0x30c0dd82869b7b) (w 0x3e41454287800e 0x37062e385ea9b7f 0x16526e1c2571a21 0x170433647738ee6))) (q (q (w 0x371e1fc85f69b8b 0x37262e0862b1855 0x17ba6e5c1f505a1 0x17442ce4dcd8abe) (w 0x235430888d09b9f 0x1bfe35c86fe9ba3 0x2e5c16a805b0299 0x37562918ad09ba7)) (q (w 0x18f266ec43b19b9 0x346c1694dd78ac2 0x174c67f4d1b828e 0xc4c5e94dd983d2) (w 0x32c3064bd3862e 0x377628884c89bb7 0x2b026efc40f0c0d 0x5142624de1881e)))) (q (q (q (w 0x2d161f88b449bc7 0x37962e6823b043d 0x16826f3c2f105a9 0xb62606c59f181a) (w 0xbc1474de98186 0x2f64016828a9bd7 0xd8c51f4ded84ae 0x265e2358471132e)) (q (w 0x10626f7c3d90e25 0x10d43274df18966 0xa46cd4df38c52 0x37d61a183cc9b37) (w 0x287a317c2570c5d 0x88a6fbc2d900a6 0x37dc1684df9835e 0x37ee0fb8d789bef))) (q (q (w 0x341a6fec5d30b45 0x7ec2ce4dff83f6 0x380e0d882889c03 0x381633d87ad0df5) (w 0x2cfe2548b3f0cc1 0x249447c87470f56 0x1ebe3d78c7a9c0f 0x9e2704c14716b9)) (q (w 0x1c941e04e0b8496 0xacc3274e0d924a 0x38460ed8b969c1f 0x221e44381a5104d) (w 0x24ba709c1270ff1 0x17e23b7c1d10ede 0x1e362918d6f0f1a 0x15d45f24e158496))))) (q (q (q (q (w 0x3866311864c9c2f 0x386e44183791141 0x9da709c1351c25 0x148c0d28d6f144a) (w 0x17245f24a258496 0xe9c212876897cb 0x17e41ae81c90ae6 0x150c2a385950bfa)) (q (w 0x148c0e88a250416 0x1ba450e88ff12ea 0x92c13b86e50f16 0x171c50146e5834a) (w 0x28962ba8be48ed3 0x11aa52dc1a514b5 0x36c3f44be581b2 0x5fc3e74e1d834a))) (q (q (w 0xdc42c94e1f82f6 0x281650286749c43 0x231e41981a5118d 0x130a711c5c90aa9) (w 0x143c2078a81132e 0x389e1d489e09c4b 0x38a61b2836911b5 0x31400883931361)) (q (w 0x378446d860b0a92 0xc9c62b843b1252 0x28cc7128a3d1c52 0x103c28784c31502) (w 0x34007815291b7 0x378633e87ba9503 0x38a619880830781 0x29c2715c0eb04f5)))) (q (q (q (w 0x18f449b85430c1e 0x29c63d186a10ec6 0x150a716c1e31a55 0xdc455b46a38d46) (w 0x38be1988e290a8e 0x9f2718c1cd0415 0x9ac0cc4e338492 0x4271ac5390386)) (q (w 0x249271bc0f301ee 0x20c4414e398126 0x57403684f29c77 0x5dc3fd4e3d82c2) (w 0x39060be87e69c7f 0x224a721c0770d35 0x273a722c50f01d6 0x183c5f549cf87f2))) (q (q (w 0x2c863408b2097d7 0x2bca723c5a71add 0x392618b8315063e 0x36da725c1e11245) (w 0x36de17584d90d02 0x12aa726c2570c15 0x17446c64c819902 0x393e0d88d589b1b)) (q (w 0x394610081fb0155 0x1c42729c4cb02c5 0xba434f471189b6 0x395e0e685929cab) (w 0x76272ccb1f0c19 0x136c3894e5b8082 0xe5c2d144db89ba 0x82c72d820e9cbb))))))) (q (q (q (q (q (q (w 0x137626e87109cb7 0x6d4388c0f5051d 0x39862f88d7a9cbf 0x1a7a731c1b315b5) (w 0x37da732c2a30532 0x18d432f4df783ce 0x19642f24e678bca 0xe4c55d46598c7a)) (q (w 0x39ae04587b09cd3 0x1642736c1eb043d 0xe4465f4e6f943a 0x39ce50c8d1e9ce3) (w 0x324a73ace650e25 0x6144274e778726 0x39ee098868e9cf3 0x17aa73ece791125))) (q (q (w 0x157c7114e7f8b6a 0x169c7378de09c47 0x321e64386749d03 0x275a741c0931459) (w 0x275e31e865f0abe 0x6f2623c5b7188d 0x2ca420c4e858052 0x66c13e4e878c1a)) (q (w 0x261c3a08b3e9d13 0x3a2e0cd821c967f 0x17b2746cca30e25 0x39c3474e8f8aee) (w 0x3a4e2698c8e9d23 0x149274ac4250c41 0x25645764e978eba 0x7347458a0c9d33)))) (q (q (q (w 0x10e40b34e8b8dda 0x3a76311866a9d37 0x375a74fc24b1579 0xd742b94dd78d06) (w 0xc9a750c5430a8e 0x27262f589c9076a 0x278a54eca9d0bdd 0x14ac68849e3833a)) (q (w 0x8440b7827c9d47 0x39ee0968e7a9d4b 0x68c0ce8ea78d2e 0x1b4c55f8b551d4a) (w 0x3a9633a86a70dda 0x29aa748c0e11d21 0x3aae0d18ea9833a 0x13443304ead839e))) (q (q (w 0x206e0e8881a9d5f 0x17f26e0c5b31b81 0x149474ac5f91d2a 0x1a5c34f86bd0f3a) (w 0x3ace2958ce49d63 0x1514294801d1679 0x8941074b3d8a86 0xc944948b6a9d6b)) (q (w 0x33412e4eb78646 0x390e03e8e429d73 0x19aa75dc5270eb6 0x10d44e446278c4e) (w 0x1b9e3738a0c9d7b 0x2cfe2688135167d 0x2cfa75fc52b1a3d 0x17aa4bdc13512f6))))) (q (q (q (q (w 0x7ec2cf4b3f8476 0x170c5f94ec183de 0xb0a2e1c5eb0bda 0x1ac0554bf383a2) (w 0x35e46a183c29d87 0x350e0d887610512 0x17f26a8cd791aa1 0x66c6c74ec58a46)) (q (w 0x3b2607889509d8f 0x33ce4c78cf31c31 0x386474e836916f9 0x66c1464ecb931e) (w 0x1904214861e851b 0x1dec2d8461f8c7a 0x1dee1b883cc8b63 0x2dfa766c1f71b81))) (q (q (w 0x125c3294a2f945e 0x16525bfc2b10af2 0x3b3e29187b71446 0x2bb2768c4cb0ccd) (w 0xde45104ed38996 0x3ade75b8b129443 0x1bd60e886f5125d 0x22a2591cb2304a5)) (q (w 0x47a76ac8d909a2 0x79c5e1411f8046 0x3b5e0a08de69787 0x4ee34a86ad0275) (w 0x7fc34ac1f505a9 0x3b6602d83cc8d5b 0x19d276dc0910441 0x1bfc17647878f0e)))) (q (q (q (w 0x1bfe2958ce685db 0x232a76ec5bd0b3d 0xcc44f94edf87c2 0x23261f088c89dc3) (w 0x358e0ff81f71ac5 0x88a76ec1e31db9 0x2c2c4574ee38122 0x11345f585fa9dcb)) (q (w 0x1ee4149873713aa 0x3a225f5c707124a 0x16242fc4e898482 0xdc40e68ab68b13) (w 0xcc471482110a8e 0x13445a64ab7834a 0x3b9e11b821e969b 0xf844474ee983b6))) (q (q (w 0x21410f4eeb91aa 0x27bc64e87da9ddb 0x27bc51c87de993b 0x1e1e0e6878693df) (w 0x36d251cc6231625 0xbcc4c84eef847a 0xfe44a5885c9de3 0x1e1c16a4ef387e2)) (q (w 0x3bd61948b828f0f 0x30226e5c2f31b95 0xbcc34a4c0983ea 0x7bc31485c28d2b) (w 0x19dc17982d51856 0x3be61798dc49def 0x51477dc6950cd9 0x234a77ec4ed05ea)))))) (q (q (q (q (q (w 0xe5c2cf4eff87c2 0x8b45544f018cee 0x3c1621f8b0e9e07 0x2352783c3bd1541) (w 0x11b2175c80105d6 0xf5c4f04f0986a6 0x3c3633b8eee9e17 0x47c0dd4f0f9166)) (q (w 0xa3c249848b01a6 0x213a08fc2b101f2 0x3a8a788c8930d1a 0x90455e4ea384ae) (w 0x371617b8dc49e27 0x18ea78ac1d1190d 0x83278bc5390a6a 0x3ac445a42bf857e))) (q (q (w 0x22bc1628eb305ba 0x20b40d2819d1d5a 0x22c4436880f115a 0x2b9a78cc6331172) (w 0x3c660cd8f1901f2 0x37b474389910e01 0x3ac4154f1b84ae 0x4bc4f04f1d9122)) (q (w 0x3c8664c82d49e3f 0x154a604cc091b95 0x3022791c3170622 0x3b0a604c66d1d3a) (w 0xe8c2554f25847a 0x133c3db87411e4f 0x37b43808e869e53 0xbc478d4f2b84ae)))) (q (q (q (w 0x1ac0534f2d938e 0x379a798c0351e5f 0x22c7984f3383c2 0x3cd60f082d49e63) (w 0x3d404581b51a39 0x1ac0b14d1d806a 0x3ce604380a69e6f 0x1c0a64f3b80c2)) (q (w 0x10e45874f3d800a 0x29221cc1210232 0x366c6f3806b03de 0x51c4dd4f3f806a) (w 0x7cc0ae4f418292 0x10e27a1c2f105aa 0x3d4586828f0046 0x1400381528873))) (q (q (w 0x19dc11e8b709e8b 0x3d1e036815e96e3 0x2ba7a4c2f71e6d 0x15ec3294f4b844a) (w 0x3d3e5fd8f4d864e 0x3d461db8cc51ae5 0x57a7a9c0d3064d 0x4827aac4e701a6)) (q (w 0x2dfc1b68acd050a 0x194c3278629064e 0x316a7abc2b117f6 0x35ea62dc2f709e2) (w 0xbdc62d8f571d96 0x207c4664f598562 0x3d6e1ac833c903f 0xe64236800506a5))))) (q (q (q (q (w 0x9dc4ee82109ebb 0x3d7e1798c1c93bb 0x1c6c0ec89f10679 0x4cc653869d0d8e) (w 0x3ba19ec309025e 0x64410840ef8d56 0x320c23646ab8326 0xa3c0908d750046)) (q (w 0xac44a48dbf0c9e 0x16ec17b8d4c93e3 0x3e424989f09907 0x82c52682c893e3) (w 0x1fec0a28786949b 0x20c0bb830105fe 0x61440e85111106 0x50479a478785b6))) (q (q (w 0xd40f780ac9e6b 0x4f40088f618116 0x90416982d11322 0x3d8e43780eb0e0e) (w 0x25b47b2c1411e65 0x3cc61588f31138e 0xbf43fd8f63105a 0x14540bb89310602)) (q (w 0x22dc44982db0f0e 0x13542444301830a 0x33dc22884a906b6 0x3ac39e8e4307f6) (w 0x13541b08c528913 0x198c2f2865f09ae 0x329c24481708e7b 0x1a5c3628e5b0346)))) (q (q (q (w 0x122607585a70332 0x1a4439e847318f5 0xc1c14d82950912 0x1cdc35280eb045a) (w 0x1b4c38289250e8e 0x23e43d5877f0cea 0x5c409286ac8913 0x3c9411e80730bd6)) (q (w 0x1224348c8b30cee 0x21b440788ad020e 0x1a9445080eb0572 0x224c40e88b7124a) (w 0xc1c11686908913 0x281239ec2930d8b 0x90413882d1039a 0x8b41fc830717d6))) (q (q (w 0x3c3476588b3116a 0x1cf424488b912ba 0x249433a86a50e0a 0xae4437881d1142) (w 0x122644980eb116e 0x1fec10681cd1bcd 0x22ba39ec6750da6 0x38ac45981a5152e)) (q (w 0x1cf41128303045a 0x220c04186750dda 0x20742448511028a 0x5dc3fd8931116e) (w 0x1a2c78744899126 0x20b424489610e7b 0xc060c289310602 0x51479f8f3312d9)))))))) (q (q (q (q (q (q (q (w 0xac44e38f310a2a 0x5dc49887fb0602 0x36ea180c185116e 0x12265e2896d04aa) (w 0x1e1e4c88b0d0021 0x17ec3088dc91171 0x22d41fc87870482 0x18cc43789c71e36)) (q (w 0x2e126ddc8a11126 0x19641764b858cee 0xd342ad855f0d22 0x2644169813d12da) (w 0x19dc16d82ff04ca 0x1a1c15c880f115a 0x9040bb87fb1262 0x6940ce88af0d8a))) (q (q (w 0x1dfc3d08e2b0336 0x1c1c35287050dda 0x1454492867511f2 0x1fec4988687103a) (w 0x224c41680eb02ee 0x90417882d2869b 0x3ac1a681450e0e 0x1a1c319882d1312)) (q (w 0x5dc3fd88930602 0x19a445c434d830a 0x18f432c85a50c1e 0x18cc45788eb1ab6) (w 0x4f44b6465985b6 0x341422846918282 0x8341fc819b02da 0x73445a85310416)))) (q (q (q (w 0x1a4416982d504ae 0x228433b8d1d0912 0xdc2c044898a22 0x1ac11e88971a6a) (w 0xbfc24486591166 0x1cdc31982db05fa 0x1dfc33a86d3124a 0x1fec49888f90f42)) (q (w 0x1a1c40e834d02ee 0x19660c288930602 0x17ec68386111171 0x9046ad83f90b4a) (w 0x3c6c3c388af116a 0x2284319886f0912 0x1b4c49287370a22 0x275447c877f0cea))) (q (q (w 0x271c449881d0f72 0x8b4183829305e2 0x1fec49886750e0a 0x1226343881d02ee) (w 0x1ab2362c5111b75 0x3c942f5808b0d22 0x19dc1498307044a 0x36ec17886c49b77)) (q (w 0x275432c84891166 0x1a1c33a87b90e0a 0x5dc3fd89310602 0x3c82244c34d030a) (w 0x138232cc2db05fe 0x1ecc1d6842708fe 0x184470283030cbe 0x95c0e688b5041a))))) (q (q (q (q (w 0x21b445682d305aa 0x1b4c32c88f90f56 0x22e417886870cea 0x127c77e81450106) (w 0xd3424485151106 0x207418081770ff6 0x9ea180c1851126 0x3ab40b88e4318b2)) (q (w 0x1a9437682490486 0x249433a8c87157a 0x20741a6c2e10d02 0x4d4436880f115a) (w 0x61441685111142 0x1b167288d4c8913 0x22d41fc824b17d5 0x1a940b880730d8a))) (q (q (w 0x3c34459868b124a 0x3ac28888a1026a 0x1f403b8ea88d8b 0x1a9437681711c56) (w 0x262449286750e0e 0x122445c86c5134e 0x207441680eb1262 0x224c436880f115a)) (q (w 0x20fc28888a1026a 0x3d62362c1850602 0x4340b34c5990de 0x198c30784cb0c9e) (w 0xe542cf85a50cbe 0xa2c078896d00c2 0x9043d588b1161a 0x2af447c81cd03a2)))) (q (q (q (w 0x36ee1588677190e 0x396e14580f11d0d 0xb843408dbb1039 0x12a426b83809b77) (w 0x83c72183fb095a 0xa240cc819b0e3e 0x2f245908293054e 0x321c0e881cf045a)) (q (w 0x4d41708abd0482 0x1b4c38289250e8e 0x26aa5e4c6810cea 0x168c1e680370aa2) (w 0x1cc0308395014e 0x364078817112da 0x19dc58682890516 0x2f245c288b29d53))) (q (q (w 0x321c0e888b11793 0x1a041708dbb116e 0x21b440788ad103a 0x228409a83b91126) (w 0x29bc1644dbb8a22 0x3ab633a86a7140a 0x22bc4758a271985 0xe544b64a27916e)) (q (w 0x12a277ec259193e 0x286e1fc85fb1436 0x22d42958efd1cb5 0xaec5138d1d1436) (w 0x2284449867705fa 0x74445881cd0a22 0x43c558896c9437 0x3ab403980f501e2)))))) (q (q (q (q (q (w 0x1b4c0e8892f149a 0x3aa2526c6750d4e 0x3ab40e68a1b1e26 0x1e8449287470d4a) (w 0x293445887b913aa 0x24c411688f90efe 0x286e28888a1026a 0x2bb431583711731)) (q (w 0x2de42dd84cb0cd2 0x22c450d8293144e 0x228409a822d149a 0x24943a389310a22) (w 0x18ae47c87a10efe 0x74452682ff190d 0x286c5c288b09437 0x31644d3862b1166))) (q (q (w 0x1b144988dbb1172 0x14444508135103a 0x38fc0c28301107e 0xbdc45c462b830a) (w 0xc0441f84890d8b 0x224c41680eb0c56 0x12260c28e3f030a 0x7441208ea91161)) (q (w 0x321c55e86a5039a 0x228409a8961124a 0xac417b82db0a22 0x22e250dc83f103a) (w 0x21b440788ad1792 0x144445083b91126 0x321c0e888b105ee 0x207450d89a7116e)))) (q (q (q (w 0x18ac244893105b6 0x20fc28888a1026a 0x61471f81850602 0xa540d18ea68913) (w 0x18ae590820f0536 0x89c7158a6d0e0d 0x1bb4098862b0606 0x22e433a834d0da6)) (q (w 0x21b440788ad12c2 0x206c758434d81d6 0xbf414d829513aa 0x8b438387b912fe) (w 0x22d4459824b0d16 0x22b43198e9d0b82 0x18ae3368655101e 0x5c471581311d55))) (q (q (w 0x19d438386a50dda 0x22b44d38989124a 0x20b4075886d101e 0x286c17b862a9437) (w 0x5dc3fd834d09da 0xd36041882d01d6 0x3c040b185a51845 0x3d41e1895500c2)) (q (w 0x22c40cd8289051e 0x29f4497820f039a 0x5c2315c6d310de 0x24943528abd124e) (w 0x293633b8e2e9437 0x3d41e181ff1e01 0x22c40cd8289051e 0x83c149862b039a))))) (q (q (q (q (w 0x21bc590892f041a 0x1b4c41f88b905c2 0x258447c87ab0cea 0x29b653782108c57) (w 0x19d436981d11036 0x29b653682c294df 0x58c0b0806d1ea5 0x29344578e8f17be)) (q (w 0x22c453681cd040e 0x19dc50d812514de 0x2494392808310de 0x23fc33a86a70da6) (w 0x22c2103c2250f76 0x7340e882030b6e 0x5740858290949b 0x84409282410336))) (q (q (w 0x1ac5268c870586 0x1a9c3698083040e 0x2dec103c2250cea 0x18ac112822d1166) (w 0x19dc4b088b905c2 0x1454441834d0106 0x224c180883f0912 0x5dc3fd8931103a)) (q (w 0x2de4458462b830a 0x1fec40e82ff125e 0x29b633a86d302ee 0xe5c4578c9f04c1) (w 0x3d407883c3137e 0x286c144828f025a 0x22c40e681cf0336 0x8341078293054e)))) (q (q (q (w 0x22b433b8307125e 0x1c1441f886f10da 0x81a096c6750da6 0x4b411688b305ee) (w 0x13b44d388b714da 0x20c437862b1eb2 0x122428a8883069a 0x20744498301107e)) (q (w 0x6140bb87fb1262 0xdec7ad83c0825b 0x1c6c103c1711d22 0x196472a8697024a) (w 0x662180c08305d2 0xa541398171194e 0x68c0ce8301060e 0x1c9438286d3041e))) (q (q (w 0x22b449286750d4a 0x2284221886d101e 0x20c4bf88b90a1e 0x144c441882d12c2) (w 0xc060c2881d025a 0x1354291826718a5 0x197c2c7827709ae 0x22bc2d281a50cc6)) (q (w 0xf041ac8a970bd6 0x228443686771c36 0x19d437689250e4a 0x1eec50e88f90f56) (w 0x2dc21a6c6331106 0xbc44ee44898aea 0x122445781a50c57 0x1b4c287834d1162))))))) (q (q (q (q (q (q (w 0x207428986750dda 0x220c041862a869b 0x18ae0bb87fb0a26 0x80a32cc5211a09) (w 0x277603581e30b6e 0x329438c8ca7040d 0x275a103c0831952 0x68c0d282070c36)) (q (w 0x1fec1a688b70c56 0x1eac0bb82ff0606 0x1c9436986ed0f42 0x249433a88f90d4a) (w 0x8b411588b30f9e 0x258445c8301044a 0x21b440788ad0cee 0x20c28788a10886))) (q (q (w 0x207409685131106 0x3b92103c185105a 0x124c2364301834a 0x97c31e8605116e) (w 0xc1c2af82ed04da 0xd3c139855b0aba 0x494348817101ee 0x67416a8b9705a2)) (q (w 0x83410781cd0336 0x1a9438286d30f42 0x249433a88f9115e 0x203c456867712fe) (w 0x20fc28988830106 0x1cf43fd895d105a 0x9ce32a81771262 0x8ac4598f0d0f9d)))) (q (q (q (w 0x81c139834d845a 0x61441f881d025a 0x14fc2aa88ae840f 0x18f42fc855f0a42) (w 0xa4c15888b70c22 0xa4414788b50482 0x2754107819b14e6 0x23e43dc86d30f42)) (q (w 0x36fa139c6770cea 0xac408f864f0c5e 0x9cc45c411f8926 0x144c441808312c2) (w 0x4b407c881d030a 0xa3c0118c3a84e7 0x2524459853f8242 0x269c34584930562))) (q (q (w 0x80444b462b81f2 0xac401a8d0703f6 0x248c16a828f0d22 0x83410781cd0336) (w 0x1fec4ae86d10106 0x9cc32a81771262 0x20fc40e85131106 0x4b4103862b01f2)) (q (w 0x10e461d4207830a 0xac44a4811f051e 0x50404d427381f2 0x2bc05586ad003e) (w 0x1fec03586770bd6 0x1f3c112851302ee 0x81c11688b30456 0x61441f812d103a))))) (q (q (q (q (w 0x8ae7a88162840f 0xc9c2de80711416 0x144c4378c3118c2 0x2c8221cc52b0a1e) (w 0x10e471f462f9312 0x22bc3178e9f116a 0x258415c882d12fe 0x22e417086f51162)) (q (w 0x4d428988830106 0x4b428788a1040e 0x286a21cc185103a 0x22e41708b210526) (w 0x4d428988830106 0x1c6640e850f1142 0x318419381f119cd 0x22bc45a8c310a56))) (q (q (w 0x18bc21c897f1d3e 0x1bd44588719105a 0x220c041886f0cee 0x228409a881d0a26) (w 0xb844b0812d0a1e 0x10e610381851172 0x321c52682010bd5 0x8b44598b7b0cee)) (q (w 0x22e41708439044a 0x4d440e867712c2 0x4b428788a1040e 0x386c3b74439830a) (w 0x3acc6a688b10b4a 0xb740e789e28c5f 0x83410780e101ce 0x1c143698171060e)))) (q (q (q (w 0x262449286750d4a 0x20b4436880f115a 0x74478c820e8e33 0x2afc36986a713aa) (w 0x22d412586750f72 0x25fc45787190c5e 0x4d428988830106 0x20b432a850f1142)) (q (w 0xc0418286e68c5f 0x22cc2e08d4d116a 0x20c31789a70d16 0xc0641685131106) (w 0x3a7c4578eb31169 0x22c4416897f0e32 0x3b3445943058dea 0x1bd445883050d16))) (q (q (w 0x220c041830105b6 0x143c45081350a26 0x289c77788b28603 0x83c0cd828f0526) (w 0x1b4c3bf87a11262 0x20c33b867511f2 0x1d04769866c860b 0x24bc3b786cd0b4a)) (q (w 0x220c04188a11c36 0x16ec505866c8c5f 0x220c287886f060a 0x30f2182c0f90a26) (w 0xa445f480d10192 0x24c410787fb0336 0xc1433a86d302ee 0x220c041862f1162)))))) (q (q (q (q (q (w 0x3e428782b90a26 0x5dc17b87fa860b 0xc044f8862b060a 0x4b410382b9103a) (w 0x10e41a68439030a 0x3102096c81d030a 0x19dc739420797f2 0xc1633b8cc08603)) (q (w 0x16942c885211d6d 0x21121a6c6231a9a 0x2d2c254443987c2 0x3c146df462b8956) (w 0xac408f864f023a 0x151208fc0f90926 0x39fa317c33113a2 0xcc42a346e78cee))) (q (q (w 0x1c6651a86528deb 0x3d3c327843f0239 0x222a39ec2b117f6 0x2232498c8890b4e) (w 0x3bfa4e8c827053e 0xf8440049d7853e 0x286e21c883893c7 0x1254513c0d30239)) (q (w 0x29360c487f6946b 0x29b612583f90bf9 0x29be11280730155 0x36d253ec081061d) (w 0x7c42ce4ab183ee 0x3ae43044b218cee 0x32dc3034b4b8c0e 0x12542a58b1296f7)))) (q (q (q (w 0x1a6a326c64f0c9a 0xebc3364bc98272 0x2c8404c8be98b36 0x15d433b82069847) (w 0x2fec2df8b0a840f 0x19dc5908be89863 0x16945da82d097d3 0x14c42ca858f039a)) (q (w 0x3d7c6024bb58a42 0x30f60ff859c9877 0x30aa09bc1371791 0x33d25e4c6231ac6) (w 0xbcc5da4207840e 0x2a241eb8728976b 0x19dc6114c5987b6 0x19ac4a687f29847))) (q (q (w 0x329632a84cb09a6 0x38ac13e81c714d5 0x1dc289884f01d6 0x2814108807d1552) (w 0x2124404885503a2 0x19d437686d3034a 0x3b842c682109953 0x6944268aa91c52)) (q (w 0x193c3078c0e9983 0x33dc42e84730a46 0x249439b8ef3133a 0x33dc63d8d249a0b) (w 0x2144682885f08f6 0xa4c1208cc10a22 0x6940758e2b04fa 0x1b4c49287370e4a))))) (q (q (q (q (w 0x1eec47f86750dda 0x8946da885a9a0b 0x2134554897f07c2 0x19dc682884f0a26) (w 0x11cc2af8a429a0b 0x148c63d8543181e 0x23fc492873707f2 0x39647434a438f76)) (q (w 0x9044288a4310ba 0x3ac660827d0a22 0x249439281a50886 0x23fc33a86ed0da6) (w 0x216465488350f76 0x10945a64a439032 0x1a3c16a86df05b6 0x74c05b812507ae))) (q (q (w 0x2a841ac8335039a 0xde41e082111516 0x143c4268aa910a2 0x2184521884f0a26) (w 0x1b4c65488351a0a 0x249433a87250e8e 0x694424880910aa 0x215c29688591032)) (q (w 0x21345548ab69487 0x2fc47a74ab78cee 0x32a633b8e2c97e3 0x1132660c24b106a) (w 0x183442f83f108f6 0x208c660885d19ca 0x250442d4cc18482 0x157c70c885f0ac2)))) (q (q (q (w 0x3304290852f0a86 0x23fc492873710a6 0xa4c075827d0f76 0x215c33a86ed1c56) (w 0xe9c56549419046 0x11d4023830b0c9e 0x2a2c254847308f2 0x1d1c39b83f918f6)) (q (w 0x472565c4d1124a 0x304063844d08e6 0x110c3068e8707e2 0x31ec5658d7e8183) (w 0x3306492873710aa 0x18cc157c98b055d 0x33dc1f985ae9317 0x217c23d85610c6a))) (q (q (w 0x151c0e5835d1316 0x217406085210a86 0x250443084d11982 0x2adc1dc851110a2) (w 0x9f4149824104c6 0x215408380eb1c56 0x69442988491012 0x249439b87250b0a)) (q (w 0x1eac33a86ed0da6 0x208c3dd88ff11f2 0x280c67a40c190ae 0x124c4d149418cee) (w 0x262c69d89b29317 0x148429785430abe 0x144c42688571282 0xf6c19a833c9317)))))))))) (q (q (q (q (q (w 0x134455083c115da 0x14841dd8546866b 0x218419a83710b46 0x84411281cd1316) (w 0x2134554885112fe 0x30442785130a1e 0x1c943a386d311fe 0x19dc49286750f76)) (q (w 0x215c0d288531012 0x2eda060c5851046 0x5e409287f305ea 0x304521433582e2) (w 0x4b4411881910a6 0x17ac11e87c88183 0x170419ec67707c6 0x26ce426898b90a6))) (q (q (w 0x4b4060851f10a5 0x280c0f78dc08183 0x5e43f9451f8cee 0x290e6208cf49407) (w 0x8c0cd8eb50159 0x19dc0db855d1432 0x1b4c4178329156f 0x1f225dbc6750f52)) (q (w 0x2ade19483e3156e 0x127c28a84931485 0x81a521c84d10a6 0x214c52188510a1e) (w 0x4b442680c11096 0x206455b83c0840f 0x11ec1dd87a89487 0xde4428850f109e)))) (q (q (q (w 0x19d439286d31486 0x214c103885f124a 0x2aa442680c11046 0xcf2103c12d1032) (w 0x310642d8ab78b4a 0x2874660c3e10b1e 0x213442983790f76 0x8f454b4d058a42)) (q (w 0x131a692ccf5152f 0x4ea6ddc3710996 0xeec2ca81d103a6 0x1ea42268333016e) (w 0x5c4692885f08f6 0x1cdc50e8179105e 0x3ac49287bb0d4a 0x3414428850f109e))) (q (q (w 0x213455482070a42 0x208c42988491012 0x4b440c88590182 0x11e41268b68840f) (w 0xfe463d8beb08a2 0x3ada682c9250e6e 0x19dc70b4d258c46 0x32dc47387069c2f)) (q (w 0x18243038241019a 0x216c2d38ab30c1e 0x349443084d11c2e 0x1f403b8d0510ba) (w 0x14ec42588491012 0x213c07583b91032 0x144442888230a26 0x2df477d48e790b2))))) (q (q (q (w 0x68c1874d2585ea 0x9f42c8820d038e 0xb5412081cd0e0e 0x2acc16d826d05a6) (w 0x218426885a7146e 0x385c41a885b1a4a 0x4d4099812f0fe6 0x239c0b88179024a)) (q (w 0x304425885317ee 0x1a94411884f01d6 0x19d437686d3124a 0x1eec50e88f90f56) (w 0x81c289851110a2 0x9b6096881910b2 0x1832187c24104f9 0xfc442e855d1d12))) (q (w 0x1ea42268c7b0652 0x19dc136885f08f6 0x213c07580c110a6 0x1bb449287371046) (w 0x144c28888510cea 0x136c12d040e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(39,792727552393306248),(73,95),(75,113261375783055),(76,71939794188743398680805580),(96,8486506676690533687390),(119,118477903405421912725274630),(129,9187577560622870315190),(143,76171514082647081867395225),(150,1004398384683663425),(155,122407096840672632358789126),(157,1825580289944514897476308764278790),(165,107214867234971),(167,119859250954395),(168,131396874534958),(185,10469769241),(204,1819509228529057826),(213,10847144907794660253702),(214,10847144912192706764806),(219,71939609680754869359984774),(223,1076474122610204806),(234,13355924648406880313355),(235,1342130966160039946),(236,1342130966965346314),(259,579423343600879793397577023582),(266,100067437764751),(277,584374197506482051784547475596),(281,277328793864097632645758074896),(296,11289920813158069854226),(297,11289920815357093109778),(308,34714767393885933500583382057903757640672481845282),(310,579424250922433802875582808158),(313,623997044324401689479792148633),(323,69520023853916902682484883),(326,828762948696719399),(334,8006855301971831169081),(343,297135834935421606908727148568),(351,91276150149420264703877134),(352,7505387856700126030729720984199195),(373,9298239962829606625341),(374,307039355139028688265290203164),(381,309521584107542002496432750657),(384,69823805015486530030190735),(386,71032730835103358228185226),(389,262473514573395310948597170186),(391,1396214294466838550),(396,14794739153262386675778),(410,389325069522130210165919528623776882409486),(412,12027664488512367419398),(413,12027736546106405347334),(414,8892393615642120020032),(421,599230082440861471039386992786),(422,60152698875464756972919786877255245866),(424,963883583378350214),(425,1035941177416278150),(426,589328980125787104889838043330),(448,12175328513094859710474),(449,12175328519691929477130),(460,981897982156300426),(461,70730351788228314701971594),(462,1053962173263995018),(463,1053962173398212746),(481,873796744135131270),(484,8966135548799832473746),(486,113813011087502),(487,16175186109),(502,247617025176151133020431597584),(512,34458149440711615975153682),(513,12470512453668838203410),(523,1089990970954121427),(524,981902380739747986),(525,1089988771796639890),(526,1089990970819895442),(539,9298280542513844240568),(540,1080966171660509242),(544,73752592536779443454320793),(558,69521425950599287017750662),(580,9187564045425673232529),(581,9187518998433074962585),(588,136354006221005),(602,131951059796047),(621,123315045737123898500644930),(622,122408351372412926619615298),(624,2028478672963555933725056765018140),(626,9335052420825128337562),(635,138553297944732),(636,8191322754810400415879),(637,1135028616293875868),(640,28723388481),(645,1540294300318351379),(646,38688983926947801589170246),(655,1139543212648317151),(658,194620672491619),(659,194621209362531),(660,194621209395299),(662,15705358563),(663,16242229475),(664,16242262243),(671,5050916748836100303610307329335446),(695,7627077366491404415415201427030088),(696,297137347494842340577020018722),(697,13282196226605859799080),(705,9150666055327894225062),(707,4650209049288385189583074884517069763633700946),(708,111829918476952186988675115),(715,8781708649255543324826),(727,517250467903347459517702984790224400875586),(728,307042983687564127608225726498),(737,9187564047073665368240),(782,13724918087124272185396),(783,7627107077052457967525339045756980),(784,13724936103172250435636),(787,1139544311153205436),(789,470969905499491962500187657180306317983750),(791,886437914690406927486400716838),(806,5050924179499204120390171379425433),(812,1071983716048068679),(824,9335151509361906958493),(825,1094498968963571890),(826,28992077918),(839,14351864145614343323654),(840,842259452384034912),(841,14499438098204019736582),(842,139104127246490),(843,1747451634491129890),(844,282280554242613596177530372114),(845,14942159955973048975366),(846,15089733908562725388294),(847,1842027226665910306),(848,3449143),(849,1400676665629884454),(850,3514655),(851,3547451),(852,21270183513565901537836806884918157372),(853,166029410197518),(854,15906332826),(855,1121530462063755417),(856,3547423),(858,1769969632627982370),(859,1787984031137464354),(860,1805998429646946338),(861,14499591248083033849922),(862,3187043),(863,8228094636420488282251),(864,3186983),(866,103914385932384),(868,3350827),(869,73450582456316567458594962),(871,1891538234929102862),(872,20335034462),(873,3547439),(875,8929066404873044705419),(878,1382660064674119714),(879,14315123807345938333762),(881,3383607),(882,163354646046384696539016463816118745096239),(883,1085496717779509424),(886,3547447),(889,3383611),(890,13208332681419566997542),(891,2974011),(893,14020088512500852293692),(895,8966189605742276354218),(896,124804368777350),(898,3547457),(899,4722789852024635015190),(900,282281160255261593010564563010),(901,3187015),(902,14647165200672710262850),(903,3252597),(904,828762947891437703),(905,15052993570294320398402),(906,3285347),(908,108208048306936699987705926),(910,38689869442725882091987023),(911,3318091),(913,3481935),(914,3514703),(916,2028466291749516060052333485178886),(918,282280555275775397087943393298),(919,1094503917571219657),(921,3449175),(922,132506923581610),(923,3514711),(924,131955221250102),(926,75264524520495183022989462),(927,13356005721448725102666),(928,3416411),(931,3514715),(937,1035908187906162790),(938,8191340772507713495179),(939,1089951383434608754),(940,1080944184179867760),(943,3023207),(944,1040432681274695830),(945,3449191),(946,11585073225236054728730),(948,1139543212648317098),(950,3383659),(951,32644945066125572801159182),(953,1562807901146923050),(956,114852565094406983399596124),(957,113812742193227),(958,1116972981198831736),(960,11437445227251558137903),(961,3481969),(962,73448995856160252102754368),(963,58639839069355527435075730),(964,7969822188495894134931),(965,3416435),(966,287236849716500806075570077743),(971,1053922586415644778),(975,657604719695413264),(977,3449209),(978,999912930287149198),(979,11806479192865622130736),(980,576509136654090295),(982,25569525854),(983,38689869402193485445652502),(984,1040453573605965959),(985,4722911482202540408888),(986,132507124498541),(987,27918336094),(988,28186771550),(989,28455207006),(990,122408203798455938494070850),(991,129207314800838),(997,837771247530205330),(998,131955220938849),(1009,136353804386393),(1014,1040432130981970062),(1037,38689574254271261716135983),(1038,1425454),(1039,9150639005139001606187),(1042,819735405792378934),(1044,1117010367546597430),(1047,144),(1084,126455515504777),(1086,1134987379708313724),(1087,11437765008663691845682),(1091,8486430115490425069607),(1099,11812307080),(1123,9150620988537844391975),(1124,76171514163677235107340367),(1133,1094502817254269082),(1134,1040455773166624934),(1135,136353267253361),(1136,136355549659256),(1137,196819561537603),(1138,196819561537571),(1140,8781650092016033685643),(1141,1117019159009239136),(1142,3793251341227086400811801053454418),(1143,9335174029561080512725),(1144,102261024579611),(1145,132506990739601),(1146,977399330331181209),(1147,13872496542763753201752),(1148,27717009502),(1149,1697887849535553558),(1150,247613398103517356856889901090),(1151,3481959),(1152,38689869460746878073749542),(1153,8965991418767879520390),(1154,4722911475605470642232),(1155,4464634545523806421080),(1156,130857723322563),(1157,100617260548153),(1158,127008023109834),(1159,70125741106263291079778394),(1160,71334740879529738610688140),(1161,1071978770997665931),(1162,8781708647057862533262),(1163,1058448728514674830),(1164,11142297321521979711530),(1165,102814672461867),(1166,828762948495417479),(1167,76473524293741835720483018),(1168,8781650092015765217415),(1169,1094478076094898346),(1170,28723642462),(1171,101167351095319),(1172,133605831188693),(1173,7969898772779303616660),(1174,1612398074918617126),(1175,11142315338119512449038),(1176,8855491110951476633678),(1177,8965991420966902775942),(1178,34458075451054643992657938),(1179,11437526296992653131814),(1180,23287824478),(1181,13577348635934796931113),(1182,1062978716488294539),(1183,16980541611),(1184,626468692609237496061590364224),(1185,12765628834750780792861),(1186,8781695141208057634991),(1187,68308736531263476317208622),(1188,1121523864993988761),(1189,1139547611231568050),(1190,851266649557827642),(1191,1139513522008596634),(1192,963850593868234838),(1193,93693927983656080322551830),(1194,986394981559394438),(1195,3383643),(1196,2842939),(1197,3416379),(1198,851266649558089786),(1199,12483305530),(1200,2064513),(1201,14630789210),(1202,707150362641645626),(1203,981864992377716826),(1204,3121499),(1205,80273610948672),(1206,80273610948704),(1207,837749804301860922),(1208,76473081472792229632860314),(1209,8781690611216795689130),(1210,3481903),(1211,1396217593001721878),(1212,122060556427459),(1213,69292378558581835830669463462978486331),(1214,1135039056150757441),(1215,38689426680315922522431502),(1216,1071953480082636939),(1217,1040432131183337622),(1218,1139532216458084546),(1219,3416445),(1220,136351656443961),(1221,1139543211841806400),(1222,1121496924475826326),(1223,1139547611231617208),(1224,103366643826827),(1225,8191340775807120490643),(1226,8781708627814328426662),(1227,8191349782456284315798),(1228,1062978718233223343),(1229,14899863727),(1230,1139547611231699122),(1231,1094504467595583658),(1232,16913465473),(1233,1139547611231748312),(1234,16644964481),(1235,2031745),(1236,2941271),(1237,1035945575462789254),(1238,69823804979453883109982342),(1239,1044962120432017583),(1240,576949579732942313738684973250),(1241,1139543211842846784),(1242,1089990962430238784),(1243,130857387450534),(1244,13208413754460270542886),(1245,927821796849270862),(1246,599232499111764944048062873734),(1247,255045873673483133110011969546),(1248,1053905541636317280),(1249,9335151499467107565724),(1250,999917329071677587),(1251,842274297670213779),(1252,72846562277375322411778224),(1253,138553096110173),(1254,130857655943357),(1255,111829918476942290041921591),(1256,9150512902143969075257),(1257,94905289007684416478355482),(1258,3449203),(1259,74962255690154988343337015),(1260,1071974922706862215),(1261,130856783569091),(1262,72846451448275597360603281),(1263,38690090848697360352739384),(1264,2028448957264014187361744988487686),(1265,1080949678986092572),(1266,2170465435547780508135207559380998),(1267,1071985915339841611),(1268,132507124990001),(1269,11142315338119445266446),(1270,1630414672786972770),(1271,136349642858551),(1272,9187446924894105092249),(1273,13208332681418425950255),(1274,927810247950049339),(1275,1058467972115447947),(1276,1071985919098314891),(1277,1346631267655155746),(1278,1071985919098216587),(1279,16107815056),(1280,1878064824006098994),(1281,10469777472),(1282,4722789847626051567654),(1283,61484137663793644405439341881795108962),(1284,139102985822269),(1285,601710194387062244390360170690),(1286,11437499272096421175334),(1287,1049460773398061206),(1288,136352528539703),(1289,132506923581642),(1290,999917324843294791),(1291,136355885498585),(1292,1071983720074961031),(1293,1080977172749623354),(1294,3481963),(1295,130854568714382),(1296,109411771653779054783848495),(1297,3416427),(1298,9187564043226314096814),(1299,7969952807728763314326),(1300,8781690634855624401031),(1301,35063092006408789468790858),(1302,4612109392530448465962),(1303,76473450484245341977149597),(1304,8781690634856295686279),(1305,122060489121946),(1306,9187437916593593720982),(1307,14020088508102268911676),(1308,76473745663672971553325268),(1309,131946697457681),(1310,1094495120404332698),(1311,995414828352340162),(1312,999912930287083655),(1313,30512214406266038790852361270453875683081461432334),(1314,79172421148736),(1315,9150670558927857172680),(1316,16175055055),(1317,139100771729562),(1318,927827291655487553),(1319,837728358858350635),(1320,121510196502728),(1321,9298280542513307254996),(1322,113643749955257344492765209),(1323,1040453573606457486),(1324,1053968764360220736),(1325,31435871654542306642878486),(1326,9187577558973267247304),(1327,1914089222441615402),(1328,4908892835657731691631724427624587),(1329,1085489569880162502),(1330,1914056233065988110),(1331,8486326530506415587462),(1332,16040878255),(1333,2028404386284037923460473700827142),(1334,111829881506892948957519927),(1335,79723988656143),(1336,69955552220664109067963232467118645286),(1337,1094477526070509718),(1338,1094477526070542490),(1339,139104060383445),(1340,131407277580488),(1341,8966135555399117086874),(1342,245136005982115758195947462666),(1343,9335146994218279608473),(1344,119859855179931),(1345,1094498968359362743),(1346,4612231017210527285304),(1347,4722789871818260496410),(1348,4722848418613416312911),(1349,563003285842837578),(1350,2028466290842674116885172300431366),(1351,1099011915513651410),(1352,70730351792736862400528588),(1353,16980541660),(1354,1121528814340202672),(1355,1121528813870375057),(1356,16175186152),(1357,8523269556600267137170),(1358,8892393589807288295564),(1359,1040449725517127830),(1360,12765709902292852490266),(1361,13872784779737511657560),(1362,262466865186225991416331452422),(1363,1099011914909311159),(1364,113253993013263),(1365,1071970524055822351),(1366,61057026490673648194666635),(1367,8966176068551893532811),(1368,139104396099773),(1369,4722929496601989464156),(1370,38690238436163497891709019),(1371,8892335006174801420352),(1372,15772401871),(1373,8781650092016033472651),(1374,4722789854223926706202),(1375,4722789853673566847002),(1376,999917878962176135),(1377,1071978770998050951),(1378,1121530462130856089),(1379,1950088878576943126),(1380,569519521424225367597751271618),(1381,22746671073765784865568077033985340609676328943638),(1382,1035929081647349934),(1383,4722789871266356936746),(1384,13208413754460270772294),(1385,13208891140419489685574),(1386,15772475614),(1387,1396163716999209010),(1388,589329584920792352575284904130),(1389,8781690634858375987335),(1390,74962256325246109491986630),(1391,76171514204273961841959128),(1392,1139547611231781084),(1393,75264598406563314047271062),(1394,1414180314733232170),(1395,1121496923670519958),(1396,71032878404550149321367746),(1397,1612413468148555846),(1398,1558296054712582203),(1399,614085362801592058547415859383),(1400,896342341883292443312474710090),(1401,9298276039463033012434),(1402,7302553858654636807934968194465862),(1403,16175161566),(1404,132507124990123),(1405,1085498367919612106),(1406,1121530461929537689),(1407,9150670557828278436040),(1408,1139544312226996437),(1409,42041764581562445830645806811278049468),(1410,972895731105456151),(1411,38689094629935189986861085),(1412,1040450275608510671),(1413,136905372827879),(1414,101167352135815),(1415,116560246309013),(1416,1085498366912733360),(1417,9003105606939157643476),(1418,8191345281055142944907),(1419,299613227610234533880162320418),(1420,1035943925054292115),(1421,133603213631642),(1422,12550815898),(1423,14161502355),(1424,1062978719844131005),(1425,2312358120432819174024336059219974),(1426,71939572755750322320285890),(1427,76473708761184222754480328),(1428,133605831123122),(1429,16175128798),(1430,71939720343215909902057670),(1431,15503966415),(1432,9187573055923462799573),(1433,16617114724944771795730637837180223498),(1434,38689574254288856049901597),(1435,12765709907790410670109),(1436,119861331779735),(1437,9298276039462093471922),(1438,487303293079916755378264737578398718771210),(1439,1085498367919120529),(1440,75264635322574957228515506),(1441,16712081639),(1442,8191327264456335106131),(1443,999920078252826651),(1444,133605831098485),(1445,1099011914909302966),(1446,38690238436157450376405052),(1447,12618469245762616877138),(1448,589328980125787104889905152139),(1449,1071985919098699885),(1450,11585118260682304167978),(1451,1094505567107211466),(1452,130857656139978),(1453,8855364977177434046561),(1454,71938244396500788295458962),(1455,1089992620221554834),(1456,13318846477486608433158),(1457,277331515939669829996165791810),(1458,284758853980834210783664201807),(1459,2535581007851665260734022372622370),(1460,2068998919981883390543564107759622),(1461,9335174018564219273410),(1462,76473745632143924931395778),(1463,129207784661199),(1464,1085496718383636625),(1465,1558314196654506013),(1466,999917328870269063),(1467,9335169527061367455956),(1468,139103993299101),(1469,73753441132045579616698514),(1470,1139532215182966941),(1471,1121523314298642585),(1472,1139543212849725660),(1473,12618090910408166268998),(1474,132506923557009),(1475,1035927976296177703),(1476,114852675792886373922201692),(1477,999917878961135687),(1478,73148203422957272563351750),(1479,8892402627248079315142),(1480,9187550532427432255689),(1481,1085498367919333575),(1482,103375480398456633684475911),(1483,103366643761299),(1484,1094504467595583690),(1485,7627107077052457967525339046019156),(1486,1139544311555875029),(1487,8191327264457341984921),(1488,1071984270166999111),(1489,1085498367919587517),(1490,1085496717980950733),(1491,923349533773119624),(1492,8892330556458223648903),(1493,1630361895557636173),(1494,17115838912022541379696567684838801414),(1495,8523395679932775022793),(1496,15973703895),(1497,1071983720075436198),(1498,109417121781592357268709450),(1499,2576043722745905713112563678271038532989870094),(1500,8929066404872709161106),(1501,76473450479736795956920521),(1502,1139543212648243401),(1503,1396214294534086678),(1504,73148203431966121018425546),(1505,846779546028187787),(1506,1058449279075721355),(1507,63475173277808086433841299),(1508,1139547611231822055),(1509,132502963200105),(1510,16617195862012337906097615701350211602),(1511,69520872399639044158505094),(1512,34714232180086052712446159812967899255549509206050),(1513,130857655886011),(1514,73148535482366097423524041),(1515,9335169527061703000269),(1516,1094477526137757862),(1517,1679897640080572450),(1518,1085498367650144305),(1519,995415927595483293),(1520,1139547611097555175),(1521,8191327264457543041159),(1522,999917878962176023),(1523,1139544862318362829),(1524,9335115480016877248717),(1525,5050636938719408686577937163894806),(1526,136905572950073),(1527,8818512056613516525702),(1528,5050916749440932274413081156059289),(1529,11585037196439035723823),(1530,1121515618656944322),(1531,1121523315976560841),(1532,589329584920792354225089265858),(1533,1121515617918664857),(1534,9298280542513307295960),(1535,576949881964397217394233630870),(1536,8966117539901095518355),(1537,139104060407995),(1538,1139547061408850107),(1539,14462706747891402465286),(1540,9335174018563145425078),(1541,1089974476467519658),(1542,1090000867967975594),(1543,4722888963654916227154),(1544,38689906390266022139248722),(1545,842273746773524627),(1546,1612416766616059942),(1547,16175055023),(1548,972895730300797011),(1549,8375398333995832557650),(1550,1094503914685292727),(1551,1094498968963268755),(1552,132506722082961),(1553,76473266012298258421596366),(1554,1094478076094898330),(1555,792719855811936392),(1556,626472924476854018960980017339),(1557,139104597450940),(1558,1062978718233084003),(1559,8966153550553824026798),(1560,76473745654668521010380953),(1561,1058467972115964102),(1562,7018303049425198640119445252096026),(1563,12765570287955625000983),(1564,73148203431966121018384589),(1565,1139547060938694839),(1566,1071985919098593450),(1567,8781650098613439217803),(1568,8227752319962619437120),(1569,67103463572353292891824282),(1570,8929206035155875651785),(1571,132507124981935),(1572,8781690632659353026761),(1573,999917328065019987),(1574,995415378108162204),(1575,123616834470152191827386402),(1576,13208413748962376736809),(1577,297140974714950986839901093940),(1578,1071978770998018063),(1579,121510599155912),(1580,174242352316445265084487844007038861524998),(1581,16980222109),(1582,8966117537701804040339),(1583,1121529913046376658),(1584,1121529913046393045),(1585,9187564032779678744770),(1586,8781704141259748794569),(1587,4722789871818260496407),(1588,4192714342501109059612010883309064809450373186),(1589,15973703887),(1590,16175030479),(1591,1089990971155439762),(1592,1040449725315375251),(1593,74962256325246109492125894),(1594,284755831186615783449415794710),(1595,15503941839),(1596,109412029912708484048576559),(1597,12618090910408166268950),(1598,9187568539678377894089),(1599,73449401725068866288173190),(1600,232760536037143348928926007322),(1601,1139547611231772829),(1602,9335174027911947329752),(1603,4722789854223926640666),(1604,1089988771796639923),(1605,139104597016753),(1606,1612413472376422503),(1607,104575551798932480008347677),(1608,931005869658613443843792371808),(1609,116009685147786),(1610,8191327264457945694343),(1611,846779546028163211),(1612,1360181098931675150),(1613,927843785403801658),(1614,1116992773347090489),(1615,8966189605742276329642),(1616,114852675792881974466011165),(1617,15089733922307694616582),(1618,76473560538633562814414906),(1619,14942272563556993163270),(1620,1139539913509429435),(1621,133605831155925),(1622,8781442908838572466311),(1623,1094503917571219669),(1624,1085498363825438862),(1625,71939277553795349765021835),(1626,1071977121730609294),(1627,981904030141407378),(1628,133606435250378),(1629,15973671119),(1630,130853629116558),(1631,999920078253801619),(1632,896335990005103472472398315584),(1633,111225640025577860217970735),(1634,990895282651816076),(1635,16980345009),(1636,120956816408724),(1637,8523350638987960705218),(1638,108208048433055081740124230),(1639,999912930018713742),(1640,1049465171377447046),(1641,76472749431397802879500442),(1642,1035947225669755014),(1643,13651113095330943262770),(1644,9335174031210079281335),(1645,1121528814340243657),(1646,5111783788315420822729688700616904),(1647,1121523865061097589),(1648,1121528814205788361),(1649,139104597409979),(1650,9335174031210683580598),(1651,1071985919098724522),(1652,113257281757248),(1653,13825351744),(1654,7583948864),(1655,1687630),(1656,4722789847075960176654),(1657,9335174031211019157688),(1658,131947905540160),(1659,1540279456911474743),(1660,702630267789516861),(1661,923334691171475592),(1662,16107814976),(1663,71938244450550581296488618),(1664,1062978719843958971),(1665,8781523980780100255919),(1666,1526461350179409909344729462289403558910762190291746242566),(1667,1139547061408858300),(1668,113257281486865),(1669,113259362263104),(1670,8892204438074390962322),(1671,16175169711),(1672,1135043461848514738),(1673,1085464278964977830),(1674,981843547941068864),(1675,79171347406912),(1676,136351858450599),(1677,8191340768108727459987),(1678,8523328107792261324935),(1679,71939609680763667063554182),(1680,8966189605742276296870),(1681,1035945567341568064),(1683,995415378779332754),(1684,16980517039),(1685,1139541563380875434),(1686,139103993348271),(1687,1071959527396688014),(1688,1080983763846643791),(1689,1080983771161567322),(1690,132506722099376),(1691,837755298839748666),(1692,16912711804),(1693,1139543212648366256),(1694,224308023312483),(1695,601708380518645410685210747014),(1696,131955220553792),(1697,71939609536631984769859759),(1698,968374537145409671),(1699,71032730812578761746538634),(1700,1058473471284658342),(1701,16175194339),(1702,1139547611231781052),(1703,2028466291749516073564784185065478),(1704,589326863472449989976341733542),(1705,132506923581615),(1706,1121530463741853880),(1707,8670969634721742692491),(1708,130307094601894),(1709,111225898316026438285582384),(1710,73146875099735434166681735),(1711,7969898747490334834833),(1712,1121528814205739184),(1713,136905372786877),(1714,1117025214578360496),(1715,1896078671618916402),(1716,104576031423286146071388186),(1717,8191345281055680061597),(1718,40213812376413816909377341111314006216),(1719,13355929156955920621615),(1720,616566079173800141666003640499),(1721,981896331680506002),(1722,134704335896755),(1723,1094503367748239538),(1724,1071953480082833547),(1725,1089973376754573478),(1726,15772401839),(1727,1116946039875231808),(1728,589330189051624733917454647434),(1729,15503966383),(1730,2711851),(1731,972878684850552855),(1732,1085498367650685073),(1733,13208386729564038815782),(1734,129207314800782),(1735,1071987015254663334),(1736,109417084343102678267068458),(1737,224308023345251),(1738,8929260061856313491623),(1739,569519521424225365398324953222),(1740,132506990280879),(1741,101167351849095),(1742,75264635363083714307678375),(1743,75264635363083714307678358),(1744,71938244396500787288752267),(1745,126457662546022),(1746,247607352773361936419373989912),(1747,14430101679),(1748,7158160955549590634634),(1749,1071977121730117771),(1750,103371201321300480420937750),(1751,104576031423285595711594522),(1752,13355924648408021327914),(1753,8781708647058667856007),(1754,139104396099760),(1755,4612208486017445404701),(1756,128103306305670),(1757,986403777450582091),(1758,846779546229465235),(1759,968375087236792473),(1760,139104396075184),(1761,9298276039463032807607),(1762,139104395952285),(1763,13651113095330339184727),(1764,1139547061408899260),(1765,139104127246514),(1766,132506990280809),(1767,1062978719843999914),(1768,9298249016208954138736),(1769,8043694750228364476572),(1770,108203325485551235583762502),(1771,13872496542763753201720),(1772,8670843516337842946223),(1773,1094498966211616915),(1774,986403781008244890),(1775,1099011914909573335),(1776,233104854622302),(1777,8191345281055143190685),(1778,1085463728873414798),(1779,102815746990234),(1780,842270998262898835),(1781,896317493198766215),(1782,1094477526137757831),(1783,123314603015258981706301506),(1784,8154424767462272884882),(1785,1139547609755197624),(1786,932356187030143111),(1787,1071959527598186635),(1788,8781474434036232470663),(1789,1071960626908414091),(1790,1058470170803429546),(1791,1139547061408465073),(1792,1071985919098495146),(1793,1040432681274720431),(1794,4612231017210527318076),(1795,4929066279031579845472555744329754),(1796,589325654546643882297691291803),(1797,11437499272096421175318),(1798,4722789864670293966862),(1799,1121530462130847896),(1800,103366643802259),(1801,119857236893723),(1802,287236849716500806075570118703),(1803,75264524642109967832629422),(1804,1139547611231748280),(1805,981897975645864011),(1806,8486186851289478258711),(1807,1179673),(1808,1630414672786972714),(1809,1085494518957260905),(1810,1094495120403939478),(1811,2028471242602572963435951522136070),(1812,100949106390486919286439983),(1813,1396163716999208998),(1814,1139541563380875451),(1816,1360181098931675174),(1817,11437247068317056942099),(1818,1819518574713430050),(1819,968380582781444234),(1820,3506304),(1821,113256140496911),(1822,623987674079266906143974391953),(1823,10469769281),(1824,10201333825),(1825,14942159963120948363279),(1826,1004423119869763607),(1827,109412398870107956040917039),(1828,138555110088899),(1829,1094478076094898315),(1830,1099011913835569335),(1831,1067480120246591663),(1832,15905988750),(1833,846763051944345693),(1834,123617277192009961460531234),(1835,1630397080600928330),(1837,601707171445247327774319198361),(1838,8781708649257690808459),(1839,1040432681274515591),(1840,837770698042949747),(1841,8781690634858376061063),(1842,15089981642828732096546),(1843,63145794043468081231188187460934246448),(1844,8781650098613438783627),(1845,1040453573605990535),(1846,8781708621766947094667),(1847,1914089222441812010),(1848,8670969634721743102099),(1849,71939609680763667063554191),(1850,2454419175439955638654474631176226),(1851,8080624277619236724887),(1852,14362091606),(1853,14351864159359312551942),(1854,1753174),(1856,4612194984015730294826),(1857,562985691509047338),(1858,126456052375695),(1859,8966135553199758000274),(1861,8782872671039066075995890319286315),(1862,2028448957264014187375489957715974),(1863,1085498367583789232),(1864,14351864157160289263626),(1865,104575662488404121520398365),(1866,921139219441970303187357696050),(1867,224307486441571),(1868,1418684466264096827),(1869,8117544790661948219532),(1870,1139547611231649980),(1871,38689869402176441069002778),(1872,891425031574052344718489354278),(1873,76171477315286115515064503),(1874,174245343079428345645767602044337928880162),(1879,114852675792886372848328764),(1880,503638508511097502809358322312611524575266),(1881,9335174031210683621558),(1885,282281160218219465731658104847),(1886,8892402621749917139120),(1887,601710798849972047855851192454),(1888,130857655943345),(1889,96767560523918),(1890,13651108587333000773682),(1891,1071987015254663207),(1892,64684283546847403920375894),(1893,76473745663655377353769117),(1895,38689869460746878073782314),(1896,139104597409885),(1898,9298276025712023183453),(1899,102815746990219),(1900,932353984919879819),(1901,8781582520977380917383),(1902,1071985917689413819),(1903,1080992560543703119),(1904,108202661326189092844003375),(1905,8781582520427289559175),(1907,1071952929991303310),(1908,1071959527396614286),(1909,1135039061318140001),(1910,8781442908838840901771),(1912,139100771729547),(1914,12618469225971206258775),(1915,76473745654664121420308634),(1916,139104395952315),(1921,927803648934010895),(1922,134702188167317),(1923,104576695519583047935803407),(1924,569517707998579937309006938246),(1925,16617317549040808164838389128619966470),(1926,139104395976849),(1928,14362353750),(1929,6604510890821396422682),(1930,38689574254271261716111386),(1931,1693423836756484184),(1934,981902378725490711),(1935,16617195854582279560451134473835200518),(1937,130857454854339),(1938,132501688426638),(1939,12765570287955624960026),(1940,4722803383716654194714),(1941,601704753445912548736354107530),(1942,601704753445912548736354197657),(1943,86321394729096),(1945,102814874550411),(1946,103366643654795),(1947,990895282651873425),(1948,932324846855086216),(1949,932331444260397192),(1950,119857237680263),(1951,463045192032649976546166186119),(1952,8080601748622762098766),(1953,102814874550420),(1954,119859250946183),(1955,8117490716677812420753),(1956,1139531662541144209),(1957,79723989368881),(1958,75264524574548275565707448),(1962,8080633257327412322444),(1963,626472923037818810783281504409),(1966,38219726978965011892785803203463151766),(1967,1139544312159625399),(1968,932339141378711687),(1970,12550643851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577228,get4 s2577228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d41a682db190d 0xd363dd8a1d03a2 0x1ca4604835716f9 0x5ac3f984a905ea) (w 0x32945da837702f2 0x2154311834d106a 0x1d1c427884b1012 0x21443dd8a1d124a)) (q (w 0x14c442c85130a22 0xb421a6c07700fa 0xb6c0e68209061e 0x169c51b88350b22) (w 0x134454b885b1c8e 0x1d43e4834d10c2 0x1bb4411884f01d6 0x287447c87ab0cea))) (q (q (w 0x144c28888510f76 0xcd21a6c52110b2 0x5c409285310d2a 0x28dc48d8590866b) (w 0xcd443084d10b4e 0x4d454b883510b6 0xd340b8882f024a 0x208c42780eb10a6)) (q (w 0x23e43d589250d4a 0x144442887bb143a 0xcd629088590a26 0x1a4c38b83590675) (w 0x1c1a1a6c07d00ee 0xb6438982411cca 0x16541d581cd06b2 0x4d425288350b1e)))) (q (q (q (w 0xfec1a68171024a 0x11ec3d4844d07e6 0x9b4290833510be 0x1eec3528737143a) (w 0x213c42880eb124a 0x81c1dc85130a22 0x2124404885510b2 0x4b4411881910a6)) (q (w 0x33d2103c0c10a76 0x2134429882f0912 0x9b609682070182 0x290c19ac37116b1) (w 0x2494392884d0cee 0x19a2244c6750da6 0x17e474f860f05b6 0x20d234ac24b026a))) (q (q (w 0x1ee44ea8695180a 0x253234ac5b310ba 0x1fcc51783d71d1a 0x5e4199832b07ea) (w 0x11ec0b887a9089a 0x2144287884f01d6 0x202442a85b30d2a 0x217c42588531092)) (q (w 0x217449287370d4a 0x21344298cf50caa 0x18aa34ac8191552 0xb4c092817101ce) (w 0x13445a683db05b6 0x184449287470d4a 0xf8428c85ae8e2f 0x11ec1fa87a90656))))) (q (q (q (q (w 0x1c5c428850f109e 0x17dc120824b106a 0x1a5443086110bf2 0x1224290852b10ba) (w 0x23e43dc87ab13aa 0x214c424880910aa 0x2aa442685851046 0x4b4136885f1032)) (q (w 0x3412136c2070182 0x14ec41188491012 0x2144289884f0772 0xe1c5a944898a22) (w 0x189426883271566 0x40c4308bf70c1e 0x17de42e8eb30a56 0x214442586770912))) (q (q (w 0xfec1a644898a22 0x24943d48737089a 0x122442f847b01d6 0xee429d88491012) (w 0x213c075851110a2 0x1dc03e88230a26 0x78c16c44899032 0x92c0b88835024a)) (q (w 0x24945f586a50482 0x144442883f901d6 0x12244118513109e 0x214c060820704da) (w 0x212c33b85f7025a 0x81c136851110a2 0x17de09688530182 0x3ac28887af10a1)))) (q (q (q (w 0x17dc42f847b1046 0x214c1368513109e 0x14ac5db4695825a 0x217c23d869510ba) (w 0x144c42784890bee 0x2064429820704da 0x81e060812d1046 0x2f2470b8be10a61)) (q (w 0x25844d3868910b6 0x4b442980c1040e 0x7145b085728183 0x15041be83db034e) (w 0xcc4714850b1202 0x1eec47f87230a46 0x9ca0e2c7b90e66 0x71442789f11366))) (q (q (w 0x214c42488090bba 0x2064060884d0c66 0x21344298cf5025a 0x2aa440c41c5825a) (w 0x36473d8170840f 0x67c11a828f0daa 0x24bc108819b034e 0x1a943dd897503a2)) (q (w 0x30bc41a426d924a 0x20241f183e104da 0x206442b88591092 0xac40e2885d040e) (w 0x216442b80c110a6 0x27820e2c12d109a 0xf6c0d3827387ea 0x2404225837d06ea)))))) (q (q (q (q (q (w 0xcc423d8e290a16 0x1ee439987bb0e46 0x21441bc8cc08913 0x2874244884f0a1e) (w 0x202442a85230f76 0x122642688191092 0x20d43078aa304d9 0xf841f88a830c0e)) (q (w 0x1e8439983e30896 0x212440488f90f72 0x2174103847b0662 0x30429688530912) (w 0x216442681c510be 0x81e09688571032 0x7d451089231069 0x216c19e85a503fe))) (q (q (w 0x21443dd8a1d07c2 0x2064103884f0a1e 0x214c244885d109a 0x215c42c81c510be) (w 0x2b320e2c12d0182 0x3ca438942078562 0x1dc03e816f0d3a 0x8442b489e484db)) (q (w 0x66c13683370c82 0x38c14582910526 0x2e0c63d832f01b2 0x81c42f847b0c26) (w 0x303c2fe824104ce 0x202442a852307f2 0x25d447c87a11092 0x1ee44ea87330f76)))) (q (q (q (w 0x2b3a136c8571032 0x90412b883503a2 0x183458c8e86867b 0x2144136885d067a) (w 0x7142898511109e 0x30442988590a5a 0x2ad20e2c12d1032 0x167443085a50c22)) (q (w 0x216a136c6771282 0x2e1442d448996e2 0x15ce1f187c907c2 0x25d410881cd1281) (w 0x1a56257866c8bef 0x1b5633b859b1642 0x714426857310a5 0xcbc2854573825a))) (q (q (w 0x1334267830b154a 0x1c5e1fc84a9095a 0x3cfc4e38bc512d5 0x21541588acb129a) (w 0x31ec6bf88350b0a 0x4a409a816f0fe6 0x1f43e48717024a 0x202442a807700ea)) (q (w 0x1d043dc87330b0a 0xcd4256416f8f6e 0xcd61fc8677026a 0x1fcc51a8bf1086d) (w 0x21845658b7301b2 0x161442582b11952 0x1d0419a883507f2 0x214442e852f0f6e))))) (q (q (q (q (w 0xee4289884f0a22 0x71c6d2471790aa 0x83c29e86150c82 0x9040cd85fd0bf6) (w 0x14f6137828b051e 0xa4c5428c3b10c1 0x2e0c63d80d90a7a 0x20d438b885f08f6)) (q (w 0x27543a0816f066a 0x1edc3d089750e66 0xfe447c87bb0f72 0x2154083885d0a5e) (w 0x21441dc88191012 0x215c289884f0a22 0x353416d8abc82df 0x2fec10385b90482))) (q (q (w 0x2aca19ac2b1131e 0x2a943cd83a70c3a 0xb941fd83f31c86 0x13444bd8aa10952) (w 0x202409a833510c2 0x17c42c2884b1092 0x256c319807d00ee 0x14f640c87b70e82)) (q (w 0x20d238bc2b1185d 0x214442787170a7a 0x133c1d18aec8a7b 0x11345d6844e8f37) (w 0x1f403b816d0f5f 0x239e3dc873308f6 0x239c267816b1e4d 0x217c473c7b70e82)))) (q (q (q (w 0x206440488550a7a 0x14f642b884f10a2 0x2afc0e7879b1549 0x21841458aa10482) (w 0xcd406c80e901c6 0x212c404813502e2 0x1a943db87410b0a 0xcd61588819124a)) (q (w 0x214419a87171069 0x15a411a4335909e 0x1a6c59e86db0ac2 0x66c55f820f039e) (w 0x25d4145828f0482 0x5c406c87bb11fe 0x12222b4c9250d4a 0xa4c320855f0ac2))) (q (q (w 0x20bc07480e30ad2 0x202409a81710306 0x23e43d085851092 0x214c23d89250d4a) (w 0x5c40928aae8913 0xa2c4e380d91e56 0xf3c42d456984ae 0xa4c3208561183a)) (q (w 0x11ec24488350ad2 0x1e84352833510be 0x206433b88f9124a 0x17c442b884f10a2) (w 0x144c288816f0a7a 0x3040e285730772 0x25820b7c12d10a6 0x5bc344885b1366))))))) (q (q (q (q (q (q (w 0x25220e2c12d10a6 0xac424980f90a7e 0x12260e88ae4866b 0x14f603a8f0d0f91) (w 0x83a28ec51d18e9 0x1cf40cd85bf13d2 0x14f428e80d9051e 0xfe42fe87930da6)) (q (w 0x206442b86770a46 0x214419a884f0562 0x71410382410a22 0x269c429868910b6) (w 0x212c060816f12c2 0x9645bd451d825a 0x147442e898f0c46 0xcd415888590a5a))) (q (q (w 0x216c0e282070a22 0x25844d388530d12 0x81e09680c102de 0x315c6f98ec11391) (w 0x14bc6708ae1131e 0x714103851f0b66 0x269c34482b110b6 0x214c33b816f12c2)) (q (w 0x5be060812d1096 0x4744e38c5b01ad 0x124c07c89f1064e 0x35e5bf82b10916) (w 0x194c5fd8c21105d 0xac40b7884b0aea 0x214c6a0812d0182 0x35c08f41c5825a)))) (q (q (q (w 0x9045a040d793e2 0xa3a08fc5fd0c1e 0x81e33b855d169e 0x3d5c19acc5b1405) (w 0xfe43dc8733040e 0x213c158885d0a62 0x2fea245c84b01ae 0xac4245898f066a)) (q (w 0x25aa19ac8511096 0x20d44e38de703c2 0x12a43f98125026a 0xfe43db874116e6) (w 0x213c1588e5f10ba 0xfc45a4865c8917 0x1eac42d84a90b4e 0x1be43798a970e8e))) (q (q (w 0x20d409a8489105e 0xac472d824104ae 0x1444428885309a2 0x147e54b882e8a3b) (w 0x90424486f71c8d 0x14f65ec8289106a 0x25ac0348f39105d 0xc9c145811101e2)) (q (w 0x152c31286010ca6 0x147c42d853d0c9a 0x1344245851d0a42 0x2dfc429833510c2) (w 0x5bc06b82b11cbe 0x216440c884b0182 0x4b40e2851110a2 0x15d46188652866b))))) (q (q (q (q (w 0x214c4b0868910b6 0x2fa2245c2b11096 0x1ccc1038f570b72 0x21741fc82b10f72) (w 0x35c427851110a2 0x275408f451d9096 0x147429087b9181e 0x213c158885d07f2)) (q (w 0x212c288885101ae 0x188c24a8b12823f 0xac408f852b131e 0x47e288884b01ae) (w 0xfe42688c671595 0x1476427885510ba 0x25ac1ca81e5193d 0x14742958e5b04b2))) (q (q (w 0xcd42c2811f10c2 0xee428888510916 0xac472f80d7038a 0x4b442588530cee) (w 0xb5206bc16f0182 0x33b442d411f85e6 0x4b4426898b038b 0x83c0e489e4866b)) (q (w 0xff455480e90422 0x66c194844f0896 0x19042af85550aa6 0x1e8439986d30c2a) (w 0x23e43dc86750f66 0x215433b885d0a62 0x15520e4c8591092 0x1904304855f04fe)))) (q (q (q (w 0x23e43d987a10c1e 0x30aa245c2930cee 0x33d433b85c11746 0x1e8430786410abe) (w 0x216a28ec8f90f66 0xf8c1f087c91e1a 0x134e26989428a3f 0xca41b38d87089d)) (q (w 0x157c5fc8ad90aa6 0x217429886110c76 0x14f6427884b0cee 0x8440e88dc31069) (w 0x206433b8d1f0336 0x391c6208d6e8a7f 0xb622b4c7b71446 0x1e1c4b581f10292))) (q (q (w 0x15a441a8257138e 0x2aa429e853f0a42 0x3044258e5f0a2a 0x214c23d884d02de) (w 0x1ee439988f90f42 0x217c42786750da6 0x218406b89a71032 0x14f60968859066a)) (q (w 0x2e542ca81d318b1 0x1ccc23d837909a2 0x1c8c3db8a230f72 0x2f7442d453f8f76) (w 0x19dc723892f1ade 0x393425c8b1c8ad3 0x2aa42b4883504ae 0x157c290853f10a2)))))) (q (q (q (q (q (w 0x1ecc320848b0c1e 0x1b4c29e82930392 0x1edc33a87a11446 0x2154427847b11f2) (w 0x5bc06088531012 0x206406b885f134e 0x216419a8861109a 0x162410841c9825a)) (q (w 0x1ee43698ab313aa 0x217c42e86750c22 0x14f674c84888973 0x66c25c8257106a) (w 0x3e46df828f0482 0x306225cc50f10a2 0x2a14545832908e6 0x14fe42f885d1c1a))) (q (q (w 0x344441a82410a79 0x1dcc576453d9b86 0x7fc2f4457383a2 0x83c0e6822505a2) (w 0x163a2c4c6770422 0x16243668a23156e 0x29cc0cd854b19ea 0x14842b9883504ae)) (q (w 0x12e4149853f0a7a 0x2aa4428837909a2 0x214c0e4850f01f2 0x35c4d3816f0182) (w 0xcd4430884d1032 0x30da0e4c12d10b2 0x18ec244860f194a 0x154c145855f0482)))) (q (q (q (w 0x2e0c63d832901b2 0x19dc42e853107f2 0x1ccc47c87a108f6 0x1edc3a0895b0f72) (w 0x3bc4527433590b2 0x25ac1fd834d0422 0x3c40cd844d089e 0xcf4145828901b2)) (q (w 0x14ec4248809066a 0x1b4c3dc873308f6 0xcd672f88590cea 0x12e61fc8c3718f5) (w 0xd3479685691069 0x152c226844f07f6 0x396c14480d90a42 0x12e442e833d0516))) (q (q (w 0x218426881790fe6 0x14ec4248809066a 0x1ccc429847b0772 0x1edc51187410f72) (w 0x144c42786750da6 0xcd642c851110a2 0x21742988ba11705 0xdfc256434d8cee)) (q (w 0xd745b4453d8266 0x112c07480e30a7a 0xcf430583f1089a 0x1904307855f069a) (w 0x1d0419a82930f66 0x1ee43db87a10e66 0x213c428847b11f2 0x7241dc85130a22))))) (q (q (q (q (w 0x214c424880910b2 0x5bc29d80c11032 0x4b406b885f134e 0xcd628e88608393) (w 0xe5c3f984ed098d 0x25ac0bc83f1024a 0x364078844d02e2 0x1ee439988191552)) (q (w 0x33d21a6c6750d62 0x83c2a582251a76 0xd34147819b0bee 0x213c23d884d0392) (w 0x1454554885310be 0x3040b78e5f1032 0x269c33a86d30f76 0x3c2a1a6c0d7025a))) (q (q (w 0xfd4199832b008a 0x113c0b8821107fa 0xa2406c819b089a 0x1b4c3dc87330516) (w 0x4821aec6750d62 0x2b645fc828506ce 0x17e42908d1f0aa6 0x18ec2af835d0482)) (q (w 0x27541a688610c22 0x19dc47c87b90f42 0x212c424880910aa 0x11ec42e884d134e) (w 0x214c06b885f109e 0x397c09688191552 0xcd21a6c0c102de 0x11ec1a68293150a)))) (q (q (q (w 0x217c4d38853109e 0x35c096885d109a 0x2ddc62b859e866b 0x23d424684910b72) (w 0xfc4308846d10c2 0x14842a885fd0bf2 0x66c10881cd04da 0x19dc6df828f0482)) (q (w 0x19d436980f91096 0x21443dc89d510be 0x3262136c85d0a1e 0x16945b18c0d0bc2) (w 0x18f4559837106e6 0x184429f83db0906 0x147c43084d1150a 0x1b4c3d0826d0526))) (q (q (w 0x2aa4428867511f2 0x217419a850f01f2 0x2064429884910aa 0x217c4d3816f0182) (w 0x21340e4858501ae 0x240c306426d825a 0x73464f84b7072e 0x1b4c28a8aa90422)) (q (w 0x269c42588190cea 0x347c0cd812d01ae 0x14ac33b80c11cbe 0xcd60b781c904da) (w 0x14ac2dd86d51845 0x11ec2458334869b 0x269c0608853109e 0x14ac09680d710be)))))))) (q (q (q (q (q (q (q (w 0xcd60e4816f04da 0xd76295873519e9 0x1be41b887471541 0x7340fa82c91732) (w 0x20d4120813506ba 0xd344308ea31a22 0x14ac19a850f10a2 0x5bc060885304da)) (q (w 0x4b442681c901ae 0x12b4024821084db 0x1d6c653869b1c86 0xa2c12085fd0a4a) (w 0x66c00e80d901c6 0x1b4c1038b8318f6 0x19d439989d50e82 0xfe429d87b90f6e))) (q (q (w 0x20644248809040f 0x2144289884f0b0a 0x249c2fe43358a22 0xfe439989d518f6) (w 0x11ec19a85210f72 0x217442f8513109e 0x12a219ac51110a2 0x1ecc3a0860f1da2)) (q (w 0x16ec41a81350f6e 0x11ec19a8293180a 0x144c42783f910be 0xcd6288885110ba) (w 0x81e1fc8c1b040d 0x25aa1a6c9690cb9 0x2024103435d8282 0x213c2c288191092)))) (q (q (q (w 0x81e28888510a26 0x184410382931509 0x269c42e833510c2 0x9b4289884f08f6) (w 0x217c060816f0392 0x81e096885301ae 0xe5464f81cd157d 0x96441a896b026a)) (q (w 0x397c72d824104ae 0x144442885130cee 0x213c23d848b0a56 0x9b4103852b0a26) (w 0x35c4d3885f0392 0x4b442980c102de 0x35e0d289ea8183 0x1ffa096c1a51b15))) (q (q (w 0x744640416f82f2 0x81e0bc87f88393 0x9b60bc81830f85 0xcd623084530239) (w 0x2364401812713a5 0x28c1db4395908e 0x1a2433f88d48147 0x122e239846c8907)) (q (w 0x1fea28ec0830419 0x3c4008417582ea 0x2efa28fc28b161a 0x5d43e7452581d6) (w 0x1fac0c5885a82eb 0x6140bf87de8a7f 0x5fc0bc87d88ad3 0x17de19888c48b13))))) (q (q (q (q (w 0x19360c1817f0f81 0x1b5644789310cc5 0x1b6e10280c10ad1 0x2c4a379c513109d) (w 0xda453c46f79956 0x29ca37cce19131e 0x13946444717804e 0x5142768d6b05a6)) (q (w 0x1cd6639846e89cb 0x1c0239ec0610155 0x23323b9c0fb01fa 0xd2439a4395872a) (w 0x2f5473b890c8e6b 0xd246398add1612 0xd2423747878b06 0x1f0669b883c8f37))) (q (q (w 0x4a63f881291079 0x6ea3ecc1cb1b49 0xfa418c48cd8062 0x186430d82ad0de2) (w 0xf9c3d088f7120a 0x35ea378c8f90ac2 0x335a481cacd1b2a 0x246e46888cb1ba2)) (q (w 0x2aca493c523140d 0x99449a49418b4e 0x30627e80c09317 0x327a27ec1911c69) (w 0x175c4a249b38b9e 0x27262e48e8e928b 0x3a4a48ac5d11229 0x176477149d389fe)))) (q (q (q (w 0x14f6283853c93d3 0x2ba24f8c31d1649 0x3146de4a07863a 0x14262848e28945f) (w 0x356a521c5d71a85 0x19dc6a84a4f8d06 0x277611e89dc94f3 0xa1a2b8c5350ae1)) (q (w 0x14dc5b142878192 0x16c629b85b09517 0x29aa551ca331885 0x19fc5a64a6b832a) (w 0x2ade2e585ea956b 0x1cd2272c2f509c9 0x141470647358a26 0x12e628184b89597))) (q (q (w 0x1e1a281c5030f5d 0x3c5c63447878a26 0x25ee27f897a8f5f 0x3aba567c68b17a1) (w 0xbc44ee4ad98cfe 0x2b962828d6893bb 0x2ad2574c23d0b85 0x141431544ff89fe)) (q (w 0x18ae33f897a8a0b 0x176a19ec5070679 0x246c4624507879a 0xac1a5467f91a6) (w 0x169c458434b96ea 0x1d043c585869237 0x25ee56a88ae8b0f 0x293a55ac3150c0d)))))) (q (q (q (q (q (w 0x9540084b0d8f06 0x6c42eb8582964b 0x20ec23d883e967b 0x7a45e98cfe9077) (w 0x26dc5214b418ba6 0x5d2521c1b10bae 0x174c2ce417584da 0x22e423d889e84db)) (q (w 0x1fbe0bf87ee9693 0x34420b9c1730fcd 0xc7c5774b4d8a5a 0xb342624b4f8622) (w 0xce638d833896a7 0x1cd2134cb6704d1 0xc9a38dc5d50f0e 0x40d64735975e))) (q (q (w 0x65435a89350d86 0x14cc29b8d6e835b 0x84413281c1035a 0x7444978489058e) (w 0x1e1e12084888d6b 0x234c44c847b1165 0x2d8e64d883e926b 0x2d3a5b4c83b108d)) (q (w 0x39b25a7c31b062a 0x1ac0574b71810a 0x2dee07d899296e7 0x8425c2c1bb051d) (w 0x1f725cac20b1e06 0x2d323eec8350316 0x29ca557c257155e 0x62c3f04b4d8376)))) (q (q (q (w 0x2e8630884fe9733 0x2e8e07881bb1825 0x5e455781410fe5 0x39f2557c18512d6) (w 0x2eb606c80f9089e 0x21640e685211b9d 0x16942d3820b0a86 0x23fc49d819f0452)) (q (w 0x1bc4426878312ea 0x21842b083e11bc2 0x614424885510ae 0x2ebe40e826f020e) (w 0x15a24fbc08713ed 0x71c5864baf975e 0x1bc44ef8de10b4e 0x215442b886110b2))) (q (q (w 0x2ebc6be81851092 0x1bc62b4810704de 0x1cf2586c1431545 0x61442d473d810a) (w 0x1bc628d86f1175f 0x2ed60f382f31245 0x47a5dbc4630799 0x4f41ae411f83c2)) (q (w 0xb4a1aec1790fe6 0x3e47644bc5964a 0x2f465be8f489793 0x21c0538bd3806e) (w 0x1fcc6748061001a 0xfac3e4856902f2 0x264a5eec6f1030a 0x121473e87df01f2))))) (q (q (q (q (w 0x2f4a4c9c47308f6 0xbdc0ae4be19096 0x5e43f980d100d6 0x1bc44b58569105e) (w 0x34408c4bdd97ba 0x2fae2e88b5897d3 0x39f25eec18517b9 0x2fc6239847b08d6)) (q (w 0x7dc01b8b7d0cdd 0x293c2d280ab014e 0x3692337c8f90efe 0x9ac307866f0452) (w 0x212c1378905120e 0x41c2b0880910aa 0x215c40e83eb0f92 0x39f45a284a887d7))) (q (q (w 0xfac239847b0a2e 0x5e43f989250e8e 0x5e43f9814310a2 0x49402680530ad2) (w 0x2414149828682f3 0x25ac06180cb17e2 0x61442b856102f2 0x5e65d786f117ba)) (q (w 0xa1e2e981eb1cb9 0x1f321f5c5d907a9 0x2d3c008466f846e 0x280e0c28a02968b) (w 0x11ec22681851369 0x2fe627684c2936b 0xcbc21283e70f5d 0x158406c8bad089a)))) (q (q (q (w 0x289a5d6c5f108f6 0x289e3038b13196e 0x277a5e8c49117a1 0x61442b4c058a36) (w 0x304e0c2896a9813 0x280a60cc2f51789 0x2eb44da4c1b8282 0x1e842b4865501b2)) (q (w 0x238c492873711f2 0x241c2b087b90ec6 0xa2a471ce7d08f6 0x289a5d6c00b04c2) (w 0x238c5d6828f191a 0x277c48382930c1e 0x15a40058e7d08f6 0x1ee43b185611406))) (q (q (w 0x21446d7884c91c7 0xfc40c28a2790b2 0x148423883eb1bfa 0x66c2a285430652) (w 0x15a407c8293051e 0x1d1c3b188e3180a 0x30242b089250f72 0x16460d8a030286)) (q (w 0x238e092805b00a6 0x277a5d6c18506b9 0x32c5f88c091216 0x238c60980c90186) (w 0x5e60bc86f117ba 0x2eba378c037014d 0x96460f417982f2 0x242e2e98b7091c7))))))) (q (q (q (q (q (q (w 0x217a5b8c0c914cd 0x5e60bc8bdd830a 0x1074191842d1b2d 0x6540cb85fc97e3) (w 0x306e08f8860980b 0x3b1202ec05d11d1 0x172c1ea48e987f2 0x2fc65f8845c983f)) (q (w 0xc9a610c33d10b1 0x308e6328b27964e 0x30ae3b481f11b91 0xf2c19083b1148d) (w 0xaac52a4c31965a 0x30de2db8d0e94ab 0x2f1261dcaf710b1 0x9544b54bc5992e))) (q (q (w 0x249c42c4a4b9496 0x2132493c85710ba 0x25e40084c419a46 0x25465a289509887) (w 0x21325a2c5cd14cd 0x316642b885d0e3a 0x2172632c5cd1379 0x216442b883518f2)) (q (w 0x31a60648dda98cf 0x31d606c89b51cf9 0x31660c28c5910a1 0xdc5a84c799cf2) (w 0x17404380a700be 0x280c0308c790b96 0x39e25a8c569105e 0xfe46084c7988f6)))) (q (q (q (w 0x25443a9887d0c22 0x2d444b387970eae 0x306a3abcc7902f2 0x292a43ec655030a) (w 0x1d5e3ab887d030a 0x30c405383671355 0x280c0308c59010e 0x5e463a8c65105e)) (q (w 0x1ee43998e7d08f6 0x12e23abcc130eae 0x2174428886109a2 0xd8c49544b9830a) (w 0x31642e58c311356 0x39e407880d108f6 0x5e43ab85691406 0x1ccc3a084b88eaf))) (q (q (w 0x30ac25cc7b90f6e 0x5e43ab8e7908f6 0x21c79247578a5e 0x280c4178c1317e2) (w 0x218243ec56901f2 0xb6c42e88511742 0x280c4178e3d030a 0x2f845e8811a9257)) (q (w 0x24ac0c280d101f2 0x2d3c43e80d1138a 0x15a44178a030eae 0x2f408d475782f2) (w 0x304c4d5836306ce 0x172c61589131862 0x11ec62c80d90972 0x15a42978e7d136a))))) (q (q (q (q (w 0x244a05ec7b90e66 0x2eb46098bf118ca 0x3e45b8856901f2 0x5e43ab8569017a) (w 0x2e8c4a78aae817b 0xd8e501856904ae 0x21442968c211d0d 0x14242b38d4e8973)) (q (w 0x310442685410896 0x12e42c289f70a52 0x38c074869b0eb6 0x2144473813502e2) (w 0x17c44248809106a 0x1ac43dc87630e66 0xf43dd87230cea 0x11ec47c87a11e2e))) (q (q (w 0x302441781851cfa 0x11742e58aba8973 0x2a84254837107e2 0xb6c729475789a2) (w 0x7441f88c870952 0x14b461088590c1a 0x21f609a87b70e82 0x12b42658371123d)) (q (w 0x27dc22e83f10952 0x4d43ab886110fa 0x1edc3a0883510a2 0x172c611487d80c2) (w 0x3e40c2887c91cf 0x15a40bc8c130972 0x30d243eca03105e 0x20d44288c41026a)))) (q (q (q (w 0x11ec22581850652 0x33c1f884131cfa 0x96407880d1168a 0x1edc399874110fa) (w 0x15a450183630f72 0xd8e05e8179103a 0x239c30683f1144d 0x21f6428852d1842)) (q (w 0x21f42e385b30b3d 0x21443ab886114fe 0x12e40c280f902f2 0x4946098d7300b2) (w 0x2a04501882f0ad2 0x12e65d687b70e82 0x12e406480c314cd 0x2f605e8363103a))) (q (q (w 0x304a1b1c38d1545 0x30fa25cca031e66 0x1d5e1948c410b96 0xab426d82e51c09) (w 0x2a1431d81cb0ace 0xab647c87a10c22 0x1bbc1568bf910c1 0x142c07486930d3a)) (q (w 0x106c23d8757089e 0x2154424803d1cfa 0x21743dc87331012 0x3e453342ad906a) (w 0x41c0bc826f055a 0x15a40308f551812 0x304c25c82611406 0xab60c280bd105e)))))) (q (q (q (q (q (w 0x14bc2768c2b124d 0x2a141498b848837 0x2754511841b10c2 0x21744c987b90f6e) (w 0xab4501856901e2 0xab60c28179017a 0x13b41cb852d15e5 0x112a20dc4c30992)) (q (w 0x39f43dc87330eae 0x103c73e847b030a 0x1847aa841b07e2 0x106e501882f0ad2) (w 0x105412c80f1178d 0x5e4156841b1826 0xab605e8a030ad2 0xab40a1813f1825))) (q (q (w 0x36c205ec0bd1406 0x216442682ad8a46 0x13ca20dc85d10a2 0x305c05e44b99252) (w 0xe8c58b40bd82f2 0x1d0430d86191542 0x136e3db87b3120a 0x1cf2377c08d1bc9)) (q (w 0x2341e9473d8476 0x9ce1fe82728eaf 0x39a243ec0bd17b9 0xb8431548e78b96) (w 0x175456d491f92b6 0x76c1114927836a 0x254625e83cc9257 0xd2a4b3c03108dd)))) (q (q (q (w 0x104c306434b800e 0xa3a4dac2591327 0x5245304a27856e 0xc442334a4b8016) (w 0xd941a94a61862a 0x29fe116820e86cb 0x2a0618d831115b9 0x292a557c22d0bc9)) (q (w 0x337452e4abb8726 0x2d160d2893695b7 0x2f3a5a7c42d1521 0x3c1e44b5183ce) (w 0x425b8c317062a 0x16cc04c4b8583da 0x2e8e04988f89743 0x23524f7c9ef1045))) (q (q (w 0x2b925e7c6830cf6 0x9c2374bd19272 0x19f44694bdd8056 0x5dc3e148d38cf6) (w 0x4d425447c38302 0x387c3f34be18126 0x4d45e8464d8c9a 0x306e0c288589823)) (q (w 0x6144284c219162 0x30c672088529847 0xb845768969146d 0x22cc45088b11c36) (w 0x61467a4c3590a6 0x22e262cccef187f 0xb9c6404c659dd6 0x14fa173c0930256))))) (q (q (q (q (w 0x3c4c7034c7587c2 0xc8c2794c798126 0xb8463c4c898642 0x4d463c4c8d826a) (w 0xb844b084cb192f 0x24c0d28cf09933 0x327e60888589937 0x2074331823b0f69)) (q (w 0x32044ab81d10f56 0x308409a837915ca 0x20bc04989610996 0x7223dac2e119de) (w 0x2074610813506f2 0x132c17087b50b9a 0x132c64f809319de 0x7260498cef12c2))) (q (q (w 0x7243dacc231141 0x14ac1da84b88393 0x75c55f44b99416 0x1cb438980b90d92) (w 0x8ec37384f3083e 0xfc456480c1040a 0x2f841ed837b06e6 0x110c3db874115da)) (q (w 0x161464485f10996 0x15a404981350972 0x21344248853105e 0x7244b08c9910aa) (w 0x2f4445841c98f6a 0x2f82364c0931106 0x2f461f886e79272 0x2c4264cc3b515fd)))) (q (q (q (w 0x3c2264fc3af1d82 0x2182652c007018a 0x72465bc8b9030a 0x213417086d48393) (w 0x2b9417088588dab 0x24c3db874118f2 0x1aa604986a89983 0x4d463c8cc113e9)) (q (w 0x228263cc4cb13eb 0x3b7c4584cc19a66 0x325c1708cfc99af 0x33760e484cb11a6) (w 0x68615181a104f5 0x1f82670c3f117c1 0xf7456747e182fe 0x19d43db8705130e))) (q (q (w 0x203445188690996 0x234c04982e11102 0x3302406c8a9114e 0x337666e88698392) (w 0x213263cc4b918f1 0xb840e24ce9991a 0x33a452e860f0cc2 0x31e43db89871912)) (q (w 0x24c66e81c90996 0x337606287ca98f3 0xd362d3834d15c9 0x216a674c2b11b7d) (w 0x31e4678c67d0d02 0x256c3154c798392 0x1a9c3c386088c57 0x2b942b987490a42))))))))) (q (q (q (q (q (q (q (q (w 0x1b9a2b9c13506f2 0x31e443446e78126 0x31e61f088b890d3 0x7260e4886918c9) (w 0x1b52434cbcf11b1 0x25842658b2b0f5a 0x30d236ac0930972 0x1b5459587ad987e)) (q (w 0x22da36ac4b90996 0x30d642f8bcf830a 0x27d248dc91b1165 0x325a4fac7b512c2) (w 0x9c42a34c9792c2 0x2bb46df83bb1046 0xa4c3a087630482 0x136c3db87b9157e))) (q (q (w 0x21244298857026a 0x258464b82e11012 0x167c29081cd0126 0x136e61a85c70b36) (w 0x216a646cc8d10a5 0x32341f087b7123e 0x136e049896109b6 0xed423984cb19de)) (q (w 0x247e21a849d075e 0x247c4288aff1019 0xed464484cb13ea 0x1b540e4843509e6) (w 0x15a42498c308dab 0x1b560e486d50926 0x20ba48fc5a71441 0x33bc3d68ebd0476)))) (q (q (q (w 0x127406086770996 0x72421a86d51912 0x136c406885093eb 0x33bc4fa84b91932) (w 0x315c23984cb093a 0x10d427983b51912 0x190c303449d8392 0x136e5a185e70a5a)) (q (w 0x1cfa3d6c7ad19dd 0x136c3d6480d86f2 0x114c21a84f3076a 0x1b5424e84cb0cee) (w 0x28b442944db8392 0x182c12085690126 0x167c0e685e70c86 0x31d461847ad8cee))) (q (q (w 0x124c67787ad13eb 0x114c62b84db093a 0x1b5427983b51912 0x235224ec1c9086a) (w 0x136e25c83e115fe 0x223c4558c11119d 0x132c4d084db0126 0x127445c8c89111e)) (q (w 0x72421a84f3076a 0x136c24987ee89b7 0x7260e4849d1172 0x320224ec34709f1) (w 0x386c0e8812b05be 0x136e04988b10ff6 0x220c44089d30fed 0x22c44a187fa8dab))))) (q (q (q (q (w 0x24c3db8a030e82 0x3c523d6c9a719de 0x21443fc88a505be 0x173440e8e130f5a) (w 0x2e7427a8321164e 0x7242658b2b0a5a 0x214a3f7c093134e 0x33023fcca031c7e)) (q (w 0x1eb626587ef0f5a 0x1fbe4588e1b15d9 0x11ac1e480c50c19 0xfc423580f9114b) (w 0x2cac2968be11287 0xae426587ef0ad2 0x1ed404989a71272 0x132c5e8873493a7))) (q (q (w 0x24c27784f1134e 0x2f844a185689443 0xae43db87410fde 0x132c510852d0126) (w 0x33043d689a70392 0x8ec11047ad93a6 0x24c49c87ee9287 0x24e611d89c88fdf)) (q (w 0x18404282370149 0x11b407980f71826 0x1edc3a08be107e2 0xdc06087f9068a) (w 0x20bc4d387ef0ad2 0x19dc59f49c98126 0x344079811a93a7 0x8dc6bc80109443)))) (q (q (q (w 0x4842368d19068e 0x183451083c901f2 0x1edc3a08be107e2 0x30401b89c90a5a) (w 0x132c3f7856916fa 0x269c33b82b90392 0x24c3d687f9105e 0x2e7427a47ad8f6a)) (q (w 0x2726505852b076a 0x282c3328bd1151d 0x28b604981c90996 0x2f8a547c3211899) (w 0x16cc57f4b2781fa 0x326421784f495ff 0x16cc5058a8f1592 0x24c58387fa89eb))) (q (q (w 0x2a3c2658ac907e2 0x282e3d681c91392 0x2292583cce11775 0x119c07c832915d6) (w 0x5f41f887e708d6 0x2c1c45988eb17c2 0x24943dc87470ec6 0x214c5be8ad5115e)) (q (w 0x72415c84cb1416 0x269c45080930f5a 0x323c4f186d4914b 0x81c04989250e8e) (w 0x27245478ac907e2 0x1eb44d384cb09ea 0x2c0a27ac8a50392 0x171c1938bbb05ee)))))) (q (q (q (q (q (w 0x1b5627784f10b66 0x304a4f1c22d060d 0x1b5462c4a0b810a 0x7243d688a509ea) (w 0x22962d989d289eb 0xd1c044819b0065 0x7ac00885431c6e 0xdc04c859f0a42)) (q (w 0x181c1dd8ad2868f 0x22cc47583470cca 0x2bb41f88371114a 0x28843a3876317c2) (w 0x24943dc80c1006e 0x28b40be88af0fce 0x132c45088b710a6 0xc9c4178cef134e))) (q (q (w 0x13c427786770f5a 0x24c0e484f50ff2 0x3044528c3e868f 0x33bc41783470ad2) (w 0xd1e0e487ad09ea 0x26c430484130f95 0x2df42bc8a0f0a5a 0x192c4c782b90ff2)) (q (w 0x13d60e483470c46 0x297452885c71399 0x2b543118a8f1386 0x1a3442d4665885e) (w 0x320c33247ad8d12 0x192c27a8ad51362 0x13d60e483470c46 0x19962308cdd1295)))) (q (q (q (w 0x22c445085731105 0x322c10e881d0db6 0x2d2c13f82f7127e 0x2df42bc852d0c12) (w 0x263c15c84cb0ff2 0x7241a386230c96 0x15ce04984f50cee 0x27341d78a511eb9)) (q (w 0x272452e85b31a9a 0x320c33b8623151e 0x263c27a86650ae6 0xd1e0e482b9068e) (w 0x6da103c2071141 0xd145d9846f005a 0xc9a27ac5cf0a56 0x16cc2e38b031776))) (q (q (w 0x19966c785e88ae7 0x214a0b9c58902e5 0x293442644db89b6 0x22cc4ef88ae8f97) (w 0xaac3f78bbd0e5e 0x11cc45b88530fce 0x23d42b48093134e 0xd1c3fc8b7d09e2)) (q (w 0xaae3da84cb0392 0xd1c155849302e5 0xd1c155848f16fa 0xc7c27941c98392) (w 0x2460942ab863a 0xc76437800f001a 0x18c455341c98392 0x288c3078af0868f))))) (q (q (q (q (w 0xde43db89411512 0x29cc4b38b4c8fdf 0x1fbe04987ee914b 0x1972434c8d310d1) (w 0x234e498888b0cfa 0x208a492c0831935 0x24fe55488571936 0x220a4b3cbc318fd)) (q (w 0x24c36847e18fc2 0x20d40c2883e8da3 0x32b24e4c1c91387 0x4f400849cd8366) (w 0x259a516c14113a7 0x8ec4e68a2d05e2 0x13dc2e489c9105e 0x29464998b1c949b))) (q (q (w 0x2b4e0da80fd14e5 0x248c612805913a5 0x182c21a863080b3 0xca4060824108ce) (w 0x5a41e087e70e0e 0xfc4572808302fa 0x1eec54487410e46 0x20b44c483790f6e)) (q (w 0x132c44188b110a6 0x2bae049881d12c2 0x2b64578c2db1c79 0x11c420f8619021a) (w 0xf5c194872d08ce 0xf6c1e08125016e 0x261c39183f115ca 0x1edc3dd8a890e82)))) (q (q (q (w 0x217c42c8aa906f2 0x3040c2886110aa 0x2074575882f0ad2 0x25842f884cb0886) (w 0x24c27b8a4d19de 0x107e1788058816f 0x13dc4e180b715a6 0x2de5a187b50392)) (q (w 0x3082233ca891161 0xfc4677872d9512 0x24a426589a115e6 0x2c42526c0b70a5a) (w 0x24a42e684f30472 0x21fa575c0b70a5a 0x1834350829d0482 0x119c1f887b91592))) (q (q (w 0x14b442988af105a 0xfc439644678126 0x119c2b484931592 0x19dc574446799de) (w 0x2bac265882f08ce 0x24a452689611912 0x2b8a233c0b70a5a 0x3f420f472d9672)) (q (w 0x191454c8677114a 0x2a0c553872d185e 0x2bac4e4846704ae 0x2dc29684f7149a) (w 0x2eb434840b78f6a 0x119e2308a72883f 0x1572526c237105d 0xd3e2eb834f0366))))))) (q (q (q (q (q (q (w 0x259e5e189d312cd 0x22e24e9c0a7105d 0x15a46184ae39236 0x26ea581c0c115d7) (w 0x2a0a4ddc141027a 0xf02396c2570e5a 0x24c1bc8a891716 0x33c44be8860960f)) (q (w 0x2b243018a5c92fb 0x14fe29f88b29673 0x22ca59fcc7911a9 0x335c3f78b8b975e) (w 0x2dc677897d167e 0x2dc66047ef8996 0x14845ac40b78fde 0x2eee0c288348fdf))) (q (q (w 0x26623eec7dd107d 0x9e24ccc3b5075e 0x20b44c48ad1160a 0xf846774b05915e) (w 0x1ee43b186a1160a 0x2e2c46f80931342 0x182c2908241186e 0x10ec49484351c9a)) (q (w 0x12e44cc84f3085e 0x29fa46fc9c9016e 0xa7c53849298106 0x10bc21a8ac894e3) (w 0x29fc64c84f294ff 0x2c1605b84b91912 0x1a843838e1d04ed 0x1f6a5dec0930f72)))) (q (q (q (w 0x32745de882d0316 0x208c4f787808317 0x1ee4350818b10ae 0x182c120818b8126) (w 0x3264279842f0876 0x237c40e8b050182 0x2dc25c89a11912 0xb642cc8d108f03)) (q (w 0xfc42cc8af2960b 0x4940ac84a905a2 0x2ef604984cb160a 0x2f4656486051a01) (w 0x21fc5f1cc09115d 0xa744eb89d090ff 0x1ee43508bd110fe 0x19e45de80930482))) (q (q (w 0x268439c87b70e82 0x150a14ec09314fe 0x15840d281cd185a 0x215c42f8823127e) (w 0x1ee43b1829d10b6 0xebc049881d1342 0x13dc53f84f3076a 0x2dc25c8c891392)) (q (w 0x2c8a14ec8df0f02 0x4c18680b906f6 0x49451684a90956 0x17c416d82e905a6) (w 0xba60498241032a 0xba4183822d0a7d 0x1c0c59f81c5193a 0x23e43f0818b0e82))))) (q (q (q (q (w 0x30404989a10f6e 0x724265881d053a 0x12e446f89c909ee 0x248a0c5c781016e) (w 0x3b74582859902b2 0x29fc2798347075e 0x2dc25c8c8909ee 0x10ec726429d84ae)) (q (w 0x19dc76e42e9885e 0x13cc1d7829d068f 0x27240c580b705d2 0x167c1128e308317) (w 0xebc1da85c71622 0x35f440e81a50872 0x1b4c420883f1072 0x13cc0e488210cea))) (q (q (w 0x322405b84b914fe 0x281214ec09312c2 0x24c4458887045a 0x1ce44768b3e8e73) (w 0x17fc2d081cd127e 0x297459c83f10c1e 0x1ce604989611592 0x1e0646281a51061)) (q (w 0x1ce424989f50fc1 0x297239cc81d0996 0x1ce243fcac90bfe 0xebc1da818b15ee) (w 0x29fc279829d1332 0xa7605b8c890972 0x1ce646289251061 0x1ce639c83e11861)))) (q (q (q (w 0x182c12d8d0d1e85 0x13cc217843d0876 0x383a21ec1e91332 0x1b4c28e48318876) (w 0x73458882250cea 0x24c1da83af0b3e 0x25843f0883109e6 0x315c76e8bf48a3b)) (q (w 0x30440e851d0cee 0x270c64484f7087a 0x2dc0c5829d0cee 0x10ec52e443d8392) (w 0x147664484f317ea 0x7344b087390fc1 0x26642cf80c1103a 0x10f428e83b5075e))) (q (q (w 0x12e40c581c91386 0xa7614e8677016e 0x2bea21ec5c7193d 0x11b41a980050732) (w 0x10ec327860b0502 0x16dc21e84f3085e 0x2fd21ccc5c71912 0x12e40c58399087a)) (q (w 0x20fc50d829d016e 0x2e142d043998392 0x229443f8c5d01fa 0x248c0ac8a748877) (w 0x19e421d872d0b32 0xebc1da8c8909ee 0xba4279843d1332 0x2dc0c584b9053a)))))) (q (q (q (q (q (w 0xba427983af068e 0x1ed414e80b70732 0x20fc0c487f0816f 0x1cbc27a4159906a) (w 0xa7604987b88317 0xd1e3dd8723160d 0x2efa1ccc6871669 0x265c30686ed01b2)) (q (w 0x132c54483f10cea 0x7346d8443b8126 0x13ce3e588828973 0x22c227ac56114e1) (w 0x30c221dc8a10876 0x2a241f887350922 0x61426588a11162 0x61441644f799de))) (q (q (w 0x13bc27884f68a3b 0x2dc3fc8b7d134e 0x14b40c2843a89ef 0x33bc4d384f109ee) (w 0x1fe45e7851d053e 0x13d4367443b816e 0x22cc0d2822d0106 0x20740c58185115e)) (q (w 0x147421d85731afa 0x13c45be8cef179e 0x269c4e482f509de 0xd1a0c5c0b70ff2) (w 0x1b5467a43478126 0x2074554834710b2 0x15a4248849d12ce 0x2144426885316fa)))) (q (q (q (w 0xbd427884cb0316 0x2dc3fc89a71392 0xd1e0448ee88317 0x10ee17a867712ce) (w 0x10ec06081851c81 0x1fe44e4818b105e 0x3042b444f5816e 0xf8c3e4843b09ef)) (q (w 0x62c27a8853109a 0x62e05b89c90ff2 0x57221dc093150d 0x127408580110282) (w 0x33fc060410b941e 0x383c12d810b0cee 0x7d42968201133a 0x192c2bc8ecb1916))) (q (q (w 0x16ec31182f517ea 0x13bc6148b7d09e2 0x27240c587f909e2 0xe64423410b816e) (w 0x20d43f888391086 0x72441e84cb0126 0x2c9c59580bc8317 0x12443ee43998126)) (q (w 0x211c41a86870732 0xe6641f8439107e 0x10e43ee8d290181 0x62c5be883f0732) (w 0x42c05b81c91072 0xadc060849c8317 0x1646a28ded064e 0xba43fc84f105ea))))) (q (q (q (q (w 0x42c05b818b04ae 0x296052882e80b3 0x42c02c8f5f1391 0xbcc7254059816e) (w 0x104c66c8ad30e02 0x14b20c5c6231c9a 0x272466c818b1ebe 0x16605b810b00b2)) (q (w 0x1c1c3d980d90915 0x212c50886870126 0x3c54188250622 0x18341208009001a) (w 0xc5c18a86070c1e 0xaac303862310f6 0x16418b8315106e 0x29fc6b640598392))) (q (q (w 0x4205bc0591592 0x42e1488d4501f6 0x5c20c5c0930895 0x24c25541718126) (w 0xba604984a88557 0x113a1ccc093094d 0x24c22844398126 0x1136049844c8897)) (q (w 0xf02227c0930959 0x24c54243c18126 0x122e049870688a3 0xbea253c0930f65) (w 0x24c33a42fb8126 0x12ae04987b68953 0x2afa256c0930f75 0x24c64744f58126)))) (q (q (q (w 0x167e04989008ae7 0x241a33ac093181d 0x24c55946cf8126 0x1c1e0498e048dab) (w 0x3202396c0931579 0x24c6f047358126 0x1ece0498e808e73 0x3a923dbc0931035)) (q (w 0x24c76747b98126 0x1f2e0498a048f77 0x321a3f8c09312fd 0x24c36d481b8126) (w 0x20c60498e9e8db7 0x250243dc09313bd 0x24c482487f8126 0x161e0498586910f))) (q (q (w 0x5e205ec0930179 0x24c43e41798126 0x4401382228127 0x37e243ec255050a) (w 0x37ec35f48a5804e 0x24ac40e48df8cee 0x23e610f881c91db 0x10e2480c3171569)) (q (w 0x136417349058e6e 0x241e0188dea85cf 0x1f223b7c3790edd 0x16dc57d494182f6) (w 0x1cd6095873492ff 0x15ca0a5c14b1465 0x37f22b9c2c712b2 0xd2a4acc1e91ba6)))))))) (q (q (q (q (q (q (w 0x76c101434b804e 0x2666030815e932f 0x87468f81df0a61 0x27262eb8237139a) (w 0x275e28980fd1929 0x265e178806b132d 0x277e652851308d5 0x32c24fac20102c9)) (q (w 0x5146f34a058b9a 0x28460e1820a941f 0x2a52519c411153d 0x2c6422e4a858b92) (w 0x144c3cd4a87800e 0xa5416e83068f37 0x68c0e7869b0332 0x1b4c107820d033a))) (q (q (w 0x61442e4a958e0a 0x5c435884a89567 0x2ace55988b4956b 0x198c55ecba30f55) (w 0x1c143d58ace957f 0x1a0417084a91746 0x2bee0058da095a7 0x2ba516c9cd1459)) (q (w 0x2c16036815f022a 0x1a52583c1d109e9 0x19dc2dd8ec103ee 0x2c4663d88508d2b) (w 0x2ba522c2371489 0x2147744b1983fa 0x27a404780109647 0x2cd612a8de8964f)))) (q (q (q (w 0x113a0bdc17b0fbd 0x2f442f4b398e82 0xa2c0d78b24967f 0x6c42ae4b85851e) (w 0x1b6e36d8852977b 0x58a5dfc3f90875 0x8e44814bd183e6 0x17ac58585e70c8a)) (q (w 0xa842d845e78cee 0x1eb214bc7df052e 0x19a46a688530bce 0x32a2150c9a712c2) (w 0x179e6a68b0b0a5e 0xba442683f90de5 0x17e43c8874715ca 0x3bdc16881250482))) (q (q (w 0x2614291885103de 0x17ac5858cdb10ae 0x353442e884b0cee 0x19b426586690c1e) (w 0x1eb415085e710b2 0xa864d3896110a6 0x20d437282971c29 0x302c40e80c110b2)) (q (w 0xe840f78239087a 0x2c2c66d8857064e 0x18a415088230bd6 0x19a4336885d0c1e) (w 0x269c31986771a9a 0x215442589610caa 0x1eb434488491012 0x214c3d68ab110a6))))) (q (q (q (q (w 0x1fe214bc9610cee 0x2584437866716fa 0x1a2c459867719b6 0xa864d382970d1a) (w 0x316c3e781870ff5 0xa84314832715d2 0x25844d3867719b6 0x1a3434588b310de)) (q (w 0x20c4764187852e 0x22ca14bc67700e6 0x61c429868b0b82 0x17043d642a192c2) (w 0x61e4b081870542 0x2c62150c3f9089d 0xac4411443d83ee 0x1a260be87ea8bcf))) (q (q (w 0x2002372c1771005 0x61c33c46f382ee 0x214a3f5c5cb0f9f 0x1a2e3d688b30d16) (w 0x1a3442547ad8fd6 0x338c4b047eb90de 0xb7c09585729007 0x1a3445a87fb07f2)) (q (w 0x22bc346885685bf 0xb7c39a87f28ae7 0x22c4346885885bf 0x148c34688b48e6b) (w 0x7442b9859118ce 0x208a476c95f0e6a 0x2172585c82d0d1a 0xb2258cc8b50d1a)))) (q (q (q (w 0x1d1c5724c0f8482 0x213420d812b0eea 0x13c426d868d0fe6 0x1eb44b08bf50392) (w 0x132c4b187eb134e 0x220a095c73503a2 0x7263d6884d0d1a 0x106e456868d10a9)) (q (w 0x64418683fd16c1 0x62c57a807b002e 0x1ccc3b1892f0416 0x23b43bb87710da6) (w 0x17744d3863303a2 0x148c15c841b0d16 0x15cc19887351632 0x188c37b44db8392))) (q (q (w 0x25844b18b651632 0x3c440e489a708e6 0x1a2c2e089608def 0x188c27281728eeb) (w 0x269c4b081871006 0x7dc6a644e58eea 0x894272895f09b6 0x3c4437b87750bde)) (q (w 0xd5c24b8369091e 0x352c4d3847312c2 0x171c39a85c90ae6 0x1a2c3e785cd103a) (w 0x25844c28a92891f 0x4ac5f344db8fd6 0x258426d86f717ea 0x15cc6a587eb134e)))))) (q (q (q (q (w 0x20742e387350b92 0x136e4af868b0b9a 0x1e341208acd1615 0x188c3238b191c2a) (w 0x25844af84db0c1e 0x1cd42e48573134e 0x1f3c2e6881d0b8e 0x278226dc48f0d16)) (q (w 0x151c0e98081065a 0x1b4c3b1820b041e 0x28ac3bb877107ee 0x139629183790b1e) (w 0x21443b8c9851805 0x7243f5884909ca 0x1cd42e485730836 0xe842e6881d0b8e))) (q (q (w 0x8944b0868b0b7e 0x13943b889628eeb 0x9343ba868d10da 0x106c0e487eb032a) (w 0x16fc1d085c70e6a 0x15cc0d2822512c2 0x1a2c2e6881d0b92 0x151c1df858e8837)) (q (w 0x1b4c47f8a1d041e 0x106c2fc87930f1e 0x7245668b0b034a 0x15cc29185cd103a) (w 0x1a2c2e387350b92 0x2d4c336441b844a 0xdc41bc8963130a 0x17e43c78a1d0b1e)))) (q (w 0x148c2f7841b0482 0x191c1938b190b7e 0x183c31486230c86 0x1fac4d38961030e) (w 0x1cd42e485730392 0x123c34587cf0b8e 0x41b89b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(39,792727552393306248),(44,1094496220117393614),(46,1071978770997797003),(73,74961887318280646809354337),(75,113261375783055),(76,71939794188743398680805580),(81,71334740848004539675189385),(82,96766553849992),(91,4665503921018522193370053112037570),(94,614087780911355058662230925409),(96,14966702233),(107,91277847448039477437915150),(119,118477903405421912725274630),(129,9187577560622870315190),(133,64986920965243517535568010),(143,139100771532939),(148,981886983817609243),(149,4746631082646319041555287478067247),(150,108203104088588605979025455),(155,122407096840672632358789126),(157,1825580289944514897476308764278790),(165,999919526887243932),(167,119859250954395),(168,131396874534958),(172,12483526714),(183,128653330301025),(184,157231907782670),(185,1278104),(186,1278096),(188,614090803521227667738425557089),(189,10201071633),(195,1826945),(197,1540279456911474758),(204,1819509228529057826),(208,11437526317883373985814),(213,10847144907794660253702),(214,282281160255058913433468862503),(219,71939609680754869359984774),(223,1076474122610204806),(226,16106774592),(228,1056846),(234,13355924648406880313355),(235,1342130966160039946),(236,1342130966965346314),(259,14631010394),(266,100067437764751),(277,584374197506482051784547475596),(281,277328793864097632645758074896),(296,11289920813158069854226),(297,11289920815357093109778),(308,2329668603827925542803029412029136331589442111276283396130),(310,1062978719843737770),(313,19109680895795185690677187267669344262),(323,1058470171944280203),(326,828762948696719399),(331,1004405532381536271),(334,3440768),(336,12765664862997775466522),(341,1558296054712582170),(342,109412029908202684592807978),(343,297135834935421606908727148568),(351,91276150149420264703877134),(352,7505387856700126030729720984199195),(367,40212311247808213603104822008350203946),(371,4612095886679368613917),(372,1558296054712647706),(373,9298239962829606625341),(374,307039355139028688265290203164),(381,37783396497502685851615297),(384,69823805015486530030190735),(386,71032730835103358228185226),(389,262473514573395310948597170186),(391,1396214294466838550),(396,14794739153262386675778),(398,195),(410,8228216246805170692244),(412,15052930516600733884422),(413,12027736546106405347334),(414,601694174053453080856019599407),(419,1071959527396614279),(421,8929224050653896237191),(422,2596457949340253374254621141884954),(423,1040455773166362759),(424,963883583378350214),(425,1035941177416278150),(426,589328980125787104889838043330),(430,842258351462817856),(433,67103463585864089290883211),(434,1049465170840576134),(448,12175328513094859710474),(449,12175328519691929477130),(458,777502516148493539412450148399),(460,1558296054712647754),(461,70730351788228314701971594),(462,1053962173263995018),(463,1053962173398212746),(480,1504245711217672206),(481,873796744135131270),(484,8966135548799832473746),(486,113813011087502),(487,16175186109),(501,8191286724913870004366),(502,247617025176151133020431597584),(512,34458149440711615975153682),(513,12470512453668838203410),(523,1089990970954121427),(524,981902380739747986),(525,134704738082924),(526,1089990970819895442),(527,102814874558598),(539,9298280542513844240568),(540,1540279456911376406),(541,576511335945879578),(542,12684763272),(544,73752592536779443454320793),(549,1540278906820018198),(550,1540279456911474710),(551,1558295504352788506),(552,563016481593032760),(558,69521425950599287017750662),(563,73450471757835527735664806),(577,138554572284001),(580,11585037213481465954351),(581,576491542320398358),(583,119310501552236),(588,136354006221005),(590,8191322754810601742471),(595,576527280542253112),(596,3539072),(597,3408000),(598,3473536),(602,131951059796047),(604,13356212883732445225039),(617,12765628837499559862301),(621,119309494919276),(622,122408351372412926619615298),(624,2028478672963555933725056765018140),(633,13825704014),(634,576493191252230170),(635,14966702177),(636,8191322754810400415879),(637,1135028616293875868),(638,222109201014823),(639,563013731606028348),(640,28723388481),(641,465523393786755840861655188370248951742470),(642,57491443542417847953778846112267059206),(643,594283460808816671519097077902),(644,12322888959833657655343),(645,1540294300318351379),(646,38688983926947801589170246),(654,12214345782),(655,7158165463548002771082),(658,1396214296614469687),(659,194621209362531),(660,194621209395299),(662,15705358563),(663,16242229475),(664,16242262243),(670,1558304301049856011),(671,16107372656),(692,1245281),(695,7627077366491404415415201427030088),(696,36271648864101102147403810),(697,15436095590),(705,9150666055327894225062),(707,8458081755156015649691427482067026),(708,10470228065),(715,8781708649255543324826),(719,4722884455657577693222),(727,517250467903347459517702984790224400875586),(728,37480832969660159670681634),(737,9187564047073665368240),(755,1121498022309003318),(763,8855473044873370263623),(782,13724918087124272185396),(783,7627107077052457967525339045756980),(784,13724936103172250435636),(787,1139544311153205436),(789,126039482375448200147861563),(791,886437914690406927486400716838),(806,1245328),(812,1071983716048068679),(818,8892402627794479472806),(823,1080977172146282593),(824,9335151509361906958493),(825,1094498968963571890),(826,576524531696156754),(831,7505115550093248009750285254524978),(836,131951596798017),(837,1966209),(839,14351864145614343323654),(840,842259452384034912),(841,14499438098204019736582),(842,1139539913308070065),(843,1747451634491129890),(844,282280554242613596177530372114),(845,14942159955973048975366),(846,15089733908562725388294),(847,1842027226665910306),(848,3449143),(849,1400676665629884454),(850,3514655),(851,3547451),(852,2596457948433337581060219975884860),(853,166029410197518),(854,15906332826),(855,1121530462063755417),(856,3547423),(858,4036862325767564787853464871448049601174781966),(859,1787984031137464354),(860,1805998429646946338),(861,14499591248083033849922),(862,3187043),(863,8228094636420488282251),(864,3186983),(866,103914385932384),(868,70729761082527710091894810),(869,73450582456316567458594962),(871,544999334170386520),(872,2482304),(873,3547439),(874,576529479565672540),(875,8929066404873044705419),(877,14965801007),(878,1382660064674119714),(879,14315123807345938333762),(881,3383607),(882,136349911810113),(883,576511335945879611),(886,3547447),(887,1085481321395208337),(888,905307647472943244),(889,131951865233473),(890,13208332681419566997542),(891,559614792221011650780376948839),(892,9335174031210951860408),(893,14020088512500852293692),(895,8966189605742276354218),(896,124804368777350),(898,3547457),(899,563016481593065532),(900,282281160255261593010564563010),(901,3187015),(902,14647165200672710262850),(903,3252597),(904,828762947891437703),(905,15052993570294320398402),(906,3285347),(907,8965959893569615552647),(908,108208048306936699987705926),(909,74962330121229603585056975),(910,38689869442725882091987023),(911,3318091),(913,3481935),(914,3514703),(916,2028466291749516060052333485178886),(918,576493741612089370),(919,1094503917571219657),(921,3449175),(922,15704531050),(923,3514711),(924,28455182449),(926,1085463728000999563),(927,13356005721448725102666),(928,3416411),(931,3514715),(937,1035908187906162790),(938,8191340772507713495179),(939,8781650092015765282961),(940,1080944184179867760),(943,3023207),(944,1040432681274695830),(945,3449191),(946,11585073225236054728730),(948,1139543212648317098),(950,3383659),(951,267427390608980068933149515790),(953,1022435325195247754),(956,114852565094406983399596124),(957,113812742193227),(958,1116972981198831736),(960,8855473083357954695207),(961,3481969),(962,73448995856160252102754368),(963,11585361481452877209647),(964,7969822188495894134931),(965,3416435),(971,1053922586415644778),(973,1040450275608486038),(975,657604719695413264),(977,3449209),(978,999912930287149198),(979,11806479192865622130736),(980,576509136654090295),(982,1695873),(983,511805950012342414503419243233543486767170),(984,1040453573605965959),(985,563012083009732650),(986,1785946),(987,4722848401019082522671),(988,21270183481367067735327128900281384994),(989,4722884455657577725994),(990,122408203798455938494070850),(991,129207314800838),(992,981886983817895994),(993,10470162497),(997,576487143736950822),(998,131955220938849),(999,1949825),(1004,259997633756860199762070355992),(1006,12483493946),(1008,13825671246),(1009,136353804386393),(1013,1597569),(1014,1040432130981970062),(1015,130857655943267),(1016,4722830383871055749134),(1020,156),(1025,134156257812609),(1030,109412398870107956041179215),(1037,576493741612023834),(1038,1425454),(1039,9150639005139001606187),(1042,819735405792378934),(1044,1117010367546597430),(1047,144),(1048,4722884429816101527578),(1053,963872582959571002),(1076,138555110064257),(1084,126455515504777),(1085,4722911480553876947000),(1086,4827693862928374670001550256169098),(1087,4722929496602325114972),(1091,576527279736946744),(1099,11812307080),(1106,8781474434036232544391),(1123,9150620988537844391975),(1124,76171514163677235107340367),(1126,126457193283751),(1129,940906974040069923420387377230),(1133,1094502817254269082),(1134,1040455773166624934),(1135,1004405532986228875),(1136,136355549659256),(1137,1094498968963309715),(1138,196819561537571),(1139,8892330563055696093323),(1140,111829881547431942942285874),(1141,1117019159009239136),(1143,9335174029561080512725),(1144,102261024579611),(1145,132506990739601),(1146,977399330331181209),(1147,13872496542763753201752),(1148,1071953479747092526),(1149,1697887849535553558),(1150,247613398103517356856889901090),(1151,3481959),(1152,16376553667),(1153,8929260061856649109678),(1154,1932092624492609558),(1155,109413756493959),(1156,130857723322563),(1157,1058442681200550027),(1158,127008023109834),(1159,70125741106263291079778394),(1160,71334740879529738610688140),(1161,1071978770997665931),(1162,1058467972115964046),(1163,1058448728514674830),(1164,11142297321521979711530),(1165,1080992561818869856),(1166,828762948495417479),(1167,896306371543924372040243961903),(1168,8781650092015765217415),(1169,1094478076094898346),(1170,4722830397065665044522),(1171,1040455772629557383),(1172,11142342370713533800486),(1173,1071959527396786318),(1174,1612398074918617126),(1175,11142315338119512449038),(1176,8855491110951476633678),(1177,8965991420966902775942),(1178,1117024663345430617),(1179,11437526296992653131814),(1180,1085494517279613073),(1181,13577348635934796931113),(1182,1062978716488294539),(1183,69520835506125051101831210),(1184,9664200729),(1185,8892402596457726746766),(1186,1044962122311065775),(1187,68308736531263476317208622),(1188,1121523864993988761),(1189,1139547611231568050),(1190,851266649557827642),(1191,1139513522008596634),(1192,8080624277618901082254),(1193,93693927983656080322551830),(1194,986394981559394438),(1195,3383643),(1196,71032730812568866141888668),(1197,3416379),(1198,851266649558089786),(1199,12483305530),(1200,2064513),(1201,14630789210),(1202,707150362641645626),(1203,73449401725068867697614982),(1204,3121499),(1205,80273610948672),(1206,80273610948704),(1207,837749804301860922),(1208,76473081472792229632860314),(1209,8781690611216795689130),(1210,3481903),(1211,1396217593001721878),(1212,122060556427459),(1213,129207515267168),(1214,16913399937),(1215,132507124981962),(1216,1071953480082636939),(1217,1040432131183337622),(1218,1139532216458084546),(1219,3416445),(1220,136351656443961),(1221,34458075482580940895879186),(1222,1121496924475826326),(1223,1139547611231617208),(1224,103366643826827),(1225,1094498968694833299),(1226,8781708627814328426662),(1227,8707705472689995227281),(1228,8117274542246028517515),(1229,14899863727),(1230,1139547611231699122),(1231,1094504467595583658),(1232,16913465473),(1233,1139547611231748312),(1234,16644964481),(1235,2031745),(1236,2941271),(1237,1035945575462789254),(1238,69823804979453883109982342),(1239,1044962120432017583),(1240,576949579732942313738684973250),(1241,1094503917571096746),(1242,1094498968694874259),(1243,130857387450534),(1244,13208413754460270542886),(1245,7600900817820719300686),(1246,599232499111764944048062873734),(1247,255045873673483133110011969546),(1248,1053905541636317280),(1249,1523770),(1250,999917329071677587),(1251,842274297670213779),(1252,73148535446330700582928529),(1253,138553096110173),(1254,8781690607368437637255),(1255,111829918476942290041921591),(1256,9150512902143969075257),(1257,9530605704),(1258,3449203),(1259,972895730905047175),(1260,1071974922706862215),(1261,130856783569091),(1262,1085496715363197073),(1263,569517707998579934009062768787),(1265,96718788444595699669467183),(1266,2170465435547780508135207559380998),(1267,1071985915339841611),(1268,932341341542989959),(1269,11142315338119445266446),(1270,1630414672786972770),(1271,1116992773347082297),(1272,8781686127410928017613),(1273,13208332681418425950255),(1274,8744747586220979339412),(1275,1058467972115472523),(1276,1071985919098314891),(1277,1346631267655155746),(1278,1071985919098216587),(1279,16107815056),(1280,1878064824006098994),(1281,1278049),(1282,132502896590990),(1283,8671005664617938149581),(1284,139102985822269),(1285,6457018031068129837153),(1286,11437499272096421175334),(1287,120409073991837),(1288,11142090152090762821673),(1289,132506923581642),(1290,999917324843294791),(1291,136355885498585),(1292,1071983720074961031),(1293,1080977172749623354),(1294,3481963),(1295,130854568714382),(1296,7969961800084342595720),(1297,3416427),(1298,9187564043226314096814),(1299,1116993324043141270),(1300,8781690634855624401031),(1302,4827785472607049532909283769016465),(1303,103366643605651),(1304,8781690634856295686279),(1305,8523382168583599734931),(1306,9187437916593593720982),(1307,14020088508102268911676),(1308,76473745663672971553325268),(1309,131946697457681),(1310,1094495120404332698),(1311,995414828352340162),(1312,999912930287083655),(1313,1040432681274704047),(1314,797233348895957056),(1315,9150670558927857172680),(1316,16175055055),(1317,73148203427459771806474379),(1318,1450159),(1319,13577348635934797389872),(1320,8965991420965225054342),(1321,9298280542513307254996),(1322,113643749955257344492838937),(1323,1040453573606457486),(1324,1053968764360220736),(1325,31435871654542306642878486),(1326,9187577558973267247304),(1327,1914089222441615402),(1328,122060287959235),(1329,1085489569880162502),(1330,1914056233065988110),(1331,8486326530506415587462),(1332,16040878255),(1333,247607957310063223078670909446),(1334,111829881506892948957519927),(1335,79723988656143),(1336,8539496120686536751460355525763110),(1337,1094477526070509718),(1338,1094477526070542490),(1339,139104060383445),(1340,67404772608979124358602918),(1341,8966135555399117086874),(1342,245136005982115758195947462666),(1343,569519521608692809984114229442),(1344,9150666055327894225091),(1345,1094498968359362743),(1346,136905372786864),(1347,569519521387291332208130965651),(1348,4722848418613416312911),(1349,33853944816845430664527938),(1350,2028466290842674116885172300431366),(1351,121510666248348),(1352,70730351792736862400528588),(1353,16980541660),(1354,4828285576670432177931104467669742351640838158),(1355,1121528813870375057),(1356,16175186152),(1357,8523269556600267137170),(1358,8892393589807288295564),(1359,1040449725517127830),(1360,12765709902292852490266),(1361,8191340768109532520602),(1362,262466865186225991416331452422),(1363,1099011914909311159),(1364,113253993013263),(1365,1071970524055822351),(1366,61057026490673648194666635),(1367,111225898279994892218802223),(1368,139104396099773),(1369,1982578),(1370,70370489188366),(1371,132506990534832),(1372,15772401871),(1373,73148203427459772142018699),(1374,3121280),(1375,576529479028670524),(1376,999917878962176135),(1377,1071978770998050951),(1378,1121530462130856089),(1379,1950088878576943126),(1380,569519521424225367597751271618),(1381,4722776353871411855374),(1382,1035929081647349934),(1383,4237577169922119083631047376055497164277121058),(1384,13208413754460270772294),(1385,20771641885506027784754795814830170146),(1386,15772475614),(1387,1396163716999209010),(1388,14020088509750865256508),(1389,623997044361407791259945992392),(1390,74962256325246109491986630),(1391,76171514204273961841959128),(1392,1139547611231781084),(1393,1135039063197065312),(1394,12765628834750780792858),(1395,1121496923670519958),(1396,9187564047073665368209),(1397,152),(1398,1558296054712582203),(1399,614085362801592058547415859383),(1400,623987674079127292905855787069),(1401,9298276039463033012434),(1403,16175161566),(1404,132507124990123),(1405,8781523974182225010827),(1406,1121530461929537689),(1407,9335169526511544615112),(1408,1139544312226996437),(1409,1826990),(1410,544759209075239204665674637457),(1411,4722848400468722704410),(1412,1040450275608510671),(1414,8191340768109532520587),(1415,116560246309013),(1416,103371200875429273300107286),(1417,9003105606939157643476),(1418,8191345281055142944907),(1419,299613227610234533880162320418),(1421,133603213631642),(1422,12550815898),(1423,14161502355),(1424,1062978719844131005),(1425,1071959527396614283),(1426,7158178974346951868550),(1427,62569069289981063516536975),(1428,133605831123122),(1429,16175128798),(1430,71939720343215909902057670),(1431,15503966415),(1432,9187573055923462799573),(1433,16617114724944771795730637837180223498),(1434,842273747041968275),(1435,12765709907790410670109),(1436,1878051077896093722),(1437,9298276039462093471922),(1438,9150666051479267631279),(1439,614087780911355058662230728768),(1440,1058449279075877039),(1441,16712081639),(1442,93696215596106098189680687),(1443,999920078252826651),(1444,1135024762164027481),(1445,1099011914909302966),(1446,73450729886136376067539078),(1447,579423041886100380633890668748),(1448,569514986882342018429739950214),(1450,11585118260682304167978),(1451,1094505567107211466),(1452,130857656139978),(1453,8855364977177434046561),(1454,71938244396500788295458962),(1455,1089992620221554834),(1457,113262180835386),(1459,2535581007851665260734022372622370),(1460,1117010367815032890),(1461,9335174018564219273410),(1462,76473745632143924931395778),(1463,129207784661199),(1464,133603750527158),(1465,96767560523912),(1466,999917328870269063),(1467,9335169527061367455956),(1468,139103993299101),(1469,8191340775807120760979),(1470,1139532215182966941),(1471,1121523314298642585),(1472,1139543212849725660),(1473,12618090910408166268998),(1474,58639802162356030840946826),(1475,1035927976296177703),(1476,114852675792886373922201692),(1477,1966192),(1478,73148203422957272563351750),(1479,8892402627248079315142),(1480,9187550532427432255689),(1481,1085498367919333575),(1482,11142761224169368928294),(1483,103366643761299),(1484,927825092632232001),(1485,7627107077052457967525339046019156),(1486,1139544311555875029),(1487,8191327264457341984921),(1488,626470506440742849764356899020),(1489,3383424),(1490,1085496717980950733),(1491,923349533773119624),(1492,8892330556458223648903),(1493,1630361895557636173),(1494,102814740168801),(1495,16107044961),(1496,15973703895),(1497,1071983720075436198),(1498,9335146978823103701131),(1499,7933050325029493072014),(1500,8929066404872709161106),(1501,12483043386),(1502,8781690634857772146863),(1503,4722884447410435317786),(1504,73148203431966121018425546),(1505,846779546028187787),(1506,58639839069354977142194310),(1507,63475173277808086433841299),(1508,6752197464743073595478),(1509,132502963200105),(1510,16617195862012337906097615701350211602),(1511,16643981377),(1512,990895283591422106),(1513,76471716134475708767543433),(1514,73148535482366097423524041),(1515,9335169527061703000269),(1516,1094477526137757862),(1517,1679897640080572450),(1518,999917878961627271),(1519,995415927595483293),(1520,1558296054712647739),(1521,1884262),(1522,999917878962176023),(1524,6789108968389319221384),(1525,129207784562890),(1526,136905572950073),(1527,8818512056613516525702),(1528,4908912643605202254936924618899590),(1529,11585037196439035723823),(1530,1121515618656944322),(1531,1121523315976560841),(1532,9335052420824926757018),(1533,1121515617918664857),(1534,9298280542513307295960),(1535,576949881964397217394233630870),(1536,8966117539901095518355),(1538,203417369329699),(1539,14462706747891402465286),(1540,15435874401),(1541,1089974476467519658),(1542,1090000867967975594),(1543,1414228693244788762),(1545,80273610948705),(1546,1612416766616059942),(1547,16175055023),(1548,626456299680560257235109888134),(1549,15704342625),(1550,1094503914685292727),(1551,8892330556458291216526),(1552,1917034),(1553,14630527066),(1554,1094478076094898330),(1555,792719855811936392),(1557,9335169527061703123170),(1559,8966153550553824026798),(1560,1245280),(1561,1058467972115964102),(1562,2031736),(1564,73148203431966121018384589),(1565,132506050183232),(1566,1071985919098593450),(1567,16106922063),(1568,1035945575864393792),(1569,8191345281051384692870),(1570,8929206035155875651785),(1571,132507124981935),(1572,8781690632659353026761),(1573,999917328065019987),(1575,123616834470152191827386402),(1576,13208413748962376736809),(1577,297140974714950986839901093940),(1578,1071978770998018063),(1579,121510599155912),(1580,16107815009),(1581,16980222109),(1583,1121529913046376658),(1584,1121529913046393045),(1585,9187564032779678744770),(1586,138554572914812),(1588,133605830647955),(1589,15973703887),(1590,16175030479),(1591,1089990971155439762),(1592,1040449725315375251),(1593,74962256325246109492125894),(1595,15503941839),(1597,12618090910408166268950),(1598,9187568539678377894089),(1601,1139547611231772829),(1602,9335174027911947329752),(1605,139104597016753),(1608,931005869658613443843792371808),(1609,116009685147786),(1613,4722830383870988599310),(1614,1116992773347090489),(1616,114852675792881974466011165),(1617,15089733922307694616582),(1619,14942272563556993163270),(1621,133605831155925),(1623,1094503917571219669),(1625,71939277553795349765021835),(1626,1071977121730609294),(1627,2064508),(1628,133606435250378),(1629,15973671119),(1630,130853629116558),(1631,999920078253801619),(1633,111225640025577860217970735),(1634,990895282651816076),(1635,16980345009),(1636,120956816408724),(1637,8523350638987960705218),(1638,108208048433055081740124230),(1639,999912930018713742),(1640,1049465171377447046),(1641,76472749431397802879500442),(1642,1035947225669755014),(1646,102266997989527),(1647,1121523865061097589),(1650,9335174031210683580598),(1651,1071985919098724522),(1652,1121514516997619865),(1653,13825351744),(1654,7583948864),(1655,1687630),(1657,9335174031211019157688),(1659,1540279456911474743),(1660,702630267789516861),(1661,923334691171475592),(1662,16107814976),(1663,71938244450550581296488618),(1665,8781523980780100255919),(1667,1139547061408858300),(1668,113257281486865),(1669,113259362263104),(1672,1135043461848514738),(1673,1085464278964977830),(1674,981843547941068864),(1675,79171347406912),(1676,136351858450599),(1677,8191340768108727459987),(1678,8523328107792261324935),(1679,71939609680763667063554182),(1680,8966189605742276296870),(1681,1035945567341568064),(1683,995415378779332754),(1684,16980517039),(1685,1139541563380875434),(1686,139103993348271),(1687,1071959527396688014),(1688,1080983763846643791),(1690,132506722099376),(1692,16912711804),(1694,224308023312483),(1695,601708380518645410685210747014),(1696,131955220553792),(1698,968374537145409671),(1699,71032730812578761746538634),(1700,1058473471284658342),(1701,16175194339),(1702,1139547611231781052),(1703,2028466291749516073564784185065478),(1705,132506923581615),(1706,1121530463741853880),(1707,8670969634721742692491),(1708,130307094601894),(1710,73146875099735434166681735),(1711,7969898747490334834833),(1712,1121528814205739184),(1713,136905372786877),(1714,1117025214578360496),(1715,1896078671618916402),(1717,8191345281055680061597),(1718,40213812376413816909377341111314006216),(1719,13355929156955920621615),(1720,616566079173800141666003640499),(1721,981896331680506002),(1722,134704335896755),(1723,1094503367748239538),(1724,1071953480082833547),(1725,1089973376754573478),(1726,15772401839),(1728,589330189051624733917454647434),(1729,15503966383),(1730,2711851),(1732,1085498367650685073),(1733,13208386729564038815782),(1734,129207314800782),(1735,1071987015254663334),(1736,109417084343102678267068458),(1737,224308023345251),(1740,132506990280879),(1741,101167351849095),(1742,75264635363083714307678375),(1743,75264635363083714307678358),(1745,126457662546022),(1747,14430101679),(1748,7158160955549590634634),(1749,1071977121730117771),(1750,103371201321300480420937750),(1752,13355924648408021327914),(1753,8781708647058667856007),(1754,139104396099760),(1755,4612208486017445404701),(1756,128103306305670),(1757,986403777450582091),(1759,968375087236792473),(1760,139104396075184),(1761,9298276039463032807607),(1762,139104395952285),(1763,13651113095330339184727),(1764,1139547061408899260),(1765,139104127246514),(1766,132506990280809),(1770,108203325485551235583762502),(1771,13872496542763753201720),(1772,8670843516337842946223),(1774,986403781008244890),(1775,1099011914909573335),(1777,8191345281055143190685),(1778,1085463728873414798),(1779,102815746990234),(1782,1094477526137757831),(1783,123314603015258981706301506),(1784,8154424767462272884882),(1786,932356187030143111),(1787,1071959527598186635),(1790,1058470170803429546),(1791,1139547061408465073),(1792,1071985919098495146),(1793,1040432681274720431),(1796,589325654546643882297691291803),(1797,11437499272096421175318),(1800,103366643802259),(1801,119857236893723),(1804,1139547611231748280),(1805,981897975645864011),(1808,1630414672786972714),(1809,1085494518957260905),(1810,1094495120403939478),(1811,2028471242602572963435951522136070),(1813,1396163716999208998),(1814,1139541563380875451),(1817,11437247068317056942099),(1819,968380582781444234),(1820,3506304),(1821,113256140496911),(1825,14942159963120948363279),(1826,1004423119869763607),(1827,109412398870107956040917039),(1828,138555110088899),(1829,1094478076094898315),(1831,1067480120246591663),(1832,15905988750),(1834,123617277192009961460531234),(1835,1630397080600928330),(1837,601707171445247327774319198361),(1839,1040432681274515591),(1840,837770698042949747),(1841,8781690634858376061063),(1842,15089981642828732096546),(1843,63145794043468081231188187460934246448),(1845,1040453573605990535),(1847,1914089222441812010),(1848,8670969634721743102099),(1849,71939609680763667063554191),(1850,2454419175439955638654474631176226),(1853,14351864159359312551942),(1854,1753174),(1857,562985691509047338),(1858,126456052375695),(1859,8966135553199758000274),(1861,8782872671039066075995890319286315),(1864,14351864157160289263626),(1866,921139219441970303187357696050),(1867,224307486441571),(1869,8117544790661948219532),(1870,1139547611231649980),(1872,891425031574052344718489354278),(1880,503638508511097502809358322312611524575266),(1885,282281160218219465731658104847),(1886,8892402621749917139120),(1887,601710798849972047855851192454),(1888,130857655943345),(1889,96767560523918),(1891,1071987015254663207),(1898,9298276025712023183453),(1899,102815746990219),(1900,932353984919879819),(1901,8781582520977380917383),(1903,1080992560543703119),(1904,108202661326189092844003375),(1907,1071952929991303310),(1908,1071959527396614286),(1910,8781442908838840901771),(1914,12618469225971206258775),(1916,139104395952315),(1922,134702188167317),(1923,104576695519583047935803407),(1924,569517707998579937309006938246),(1928,14362353750),(1934,981902378725490711),(1935,16617195854582279560451134473835200518),(1937,130857454854339),(1938,132501688426638),(1943,86321394729096),(1946,103366643654795),(1947,990895282651873425),(1949,932331444260397192),(1950,119857237680263),(1952,8080601748622762098766),(1953,102814874550420),(1954,119859250946183),(1955,8117490716677812420753),(1956,1139531662541144209),(1957,79723989368881),(1958,75264524574548275565707448),(1962,8080633257327412322444),(1968,932339141378711687),(1970,12550643851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c37b8435169d 0x106c40185bf17ea 0x25840c3848f09b6 0x352c3f589a70f5a) (w 0x171c39a85c90ae6 0xb7a0c3c68b0f9e 0x4ac1bc8f111472 0x13a44af896303a2)) (q (w 0xc9c16d84cb09e2 0xda433486671006 0x1fac4d385ef0c86 0x17242b98d4b0392) (w 0x173440e85c70e6a 0x61c2d28a770d16 0x20ba095c9610f9e 0x4ae345812b047a))) (q (q (w 0x61e2ba85c91e45 0x7263ef80df1045 0xf0216fcc9d13dd 0x92c13e441b8652) (w 0x136e5308866891f 0x242220bcd6d082d 0x1e7a272c8750b8e 0x17ba2b9c00d001e)) (q (w 0x5f442945bf990a 0x8f42df417d8ad2 0x4ac4b08b7d0af6 0x20bc3f589a70d16) (w 0x25843fc8dc50ff2 0xfe4174412b8d16 0x1a2e1fc844a8b7f 0x21ba346c3931bb9)))) (q (q (q (w 0x8e468146f79826 0x275414e47358b9a 0x2a43e647718bf2 0x1e3619785408eeb) (w 0x21323c7c3210131 0x37422647ad93a2 0x1cdc71c40dd8902 0x220437388388903)) (q (w 0xe046c281d68dcf 0x2f842278049074a 0x1e4435387470592 0x75e09a85fd0f26) (w 0x1bfa1c0c1df1dcd 0x120422546ff8cee 0x1e4e39b844a8f23 0x197a3e7c6ed0951))) (q (q (w 0x4ac71c47eb957a 0x1fda433c7371007 0xf0243ac2f102ee 0x112639281710892) (w 0x12aa476c6771ae1 0x14f478f49099402 0x1d0426b84d5089e 0x12ac54483330656)) (q (w 0x30f2195c3790a1a 0x19d24afc67703be 0x16524b0c5390a66 0xcaa4b1c193032e) (w 0xfe428689610612 0xde42558a2312c6 0xcae04181708613 0x113c0b883bf0895))))) (q (q (q (q (w 0x25861c88ddc877f 0x258e04480350159 0x57a4d3ca5f0959 0x1bc419349d181a2) (w 0x126e060849a8de3 0x1cd2159c2b30ca5 0x287425649e19ac6 0x169c33e87ea93df)) (q (w 0x7fc0fd8b408fd7 0x87c742821c9403 0x150c47f84ac9457 0x2af65fd898e94bf) (w 0xf441e983851995 0x6943e7827695eb 0x2c2e2888c388f9f 0x33fa58cc1b313d1))) (q (q (w 0x9c47504b41842e 0x155c10a83d2969f 0x269e1bc89a696a7 0xb4c3068c691be1) (w 0x2d961bc844e96c3 0x33dc7058637139d 0x1ccc3a486ed01d6 0x18de1fc874313aa)) (q (w 0x11d623a84790e25 0x38e23a1c3dd1bdd 0x2afa3a4c331120a 0x184436a490585c2) (w 0x2f9e394818a957f 0x33fa601c52b0609 0xfe4645889917de 0x17e42fe860f07e2)))) (q (q (q (w 0x232c14e852313aa 0x16c6fe88a70256 0x904468852f0292 0x2e5c16889230eb2) (w 0x21dc5e281b1118a 0x2e5e17981db035e 0x2fbe400817710b5 0x21dc5e24c1185e2)) (q (w 0x2262614cc11035e 0x2efc21d83291896 0x10dc4344c2d8b3e 0x200446584d9185a) (w 0x5240a088a712b2 0x66c064827f0eb2 0x30a409288d5118a 0x6c429788d1035e))) (q (q (w 0x13665cb8c111246 0x200609e81410eb1 0x216a434cc111c21 0x136433b8ee90f86) (w 0x21a43ac805303b6 0xb440d78c291002 0xa3c26ccc1103b6 0x86c04287d48f87)) (q (w 0x4ac18382250302 0xa4c5d1870310b6 0x1364095886985b6 0xa824acc7c303ce) (w 0x38e41bc88990e8e 0x4940a488a717e2 0x174c5e2888b1196 0x234443b85d90bae)))))) (q (q (q (q (q (w 0x1afc005800514e6 0x216a4acc95909b2 0x2145cbc7d50302 0x79c4ac8223178b) (w 0x19fa4acc12b09b2 0x30466ff829d13aa 0x1f5604481810fa9 0x256412a87591256)) (q (w 0x86a614c4d910b6 0x76c1798c110faa 0x174c14e89d50cfe 0x13645398c290bae) (w 0x256412a87590482 0x1fb23eac85b0256 0x14fa4acc5d71432 0x1f0c3ea853f8562))) (q (q (w 0x1d6226cc4d90522 0x4ac15b80f510d2 0x76c1688b350a7e 0xa0e26c82830502) (w 0x20045f7453f8512 0x14fe16c853f035e 0x275433f82f517dd 0x175c09585d3053a)) (q (w 0x19fe29f82570482 0x19fc1118bc510f9 0x136443b853f050a 0x88c029887c8a7f) (w 0x2f0c5f7467f850a 0x86c0958c108f87 0x174c3e183c3004e 0x904142867f0bae)))) (q (q (q (w 0x14fc168892305aa 0x2a0a10dc4d910ee 0x2f640d88c930a5a 0x86a29fc1e703d2) (w 0x11cc38c421b83b6 0x148c14e87490ec6 0x324c306467f8662 0x19fc468825717b2)) (q (w 0x175c534888b118a 0xa0c26c80d90bb2 0x2cd43ac47198436 0xa0c26c8ded0a7e) (w 0x6c45148d1e8a7f 0x364445867f118a 0x110c10d828309b2 0x136407a86888cff))) (q (q (w 0xfe463588a68d13 0x231430785230cea 0xf0c14481b11b3a 0x136443b867f0d12) (w 0x2344298821b0506 0x86e46587190a7e 0x14fe07d80fd0eb1 0x136429f821b1131)) (q (w 0x2cd445287588437 0x14fe26c85d303d2 0x14fc095821b10b5 0x14fe09584aa8437) (w 0x79c1668de717dd 0x1f0c14182890436 0x50437942838436 0xa1410d81e705b2))))) (q (q (q (q (w 0x86e42d828309b2 0x10e2141c9ef0b29 0x217a166cb831e3a 0x15a442944d98dca) (w 0x19fe56384a88b2b 0x82a344c24b09e9 0x19f471c46e5845a 0x112c21084028de7)) (q (w 0x10ac30e44218872 0x1eac17089050cbe 0x169c710461d9746 0x51c58f839a8e33) (w 0x3d45e441478016 0x4741b58a3e8737 0x4f40ae41198232 0x1d6604183c086d7))) (q (q (w 0x13ee26284fb0991 0x344a3e1c085105d 0x1bdc00847d58472 0x1dc2434c2551003) (w 0x7bc11047718a46 0x22664e088ae90fb 0x21a643480f515d5 0x213a345c3310d15)) (q (w 0x229e42e88a59622 0x2aba468c2f10ff1 0x4ac42988b315c6 0x10724f7c3e11383) (w 0x30406a44318862 0x10c43274a2982ca 0x5044cc4a3f98de 0x214a557c7f9105e)))) (q (q (q (w 0x3b5c3fc4b1199f2 0x5240a089ca963f 0x2f260f08868978b 0x2f2416a81410ff1) (w 0x2c7c4344bc990d2 0x165a165cbc90596 0x165e33b81ed13f2 0x9b2031c0630155)) (q (w 0x32ec02c486983d2 0x17aa58fc6771762 0xdc41734bb19c9e 0x19dc2ce859b039a) (w 0x2f260e68c0e85cf 0x175c68f8a191979 0x61c43b4c0f8362 0x175437c890290ef))) (q (q (w 0x6ec46689208df3 0xb2e165828e919b 0x30945b084b300b1 0x2a0c17985c10cda) (w 0x2e62259c2571652 0x2b342598d110562 0x21344418c171656 0x95c33c8d4b0b96)) (q (w 0x104c07d84708967 0xbc53949218692 0xa438b4b618062 0x2cd40f88a2e8e2f) (w 0x1c0418a8a82966b 0x28be5178b998022 0x31a4534854f1699 0x1c59a82911636))))))) (q (q (q (q (q (q (w 0x21d44914b3584ae 0x14b455c8599109a 0x95c14886790a9e 0x12f42d085068a9f) (w 0x370c323846f1d0e 0x2cd416782f303fe 0x1c5c5b08a831636 0xa441458609036a)) (q (w 0x254474342cf84ae 0x1c5c5b082571506 0x19b42788f3c8a0f 0x191c15b8d1109f2) (w 0x176c28389d7081e 0xb3c4918c1d03ea 0x19e459a8b61036a 0x182454182911636))) (q (q (w 0x1fda167c2570516 0x2204426888f1b6e 0x5040a485d505e6 0xb3c0088b4d1c96) (w 0x2c6c33c8b350966 0x183c54183f1062a 0xb3e12b854f0c12 0xbcc4408db7111d)) (q (w 0x248c4dd8f410fee 0x8640d785d902a2 0xfc430782cf040a 0x2c6c2a78a830c12) (w 0x86633c82570522 0x3cf2167c2f109e5 0x2a0c5b0871712a2 0x14c5db44b38a5a)))) (q (q (q (w 0x12cc008810100b6 0x2a0c6e183150562 0x17442ea852d159a 0x2c7459a82cf0bb2) (w 0x864179825705e2 0x51474341018cf2 0x95c2ea84b30a5a 0x30743f080fd166a)) (q (w 0x30947258a2f01ea 0x40633c82190202 0x216442b877110b9 0x13a458542198256) (w 0x12ce23d88f6859f 0x13ce2eb81b31765 0x2ea2165c2cb0511 0x380c06044f98116))) (q (q (w 0x153e5fc87f88a0f 0x2dea2ccc51111cd 0x41c0be45db8a1e 0x1dc62ec8cb282fb) (w 0x27323f0c4e917ad 0x3457d47f78bae 0x2f634280bc90eb 0x1272342c5111575)) (q (w 0x171c4bf449d8642 0x21a6500886891cf 0x2b220c3c18713c1 0x276c1aa495194c2) (w 0x25fe53089b086ab 0x29fa354c67d0d51 0x4ac59f49b18646 0x273606689de9377))))) (q (q (q (q (w 0x2da43fc67d10fd 0x110c16640b794c2 0x9ce1868272859b 0x29c2186c5d516a5) (w 0x18cc05e46878d0e 0x1a0e341887a817b 0x2e8243dc31f1361 0x3144e649b18b8e)) (q (w 0x19ee33d8abe939b 0xd32340c6811209 0x3ec543434d8cfa 0x2416095893e8cfb) (w 0x1ad219ec12b0679 0xca422546b5826a 0x1adc36c8234927f 0x7f40ff8a9c846b))) (q (q (w 0x18e02980628db3 0x22bc45a889914bd 0x4dc1eb838293b7 0x69c3ad83c10e3e) (w 0x15042a285290412 0x230c40988890662 0xb0c02288731162 0x23fc4e1872d0f6e)) (q (w 0x12a425687250d4e 0x17c473e812b1c72 0x15c05587c6826f 0x1641db83e3073e) (w 0x2b044b241a79072 0x377c46d840f0c86 0x20fc19381a7093e 0x30843db82f9106e)))) (q (q (q (w 0x30bc40e813718c2 0x7f40fb82db0256 0x358c566824103fe 0x171c33b857b0abe) (w 0x4de1e78d4b0b96 0x6ec6cd80a902e9 0x240c16582f110f2 0x358c0fe81f7026e)) (q (w 0x2a60ff81f70bde 0x1be46a580591625 0x29dc2bd8ebd130a 0x263c70c8ae11202) (w 0x2a417989030c46 0x36640ff8d6303ee 0x182a054c1f703fe 0x165c6a3413799ba))) (q (q (w 0x27f4700821e834f 0x339c2da8af883fb 0xf3e2db809885f3 0x87c060803b112d) (w 0x7d4182800513fa 0x143c04c820103f6 0xc8c33b83250a26 0x15160b0817287c7)) (q (w 0xa942dbc0db0915 0x20b438fc7e7116e 0xac018892a8f8f 0x4241cc0f708da) (w 0x19dc0608839155e 0x15a43e34839939a 0xc7c58f83c91072 0x10fc63089a10482)))))) (q (q (q (q (q (w 0x27345ce84070c0e 0x20e665583231652 0x214c17081350e59 0x21ce45c88a1107e) (w 0xc465e48899342 0x3e423683530056 0x95c44485690182 0xc8c28986771072)) (q (w 0x2ca41208c611956 0x20e65ce850f080e 0x35e446dc2390b05 0x19dc4da81b10022) (w 0x3041a78c61063e 0xad408e492b9072 0x32ac49583c9018a 0x181c21f8c611652))) (q (q (w 0x59a495c569080e 0x25960a9814f009a 0x2ca4120892b10e5 0x2e742878c611342) (w 0x25b47b287fa90e7 0x3043a3834f166e 0x220c416871f1c72 0x144c45c88b11142)) (q (w 0xf8c63089a10482 0x95c12d88390a1e 0x1c7e5ce8b2910e6 0x3ba4495ca050f99) (w 0xb6c35f8cff042a 0x79c12b867709fe 0x6144a649df9266 0x233c269880512ce)))) (q (q (q (w 0x38e43a389df111e 0x134e28982b91342 0x85449b8ee91a2d 0x19dc35f8cff0336) (w 0x79e0f382570482 0xb6c3308f651395 0x12a43d586ed03ce 0x22ac454882b1746)) (q (w 0xd3c49984d31102 0x31844d0831f0a26 0xf8c20386070c1e 0x21cc12b88390a1e) (w 0x13dc38f8b9d1652 0x31cc23641e78e3e 0x2a4c1938603068a 0x11b218fcb1f0cee))) (q (q (w 0x8fa1f1c6070c86 0xe408d423f814e 0x3d947828b2309a7 0x3c8c2a9893308ca) (w 0x124c33b8b910182 0x3c1401c812289ef 0x30433b8f651646 0x181c27b864516b6)) (q (w 0x19dc5c8825b0a26 0x15a406081870926 0x2c8c58784d28073 0xc5423089331eca) (w 0x19dc5c884930072 0xe62b480c103ce 0xbcc33681fb1a05 0x2c3c68c833515e6))))) (q (q (q (q (w 0x19dc0068f6511be 0x48e06081e7163e 0xc447248ef915b9 0x19dc09189330636) (w 0xe601c8569163e 0x48c0c38b230969 0x144c44186770182 0x48e12d803912da)) (q (w 0x96c4b68f6502e5 0x193201cc0390246 0x1624178816700d6 0x96c0f380d5163e) (w 0xe41a780c11862 0x48e774881c8073 0x2644038839f076d 0x216c16d82eb0b4a))) (q (q (w 0x13441f08ad90cba 0x113c4ab87ab1192 0x34c458e812506f2 0x25a446940719dbe) (w 0x220444784d105d2 0x372c336407180e2 0x14ec038418785e6 0xc545c883270c1e)) (q (w 0xfc458e81250c12 0x15d424185130a1e 0x19dc306845f0aa6 0x300a038cb1f030e) (w 0xbae33b89f903c6 0xbc450e8e5705a1 0xd3422789cb0e8a 0x22cc48d88b106f2)))) (q (q (q (w 0x1c445088831172 0x61c318857505d6 0x183c2a98b1d024a 0x183430483f108be) (w 0x143c28986770072 0xeda01cc1e7163e 0x1345ae807183f6 0x35cc0a981b703ba)) (q (w 0x19bc10f404d9e8a 0x2143e642eb80ae 0x1a40db82eb00be 0x57c2c44069800a) (w 0x1be326806f05d7 0xd3c54d80690021 0x1824322828b009a 0x79c5c8832708c2))) (q (q (w 0x117c2ae85530aea 0xe430683150826 0x19dc289850f163e 0x30406a806e80d3) (w 0x1914145804d00d2 0x2e4419384610c12 0x104c22f855303ce 0x2c7c01c860d062a)) (q (w 0x1fea034c6770a1e 0xecc0ef81f11452 0x32e437f85bd05ce 0x20341ee870880df) (w 0x113c26a8745143a 0x1bc4588e1b069a 0x20fc45c88b3026a 0x22b443688a11106)))))))) (q (q (q (q (q (q (q (w 0xa2c1d0804d00d2 0x26742ba8645064e 0x143c28985f11722 0xe429d81e7163e) (w 0x104c23083f1062a 0x117c2a986090c1e 0x2b72026c6770c1a 0xc84034c5c51702)) (q (w 0x30415b406f8cee 0xcd64c1828b05cf 0x1d042bb89a50955 0x386c037844f064e) (w 0x228441f88b1026a 0x2d92037c6770aa6 0x3b7c698834d826a 0x133c2668e74869f))) (q (q (w 0x209c44686e70c7a 0x218c44088851016 0x1e8c2558741069e 0x15dc4d28a1b053a) (w 0xc9a1a7c55f06ae 0x154c037834f00d2 0xc541f8845f0cee 0x2e02034c5130a1e)) (q (w 0xcd4034406f8b82 0x2c84336406988c2 0x344403485bb066b 0x1834304860f009a) (w 0x13601c81e7163e 0x59a034c1ff0a89 0xd3e3fc8067163e 0x18e32680631991)))) (q (q (q (w 0x3543fc834f03ee 0xc540da801103ce 0x9742ae81b10182 0xe4026845f0826) (w 0xc7a12ec677163e 0x17142c182851502 0x1fe218fc6770b82 0xc7c336834f85ee)) (q (w 0xa3a18fcb1f0c46 0x15542ae864508ca 0x153432944658cee 0xf8c2a9445988b2) (w 0x1194142827f08b2 0x18c21f1c6070cee 0x1340f383e3063e 0x1fe218fc25d0c0e))) (q (q (w 0x116658f83e39992 0x11620b2c1650ff1 0xc7c1e48c69017e 0xe601c804d04ba) (w 0x80418289fd0149 0xdb404c81fb03ea 0x13633b857f0642 0x220c45789251059)) (q (w 0x143c289804c84bb 0x77c515404d8072 0x19dc0f78e00863f 0x119633b831e88b3) (w 0xbaa22cc03908b2 0x143c0038f4501aa 0xbae06081e7163e 0xbac04d803b0ee9))))) (q (q (q (q (w 0x7d412e80990642 0x78c0f781e503e6 0x25f401c8677039a 0x143c289881d0182) (w 0x345fa82b28077 0x30401d830519ce 0x19dc287804d08b2 0x15a412e403b8a26)) (q (w 0xc14060881d039a 0x18c45a58597034e 0x79c28785130076 0xc1201dc97d0072) (w 0x1512026c59703c6 0x2c7c0f881e502a6 0x26d402680c101aa 0x144c28781e70076))) (q (q (w 0x16744fc8068809b 0x30406a804d060a 0x2c7c28785130cee 0xee01d89b503ce) (w 0xec0ef81fd0609 0xee28785130cee 0x143c01d82f9079d 0x151201dc6770a26)) (q (w 0x119c541404d92ca 0xc44031801080d3 0x7967a28cc8834f 0x3542878b1f034e) (w 0x1fe423689b503ce 0x181c57986470562 0x69e147806903ce 0x19dc6bc815307c5)))) (q (q (q (w 0x1fe20fecb1f0a1e 0x144c019809716e6 0x4403187f88067 0xdb406a81fd0066) (w 0x2c7c3258a5d0562 0xa3c4da803903ce 0x35d422f8453062a 0xce1488069034e)) (q (w 0x7cc00f836f1221 0x8746c7839f0022 0x15f40608d790442 0x114c22f8033056e) (w 0x144c33b81a7062a 0xe40f38b1f0a1e 0xce14789b50076 0xadc2f58d8f0181))) (q (q (w 0x191c236403b8cee 0x170c18a83111202 0x79c33b80330076 0x59c3fc4033851e) (w 0x35458f81f903ee 0x13201dc2390182 0x7dc58f850f01aa 0x69e0298152812f)) (q (w 0xac411b87cd1111 0xcc01d80970182 0x144c148828f0482 0x1a44da850f03ce) (w 0x19c0a98cc88067 0xc6c03183c28077 0x13405481f70afe 0x1a42878039163e)))))) (q (q (q (q (q (w 0xa0432989b501aa 0x1184579845b0c1a 0xcc07e80f903ce 0x118430640338ff2) (w 0x8dc4954063850a 0x9044448677043e 0x9fc35781dd0f86 0x144c48086090022)) (q (w 0x3040d789b50a1e 0xd9423640678066 0x33a424989490c06 0x6bc03386310562) (w 0xe40f385130182 0x287a031c03300c6 0xec0b38cc9034e 0xec0f281ba8077))) (q (q (w 0xe458f850f0cee 0x18c06a87f90066 0x29201dc9b503ce 0x8c0f7806383e6) (w 0xbc400889230e2e 0x37dc0dd40679eca 0xc54033814d1e7a 0xec12b8a831636)) (q (w 0x143c33b89b50066 0x144c4ff40338072 0x19dc0318a2a8077 0x6f401180290372) (w 0x6e452680390066 0x32f2031c0390066 0x31a40d340678cee 0x25e02b839e80d3)))) (q (q (q (w 0x7e4052c1f702c5 0x18c033850f00d2 0x2f42054cb1f0ff2 0x1a4054821d03e2) (w 0x2c7c287867700ce 0x264a054c7f900c6 0x29a06ac0d5017e 0xf2422982b31b72)) (q (w 0x143c7a28c6900d2 0x2d2c31880a90182 0x20bc035803303ce 0x30406a8cc90ff2) (w 0x79c58f87f90152 0x2a47a181728153 0x2ad207ec1e701aa 0x20b43f380db052e))) (q (q (w 0xcc28985691106 0x3f409280a900c6 0x8e401d40638256 0x3040ed8a2b046e) (w 0xe433b80a900c6 0x2b8c4d340338066 0x25f445088831162 0x2c7c33b806e8077)) (q (w 0x121425340638066 0x3a740ff8ae08153 0x3f60b187f881b7 0x6ec06a8f4502c9) (w 0x79c33b821f0182 0x7ec10081f50072 0xcc58f834f0cda 0x2c7c07e41658a1e))))) (q (q (q (q (w 0xd3c336820100d2 0x1a62878b1f0066 0x87c0b280c1144d 0x7ec0fa867700d2) (w 0x2c7c06d834f0cda 0x35402640698066 0x26d41a7806901f2 0x143c01981e7163e)) (q (w 0x22dc4758c90809b 0x2bb2034c9a51166 0x20d41bc86cf0a2e 0x30d40c28c2110b6) (w 0x1d046778c091846 0xa743d180690956 0xe43078513134a 0xcc0268b4b0c46))) (q (q (w 0x26c2026c50f00c6 0x16ec04c406385f2 0x1a633b85130a1e 0x2c7c03485b90669) (w 0x36a026c033009a 0x1f6a034c033163e 0x20ca06ac7e90f9e 0xb7c06a85b70152)) (q (w 0x183c09587c70256 0x95c179881d0cd6 0x2a606081870482 0x95c33681fb1455) (w 0x2a40c382f303b6 0xe4019804d00d2 0x27fa019cb1f0cee 0x340c39a8039846e)))) (q (q (q (w 0xcc18b85130cee 0x302026c8d11606 0x2eb42b4882f068e 0x2cea034cb1d0cee) (w 0x1192054c453091a 0x2d7407e40d58a56 0x23d42a8846d01e6 0x7d41008d590bfe)) (q (w 0xd3c336866b0b8a 0x14b406083170cee 0x2c7c6638b1f0066 0xe611c803882cb) (w 0x33140b188750e01 0x20bc3fc87f700d6 0xe42968b1f0cee 0x61e28980330182))) (q (q (w 0x1344458880d1105 0x31943318b8b0f6a 0x2e8c29f87ab1446 0x203448741b98256) (w 0x31944988c1b1716 0x6e429f8ae31446 0x7fc10e854b0bd2 0xe40c382db03e2)) (q (w 0x144c33b852d02ca 0x30401985210a1e 0x59452680d482cb 0x35657580330182) (w 0x8740f981f101f9 0x19c12c81a70072 0x144c33b81b11306 0x3e40608b1f0a1e))))))) (q (q (q (q (q (q (w 0x2a41918f088073 0x9643058ce90c62 0xe407c85130826 0x19e02680d515d6) (w 0x33a415886011b3d 0x242a054c0f90182 0x311c3e64165846e 0x2bac06080390a5a)) (q (w 0x144c019804d01aa 0x36a410e41878cee 0x22240c3823702ca 0x77c18b824104b2) (w 0xe42968c470152 0x35457586770182 0x2a6026850f0066 0x19c3808165105d))) (q (q (w 0x14b406080a91a8a 0x13406a8aeb0072 0x44c21e40678066 0x24f40088095019e) (w 0xa2c6a281f7143e 0x18042ff814f0cda 0x19c5498b790b76 0x30407c80390a5a)) (q (w 0x19dc02680d515d6 0xc5c58f850f0a26 0x23d451040338066 0x1364b281608073) (w 0x62a033c033182d 0x2c9c11140a98662 0x13145af84c881ab 0x53e1c98b0c8227)))) (q (q (q (w 0x14bc2fe82411305 0x222a0c3c5f10a42 0x9c1e641b98bee 0x293c3af8ad0837b) (w 0x215c3a4884c83cb 0xeb427041e78256 0x88e068836a83fb 0x309a12ec60f10fd)) (q (w 0x35da13fc089006a 0xcc12c84131242 0xa162e88cba8503 0xa5e07c82b117fd) (w 0xace19880eb14b5 0xb7e25687230781 0x212a175c3311ba9 0x4a217cc7f502ee))) (q (q (w 0x1a9422441299c26 0x1cc04188f88623 0x74440d43178cee 0x1e403f87288637) (w 0x1d9450489ce866b 0x215a1a3c78b12b6 0xeda1b5c85b0d06 0x29543f243c380ae)) (q (w 0x4ac44888511152 0xf8e1998420879f 0x2ce2224c7230959 0xde429f88030622) (w 0x7e411f44538106 0x8fe1588e5e83f3 0x16222cc677143d 0xcc69f445b947a))))) (q (q (q (q (w 0x1ec64d445f800e 0x3947194461839e 0xe8c1d5858e88cb 0x72c0e1854288cf) (w 0x96406189828397 0x120e2958c688187 0x19e2242c4ef0c4d 0x74448c44b58066)) (q (w 0x3cc07b896a899b 0x13de39283c089a7 0xb7e0958d2305bd 0x1f522a2c5cf1a41) (w 0xf9427a885b039a 0x22404887c9109a 0x90409a86db103a 0x4ac5398291106a))) (q (q (w 0x152e0148851004e 0xf041ef8d4f0f21 0x1f244268c410892 0x4ac03980890122) (w 0x2144009880910aa 0x1b1c0ec43df909e 0x2ad40998ca7026a 0xf7c40e84499936)) (q (w 0x1cc2a5882301d6 0x2024424812b0b0a 0x215c42788510026 0xf7e014802b0a8a) (w 0x208c09a8a731069 0x2024424844902e2 0x112609584a90d62 0x844164819f1315)))) (q (q (q (w 0x146c5f342c7858e 0x310416f837307b6 0x214c417808b109a 0x20d409a82c7039e) (w 0x3ac071882314e6 0x1b4c35387370892 0x1cc40e84a91c72 0x215409585850be2)) (q (w 0x214401380131012 0xac2a28857109e 0xb1e1ef8d7d0052 0xf7e16380331af9) (w 0x1cc42881690891 0x207401380130b0a 0xac2a2885707be 0x2bfc6a043df8052))) (q (q (w 0x134421d444990a6 0x1274249844910c2 0x214409583df15d6 0x2dd41f8802708de) (w 0xac2a288530066 0x20ba163c2c70052 0x2dd2163c2c70116 0x2a21efc50f081e)) (q (w 0x12fc1f884498a36 0x215c42782df06e2 0x224060884d10a6 0xf7c575882f0116) (w 0xa40158545058e 0x1206095848100e6 0x3ac09085e710bd 0x2a4225847308f6)))))) (q (q (q (q (q (w 0x350411e88968a97 0xb7c1b884c902ae 0x152c1f8884d10a6 0x3104060848110ce) (w 0x2bac0458089109a 0x213c429882f0ff2 0x151442b82c707be 0x9c014801f0056)) (q (w 0x4fc4b5401f80e6 0x1cc16f415780a6 0x13241b88961109a 0x1122163c01f02ae) (w 0x4ac4268e390e6e 0x21c41743df90a6 0x10544b583df0893 0x110c00f82c707e2))) (q (q (w 0x357a163c7f90a76 0x79c11d80d91d7a 0x131c5ef851b1a82 0x110c42582df06e2) (w 0x1054068853b109a 0x2bac060808512d6 0x214c3fc8157105e 0x1cc16386770a22)) (q (w 0x66c33f41e7803e 0x208c68f824101d6 0x120c47189610c1a 0x14ac4fe896b082a) (w 0x110c0f388570b9e 0x2baa0f3c01f0256 0x389451e805709a6 0x1fe20f3c1e7109e)))) (q (q (q (w 0x7e00f81e702ae 0xc9a0abc2b10e21 0x27a20f3ccaf0e5e 0x1b6c40e81af10fa) (w 0xe62163c08b0cee 0xb7e1fc8b830a2e 0xf7e23d8ae710bd 0x12064b582c70cf1)) (q (w 0x362c2ef89ed0799 0x287401888ff0336 0x2174291812b095a 0x134e045885910b6) (w 0xac43ef847d10a5 0x188223ec4730ca6 0xdc434f873f0f3a 0x17f41338429079a))) (q (q (w 0x67c19484450cea 0x11f42af8d8b0a82 0x22c40488550c66 0x148c2e5885b02a2) (w 0x21742ea885710b2 0x1e2c2568a1d11fe 0x4ac1dc85d10956 0x217c23d885288fb)) (q (w 0x13b40b9447d88fa 0x36407a88a71526 0x183c308828f10c2 0x215c34188f70526) (w 0x1e842e5885b0baa 0x12ae095885d1746 0x217c2a2c15715d5 0x1cdc269847d0956))))) (q (q (q (q (w 0x17542e588571c72 0x25ac09584810ba2 0x178c2c9447d909e 0x66c52087cb06e2) (w 0x21640e885cb10b6 0x12b450e8151106a 0x120609583b90ba2 0x199c42f860f0965)) (q (w 0x13b450144ab95c2 0x218425583af073a 0xdc42c985a50b4e 0x2a8c3f944ab90b2) (w 0x2c1c4288125024e 0xbc1488241067a 0x215c25583cd1bea 0x7442e5885b0baa))) (q (q (w 0x1e840a8883510b2 0x17442568a1d1746 0x120409583b90202 0xee416381010116) (w 0x217c61d836a8903 0x5fc3ef83df0562 0xa3c14987b10b0a 0xb1c1e9802f0062)) (q (w 0x22c42788530902 0x2c1a0bfc47d12d6 0x32f453d881d024a 0x5fc42c852d073a) (w 0x40441a812b064a 0x90456187b10772 0xf4c01780310522 0x11f44298481058e)))) (q (q (q (w 0x5fe4b5808b109e 0x32f4428833d1039 0xc9c1c3838510b2 0xc4017829102fe) (w 0x120456183d30686 0x212c163847d10a6 0x20bc4b5808b109e 0x17442888db282ff)) (q (w 0xb1e0458d8c8523 0x283a08dc42d0235 0x22c445787bb039a 0x4ac0a2811306e2) (w 0x2acc1638531124e 0x1fe41dc85110202 0xb1e0bf882f030a 0xbc19eca41051d))) (q (q (w 0x14163402f879a 0x176459642c7800e 0x23046e388948687 0xdae29c85331146) (w 0xbe01780270679 0xee408082e71bd9 0x1cdc3a382de85cf 0x235c45488b70a02)) (q (w 0x5a422542df913a 0xcf645a83f90542 0xcf423d8b831565 0xb7c40187370e8e) (w 0x172c1e9832906e2 0x20bc2e5808b1586 0x14003817f058e 0x19ea19ec2c70f6a))))))))) (q (q (q (q (q (q (q (q (w 0x16cc44f83df89a2 0x291c2d283b1073a 0xcf444d88911126 0x2b0c194837105be) (w 0x5fc0608ba907a6 0x22c1638005000e 0x20bc2e58aeb05ce 0xd40fc80ac85bf)) (q (w 0x2bac41782df0116 0x2b468e8aea815b 0x176477440ad905e 0x2b6417808b015a) (w 0xf4a0fcc0c11199 0x48424b84950936 0x2e1441780350116 0x241c07a8009000a))) (q (q (w 0x53216fc0ad0562 0x10dc17982d51e5e 0x37b47b082df0b96 0x1c68e80350562) (w 0x20bc04582c7000a 0x1512056caeb015a 0xdb4090414d835e 0x2fec15880f5064e)) (q (w 0x5340fc42c78012 0x274a0fcc157036a 0xbc01180290766 0xac40a680c102ae) (w 0x2fec16386528047 0x1be421b86250046 0x6d40fc85cb1aaa 0x2b400482b102ae)))) (q (q (q (w 0x1cdc2264023829a 0xbe0038d5c8053 0x2bac011849313ad 0x53679787f88047) (w 0x55e417808b006a 0x2baa08dc4330235 0x32c58d415782ae 0x6d612b8a831d0e)) (q (w 0x7e6002808f16a1 0xe24032805d00bd 0x1972032c0871226 0x1c4c30c84a7084e) (w 0x1eac38183071caa 0x1dfc2f2856b1746 0x18e413442c79746 0xba134c2a70552))) (q (q (w 0x246475d402f81ea 0x149a16fc1d1125e 0x66435e8e431936 0x391c16f82290d2e) (w 0xe1c47342df83a2 0x4de09b865085cf 0x204a19ec5d71779 0xdb60c981971b62)) (q (w 0xec6627879d0c39 0xa6c1d4836111f9 0x1ce43c187a70bca 0x1fac21584a90e0a) (w 0xece2d3868105c2 0x10b60c981970b21 0x10de26a83f31511 0x250a23ec4ed1bc5))))) (q (q (q (q (w 0x38c1df44818b9a 0xf1c2d143bf87f6 0x27d21e3c677043e 0x17643ab449b887e) (w 0x6bc0d880bc8957 0x10863988420835f 0x175c0d882390439 0x8740fb82d089a7)) (q (w 0x872280c5d70362 0x175c06a884d148a 0x216c0d882551096 0x7a428081e909a6) (w 0x6c4760821c81ab 0x25ac3f680570bae 0x134e11b894084ab 0x1f7a0b9c15d02e5))) (q (q (w 0x87412a80f109a6 0x9564c185d70362 0x7ac4b580f115d5 0x32f20f5c98304aa) (w 0x6c44c181eb004e 0xfe40eb41eb8bae 0xf94426896110a2 0x160c11b85210f92)) (q (w 0x35ec11c82b110b6 0x175c0d880c9019a 0x7ac12088350b0a 0x98440c80d51566) (w 0x5f43ef884f03d6 0x8720bec81901aa 0x6c40be81d783be 0x1e120bec8190bae)))) (q (q (q (w 0x175c0d8821d1462 0x7bc0fd899e84ab 0x134e0f5852b04aa 0x33740668a9f1a11) (w 0x35ec130885b0f92 0x7ac0d88239046e 0x5f40eb80d509a6 0x20642eb81b109a6)) (q (w 0x6c42f5858281ab 0x206406a85310bae 0xf042ed8d1482fb 0x175c0d8884d1a3e) (w 0xcf419480d510b2 0x2344a041d79032 0x12b439181d703d7 0x5f415886490fbe))) (q (q (w 0x286403989450256 0x290c06a85310bae 0x28646c780111032 0x6c4425821300aa) (w 0x20642eb80d50a62 0x20642eb81b1197a 0x4407882b682fb 0x84e078817a83af)) (q (w 0x175c0d888db0439 0x20640be80d50a62 0x347c0f587de84c3 0x175c0d880fb01e2) (w 0x23c0428d0a83d7 0x18cc4a381eb12d6 0x256429d826f04c2 0x5f43f680d50a62)))))) (q (q (q (q (q (w 0xac40bd41eb9032 0x8e411b85830f92 0x5f410e81eb0ec2 0x20642eb81b10a62) (w 0x84c4c1417b81aa 0x244047896b04b2 0x35e20bec81902f6 0x9c04ac0950472)) (q (w 0x11dc1ba871283d7 0x221c1418ca308fe 0x4c033884f09ea 0x9540e687850a42) (w 0x20d41208239043a 0x157c0f58a731306 0x215442488090256 0x213406a88590bae))) (q (q (w 0x6c40bd87c902fa 0x19e149885f1032 0x19c4d7802b0129 0x5f440c81b10bae) (w 0x8e4521402b8f92 0x19c5a1802a80cf 0x5f44268a3b1032 0x21f43f6402b8f92)) (q (w 0x175c0d8802b012b 0x8dc40c402b9032 0x7cc0b940d58056 0x2ec07880c303e2) (w 0x5ec4b582591306 0x175c0d8821d1af2 0x206401580d50fee 0x2ee09a81708057)))) (q (q (q (w 0xb02061c5cf1d7d 0x18443f540d586e2 0x5f62e6881c82e7 0x1c1c41884a31211) (w 0xaaa0f5c6110496 0xbfc3e541f38a32 0x339455942139036 0x9860c287e684ab)) (q (w 0xb7a15bc1d10f71 0x287412582430492 0x12a425682b70da6 0xcf63398ab285bf) (w 0x92c3448b471211 0x128e3158ab286eb 0x2aca269cd111565 0x14842fa85018c1a))) (q (q (w 0x91c162454587e2 0xfc401442e385c6 0xd1e26583468053 0x2ea2a5c94b1565) (w 0x182455940bb8106 0x15465a58ab28a9b 0x154e51b8dbb0e7d 0x163c54486570ce9)) (q (w 0x4ac1bc84ad143a 0x117e22f8ab28ad7 0xa9c1548b671ccd 0x1c4c627812b060e) (w 0x600083e2854f 0x2c8c11b827f1265 0x16544178a031096 0x1652154c1850cee))))) (q (q (q (q (w 0xaa60c282a90182 0x72606f82610391 0x1a2130c2610fbd 0x12dc02f40698552) (w 0x396c0ee808510ea 0x304a02fc60d0a3e 0x19dc12c87851dda 0xcc33b806b00be)) (q (w 0x212c50182b1123a 0x8dc102802b0a5a 0x20bc2b48b03030a 0x7765268b0280bf) (w 0x14b45a5862515d1 0xaa65b88677150a 0x1cc0cd895302e1 0x19dc0e6821f043a))) (q (q (w 0x183c28c887e843f 0x87c3d985211696 0x38e414e86a50d42 0x20d407582a910b6) (w 0x614610882310c2 0x1a40198e7d03ba 0x4ac581882f00be 0x304046851480bf)) (q (w 0x77633b897280d3 0x19d2154c12b13c5 0xf8e09583f90c22 0xb1609a82e10589) (w 0x4ac26b85ad0da9 0x4cc1bd844e8aeb 0xefe09783be8afb 0x19fa2bfc0851559)))) (q (q (q (w 0x4ac344824b0412 0x160e1f08e3a8413 0x2aca207c40f1565 0x182c55945898c0e) (w 0x14ae2958ab28b2b 0x2aca2cbc5f10c59 0x17c429845a39266 0x16b63008ab28a63)) (q (w 0xc1a2dbc6051565 0x17c412f43078256 0x10762f8841c84bf 0x18fa2ddc6231565) (w 0x4ac32045bd8256 0x176e095863a8b87 0x2aca2efc12b0c79 0x102c5594407880e))) (q (q (w 0x105620a8ab28817 0x1972209c4131565 0x4ac33145e38256 0x179609585e48bcf) (w 0x19822f4c12b0cbd 0x95c55945f58256 0x17de3128ab284af 0x2aca12dc25b1565)) (q (w 0x28f4559425984b2 0x14be2f8852e8bff 0x294a300c5f1142d 0x2a0c55946038be2) (w 0x181e5798ab28c0b 0x2aca245c12b0915 0x4ac3d4460994e6 0x18362f88b768c17))))))) (q (q (q (q (q (q (w 0x2aca30ec5f11719 0x4ac28646239662 0x18960958ba28a1b 0x15ba253c12b094d) (w 0x4ac254456f8256 0xa76095829c8953 0x2a22256c12b0959 0x4ac5cd46278256)) (q (w 0x13d609584f48c57 0x2aca316cb291565 0x17c456f46399602 0x18f62f88bd48c77) (w 0x311231fc5f11781 0x4ac38e46418be2 0x19162f88bd68c87 0x31f2323ccab1565))) (q (q (w 0x300455946498be2 0x19763658ab28c97 0x2aca32fc5f11379 0x17c45dc41038206) (w 0x198e2f886d68cc3 0x2ff2337c12b0f5d 0x4ac2cf46738be2 0x19d609586748b3f)) (q (w 0x372233fc99d1565 0x2a9c55946af8be2 0x1b2e4918ab28d7f 0x2aca36acbd91565) (w 0x392455946d79a9a 0x1be62f88d068dcf 0x2aca37fce191565 0x4ac39643c98792)))) (q (q (q (w 0x1c267128ab28e03 0x3032388c12b1595 0x4ac3db471d8be2 0x1cb674e8ab28e3f) (w 0x2aca397c98f1565 0x3a1c559473599e6 0x187e095861e8e73 0x1f2a3a2c9b31565)) (q (w 0x4ac3f847578256 0x16be09585ae8ebf 0x302a3b2c12b1035 0x4ac41847758be2) (w 0x1c6e2f8871a8f0b 0x221a3c8c5f11205 0x4ac65047a98256 0x161e09585868f5f))) (q (q (w 0x2aca0bcc12b02f1 0x17c461547b191c6 0x1ee62f887e08f6f 0x2fc21a5c5f10695) (w 0x2ed455947bb8be2 0x24e09580928f87 0x1a123e3c5f11495 0x31a455946858be2)) (q (w 0x16602c8ab28f93 0x326a3e5c9671565 0x320c55947cd8256 0x1a1e3438ab28f9f) (w 0x2aca21dc12b0875 0x17c456d47d596e2 0x1f7e5288ab28fb7 0x2aca3f0c12b177d))))) (q (q (q (q (w 0x4ac54a47e594ea 0x105e2f884168fcf 0x2aca3f8ca391565 0x268c55947f59202) (w 0x202e2f889c8900b 0x1b42406cabd1565 0x4ac34446d18256 0x1d2609587488d13)) (q (w 0xa0a184c12b0611 0x4ac55a42838256 0x4060808ab29033 0x86240dc5f1147d) (w 0x2e6455942198be2 0xb3e2f882ce904f 0x20ae09585f113b5 0x2aca418c12b1211))) (q (q (w 0x17c421847178e2e 0x20ce62f8ab28863 0x2aca089c5f10225 0x116c55940db81b6) (w 0x20e65ab8ab288b7 0x2e22427c12b160d 0xcc559485d8256 0xa061408ab28067)) (q (w 0x2aca230c12b08c1 0x121455944b5896a 0xc6e095831a890b 0x2aca241c4831565) (w 0x7c55941e783ce 0x1b2609586c8803f 0xdaa1d9c12b0765 0x4dc559436b8be2)))) (q (q (q (w 0xbe2f8802e826f 0xec2163c12b058d 0x6d455943b18256 0x10de0958436836b) (w 0x2aca0bdc5f102f5 0x4ac0f540c38186 0x84e095821283d7 0xb7a15bc12b056d)) (q (w 0x4ac1ba42df8256 0x17e02f8ab28257 0x214441a848910b1 0x14161ed850486eb) (w 0x102623584090c05 0x39ba2f8c24b0915 0x22a2301c4ad0a46 0x1c0a431c8a108f6))) (q (q (w 0x54c0b148738c4a 0x15846c54875998a 0x2104096882090fb 0x171433848219086) (w 0x216409688228b8b 0x92c427488190ae 0x221e03f8170910b 0x141640187470a09)) (q (w 0x184437d81fd0bd1 0x22264338c7a83fb 0x208a446c115014d 0x9042ca451d8a3a) (w 0x22561f885889123 0x1a1a44bc8ff0959 0x2e1c457829d1b9a 0x215a343c26f10a6)))))) (q (q (q (q (q (w 0x5d20c4c7fd0312 0x1fe23fec5ef047a 0x1f24261489b89da 0x31040c5489d8792) (w 0x1ccc73e84a7053e 0x89c53e489f853a 0x11942308ee10486 0x22bc38f830713d6)) (q (w 0x26244588883170e 0x227c23d883b10a6 0x1b4c382826f1cfa 0xa743b184a90dda) (w 0x103c694881d09b2 0x171c6a5889d07e2 0x37146da86770b96 0x3be4549860f05b6))) (q (q (w 0x226c33681f704de 0x1724558489d8b82 0x226c336889d113f 0x35845b6489d8b82) (w 0x1b5c27487f503ee 0x170444e80db0b76 0x26142bd87fc89d3 0x1ff627685c105f2)) (q (w 0x20dc26381250f09 0x1ba41bc3150626 0xfc4669406f8ffa 0x92c3c285fb024a) (w 0x19dc2e6881d1042 0x9bc2af857b00de 0xa744ea87630c1e 0x7c42978769106e)))) (q (q (q (w 0x19b416d8a931ac6 0x13a43fe8ef90b82 0x1ff433681f70bde 0x2d14461406f8b82) (w 0xb0c38f881f10b2 0x1bb435381590496 0x34a43db881d0952 0xbdc17982db0a5e)) (q (w 0x227c274806f0d5e 0x1be274806f0d5e 0x92c423883b094d 0x47406c84e98916) (w 0xf3a3b4c26f056a 0x1b8c39b87a118f6 0x1f8c0e48e0b0dd6 0x9bc73e87690fba))) (q (q (w 0xf3e17b8a8e8393 0x18320e4c06f0391 0xc8c2e086af079e 0x3592371c06f079f) (w 0x1da63388175047a 0x20c22cbc5c10b2e 0x13a441d84470496 0x10fc33884d9094e)) (q (w 0x17040e486e30b2e 0x17043b441c99cfa 0x1bc1e781c90c1e 0x17bc0fb86ae8393) (w 0x10d424c832706d2 0x72430086670b82 0xbcc37c41c98b82 0xbe20e4c5c10392))))) (q (q (q (q (w 0x7260e486af05ee 0x1d7a179c47b094d 0x172434342f980e6 0xbcc40e85c10bd6) (w 0x30d43078e7d1a52 0x20bc2e08669047a 0xdc6b241c98392 0xbce0fb86d9087a)) (q (w 0x72417b836982ea 0x17041b441c98b82 0x172c02c436985ee 0x170435784b50cda) (w 0x1bc0e48369079f 0xde429382828393 0x7343a486bd1112 0x2154404869710b2))) (q (q (w 0x11ec6e082030f5a 0x61407582a30532 0x308c035823d156e 0x17043fc882f186a) (w 0x262403783cf1cfa 0x7261b4826f0392 0x1ac43284b90405 0x15cc50e823d156e)) (q (w 0x21c40c68523095a 0x21dc272886f1096 0x1b5c2ee800910d6 0x15ec479418d8b82) (w 0xda45be8dc486d3 0x1fe40c6882f0b82 0x1be03781c9069e 0x20c20c6cb93171d)))) (q (q (q (w 0x1d43af41c987f2 0xda644b854280eb 0x1e643b58b4f1d29 0xa5414d86b90d3e) (w 0x2400686f6879f 0xe60078038887b 0xdc11ec23d16e5 0x20bc5758b7d087f)) (q (w 0x1e7a24cc7f9001e 0xc9a25cc96d0306 0x20bc575843d087e 0x1fe427884ef0932) (w 0x12662bc8804887f 0x206226cc47b0d05 0x4d421d44e58412 0x674114820e89d3))) (q (q (w 0x15ce0b68e910d2e 0x1c220c4c189115d 0x197419e87c9018a 0xcf63078890818b) (w 0x16cc31c818d064d 0x19d20c6c52b174a 0x1e321fac3f50856 0x2fc12f457b86c2)) (q (w 0x14c22cbc2d302c2 0x1b6c01545c183d2 0x7a429883008bdf 0x7a633b821d0442) (w 0x200a110c5d71cc5 0x170411043018f26 0x21cc18342219632 0x1f8432d88308b83)))))))) (q (q (q (q (q (q (q (w 0x180612583f90f0a 0x18e651b89870a7d 0x332232dc5a70c05 0x266c40e465d8996) (w 0x1d611780748ccf 0x8be41780871001 0xf32334c8670899 0x3e45754671810e)) (q (w 0x2bac07a896c8d0f 0x1a1c063817f030a 0xe4c11783cc8d5f 0x3b640af46b9800a) (w 0x14117882f00c2 0x16c0af46bd8ff2 0x10cc35e46d980a2 0x106635c8d270832))) (q (q (w 0x1a1e06386870d5e 0x39f419483f10601 0x1a1e343846301b2 0x1f4a357cac51869) (w 0x1ae63e287d1025a 0x236212fc25f1639 0x53441746bd9692 0x31c08280270042)) (q (w 0xa16142814d8d0e 0x31c18a80270021 0x53423183cd0db7 0x19d466f87d68dc7) (w 0x1ae4291887d0abe 0xa743b180750fa6 0x1bb40d28977034a 0x60c45740758952)))) (q (q (q (w 0x1d428e41838fa2 0x20744d68b970306 0x1b8c00286710ee2 0x1a1c1f880d914c6) (w 0x14c423184570a26 0x1d6142814d081e 0x25bc29182c11109 0x231a0c1c7970ea6)) (q (w 0x183c3f4864f054a 0x9f42fd8293034a 0x157c410824b1c16 0x60c01080f706de) (w 0xf4c2ec825f103a 0x1d8c4ea8a230db6 0xa7429f851d0dda 0x31c1f880d90952))) (q (q (w 0xdc423184570a26 0x10141c28327097a 0xe4c64988dd062a 0x1a1c142853100ea) (w 0x2cb203ac14d081e 0xa14343802d037e 0x115c231861d064a 0xb603a814d0a26)) (q (w 0x57c36c804b0799 0xba410487c08097 0x12c094820702e2 0x158476a404b8a3a) (w 0x21145498a5d0876 0x20f4420883f1042 0x5c460f851d0412 0x12c092805300b6))))) (q (q (q (q (w 0xa7435287470ec6 0x3641a1881d1006 0x31c218864107e2 0x18742178433064a) (w 0x1d4289845708c6 0x14c40a6802d11ba 0x359a025c687050a 0x25bc291829d0496)) (q (w 0x6f441287970ea6 0x31c1f8804b073a 0x115c231861d064a 0xb446e80750a26) (w 0x1a1c1428531029a 0xe740de8010805b 0x187419280c7062a 0x1d4289845708c6))) (q (q (w 0xb45578285029a 0x144c30e8433085e 0x53403a846308ae 0xe2402886f0805b) (w 0x20bc025c0870ce2 0x534231802d080e 0x31c00280ff062a 0x3dc326402d8d0e)) (q (w 0x53401680c70972 0x2e9c010801080a3 0x118c06383cd073a 0x144142802d00ea) (w 0x8ba010c14d062a 0x860638021004e 0x1af2013c41d00b1 0xb62ef85c30c22)))) (q (q (q (w 0x14619284eb004d 0x162202dc5210f65 0x149416940758c1e 0x265a063c2db05fa) (w 0x262456b40f7846e 0x11341f8854a81ff 0x200c24587370482 0x3ac24540df81be)) (q (w 0xeec07684388253 0xf6c21d82ab1a9e 0x200c3a387370a32 0x60e22a8cd4829b) (w 0x6f658480210f35 0x21220dfc0eb0601 0x4fc0b04207830a 0x81c436420997be))) (q (q (w 0x97e1788e10840f 0x122c444860f17d9 0xcc28a42859062 0xa9617886ca8067) (w 0xe5c16a81ff0b41 0x36346a041ed83da 0x11c419f845e8583 0x19dc4ca42d38826)) (q (w 0x22e43e58b10862b 0x39f21a1c2db10de 0xd2619483490c16 0x16c21c4c0fb1465) (w 0x12d21cbc22d044e 0x1ec347439d8b9e 0xaaa03dc2070102 0xd6c2ed40818ef6)))))) (q (q (q (q (q (w 0x389a1ddc5670a82 0x1c441cc844f007e 0xfe423f8477151a 0x1bd44084405840e) (w 0x1fe2203c191032e 0x257c05f859d13ea 0x1404279801103be 0x12dc25d85f7064e)) (q (w 0xa1c189838b095e 0x19dc29588390206 0x40e1038b32817f 0x107617881e30ee9) (w 0x9f427e81a90d35 0x10be10380eb15ae 0x9d62cf82750895 0x24ba219c4b11969))) (q (q (w 0x5e445944558da2 0x118e03989ea88af 0x3c003813d1831 0x9644c6413d8016) (w 0x81c4f244b181e2 0x12e610387bc896b 0x1a6a001c2070005 0x81c34e44f3840e)) (q (w 0x1496103870c89fb 0x1b7a18cc2070631 0x81c3894567840e 0x190610386ba8bf7) (w 0x1a4a326c2070d1d 0x81c6294687840e 0x1a4e1038ace8d1f 0x329a270c20709c1)))) (q (q (q (w 0x81c651469b840e 0x19be103866e8d3b 0x2c5a35cc207137d 0x81c54546bb840e) (w 0x137610384dc8d97 0x3a42368c2071c85 0x81c53546d9840e 0x1b7e1038e7a8db7)) (q (w 0x16ba09dc2070275 0x81c56945af840e 0x1bd610387e68dc7 0x11d21f6c20707d9) (w 0x81c3a14475840e 0xece10383b28def 0xb1a134c20704d1 0x81c16f42c7840e))) (q (q (w 0xa9e10382a685bf 0x7f215bc207056d 0x81c2b941fd840e 0x129c19e848a840f) (w 0xe062e98380867b 0x349a2b9c5d91db5 0x174c18f4027804e 0x115e2498456863f)) (q (w 0x29a37cc1430ff1 0x8bc0a7806106ce 0x1441787f90832 0x144426485ff0016) (w 0x36aa0a7c6f90726 0x144408944198b96 0x197a384c3930016 0x1428884c90042))))) (q (q (q (q (w 0x1c360a783930016 0x23e288808f0f49 0x50c38647138726 0x50c384814e8e87) (w 0x1c4c3a1890d0ff2 0x792384c3930ff2 0x22dc44c88af045a 0x5e442988b315c6)) (q (w 0xca419f81830fb6 0x1440e882f0ce2 0x14bc0f68c6d121a 0xe4c2628755121a) (w 0x1c2434285110292 0x7961c9808f029e 0xe4c288847d0ff1 0x243438641e583ca))) (q (q (w 0xe4c00585110226 0x23c37c81e5029e 0x33541e6408f8726 0x1fec3d7883e829f) (w 0xe520f2cae31172 0x5bc0c187db0ef2 0x17543388d3917de 0x10cc5ef898503ca)) (q (w 0x20741c980050996 0x1eac25486a70d1a 0x1c4c41785990c4a 0x1444262800d1b1a) (w 0x784330416f8726 0x5be047800b02de 0x5bc338833f0225 0x20bc1c9800b0a22)))) (q (q (q (w 0xc8479d84fa82df 0x17fc00289ab06ce 0x14443388cb50baa 0x7861c9882f02de) (w 0x3ac39b88290315 0x39f41f883011006 0x20142ff84c90652 0x53c3388cd103c2)) (q (w 0x5bc2ff8cb50baa 0xe4c0028511105e 0x36320a7c449011e 0x10620b7c14f00a6) (w 0x167a0f0c14f00a6 0x69427e85630672 0x211442088071042 0x19c40ba41e5910a))) (q (q (w 0xf241f883010652 0x2c0628e7d01d6 0x147429681430726 0x23c0a7814902de) (w 0x3ac2728158818b 0x2074092851d1cfa 0x3140a1808f0e26 0x9f20acc14f0292)) (q (w 0x1f40d281e5049a 0x139440c88411086 0xa743b184a90dda 0x1ffc171820682eb) (w 0x79440988bd1086 0x110c0ba80e101ce 0x1b4c353876302b2 0x2fbc06284a9053a))))))) (q (q (q (q (w 0xee40b781e10a3a 0x1c4c40e808f007a 0x53c0a48143024a 0xe4c0a7805314ae) (w 0x39c4621403d8a22 0x290a029c03d0a22 0x30415887ed03de 0x3160758748811f)) (q (w 0x33a070c64d0acd 0x28544dc40cf8482 0x17cc13c40e78d06 0x15720a4c29f0b7a) (w 0x224240414f8a62 0x2a4307889482b3 0xdf40ea416f91ee 0x756326869682eb))) (q (q (w 0x216a029c29100a5 0x22450541e18476 0x1ac17b816683cb 0xe6c158811c83db) (w 0x30d428e8e7d0926 0x81e38387850fc2 0x2ac4b180611825 0x20bc0f28a030ad2)) (q (w 0x382c17e82c283cb 0xa7425486a10d4e 0x1c9c1f742798496 0x13b40a542918c82) (w 0x13dc401414b92f2 0xc7408542e38662 0x66c13b410b8a3a 0x214409a88348673)))) (q (q (w 0x3be34380ee867f 0x34ba1c9c1db062d 0xe5633b82f11682 0x22c42ae83790835) (w 0x19dc1ca83150a62 0x3a2c344431590de 0x4d43c282fd0952 0x2bac42980c10cee)) (w 0x143c28980331142 0x72b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,1805962143481282566),(15,1058466318552809536),(16,14161666199),(17,136903090692231),(19,8154442781860782784658),(20,1932160244524965910),(21,127005874454574),(22,931007081019790585770514645048),(23,6863013050369298194547),(25,122610177917042),(28,7933018772341022417032),(29,76171182126839191988600874),(30,14698537099),(37,64080706283441251129893003),(38,66498963705999737037684882),(39,792727552393306248),(40,66801084584032741841150098),(41,129207382008015),(44,995415378846400626),(45,1022385842474016810),(46,1071978770997797003),(47,9298280538114655928417),(49,76473450493254742402875598),(50,8781650092016234799243),(51,1085494516138827951),(52,8228229759251239805071),(55,16980516919),(56,990904631520796812),(58,124258907758706),(61,14351922699557398528015),(64,104579721240502737086144538),(71,9187519002829107961998),(73,9150621010532305518689),(74,8781690611216728506510),(75,1053962173398212751),(76,71939794188743398680805580),(81,71334740848004539675189385),(82,990889235337920652),(84,12618036865563303231567),(86,963884132261617799),(91,569519521608706322432867811528),(93,10551947481162623344662),(94,8486502173637977514081),(95,616565172479421921543232807026),(96,14966702233),(97,71032915262005098922950770),(98,463919145969901623),(99,93698650796019504145473591),(103,7748326147773932134451),(106,7505387883296789250697935456788507),(107,91277847448039477437915150),(109,139104932823154),(110,1540297598853333017),(111,626472919716927443170583044121),(112,247613398103517339262421909510),(115,7261652348470038093121286408962086),(119,212942008510136900825406062598),(123,1062952328141971601),(126,120958896783500),(127,93700901424902235555815474),(128,999901933895303246),(129,2028456387322359838346022978994186),(133,7932901688647187775542),(137,67103463626397585247453299),(140,66800678679089828448092308),(141,959382729375531144),(143,139100771532939),(145,1071959525383323694),(148,47832514355250),(149,549711876442984031727257051178),(150,108203104088588605979025455),(155,616567892599378012461369319538),(157,222846737750257574251306500102),(158,1139513522344140947),(163,8634076146023695605907),(164,7626953570371634206016490975977494),(165,1139532766213857466),(166,2028481148239097821214444146147354),(167,8781704148405433188467),(168,131396874534958),(171,1695879),(172,1085463728604979335),(178,129204361502859),(183,62480652945560966867165760774480781391),(184,157231907782670),(185,4612231017211802509372),(186,13355924648407215857675),(188,74962256289212361784475745),(189,1040432126954569774),(190,16175194158),(191,7896138809285666750528),(193,1035947225468428422),(195,111834013960417611940257874),(196,15436316774),(197,1540279456911474758),(198,626470506440742852513202978930),(204,1819509228529057826),(208,11437526317883373985814),(211,981886983751221391),(213,10847144907794660253702),(214,282281160255058913433468862503),(215,8191178623677325320289),(218,8338910223695779127410),(219,71939609680754869359984774),(220,8855473096552094556231),(222,127008090284239),(223,47834259308599),(226,16106774592),(228,522480784801194034),(229,1612345298024603689),(234,30225064131912073161555974),(235,74960558986074154649862278),(236,1342130966965346314),(238,8523400165387843002538),(240,797233351043711040),(242,96768768491617),(243,8671010165468115255410),(244,4685788804386189397745348325458035),(245,37783396492986988374745143),(246,1139531662541095057),(249,1558298803491651610),(252,8486434621845811880075),(254,517249969361716922252418954640481151582236),(259,25424487557717090534301485405640810522),(260,66196068195332123476000915),(265,2398342467801598705690),(266,100067437764751),(268,8634112118189757825074),(269,1080966727188471920),(271,6288255146238597554532786523955222),(272,8523328109992760893555),(273,6936818031167041331340),(277,584374197506482051784547475596),(279,113809252540550),(281,277328793864097632645758074896),(282,277328794306833002862936866832),(286,132501688426632),(287,1121523313090437255),(296,11289920813158069854226),(297,11289920815357093109778),(298,9335174026812032729202),(299,102816619585650),(300,100617327632498),(301,102816350888050),(302,1103450635766685788),(303,102816082534547),(304,1245208),(308,34714767393886764328940354632340517085829843591202),(310,1062978719843737770),(313,2332724718724998253256490438705158),(314,6936868843000473018281953585455155),(316,4243043903368260304918),(319,6494042130202483630215),(320,8634044614227690414194),(321,58830449360938),(322,616528899539132577154924429334),(323,1058470171944280203),(326,828762948696719399),(328,33853612730416107618893840),(331,616564568016507608981965299865),(334,420),(336,12765664862997775466522),(338,842273747042017394),(339,284383376665048475588053373827342429686508180879081506),(340,11806425149670160793647),(341,1558296054712582170),(342,109412029908202684592807978),(343,297135834935421606908727148568),(345,31435871731116144759070767),(347,309517352276634317415055220770),(351,91276150149420264703877134),(352,8855495621699070337088),(354,11585118278275161350194),(355,170161290326085189071339062072786997805090),(357,102816686727334),(358,103371201177185291808202822),(359,9335038907277064642675),(361,69521425950594335457304690),(367,309519165923802806174831992866),(369,463918595677175822),(371,132506923425997),(372,1558296054712647706),(373,886401642377635721902182555727),(374,307039355139028688265290203164),(377,1117025214578270353),(380,644071375254192175),(381,37783396497502685851615297),(384,47834259308566),(386,71032730835103358228185226),(387,1441187618913452080),(388,4612203991214515216463),(389,262473514573395310948597170186),(390,574474002033427426634769023153),(391,1396214294466838550),(392,129660504260980009196535822),(394,30511422718915974272490766788736587966811212472334),(395,1004399485336018959),(396,1805998431794724936),(397,481918149437284378),(398,195),(399,1058472368484516015),(405,1288072927291588630),(410,2028466291749516073565333940879375),(412,1396207697464320050),(413,12027736546106405347334),(414,63473070155292609173970966),(415,119859250200603),(417,76169226506208815098888253),(419,8458391237142673787398800298926106),(420,1040445326731444279),(421,8191336271652905345139),(422,12765628834200420999227),(423,2072765),(424,963883583378350214),(425,1035941177416278150),(426,71939572769261121202372808),(430,842258351462817856),(433,67103463585864089290883211),(434,1049465170840576134),(436,57181517660198),(437,1666451723256750181),(438,1630431714076123171),(442,94909310897861863928119343),(448,129204361502862),(449,12175328519691929477130),(452,8523382168583600005267),(457,8228090126773546246159),(458,8228216227557810855991),(459,307042075775556668590215520290),(460,1558296054712647754),(462,129208120172658),(463,1053962173398212746),(472,170161124192880507379636556270046649131042),(473,20771479611373917103784108114372329506),(477,113652235457531251960594505),(479,104584702257691367991533587),(480,1504245711217672206),(481,8707854107418469433483),(483,71032730835097308901007530),(484,8338874179505261527154),(487,33801217365467661710479232388333880493770145194018),(495,4612231017211466883163),(497,4612231017210795745367),(501,8191286724913870004366),(502,30226687643573136355033104),(506,517967839459205205),(512,34458149440711615975153682),(513,12470512453668838203410),(514,3858193635121068443402515334027711944998404102),(515,1612415116274950179),(516,5111783784385673931124553341362291),(517,120410819158130),(519,120410953375858),(521,118211661160562),(522,120410684416114),(523,4665503920111754023666188860063859),(526,1058448728984363123),(527,102814874558598),(528,1010262439420710375717817466898),(534,199018853261347),(535,6287836686234260446678970582319114),(536,1103501769634365555),(539,4612167953621134778447),(540,1540279456911376406),(541,50583642456090),(542,1597586),(543,16980517085),(544,73752592536779443454320793),(549,1540278906820018198),(550,1540279456911474710),(551,1558295504352788506),(552,563016481593032760),(553,3948013107173992554522),(554,481917598943272974),(555,4868347824397862020588238514733168),(556,122608231506062),(557,8154429267762761384050),(558,69521425950599287017750662),(559,8486470661086043594866),(560,3800385095994014294027),(561,11142477494095115051046),(562,11437373171306787553299),(563,199018786078797),(570,15052993577442018517068),(577,1058472916428152946),(578,1139527816330846322),(580,11585037213481465954351),(581,30790016974870),(583,11437499272096353927190),(588,9335174024612338540658),(589,74055451198996003905839258),(590,999917328266371207),(593,126035128894307208792604731),(595,66528238829624),(596,432),(597,999912930018713745),(598,424),(600,1121496922798055538),(601,113643491678320666228826199),(602,264949393471234821048244518918),(604,14942407690241203429452),(614,91277847448039477437923375),(617,1135043460707270770),(620,4464621029226963460152),(621,122060287795286),(622,14942425704640249831496),(624,247617025508246573941046968348),(626,4243016879570935824406),(628,50583642456123),(633,1823976541990764550),(634,32438948806682),(636,8892330556458223673479),(638,1841990940500246534),(639,563013731606028348),(640,124258908258418),(641,465523393786755840861655188370248951742470),(642,2332724721747644911244232848785414),(643,8523400165938068603033),(644,12322888959833657655343),(645,1540294300318351379),(646,3357699279667998572614),(654,1490998),(655,7158165463548002771082),(658,1787984033285242952),(659,194621209362531),(660,194621209395299),(661,129208120270962),(662,15705358563),(663,15436898419),(664,15705333875),(670,1558304301049856011),(671,416),(674,97863179329587),(677,1139547609016713330),(678,134155586650226),(679,1139532766213980314),(680,1099002566376079474),(681,63145672574341237362310819491322019900),(691,1747451636638908488),(692,1245281),(693,37783175096033157212422223),(695,931039717331005828323848421448),(696,36271648864101102147403810),(697,932341891634348167),(698,563013732679770189),(701,1612345298024849481),(702,1558295504352829451),(703,61057211016662830317445259),(705,927803650947276815),(707,1032479775976032704315389599826),(708,134155586912370),(714,134154512908402),(715,66497856896849515814010995),(719,517972787932479526),(721,7158178972145177116786),(726,134705409581170),(727,7707625169460437423101979533148232),(728,37480832969660159670681634),(731,124808731189362),(733,139104933027954),(735,12765664863547799822362),(736,35738154893360),(737,1693419987324829752),(738,9335151492319476727965),(749,1693419988130267224),(751,1693419988130267192),(753,1711436585663037532),(754,1657386792527921200),(755,1711436585126035516),(756,1711436585663037500),(759,127008559784000),(760,517946396499173398),(762,1711436585662906428),(763,136905641074802),(765,1837523629186318408),(768,37783175023969513712836634),(769,517973337956999210),(770,1017928977057505394),(771,9298276030116244635762),(772,842273746773524594),(773,48384350666807),(774,9335169523761758765171),(782,67103426741923787801411699),(783,931043344219167655751412285492),(784,13724936103172250435636),(785,9187564043225643262066),(786,413),(787,481935743771099215),(789,931043344219167655751412547668),(790,124259109585010),(791,886437914690406927486400716838),(795,104878779481598909382877239),(796,563012083009683516),(797,76171514199764863985320051),(798,69823657419017042332819571),(799,67103500542410331765948531),(800,1769969634775760968),(801,4243215057748501389391),(802,9335169526510537777267),(803,124259378307186),(804,9187460451637516640371),(805,8191345281052122964082),(806,1751918947952836614),(812,1071983716048068679),(813,4612203994514123972650),(814,86321998757981),(815,569508639874179046496250413171),(816,6899902032168378056819),(817,6899902034917157068915),(818,8892402627794479472806),(819,14899863598),(820,48384350765078),(823,7626493056676983223126425174900808),(825,9298280537015010918515),(826,63779392733266),(829,563016481593196636),(830,69521425950597086451187859),(831,1139547610090455154),(832,563009333223759931),(833,544997684231733304),(835,1769933346462318598),(836,517946396431958042),(837,103367400792108542871592982),(839,36272091640008665385730100),(840,842259452384034912),(841,517282369375258677201055587897399489036322),(842,1139539913308070065),(843,1747451634491129890),(844,282280554242613596177530372114),(845,1824007879146037254),(846,1842004685469474822),(847,1842027226665910306),(848,3449143),(849,1400676665629884454),(850,3514655),(851,3547451),(852,309519165923766794971811274812),(853,166029410197518),(854,15906332826),(855,1098997068616376440),(856,3547423),(858,492781045625923436017268661065435742330894),(859,1787984031137464354),(860,31133529438104464922918922),(861,36573880323514957748928546),(862,1135043459901522009),(863,1099002566443196530),(864,3186983),(866,103914385932384),(868,8634004020802041372698),(869,4132561623150076985416),(871,544999334170386520),(872,1823983689890152463),(873,3547439),(874,842274297670320242),(875,1139547610761625714),(876,1751930493898776586),(877,30225322453892446831067142),(878,1382660064674119714),(879,1751932692922064902),(881,2535600816101810032318700593831970),(882,11142342363015744405542),(883,138555109695602),(886,3547447),(887,1085481321395208337),(888,64080595584939869837836428),(889,28723617905),(890,71946493673768975580257750110984880142),(891,1837530777085706319),(893,14020088512500852293692),(895,1139547610493157490),(896,32989308665882),(898,3547457),(899,563016481593065532),(901,3187015),(903,3252597),(904,409871001766641678),(906,3285347),(907,842273745229897842),(908,13356357008817132494890),(909,74962256293718162583183475),(910,1062978718233084019),(911,481918149437308975),(913,3481935),(914,3514703),(916,2028466291749516060052333485178886),(918,1139547609687883890),(919,1139547609419415666),(921,3449175),(922,9335174029561080250482),(923,3514711),(924,8338910223695174844530),(926,1085463728000999563),(927,13356005721448725102666),(928,3416411),(930,1058472919582457970),(931,3514715),(932,463919145969901590),(939,26391433527334),(940,1504245711217672239),(943,463901001410535438),(944,1040432681274695830),(945,3449191),(946,32989308600346),(950,3383659),(951,267427390608980068933149515790),(953,1022435325195247754),(956,114852565094406983399596124),(958,1116972981198831736),(960,8855473083357954695207),(961,3481969),(962,517946946456313882),(963,11585361481452877209647),(964,7969822188495894134931),(965,3416435),(967,71939794188743398680805577),(968,8486340044604436758643),(977,3449209),(979,11806479192865622130736),(980,66527433523256),(983,14020088505352482938909),(984,1017933924591100018),(986,1785946),(988,9335169526510470668403),(989,4665503920111717103122904545017971),(991,129207314800838),(993,9334894775044410531954),(995,67103463626397587461988467),(996,124255217016946),(998,463901001343385614),(999,1139547610694262898),(1002,107214867447922),(1004,259997633756860199762070355992),(1005,623997044287575774020696080499),(1007,7158178958401281769586),(1008,517964540790104090),(1010,842273747041992818),(1013,563013732679901244),(1014,1040432130981970062),(1015,130857655943267),(1016,76473745587107379573063794),(1018,16376160370),(1019,1040428282691068039),(1020,156),(1024,9799024774),(1025,428),(1026,1139547610493419634),(1029,69823362217046124174385267),(1030,76473745488014991617630322),(1036,1745010702),(1037,9187460449436949430387),(1038,1425454),(1043,6899906522572792053874),(1044,1117010367546597430),(1045,8634112117639264075814),(1047,144),(1049,1121520566325100658),(1063,481917599077490714),(1070,14020088509751939129436),(1073,1117012560395837527),(1076,129207784399023),(1082,66498963705999737037619338),(1084,126455515504777),(1085,8486502194534135013582),(1086,108203325485551235583762470),(1087,563013732679901276),(1088,886435798775101724901966872623),(1090,4243233054552609906714),(1091,1288072925882269703),(1092,517963990832963606),(1094,8006576060656281305228),(1100,1053968764360220768),(1101,16980353243),(1106,103371201321300479883870230),(1126,8781686129059725426855),(1136,136355549659256),(1138,196819561537571),(1140,111829881547431942942285874),(1141,1117019159009239136),(1142,616563963369134864528970277043),(1143,9335174029561080512725),(1144,102261024579611),(1145,132506990739601),(1146,977399330331181209),(1147,13872496542763753201752),(1149,1697887849535553558),(1151,3481959),(1154,8486430115489485545514),(1157,1058442681200550027),(1158,127008023109834),(1162,1058467972115964046),(1163,1058448728514674830),(1164,11142297321521979711530),(1165,1080992561818869856),(1166,828762948495417479),(1167,896306371543924372040243961903),(1171,1040455772629557383),(1172,11142342370713533800486),(1174,1612398074918617126),(1175,11142315338119512449038),(1178,1117024663345430617),(1180,1085494517279613073),(1181,13577348635934796931113),(1183,1540340479806816278),(1188,1121523864993988761),(1191,1139513522008596634),(1192,69521425955105635693084872),(1193,93693927983656080322551830),(1194,986394981559394438),(1197,3416379),(1198,851266649558089786),(1199,1058470172212830383),(1200,1058466323049865370),(1206,80273610948704),(1208,76473081472792229632860314),(1210,3481903),(1213,129207515267168),(1215,70428415494743934782554318),(1216,1071953480082636939),(1217,1040432131183337622),(1218,1139532216458084546),(1219,3416445),(1220,136351656443961),(1222,1121496924475826326),(1228,8117274542246028517515),(1236,2941271),(1237,1035945575462789254),(1240,76473450479738995181469900),(1243,130857387450534),(1244,13208413754460270542886),(1245,74961887318280646809100352),(1248,111230473644551594096459823),(1249,1523770),(1250,999917329071677587),(1251,842274297670213779),(1254,8486475169636828995731),(1255,111829918476942290041921591),(1256,8117274542246364078220),(1258,3449203),(1260,1071974922706862215),(1262,1085496715363197073),(1267,1071985915339841611),(1269,11142315338119445266446),(1271,911200040096166663786538328111),(1272,8781686127410928017613),(1273,13208332681418425950255),(1275,1058467972115472523),(1277,1346631267655155746),(1279,16107815056),(1283,8671005664617938149581),(1286,11437499272096421175334),(1287,120409073991837),(1288,11142090152090762821673),(1289,132506923581642),(1292,1071983720074961031),(1294,3481963),(1296,7969961800084342595720),(1297,3416427),(1298,9187564043226314096814),(1302,4827785472607049532909283769016465),(1306,9187437916593593720982),(1307,14020088508102268911676),(1313,1040432681274704047),(1315,9150670558927857172680),(1316,16175055055),(1318,1450159),(1319,13577348635934797389872),(1324,1053968764360220736),(1325,31435871654542306642878486),(1326,9187577558973267247304),(1330,1914056233065988110),(1331,8486326530506415587462),(1332,16040878255),(1334,111829881506892948957519927),(1335,79723988656143),(1340,67404772608979124358602918),(1352,70730351792736862400528588),(1353,16980541660),(1355,1121528813870375057),(1356,16175186152),(1359,1040449725517127830),(1360,12765709902292852490266),(1361,8191340768109532520602),(1362,262466865186225991416331452422),(1364,113253993013263),(1365,1071970524055822351),(1372,15772401871),(1379,1950088878576943126),(1384,13208413754460270772294),(1386,15772475614),(1387,1396163716999209010),(1390,74962256325246109491986630),(1393,1135039063197065312),(1394,12765628834750780792858),(1396,9187564047073665368209),(1397,152),(1399,614085362801592058547415859383),(1400,623987674079127292905855787069),(1402,589329282357264529294383136910),(1403,16175161566),(1406,1121530461929537689),(1410,544759209075239204665674637457),(1414,8191340768109532520587),(1418,8191345281055142944907),(1422,12550815898),(1425,1071959527396614283),(1426,7158178974346951868550),(1429,16175128798),(1430,71939720343215909902057670),(1431,15503966415),(1438,9150666051479267631279),(1441,16712081639),(1450,11585118260682304167978),(1452,130857656139978),(1454,71938244396500788295458962),(1457,113262180835386),(1460,1117010367815032890),(1461,9335174018564219273410),(1463,129207784661199),(1466,999917328870269063),(1468,139103993299101),(1470,1139532215182966941),(1471,1121523314298642585),(1475,1035927976296177703),(1477,1966192),(1482,11142761224169368928294),(1487,8191327264457341984921),(1491,923349533773119624),(1493,1630361895557636173),(1495,16107044961),(1496,72846562322414615274061999),(1501,12483043386),(1505,846779546028187787),(1506,1135009920837574749),(1507,63475173277808086433841299),(1508,1414228700761120794),(1509,132502963200105),(1510,16617195862012337906097615701350211602),(1511,16643981377),(1513,76471716134475708767543433),(1517,1679897640080572450),(1518,999917878961627271),(1519,995415927595483293),(1520,1558296054712647739),(1521,1884262),(1522,999917878962176023),(1524,6789108968389319221384),(1525,129207784562890),(1529,11585037196439035723823),(1531,1121523315976560841),(1532,9335052420824926757018),(1533,1121515617918664857),(1538,203417369329699),(1539,14462706747891402465286),(1540,15435874401),(1543,8523413693231168676015),(1545,80273610948705),(1546,1612416766616059942),(1547,16175055023),(1549,15704342625),(1552,1917034),(1553,14630527066),(1555,792719855811936392),(1561,1058467972115964102),(1562,2031736),(1566,1071985919098593450),(1567,16106922063),(1568,1035945575864393792),(1572,8781690632659353026761),(1575,123616834470152191827386402),(1576,13208413748962376736809),(1578,1071978770998018063),(1579,121510599155912),(1580,16107815009),(1581,16980222109),(1585,9187564032779678744770),(1592,1040449725315375251),(1595,15503941839),(1597,12618090910408166268950),(1627,2064508),(1630,130853629116558),(1631,999920078253801619),(1633,111225640025577860217970735),(1634,990895282651816076),(1636,120956816408724),(1637,8523350638987960705218),(1638,108208048433055081740124230),(1639,999912930018713742),(1651,1071985919098724522),(1652,1121514516997619865),(1653,13825351744),(1654,7583948864),(1655,1687630),(1659,1540279456911474743),(1661,923334691171475592),(1662,16107814976),(1663,71938244450550581296488618),(1665,8781523980780100255919),(1677,8191340768108727459987),(1679,71939609680763667063554182),(1685,1139541563380875434),(1686,139103993348271),(1687,1071959527396688014),(1690,132506722099376),(1694,224308023312483),(1696,131955220553792),(1698,968374537145409671),(1700,1058473471284658342),(1701,16175194339),(1703,2028466291749516073564784185065478),(1705,132506923581615),(1706,1121530463741853880),(1707,8670969634721742692491),(1711,7969898747490334834833),(1713,136905372786877),(1717,8191345281055680061597),(1719,13355929156955920621615),(1721,981896331680506002),(1724,1071953480082833547),(1726,15772401839),(1728,589330189051624733917454647434),(1729,15503966383),(1732,1085498367650685073),(1734,129207314800782),(1736,109417084343102678267068458),(1737,224308023345251),(1745,126457662546022),(1747,14430101679),(1750,103371201321300480420937750),(1754,139104396099760),(1759,968375087236792473),(1762,139104395952285),(1771,13872496542763753201720),(1772,8670843516337842946223),(1774,986403781008244890),(1778,1085463728873414798),(1792,1071985919098495146),(1793,1040432681274720431),(1796,589325654546643882297691291803),(1797,11437499272096421175318),(1800,103366643802259),(1805,981897975645864011),(1809,1085494518957260905),(1813,1396163716999208998),(1814,1139541563380875451),(1819,968380582781444234),(1821,113256140496911),(1826,1004423119869763607),(1827,109412398870107956040917039),(1832,15905988750),(1834,123617277192009961460531234),(1840,837770698042949747),(1842,15089981642828732096546),(1845,1040453573605990535),(1848,8670969634721743102099),(1849,71939609680763667063554191),(1854,1753174),(1857,562985691509047338),(1866,921139219441970303187357696050),(1867,224307486441571),(1869,8117544790661948219532),(1880,503638508511097502809358322312611524575266),(1886,8892402621749917139120),(1889,96767560523918),(1891,1071987015254663207),(1904,108202661326189092844003375),(1908,1071959527396614286),(1914,12618469225971206258775),(1923,104576695519583047935803407),(1938,132501688426638),(1946,103366643654795),(1947,990895282651873425),(1949,932331444260397192),(1955,8117490716677812420753),(1956,1139531662541144209),(1957,79723989368881),(1958,75264524574548275565707448),(1962,8080633257327412322444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577228 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9444c8a2d0629 0xde440183930506 0x33fc6ec81cd1842 0x304441886f0cee) (w 0x1fe401988a115d6 0xe5441f82f1105e 0xc56289850f0ff2 0x135c67486bb1869)) (q (w 0x20ac120824709aa 0x66c3808207060a 0x77410e852f115e 0x34417b81f1196e) (w 0x21441f896d026a 0xb6c22c82f10112 0x1fe4060880f0cee 0x143c01988a115d6))) (q (q (w 0xc54416882f0a26 0xf0400e80ee840f 0x5d40e6831702e2 0x203c4578899055a) (w 0x260a00ec379026a 0x72077c1dd1792 0x76610834d07fe 0x7448581df0609)) (q (w 0x1a9c50e80ef0a5e 0x12b435287250e8e 0x41c44188030952 0x20bc0198aeb0182) (w 0x764508135105a 0x81c00e8d03107d 0x110c18a882d01f2 0x2bac060886f0cee)))) (q (q (q (w 0x30452685130a1e 0x3844060401d95d6 0x304c11b827e81df 0x5d606087f9105e) (w 0x1fe2077c0ef003a 0x3be06080ef1786 0x144c677823b187d 0x77600e80c1105e)) (q (w 0x1fe2103c7071869 0xad2182c82f00d6 0xd4c5d789830c76 0x23d408c846d07c2) (w 0x1c2898cef0066 0x2df40ae80c90196 0x77407980af006e 0xc1443a882f01a2))) (q (q (w 0x5d4007850f01de 0x46600e80c10ff2 0x73410b86890215 0x4641da82030156) (w 0x57443a81250192 0xcc0ba80d1060a 0x20bc3fc85130a1e 0x3bc00e80c11776)) (q (w 0x2c0f240ef83ba 0x30400e81dd01de 0x42e11d81e481df 0x7400580c1187e) (w 0x466417851319de 0x77641782370181 0x124c0ff82f3187d 0x5d407980d1023a))))) (q (q (q (q (w 0x20bc3fc8cef0232 0x466289801d01de 0x1bea0bac34f01dd 0x1eac0ba8cb709a2) (w 0x3bc61182db0c4a 0x144c287801d0066 0x874376833882eb 0x2eec0f884a90496)) (q (w 0x30d4158851d05e2 0x77408c829302ea 0x19dc06080ef0ff2 0x7428785130066) (w 0x2b1c254401d95d6 0x1b6440c4033970e 0x46606881ec81df 0x9ea0bac3f10a01))) (q (q (w 0x740d280e701b2 0x1a5c36f80ee81cf 0x83c0e7819d0346 0x3be25486d3041a) (w 0x20fa0eec4dd0331 0x13a20f2c8b108aa 0x25ec0f241ed8996 0x80e00e851d0ebe)) (q (w 0x2bac3fc849d17bd 0x1c210bc009003a 0x29c00e8b75097a 0x23d403680af042e) (w 0x2bac01a87f90012 0x1b405780a5105e 0x1fe410b800911ea 0x85e575882f006a)))) (q (q (q (w 0x29a10ec0a5015d 0x85c03582f397ba 0x2bac3fc882f006a 0xd41794217803a) (w 0xbce575882f003a 0x1fe4179806b105d 0xc1601a823c85e7 0x1438b81530439)) (q (w 0x1fe403680a7000e 0xe7c0384153905e 0x147417c8be3073a 0x2dd41a5805102a6) (w 0x85c0038005003a 0x22440e80af044a 0x1b401a80a70116 0x20bc3fc800911ea))) (q (q (w 0x214a004caeb05e6 0x4fc26040518606 0x2002038c01d0822 0x2400e8071162a) (w 0x3bc40e40718ff2 0x17c42bf826b0606 0x5ac0b481cd0bea 0x18943808e830f56)) (q (w 0x22b442982e10496 0x20bc4e187f9101e 0x15dc1a28d4882a7 0x1d7c4978be31842) (w 0x20740398225042a 0x18408580a7015e 0xdc3fc80091002 0x30fc137882f15d6)))))) (q (q (q (q (q (w 0x270c0a984a90da6 0x42e67780091002 0x1c740bc81e51039 0x8f40398085044a) (w 0x29c05781ef03f6 0x11bc09083450562 0x74085851d01f2 0x18427588f50996)) (q (w 0x2bac21e8bdf006e 0x1c401e845b105e 0x1fe400488010286 0x2f7c47a8d5e8217) (w 0x3c0a9c0f301a2 0x2bac03884eb0216 0x32da038c82f0ff2 0x104409f810b8a9e))) (q (q (w 0x13120bcc7f9003a 0x20040a18cb709da 0x2400e807102f2 0x18405240718ff2) (w 0xe347aa86f0814b 0x1fe4575806100ae 0x54a0bcc313105e 0x20040688cc909d6)) (q (w 0x1fe4575800902f2 0x20020a9c313105e 0x1c40a98143027e 0x83a038c0090ff2) (w 0x54e25486d31e96 0x17c20bcc2e10e0d 0x2f4a0f7c78505fa 0x266210aca210196)))) (q (q (q (w 0x10b4153421781a6 0x1dfc3d58a1d1842 0x186c30c85e10e06 0x12b41ee839d0a72) (w 0x129c3d485c10c4a 0x30d4239829f03d6 0x7ae1708aeb0926 0x262210ec01d173d)) (q (w 0x207211ec2931b7e 0x273453342a7811a 0xbcc073851c85e7 0xa4c2c08d351716) (w 0x344510811d0142 0x1fe4004822f01e6 0xa743b184a90dda 0x20745f18c35105e))) (q (q (w 0x39e209846a8143 0x147414981a5141a 0x3cc06882f3023a 0xbce40e8009003a) (w 0x147407c878714cd 0x2ac6108225099a 0xbcc400806113ee 0x1bb46d3881d0142)) (q (w 0x14fc254895b0da6 0x1fe44178009003a 0x2f8c03887b51386 0x3cec01c88008143) (w 0x1fe40508321006e 0xa3a050c82f0012 0x21f428e819b01f2 0xa4c3078589025a))))) (q (q (q (q (w 0x1d8c2b0868311ee 0x14b440e8b8b0f42 0x172c312829d1842 0x4b65f185d10bb2) (w 0x67c1708ad10b61 0xc6c291860304ca 0xa040e884890b3e 0x1d8c29f895b1842)) (q (w 0x115a140c135053a 0x2d642908ad105ce 0x214c1948281070e 0x270c05e8aef101e) (w 0x20041d080710f6a 0x74239812d00ca 0x12442468327105e 0xa743b18009063a))) (q (q (w 0x2845f18c35103a 0x7342908ce68503 0x1cc19487cd0a8e 0xa743b189151866) (w 0x29bc4f542e7834a 0x6941738c21099a 0x12a436982810a3a 0x2f8c4e1801d103a)) (q (w 0x1244246832700da 0x4b43fc882f063a 0x4b60508473186a 0x234140ca4d0155) (w 0x1234193806d025a 0x1fe4417831d0922 0x7b40af412d8142 0x12c40080d10196)))) (q (q (q (w 0x1b409683f10306 0x270c3da831d064e 0x28424684910ff2 0x2bac41780710012) (w 0xf7c17d88528097 0x146c42940a18c22 0x60e33e865e825b 0x4b414f851d01f2)) (q (w 0x4b6004801d0ba6 0xe3c4008e370f11 0x1694096859b0132 0x15846eb82930142) (w 0x14bc57580090d9e 0x1e8418e87b50ff2 0x12c5f180710c4a 0x291a050cc350c22))) (q (q (w 0x214a096c5c70f1e 0x18441ef85e905c2 0x2840968b8a83db 0x32dc0f685a50a5e) (w 0x30d402586250f56 0x2864e180710f6a 0x1aec27f823d0bbd 0xfdc12082470576)) (q (w 0x16ac156856b0bf2 0x288c610836d0a46 0x30d4308853f0f16 0x157c4798b8a825b) (w 0x28423985db0d9e 0x4b42d28611105e 0x32dc61a87ab03da 0x33bc5f186250f42))))))) (q (q (q (q (q (q (w 0x270c03887b50096 0x1a7c2fd40a195d6 0x17e430a8613025b 0x87428e824b18a2) (w 0x16a45688329065a 0x1d8c2b088e50a46 0x11a20f6c537053a 0x200471b8353042a)) (q (w 0x166c04c838f0642 0x20bc3fc8009003a 0x7b42c74099863a 0x80a0f6c52306f2) (w 0x2ec11680d90306 0x2400e88531c76 0x1a9403887b51386 0x20740258cef1006))) (q (q (w 0x12c67785d307c2 0x121c320873a8307 0xf7434185df0852 0x22b4429830307b2) (w 0x2642d283e1149e 0x15840f68c210306 0x1ed429781070886 0x18943d0877f186a)) (q (w 0x2f8c29f878b1446 0x2bac4e180a119de 0x2665c580710096 0x18342e68323148d) (w 0x163c0e885a5103a 0x30842918379055a 0x14bc21f86451362 0x2f8c29f8a230f6a)))) (q (q (q (w 0x25c140418399de 0x7442d2881d076e 0x148c1bc82ad0b1e 0x33bc3da89c31842) (w 0x25e3fc882f00da 0x2df404b85b90c19 0x264246849111ea 0x14fc51180a10306)) (q (w 0x1fe44e1831d17c6 0x25e575804b00e2 0x293a04cc0f308bd 0x2e2c1f0868300a2) (w 0xe3c1db85a50b6a 0x14661a86250efe 0x23d4028834d1841 0x200c3a3831d08e6))) (q (q (w 0x146417806117c6 0x2bc05381a70149 0x11bc1a983670143 0x11741f880510307) (w 0x1ed44e18059003a 0x20040308cef00e2 0x240258aeb0132 0x14641780970ff2)) (q (w 0x8dc039875f1039 0x42405780a7044a 0xef440c40af80c2 0x1d1c3da83f1089e) (w 0x4444a841ed9006 0x69c053803703da 0x1474057815f024a 0x18402880d901f2))))) (q (q (q (q (w 0x20bc6778be31002 0x1643fc8009003a 0x2bac04b809900e2 0x9745c5404b8096) (w 0x2df47928cb714ba 0x27dc79d8c21006e 0x20bc3fc8aeb010e 0x39a028c4cb063a)) (q (w 0x164028880101e6 0x2bac2498009003a 0x744e28ae8812f 0x26402888008133) (w 0x19245be87db0b96 0x20bc3fc8009003a 0x25c5758493063a 0xa4c2f8851c80a3))) (q (q (w 0x1eec32980d901f2 0xdc30e803906ca 0x14405b887b0642 0x1fe4004801d012e) (w 0xe65758493105e 0xa4c40d897f1291 0x36407c851d0be2 0x124c004801d0f76)) (q (w 0x11746af841680a3 0x14407980d1138a 0x20bc3fc8009003a 0x3d1a028caeb0926) (w 0x271423583270196 0x25e00e80f301a2 0x11bc21883291999 0x13204cc01d08d6)))) (q (q (q (w 0x1d8c04c810903ee 0x2ac6108523053a 0x8bc03089f71e76 0x14432480971002) (w 0x20bc3fc8009003a 0x2bac2498be3063a 0x1c402589c30072 0x34c051832680a3)) (q (w 0x2940b38d7303f6 0x3cec055803703ee 0x2bac400822f00c2 0x26618e882f0ff2) (w 0x7407982d3012d 0x7dc0d380aa812f 0x18402689990147 0x3e4057851c816f))) (q (q (w 0x26403080b70306 0xe402880971002 0x1fe40388009003a 0x2f8c18e89c3105e) (w 0xe60258aeb0926 0x1022025c0610141 0x189c61085a10a92 0x2ac04d8983056a)) (q (w 0x3340ae81f703e2 0x11bc08e83f10196 0xe4004801d08d6 0x1ed406880f30016) (w 0x129a028ccef00e2 0x25e61a84730526 0x3af204cc1eb19d9 0x147404c8b8b0476)))))) (q (q (q (q (q (w 0x243467785d70ec2 0x3bc3ec4099996e 0x1e844048aa90bb6 0x89429b82e505c2) (w 0x114433d87070c4a 0x26440e809b0156 0x124c61a8611012e 0x243402c805108e6)) (q (w 0xe8403683b5075e 0xc9c4e187b5196e 0x41c038800916fa 0x2714079800b001e) (w 0x146265801d0072 0x100204bc4911abd 0xaac227858f0846 0x200c29f87471446))) (q (q (w 0xe7c1bc83b70b4a 0x2c29d84831842 0x33bc3da81250162 0x1d1c0f98e3a8017) (w 0x1472050c8030e22 0x20744c180af8f0a 0x7fc1db83710142 0x11c467783290016)) (q (w 0x31c416d89c30f6a 0x59c09280cb0192 0xc9c028806d02be 0x3c0388443012e) (w 0x7401c89c501e6 0x2e3fc882f01a2 0x743398297015d 0x132c3da8135040e)))) (q (q (q (w 0x2df465b89c305c2 0x1c40de80590c7a 0xe400e844309b6 0x2f940b840518ff2) (w 0x10ec03f86a507e2 0x214c00e85051006 0x14419f88551012 0x1c43da84cb00b2)) (q (w 0x14601c81bd19de 0x207204bc2371039 0x7dc05540af8476 0x57c051804c816f) (w 0x2c400806100e2 0x14441787f90012 0x1c4084804a809b 0x20bc004800b1002))) (q (q (w 0x12e3fc804d00a2 0x7dc0ff83c30155 0x12c2378345064e 0xe400e844309b6) (w 0x24005880100c2 0x1340698051105e 0x7ec115404b8ff2 0x29c0558037064e)) (q (w 0x34c02580fd034e 0x20040308051009a 0x110c26d87f9105e 0x2c0388009003a) (w 0x59c0d3888c8097 0x13641787f901fa 0x214c1f083db0b5d 0x14dc170898707ee))))) (q (q (q (q (w 0x1c1c29f843b06f2 0x49440e80a10cf6 0x11c40ae80990652 0x740888115022e) (w 0xc9c26583a1105e 0x315c4868cef091a 0x12445be8cb70c22 0x124c61a87f9063a)) (q (w 0x141400d815280a3 0x214c404833f0656 0x1c1c29b86a505c2 0x21440e867b1006) (w 0x9c02880a700e6 0x243465b8cef00b2 0x1342658c5716fa 0x270c248848d0072))) (q (q (w 0x30d418e80710f6a 0x2c40080610926 0x12c41787f90012 0x2df437d8cb68037) (w 0x9e18e87f90996 0x261c01380a51609 0x9e41787f90a7e 0x30842d282250edd)) (q (w 0x1643a283b7160a 0x69c677881d004e 0x8bc02b8055010a 0x1ed44e1803900e6) (w 0x1234248832700e2 0x1842498c35063a 0x1fe4004800b1002 0x6c16d804b105e)))) (q (q (q (w 0x2004030801b016e 0x2400587f9105e 0x3cd4400400b95d6 0x2403582f10446) (w 0x20bc3fc8aeb0016 0x18641f3812c8013 0xa8c14c85db07d2 0x11ec31287a90f42)) (q (w 0x1bd403d86968017 0x6e181829b052a 0x9e2b3870b0675 0xe600b80190b3d) (w 0x11602280470505 0x2072023c1c71421 0x1f84428404b83b6 0x9042a2404d867e))) (q (q (w 0x1460d28ee104fa 0x1fea02acc7b1151 0x14ac031405989da 0x200c014833c80c7) (w 0x13f46c9857a8053 0x52422640719a9e 0x1ee3d186a10e66 0x20ca04cc8ed064d)) (q (w 0x26405f40a18816 0x12dc0f388330a02 0x14ac5ac83130716 0x10d474d40998cee) (w 0x1ac5748d630c46 0x29657185e88147 0x228205bc6771a5d 0xddc1cc40bf91e2)))))))) (q (q (q (q (q (q (q (w 0x1e409888188193 0xa8c0d586c30d0e 0x1bb41258e0b04fa 0x97c00840cd8952) (w 0x6c440540e78366 0x7457580c101df 0x9f40cd880a81e7 0x3ac25486ed0496)) (q (w 0x7a207cc01d1cfa 0x51433180e7046e 0x2bac06080f91386 0x3cc28e801d0a2a) (w 0x39e3fc882f063a 0x30413c8a4d043d 0x1bb440186a515d6 0x7473e80eb0952))) (q (q (w 0x51435680f681e7 0x33dc2f7882281ef 0x7473e847b030a 0x2560d8809481f3) (w 0x53a084c08d0cee 0x2da40cd8329122e 0x33dc7158e0b0602 0x42428e898901d6)) (q (w 0x1cdc33b8c3501f2 0x23425486ed1006 0xfe44178aeb0182 0x39f407385110f6a) (w 0x2fc27a40f9803a 0xb2c0e682411386 0x6c43f68e03030a 0x2bac06082b10bde)))) (q (q (q (w 0x2dc110841e8213 0x3ac142824b1386 0x1fe407c81090a3a 0x20bc57580c1011a) (w 0x39c28887b507f2 0x11d205bc01d1cfa 0x152064c5170192 0x229402ac73300f6)) (q (w 0x38041e3407b8e66 0x3e6075848e81cf 0x39e33b81df01cd 0x42611c86770c5d) (w 0x66c088c2b11cc1 0xcc4175859f116e 0x45600e889315d6 0x3046778d53187d))) (q (q (w 0x39c05b852f15d6 0x2dc2978aeb0182 0x19dc11d866481cf 0xbac0888c34822f) (w 0x2bac0608117175e 0xcc42cf819b105e 0x2dc604801d1cfa 0x15042af80f71836)) (q (w 0x20bc67785230662 0x30460485150ff2 0x7473e80b715d6 0x1aba08ec0e71836) (w 0x39f4575847308f6 0x3c945d7412d803a 0xa2c61a829309b2 0x4b444480d9131a))))) (q (q (q (q (w 0x1a433a82410c1e 0x20bc1fc88e90a46 0x14443da8c090ff2 0x1d8c0738c1b023a) (w 0x2bac29f829d0f16 0x47600e8e7d016e 0x12bc4af806b1989 0x21a40178b591002)) (q (w 0x2bac0608677050e 0x20bc3fc80b70a5e 0xbc0348380805f 0x2bac060801d105e) (w 0x45408b88b2805f 0x3dc4588aeb0182 0x167c2a0819b0abe 0x30444185150662))) (q (q (w 0x22c400e8e7d15d6 0x355443e8c3481ef 0x2dc45782890336 0x474459802f1162) (w 0x30d40cd887c822b 0x22cc08a82b1197a 0x22bc57580c10cee 0x47401788b1016e)) (q (w 0x19d4120860f1e4a 0x2343da83f911d2 0x1fe441780f70a22 0x22bc73e8aeb0182) (w 0x47401788991162 0xa743b1853f0f16 0xe02017c01d016e 0x19dc6c440f7811a)))) (q (q (q (w 0x15042af8c3f022b 0x39f457580c10662 0x20bc00e829d0ec6 0x306c05b8c090a46) (w 0x13f4064411781ce 0x9d419b8cf70a7a 0xfe44748195049a 0x33bc28887b506d6)) (q (w 0x147473e8c09022e 0x1cdc0738c1b005e 0x14fc3c588030e8e 0x214a064c01d016e) (w 0xbc28e80c901e6 0x2bac43480c081cf 0x165a079c0b70a5e 0x154c65b895d09da))) (q (q (w 0x15042af81151166 0x3cc06388b11132 0xfc407389c3028a 0x220c28a83310602) (w 0x22bc4298aeb0182 0x14fc51186250f56 0xa743b184a90dda 0x3ac41787f9016e)) (q (w 0x147400e8e7d0192 0x2eac1cc40c7805e 0x1934214856706ee 0x23a429e8675049a) (w 0xcdc07b88b11132 0x36b41fc8301065e 0x3ac06385110f6a 0x39f457580c1105e)))))) (q (q (q (q (q (w 0x22b4407802f0a3a 0x1d1c39b80c9115e 0x14fc3c58a231006 0x2ec2017c01d016e) (w 0x2fec24c40b78472 0x2bac06d8c5b16fa 0x8dc18f40c7805e 0x30411b8ec28193)) (q (w 0x7441780690ff2 0x1584005406995d6 0x2ebc404885501b7 0x9644c140e7830a) (w 0x1fdc079c01103ae 0x26dc11b8d7914f2 0x3de01786770362 0x18c208ac2b11485))) (q (q (w 0x167425d84af0936 0x303c2a8895f1a5a 0x19dc2958b5903be 0x2bac060802f003a) (w 0x2da08bc0690a22 0x27fc57580c10cee 0x144457580c101ee 0x2d740b140b780d2)) (q (w 0x7d457586770232 0x7ec100882f0cda 0x30427682f70cda 0xbc3ea806915d6) (w 0x2f7c09f89d081ef 0x1ac39e89391826 0x30411c882f04fe 0x1f543fc806915d6)))) (q (q (q (w 0x144405b8c59005e 0x16c119411d80d2 0x704121827f1a3e 0x29340c0821f0336) (w 0x38ac56b87a7105e 0x20b44c48cb71c8a 0x1c1437680b701ee 0x20fc40184a90d4a)) (q (w 0x22c4429880f115a 0x81433b8117023a 0x7473e8aeb0182 0x16e03485110ff2) (w 0x16dc4aa8057098d 0x26dc5ef82590022 0x2dfc607808f0a0e 0x19dc158823f0362))) (q (q (w 0x2bac060802f003a 0x17a02bc0690a22 0x31c57580c10132 0x1fe401780570faa) (w 0xeca047c06900b6 0x2b8c5aa80b78762 0x293454b821f1166 0x1a9437686a7105e)) (q (w 0x20b407588030952 0x203c456883f1162 0x31c65b808f10a6 0x18cc04c80570faa) (w 0x2bac060802f00b6 0x1fe400e8e7d00d2 0x1fe42768b7880af 0x4fc5e3405b80d2))))) (q (q (q (q (w 0x105412c80f1011f 0x8dc0b2827f0022 0x2bac06087f9105e 0xbc02d86e700d2) (w 0x266075851c80b7 0x2bac0608695063d 0x31e02d805700d2 0x33bc5f1847b0189)) (q (w 0x39f42888c350a3a 0x1a402d8057003a 0x1d940d4869c818b 0x100c10f827b0e62) (w 0x1a94376822508ee 0x170401483010492 0xcc424588030952 0x20b44c482e10132))) (q (q (w 0x20fc4578883116e 0x32dc0628853101e 0x304017805b018e 0x1a4288849f15d6) (w 0xa602b801d1cfa 0x59400882590a3d 0x304575891d005e 0xa44178aeb0562)) (q (w 0x3244174029863a 0x15c57580c10052 0x17ac76381088053 0x7473e86770476) (w 0x11ec0b78baf00b7 0x14b473e8aeb0182 0x33bc61a882f005e 0x1e84401873717c6)))) (q (q (q (w 0xa414e87630c4a 0x15c00e80690a22 0xa4c11b8a788133 0x22cc4dc8dd70336) (w 0x3042c4860f00b6 0xcc4017852d15d6 0x38202dc01d1cfa 0x11fc171837d0746)) (q (w 0x5b407180e908ee 0x16c1f883010152 0x1d8c2038099115a 0x189414e87370f42) (w 0x2f8c61083311006 0x20bc18e8c3519de 0x1a428880291cfa 0x5d202dc057003a))) (q (q (w 0x391424583010482 0xcc4305847b1312 0x30d428e8cef17c6 0x7473e802f00b6) (w 0x1a428880290a5a 0x8dc4c0405b80ae 0x24740088677010a 0x30401782b10f62)) (q (w 0x1542042c06915d6 0x31601780998b76 0x1f24068865d0be9 0xfc42a883c90c1e) (w 0x214c72282e10602 0x14740628cb700be 0xcc431287ab010a 0xc744e18cef17c6))))))) (q (q (q (q (q (q (w 0x14b402d87f9105e 0x7473e80570052 0x1a4288802f15d6 0x22470487de803b) (w 0x76c5918ee9046e 0x2bac060802f0cee 0x74417831d00d2 0x14a427e875c803b)) (q (w 0xbe170831a8053 0x18a02bc1330e51 0x74595405b8b92 0x18e00e8d7c80bf) (w 0xb842e08c0704f5 0x203c42989890d0e 0x206444380791e0e 0x1bb409a851d01d6))) (q (q (w 0x14fc3a083bf0952 0x39f440187370d4a 0x7460b40698012 0x26dc0794085903a) (w 0x6c40338d790fee 0x2b52033c23b0b92 0x3bd41e54089803a 0x31636886e08183)) (q (w 0x7455c40c784a2 0xf4c0cd846281e7 0x308207bc01d0aba 0x42640e8cb7005e) (w 0x3c9208bc43f1b89 0x315440c411d811a 0x74597412d8692 0x53e02f8b8a8293)))) (q (q (q (w 0xcac10780d90519 0x904701881d1c76 0xa4c17e83030e02 0x12a435886d3030a) (w 0x364081830082a7 0x2cf4290818707ea 0x17f20b1c0091cfa 0x3a415d84fd1d2e)) (q (w 0x8b419582a9041a 0x54c0b1881d1c76 0x22b44078e7d0a76 0x1ac43698705030a) (w 0x7ba0a9c0090952 0xdcc0a9851d01d6 0xefc227834d0afa 0x1ac439b87470f16))) (q (q (w 0x12a4401853f0fc2 0x270c3da80bf07f2 0x61473e805f19de 0x19320a7c14f0012) (w 0x5c43a580190086 0x364271824f0602 0x61c1f183f50bfa 0x12a43588b3d0a42)) (q (w 0x1d1c22783a5180a 0x4d43f083f91006 0x6423b80268087 0xc04444817106b6) (w 0xe9425486b10656 0xfe44018747089e 0x12455240198fc2 0x3a4071892f041a))))) (q (q (q (q (w 0x2074116801902da 0x1e2c2278043074a 0x14fc3f086d30e8e 0x61429d84a91006) (w 0x2473e83f902ee 0x203c61a89c30772 0x660c288b3115a 0x1cdc046893f07a9)) (q (w 0x113c375881d06e2 0x3ac31b8e0b09ca 0xfe400c851d1312 0x30d43da882f017e) (w 0x61473e805f1386 0x740a785d50012 0x1acc1f2818e8033 0x15f405d80e90006))) (q (q (w 0x1ac41df83e107f2 0x2473e87470952 0x332001c8030e6e 0x5ec28e80eb110e) (w 0x1d1c1df80dd0006 0x12a440186b10e6e 0xcfc404853b109a 0x2473e83f9106a)) (q (w 0xe3fc815510a2 0x217c429847b0181 0x742ea80091cfa 0x1cdc3a382a106e2) (w 0x2473e833f1006 0x17c42d800310a2 0x252001c01910be 0x746c140198bae)))) (q (q (q (w 0x14d429b85e4804f 0x2560398cbc8087 0x207418885d70362 0x30841bc8453069a) (w 0x4d40048e7d19de 0x270c04488030e8e 0x1c06140c18f6a 0x90471587390336)) (q (w 0x2624254848b0dda 0x147407580030a56 0x2eaa061c0091cfa 0x1d6c3a884e30a4e) (w 0x1e427984fd0846 0x2064443834d00d2 0x308436483bf0176 0x33bc4e180bf101e))) (q (q (w 0x147407587f902aa 0x1cdc25486b11cfa 0x14fc51188030e8e 0x30c001853b0012) (w 0x1a63da81850182 0xfb200cc08d0031 0x1ea42d4847f08ee 0xb740d6856d1276)) (q (w 0x213c18d821305fa 0x1dfc00c881d03a2 0x2fc4568c210c4a 0x270c61a882f1166) (w 0x2473e805f0a76 0xee40c081850006 0x2ee044806904de 0x207403b819d0db5)))))) (q (q (q (q (q (w 0x38ac0cd8017012a 0x2064254848b0dda 0x270c05f88ad1312 0x39f428e80eb030a) (w 0x1a405d85d50012 0x25602f8cfc80d3 0x175409640bb80d2 0xfec06340c1803a)) (q (w 0xc6c0b68265089a 0x9bc01586b5109e 0x1b4c0048e7d0a76 0x200c39b84a90d4e) (w 0x1474075812c8187 0x2024429847b0186 0x288c42c85d510a2 0x740048e7d0a7e))) (q (q (w 0x20d442f80bb0112 0xe0018069067e 0x19e2034c4f30d8d 0x18c40e40bb803a) (w 0x32dc17086fa80c7 0x32da061c4cb087e 0x2f7c27683570dc6 0x31e3fc831d0996)) (q (w 0x14744c480eb0be1 0x4b600e8c4881bb 0x22e208dc0350235 0x1fe40c284ed02f2) (w 0xc26589c3186a 0x66c711802c829f 0x20c0f289eb0606 0x14c40778dc5103a)))) (q (q (q (w 0x1b4c31287a1030a 0x39f2077c0090952 0x37600489c301ba 0x20c0a9c22d03c9) (w 0x3bc4598b3d103a 0x3084677818501ba 0x270c61a87f9105e 0x3be0448531029e)) (q (w 0x347c7398025184d 0x27ac112819b0aba 0x14c40bd8aa9125e 0x12a43698859106a) (w 0x49408540258b92 0xccc0668885056e 0x33dc30583f107fa 0x200c39b824b01d6))) (q (q (w 0x33600e80091cfa 0x33428e80251a81 0x39f43fc882f08f6 0x2164429884d0012) (w 0x202442a883510be 0x224001853b01de 0xf41c48010804b 0xc3469a40cd924e)) (q (w 0x103419389710aee 0x3be00e813f17f2 0xc9c38f840d019d 0x57c1a082db00da) (w 0x1b4c06180f702c2 0x207431284a90f56 0x1754298801901e2 0x344610831d1386))))) (q (q (q (q (w 0x39ac400813f15d6 0x743fc803d105e 0x30d4012800301ba 0xc6a067c1850112) (w 0x58449782db02d6 0x2074068813f045a 0x1b4c0ab80191002 0x22cc25480dd018e)) (q (w 0x61440788ad019e 0x30d43fc882f1842 0xf40448aeb1386 0x3ba00cc003004a) (w 0xb6c18d40cf8f72 0x10e4104816901bb 0x1cdc07b83290682 0x5ec25488030da6))) (q (q (w 0x2473e85d50a62 0x47415b881c81df 0x1474067824b10c2 0x39ac60980d101de) (w 0x2bac3fc882f08f6 0xf429880091cfa 0x20244258003004a 0x216442f883510aa)) (q (w 0x7400c88530112 0x1fe406880ee819f 0x212c01e817f15d6 0x217c23d85310e36) (w 0x2a4a077c85310b2 0x176c65b860f09da 0x66c2ab855f0016 0x208c1a480f90ff2)))) (q (q (q (w 0x11ec37687a101de 0x1c6c73e84a90c4a 0x217c42980cf10b6 0x644048855106a) (w 0xc29880250baa 0x17c47040198112 0x3343b98a9e804b 0xa066c03d081e)) (q (w 0x9601280cf98ee 0x1382077c0271039 0x134c2fa85211756 0x36d423b847f0d7a) (w 0x9040d68267094e 0xbfc18182270e3e 0x38ec0f289eb044a 0x14ec2e48067103a))) (q (q (w 0x1eac4568e7d04de 0x2425486d30c4a 0x207471d815280cf 0x288c03388b3004e) (w 0x30840c281770a7e 0x22424f89c3105e 0x9e01280030032 0x1b6c3ce856d0c3d)) (q (w 0x2064443807909fa 0x1a9431287a1057a 0x122c12182491006 0x415481aa80cf) (w 0x313c34b87310d82 0x189438185c10462 0x19a000c8030e6e 0x17c459800105c2))))))))) (q (q (q (q (q (q (q (q (w 0x122c35082431c56 0x203c4568989053a 0x33bc0c2851d01d6 0x9c0048e7d1386) (w 0x64001849f0a76 0x2052000c0cf004a 0x1b9a012c1910dca 0x252013c01d0296)) (q (w 0x4fc3fc40678002 0x148414183711bba 0x3340bf84150f62 0xac0e88067007a) (w 0x20d40018019004e 0x9e000808910b2 0x6dc0e885210505 0xf2c735881d06e2))) (q (q (w 0x742ea8859023a 0x153c09280c08057 0x33dc1f880eb0006 0x39f423d88030e6e) (w 0x208c42f88530012 0x74000802700ce 0x18d40ee85e28007 0x21842d3800b06b2)) (q (w 0xa64015885b0006 0x33dc1f8833d0546 0xd2430587ab0e6e 0x202400c86251006) (w 0x22442c883510aa 0x11ec41787f900ce 0x39f4075885f10a6 0x401388230012)))) (q (q (q (w 0x17540468af48003 0x1b244504003803a 0x9e1f880d48033 0x12aa015c01d199d) (w 0x7457b4067803a 0x494262833e811b 0x13b45fc8027003a 0x49419f81270fe6)) (q (w 0x288c14e89d5106a 0x7f2013c01d0a7e 0x49c15e87070846 0x741e94095826a) (w 0x33600e8a488183 0x33e29c85370bd1 0x101206ac01f1b19 0xcc41df868b01d2))) (q (q (w 0x1d1c39b86a50c86 0x3a40b840f79006 0x138c3a5864d0072 0x14f41f183f5049e) (w 0x2fac458889911d2 0xdc41d280f719de 0x1a943a389d50542 0x5dc401829d0fc2)) (q (w 0x20fc0008be30a5e 0x614456880f186a 0x2fc0048e7d07f2 0x9a201cc1850f6a) (w 0x1fe2085c47f08ee 0x279c2f3414b822e 0x11fc394414f8556 0x5b403f80790e92))))) (q (q (q (q (w 0x2473e844f05c6 0xc0423f8bcc80ff 0x135403f84a10152 0x1a9439b83bf09ae) (w 0x39f419888030e8e 0x171c0a741538012 0x1d940e681530032 0x1ed40a58cb705c2)) (q (w 0x18943d588ad101e 0x61444188030e8e 0xdcc25c862a8033 0x1e8421d82ab07e6) (w 0x1d6c40187470c4a 0x2a20a5c7150f32 0xea403f84b90942 0x1d1c39b875b0296))) (q (q (w 0x52e0048e7d1006 0x2b941bc83a900fd 0x54c1ee869282c3 0x584294814b05c2) (w 0x64459856115a2 0x2473e88830662 0x614456880f0f6a 0x1d1c31287ab0e06)) (q (w 0x6614e87631006 0x14842f483bb0d95 0xfc42ca85010c1e 0x161414e87630f42) (w 0x7340a784d509ae 0x1eac40187470eca 0xd5c185414b8c4a 0x113c1b8804906aa)))) (q (q (q (w 0x53c26b84d50296 0x18943d580090b0a 0x7341dc88030e8e 0x4220a5c01d0eca) (w 0x9040e6814b0dde 0x32dc17082c50eca 0x1fe42ee85cb022e 0x614456882f0f6a)) (q (w 0x30d400c84a90d4e 0x11fc315411797c6 0x138c3a6870f0a4a 0x113c15584230752) (w 0x2b420a9c5610297 0x17441e583290fde 0x39f40a98371003a 0x1e840c281770012))) (q (q (w 0x1d8c40187470c4a 0xc643a74153853a 0x1e840a5416389c6 0x52e40187470c4a) (w 0x5c439480171371 0x5e223847f088a 0xfc400b807511ed 0x58a00bc8ad101e)) (q (w 0x58a03ac47f08ee 0x23dc0c5842b065e 0xdfc00b843b00ea 0x14b4458814b06ee) (w 0x22b40bb8e7d02a6 0x1a9431287a1030a 0xa743b188030e6e 0x2f8c61a85610012)))))) (q (q (q (q (q (w 0xc0c52740178002 0x1d647b86830cae 0x52e03a847f07d9 0x18e461085d1029d) (w 0x135c26a814a829f 0xb843b281cd029e 0xee408b88b3002e 0x1e843d587470032)) (q (w 0x39f431288030efe 0x1ed401c81810012 0x30d441f800117c6 0x5e0c280bf115a) (w 0x1d241bd80e900e1 0x200c3a3840702c2 0x39f41fd829d0ec6 0x109c03a40198012))) (q (q (w 0xf741ec86e309c2 0xe631287a10efe 0x20bc3fc80591e91 0xe8c1484071824a) (w 0x1d24171847f08ee 0x1d60048e7d0072 0x19d42fc83bb0129 0x184406180531132)) (q (w 0x1d8c31287ab0f42 0x1d4677829d13aa 0x5a40b58071196e 0x127c5f1880f115a) (w 0x14e0c08177030a 0x2564b0852d0b11 0x102c40084f9064d 0xf4417831d082a)))) (q (q (q (w 0x183c04a40bf803a 0xb8431287ab0bea 0x14c05f84c30996 0x33bc09285cb13e2) (w 0x5ac0388cb700ea 0x30d440788ad02d2 0x5dc0c2849f17c6 0x14e00e80090302)) (q (w 0x14bc0b98b6f1841 0xea42fd4095996e 0x1a7423f8477146e 0xe44009844d1162) (w 0x130c262880107e2 0x22cc06380950c96 0x1d4677803d00a6 0x5ac0388cb705c2))) (q (q (w 0x60473e812502d2 0x18943d5849f02ee 0x2f8c00488030e6e 0x22b440787f9186a) (w 0x1fe2009c01d030a 0x5c0bb80591b8a 0xf641394053830a 0x5c4443844b00f2)) (q (w 0x1cdc35280091cfa 0x2002038c3dd1006 0x32fc25f80758236 0x5b417183710c7e) (w 0x22646ab807101b2 0x203c41787f915d6 0x6140bb8059115a 0xcc414e876315a2))))) (q (q (q (q (w 0x740048e7d17c6 0x1d6c2c2852880e3 0xf645d384b91522 0x12fc0a18801006a) (w 0x112c03983f10a9e 0x1cdc35281710e92 0x2b444178aeb1006 0x39f4198829d0ec6)) (q (w 0x743fc864b0012 0x13f41be8528812b 0x11dc25c86f70eb6 0x38c17183d902de) (w 0x1c404a816d01d2 0x14c4598ad10a42 0x1e8473e88830662 0x1d8c40187370c4a))) (q (q (w 0x30d45f18009053a 0x20fc00988ad101e 0x6140bb80590002 0x4644004053802e) (w 0x20bc3fc8aeb02ae 0x32dc02c8053007a 0x14e00b818502ee 0x112c03c847f04e5)) (q (w 0xcc40b88749110e 0x162c2d08c2080b3 0x1640b682e306e2 0x1c1c2f483ad0b4a) (w 0x2473e852f0c22 0x1cdc35286250f56 0x1660e68be31006 0x1e405c84fd0841)))) (q (q (q (w 0x1a940b888870896 0x16342bd40718e6e 0x1c84395838307de 0xb8c1d1804909fa) (w 0x1c40b680e901c6 0x39f4198803900b2 0x200c0bb81810012 0x203c5f1829d0ec6)) (q (w 0x1d943808185115a 0x1bbc571403985c2 0x132c4008e710212 0x184438381570bd2) (w 0x195441786250f56 0xf41708765039a 0x4c029803919de 0x127c0c2883f186a))) (q (q (w 0x12600e80170002 0x20bc6c68de50211 0x200406c808e80b3 0x164039808b02e2) (w 0x242e589f1017e 0xf441787f915d6 0x192c0ab880080b3 0x12402c88b3018e)) (q (w 0x73401c8cef007a 0xb8438087650482 0x22b400980530caa 0x20fc61a87f9101e) (w 0x1a9400b849f030a 0x4e00e80011006 0xf5c054801900fd 0x2473e847b01ee))))))) (q (q (q (q (q (q (w 0x5e40187470e6e 0x7442981571375 0x5440f085ec8033 0x158403b8baf103a) (w 0x133c33785030abe 0xcdc1f9808109a2 0x33dc0398329065e 0x3ac03d88190c16)) (q (w 0x5c67780191046 0xa743d087370e8e 0x214419f86251006 0x442b88551012) (w 0x217c429847b105e 0x5e0048e7d0026 0x14744dd83051a81 0x11ec4178aeb0c16))) (q (q (w 0x310473e885f10a6 0x371201cc01d0012 0xe43fc404989da 0x207201cc0130002) (w 0x3e40d2805380ce 0x39f44178857106a 0x400c88230012 0x35a02cc3290026)) (q (w 0xf4c42c881d00e6 0x742e587bf00ce 0x10941f3866e80cf 0x216c07385610d9e) (w 0xcbc67b805900ce 0x1cdc35086d30652 0xa74254860b0f42 0x215c41a86251006)))) (q (q (q (w 0x217c429847b105e 0x208c00b80091cfa 0x4c00080390032 0x4e31483268003) (w 0xd8a00bc0fb08bd 0x2a4a00cc01d0286 0x35ba01cc5f90c1e 0x16641f88b91236)) (q (w 0x792033c5f715f9 0xafa038c92f1836 0x69407c407982d6 0xa60cb802880ff) (w 0x5ac0d289530f99 0x2060048e7d01d6 0x23e00480db1cf9 0x25612682450969))) (q (q (w 0x183c67b851710fd 0x8a436e40a987e2 0x5ac05a875f04a6 0x2fe00e86668173) (w 0xa407680510601 0xcc4770846108ca 0x12a43768585034a 0x1eba014c29d0ec6)) (q (w 0xf2a061c5a709be 0x7426240c7803a 0x36e00e84c881af 0x281a071c01d07a1) (w 0x7459640e7803a 0x42600e864a81f7 0x346a08bc01d1ad5 0x746c04119803a))))) (q (q (q (q (w 0x52e00e8e6a8237 0x2f20a7c01d1545 0x741f540bd803a 0x24e00e809282a3) (w 0x1f1a02ec01d00b9 0x740a34153803a 0x40600e8100828f 0x23320b0c01d09f1)) (q (w 0x740894165803a 0x59e00e8af48227 0x4aa032c01d00c9 0x740d7412b803a) (w 0x7600e8b0c82d3 0x1f820b5c1b913e5 0x174c40e416d868e 0x246048881c82df))) (q (q (w 0x207204dc2050135 0x29a440e41758bb2 0x5ee10281b682f3 0x1e420bfcd451039) (w 0x9b440e4181840a 0x5460a8881c8307 0x21e20c3c2050375 0x814512418f840a)) (q (w 0xae015881c834f 0x5920d4c21b1039 0x7e440e4165840a 0x6b62b9881c8357) (w 0x20720d7c7c31039 0xd0c40e416982d2 0x6ce526881c8363 0x20720acc1591039)))) (q (q (q (w 0x32440e4115822a 0x47608e881c8193 0x39f2001c0031039 0xfe414241b78012) (w 0x15e4009864e8373 0x38623f80e08027 0x188200dc4650035 0x9ac076864d0f2a)) (q (w 0x119409c83990856 0xfe44e7827704fa 0x214412581a502da 0x195441a880910ae) (w 0x1d1c25486ed0a7e 0x4e614e89d51006 0x5b629c85330bf1 0x23120ddc0ed0c99))) (q (q (w 0x2cc034416b82d6 0x10400a819303b2 0x2464506827704f6 0x3ac200ac1a50ebe) (w 0x92c50682dd033a 0xaa400a88411022 0x7346954069845a 0x2ce2e8822d1232)) (q (w 0x2104408824b1d61 0x1a414d82950166 0x189438186550b0a 0xdac25486ed0da6) (w 0xdc409c829d13aa 0x6dc2e8800916b2 0x18cc031852f16de 0x982059cb8b0002)))))) (q (q (q (q (q (w 0x11cc5fd829301be 0x37e0db88050dfe 0x62209cc1a506d1 0x37c2af81390f9e) (w 0x2cc12a80e70a42 0x18c000826f063a 0x8b400a40b38012 0x9f40dd8696802b)) (q (w 0x2d8c125846502da 0x64c00a829b052a 0x6943af89190082 0x3ac200ac22d0b0a) (w 0x92c034829b052a 0x5442088111176 0x195400086330b0a 0x6c5064015836e))) (q (q (w 0x22fc42287811116 0x9bc67e8015102a 0x1bb436986250e06 0x18c14e89d50952) (w 0x33ba00ac0b3036e 0x6dc14e87631dc2 0x9bc12a85211b46 0x954290816b0002)) (q (w 0x1d8c0db80b3002a 0x41378063053a 0x1ed409a8600802b 0x3f200dccb7036e) (w 0x169410086810996 0x7340928183187a 0x7141708e830f0a 0x5bc00d8b6f19de)))) (q (q (q (w 0x544e1824b196e 0x1fc4e1401b8a5e 0x12a437681b717c6 0x24b43df401b8036) (w 0x11a020cb6f0a42 0x9f417282af0576 0x214c07584a31c56 0x14fc0db880910aa)) (q (w 0x69425486ed0da6 0x1b6a034caeb020e 0x1d7c0e7829b00fa 0x8b437282a9058a) (w 0xb8406781851166 0x33bc02087b500d2 0x270c65b81a50052 0x6c00a863317c6))) (q (q (w 0x18943d58703036e 0x1d8c25486a70da6 0x560318001053a 0x6e5fd80671e99) (w 0x56044808d0029 0xa607681a304f9 0x4e5fd80130ca5 0x132020c22d0bc9)) (q (w 0x7ba026c85309a2 0x70c21782af0262 0x3ac07c8ad70322 0x5b40db84a90dda) (w 0x185c14e89d50496 0x17f41fe85f90c22 0x92c14e89d50a46 0x226c01c4069836e))))) (q (q (q (q (w 0x29b43da8069196e 0x2bac291824b020e 0x6dc6108be31386 0xe600a829d13aa) (w 0x1a6167898516d5 0x4aa03fc0ef0071 0x1fcc276866b0c1e 0x49c1ba886105b6)) (q (w 0xb7c0e888850e3e 0x215442d88590496 0x12a435388351012 0x92059c01500fe) (w 0x6740ea40cf8326 0x9e437282dd01ca 0x744442871f007e 0x5b43698c2100e2))) (q (q (w 0x92c014829d13aa 0x6dc00a84a90dda 0xbfc03c4029845a 0xa446588850e3e) (w 0x2cc06789c30496 0x5403f84a90da6 0xa413780988053 0xfc0bc80ba807f)) (q (w 0x15e406f40798002 0xbdc3968b7d09e2 0xfc0a4852c80ff 0x1d5a059c0150002) (w 0x33f41cb830704e2 0x2fcc0ca82430166 0x16941d386d705b6 0x1c0c3538a231ade)))) (q (q (q (w 0x1894254853f0506 0x148403c8c2103a2 0x5432a8001007e 0x20ba01fc9c30052) (w 0xca4620805380a6 0x6dc429851b0c16 0x102c22040798012 0x2ce2fb84e7092a)) (q (w 0x11e41a440038006 0xddc17281510d1e 0x18e443f83f306e2 0xcfc2688be11542) (w 0xa415380030f6a 0x6dc42580010c66 0x30c3f988030e8e 0x21644e186250f56))) (q (q (w 0x216c01f8861002a 0x20bc429856900f2 0xb7a001c8531a82 0x216c4e188551012) (w 0xfc430801510b2 0x146431c40038006 0x308465b8baf05c2 0xa541218ad68177)) (q (w 0x22cc57188b9016e 0x1bb405d880f115a 0x2de0db8c210952 0x2ce2ea80b302cd) (w 0xfc0008633016d 0xc00a80291386 0x1d8c29183ce8007 0xa744ea824b02da)))))))) (q (q (w 0x3a540e58bda8053 0x86442b8a5904d6 0x27540b687631012 0x4a40db403f853a) (w 0x2f8a05bc9c30496 0xbf416181930052 0x270c12580b7007e 0xc2ee84a90d4e)) (w 0x308400086330caa 0x9bc2968099002a 0xc02f8001002a 0x53))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031802),(1,16107651127),(4,215),(5,2535600816101957642313832660918306),(9,76473745609617679786115225),(10,15772106807),(11,8486470661088258187378),(12,986401031759044747),(13,75264524520495183090098290),(14,986399382491603083),(15,1058466318552809536),(16,14161666199),(17,136903090692231),(18,11142914320168420458531),(19,76471420797393502850252827),(20,16980066359),(21,113812742193198),(22,931007081019790585770514645048),(23,4612167939325604257818),(25,69519949675059811975553046),(28,126456320385079),(29,76171182126839191988600874),(30,14698537099),(32,13577312604388730609711),(33,202317723639856),(34,58830448975883),(35,1360118426701742121),(36,139104395944093),(37,12550758446),(38,65893319920805891422216256),(39,792727552393306248),(40,7261870192064704909931283600498710),(41,13893156910),(42,8539508527287539113596986302324758),(43,2028466291749516060052333485318150),(44,7342856270845887615960061817126959),(45,76473450479741743960539250),(46,130855776641163),(47,1974503),(49,1925166),(50,1071970524526157963),(51,1121513417552896114),(52,626472923591311218183000047731),(55,16980516919),(56,91282533294832968266014734),(58,64383085109611325142737034),(60,126448132612142),(61,8539508527291191690521321964757014),(63,76473745609612179744374839),(64,11437445228900825554971),(66,1974318),(68,1925351),(70,1974507),(71,309521583996816497659385143330),(72,113809051148334),(73,1117019163707097185),(74,2332742053813524032056022133964806),(75,11879456814),(77,927820147581829167),(80,1121520566727778418),(81,616566986126441775570374238322),(82,940910601039015796981992521788),(84,6937190738843570300980365139566647),(86,963884132261617799),(87,132503030603822),(89,5050891985803742230981981676617842),(92,155187536750724195991436477460611879682075),(94,1035928528602734689),(95,1695790),(96,130855776862350),(98,1382630926407843855),(99,130855776895174),(100,1058472368484261934),(102,1974479),(103,1360219033223684131),(106,1058466322847776832),(107,120960977551514),(109,120410617757850),(110,851239157404917786),(112,20106601897586841973482080276253327366),(113,130855776895118),(119,1892398),(121,1925327),(123,299616249924855636294883729442),(125,8781704141259211899078),(126,120958896783500),(127,93700901424902235555815474),(128,102816619053134),(129,2028456387322359838346022978994186),(132,990912325082046578),(133,4237642504136567911247601883830631175876452386),(136,9187316318854502883443),(137,8080637785666051260531),(138,9187518980838405644334),(139,990912328639144093),(140,986399381686542483),(141,71939720325195463675461770),(142,1085481320187043886),(143,139100771532939),(145,1071959525383323694),(150,1071983718800376009),(155,616567892599378012461369319538),(157,222846737750257574251306500102),(158,1139513522344140947),(163,1053962723153895571),(165,127007485730951),(166,2028481148239097821214444146147354),(167,986399382491603098),(169,8080637785668265795699),(171,1695879),(172,1085458779393286190),(176,1085481323139833991),(177,307039356430458417006519058460),(178,1071983169044275247),(180,824250549150687278),(184,157231907782670),(185,4612231017211802509372),(186,16040714286),(189,71939609680754869359657007),(190,16175194158),(191,968374537145081902),(192,8486340044604436275247),(195,126455045472303),(197,1540279456911474758),(198,626470506440742852513202978930),(199,126455045496879),(204,1819509228529057826),(208,11437526317883373985814),(211,9187564043226314096687),(212,1080966727187955758),(213,8486434621845811585070),(214,932341891030114350),(215,9334894775041994407982),(216,76169226321550234052173870),(217,1450030),(218,8338910223695779127410),(219,86),(220,75259875432023017860251670),(223,47834259308599),(226,16106774592),(228,522480784801194034),(236,1342130966965346314),(267,66498779098929819039178891),(273,6936818031167041331340),(279,113809252540550),(282,277328794306833002862936866832),(287,1121523313090437255),(297,11289920815357093109778),(299,102816619585650),(300,100617327632498),(301,102816350888050),(321,58830449360938),(334,420),(336,12765664862997775466522),(338,842273747042017394),(339,113809185431598),(340,11806425149670160793647),(341,1558296054712582170),(345,31435871731116144759070767),(352,8855495621699070337088),(355,170161290326085189071339062072786997805090),(357,102816686727334),(358,103371201177185291808202822),(369,463918595677175822),(372,1558296054712647706),(373,886401642377635721902182555727),(374,307039355139028688265290203164),(384,47834259308566),(388,4612203991214515216463),(391,1396214294466838550),(397,481918149437284378),(398,195),(405,1288072927291588630),(410,2028466291749516073565333940879375),(414,63473070155292609173970966),(424,963883583378350214),(430,842258351462817856),(437,1666451723256750181),(442,94909310897861863928119343),(479,104584702257691367991533587),(497,4612231017210795745367),(502,30226687643573136355033104),(522,120410684416114),(526,1058448728984363123),(539,4612167953621134778447),(541,50583642456090),(542,1597586),(543,16980517085),(549,1540278906820018198),(551,1558295504352788506),(553,3948013107173992554522),(563,199018786078797),(578,1139527816330846322),(580,11585037213481465954351),(581,30790016974870),(596,432),(598,424),(600,1121496922798055538),(601,113643491678320666228826199),(602,264949393471234821048244518918),(638,1841990940500246534),(639,563013731606028348),(640,124258908258418),(644,12322888959833657655343),(645,1540294300318351379),(646,3357699279667998572614),(654,1490998),(659,194621209362531),(660,194621209395299),(661,129208120270962),(662,15705358563),(663,15436898419),(664,15705333875),(670,1558304301049856011),(671,416),(677,1139547609016713330),(678,134155586650226),(695,931039717331005828323848421448),(696,36271648864101102147403810),(698,563013732679770189),(702,1558295504352829451),(705,927803650947276815),(707,1032479775976032704315389599826),(714,134154512908402),(719,517972787932479526),(721,7158178972145177116786),(726,134705409581170),(731,124808731189362),(733,139104933027954),(735,12765664863547799822362),(737,1693419987324829752),(738,9335151492319476727965),(765,1837523629186318408),(769,517973337956999210),(770,1017928977057505394),(771,9298276030116244635762),(772,842273746773524594),(773,48384350666807),(786,413),(789,931043344219167655751412547668),(790,124259109585010),(796,563012083009683516),(801,4243215057748501389391),(803,124259378307186),(812,1071983716048068679),(813,4612203994514123972650),(816,6899902032168378056819),(820,48384350765078),(831,1139547610090455154),(837,103367400792108542871592982),(840,842259452384034912),(844,282280554242613596177530372114),(845,1824007879146037254),(848,3449143),(849,1400676665629884454),(850,3514655),(851,3547451),(852,309519165923766794971811274812),(853,166029410197518),(856,3547423),(859,1787984031137464354),(860,31133529438104464922918922),(863,1099002566443196530),(866,103914385932384),(871,544999334170386520),(872,1823983689890152463),(873,3547439),(874,842274297670320242),(882,11142342363015744405542),(886,3547447),(889,28723617905),(896,32989308665882),(898,3547457),(908,13356357008817132494890),(913,3481935),(914,3514703),(918,1139547609687883890),(919,1139547609419415666),(921,3449175),(922,9335174029561080250482),(923,3514711),(924,8338910223695174844530),(927,13356005721448725102666),(928,3416411),(931,3514715),(932,463919145969901590),(939,26391433527334),(940,1504245711217672239),(943,463901001410535438),(945,3449191),(950,3383659),(956,114852565094406983399596124),(958,1116972981198831736),(961,3481969),(984,1017933924591100018),(986,1785946),(998,463901001343385614),(999,1139547610694262898),(1007,7158178958401281769586),(1010,842273747041992818),(1013,563013732679901244),(1016,76473745587107379573063794),(1018,16376160370),(1020,156),(1024,9799024774),(1025,428),(1030,76473745488014991617630322),(1036,1745010702),(1043,6899906522572792053874),(1044,1117010367546597430),(1047,144),(1063,481917599077490714),(1070,14020088509751939129436),(1073,1117012560395837527),(1082,66498963705999737037619338),(1087,563013732679901276),(1088,886435798775101724901966872623),(1092,517963990832963606),(1100,1053968764360220768),(1140,111829881547431942942285874),(1141,1117019159009239136),(1143,9335174029561080512725),(1149,1697887849535553558),(1151,3481959),(1154,8486430115489485545514),(1167,896306371543924372040243961903),(1172,11142342370713533800486),(1178,1117024663345430617),(1181,13577348635934796931113),(1191,1139513522008596634),(1197,3416379),(1206,80273610948704),(1210,3481903),(1219,3416445),(1220,136351656443961),(1236,2941271),(1237,1035945575462789254),(1248,111230473644551594096459823),(1249,1523770),(1251,842274297670213779),(1258,3449203),(1260,1071974922706862215),(1262,1085496715363197073),(1269,11142315338119445266446),(1271,911200040096166663786538328111),(1272,8781686127410928017613),(1277,1346631267655155746),(1287,120409073991837),(1289,132506923581642),(1292,1071983720074961031),(1297,3416427),(1306,9187437916593593720982),(1325,31435871654542306642878486),(1330,1914056233065988110),(1356,16175186152),(1360,12765709902292852490266),(1362,262466865186225991416331452422),(1364,113253993013263),(1365,1071970524055822351),(1384,13208413754460270772294),(1387,1396163716999209010),(1390,74962256325246109491986630),(1393,1135039063197065312),(1396,9187564047073665368209),(1397,152),(1400,623987674079127292905855787069),(1422,12550815898),(1426,7158178974346951868550),(1441,16712081639),(1470,1139532215182966941),(1471,1121523314298642585),(1475,1035927976296177703),(1477,1966192),(1482,11142761224169368928294),(1495,16107044961),(1506,1135009920837574749),(1509,132502963200105),(1511,16643981377),(1519,995415927595483293),(1521,1884262),(1524,6789108968389319221384),(1529,11585037196439035723823),(1531,1121523315976560841),(1533,1121515617918664857),(1546,1612416766616059942),(1552,1917034),(1562,2031736),(1585,9187564032779678744770),(1595,15503941839),(1627,2064508),(1633,111225640025577860217970735),(1637,8523350638987960705218),(1653,13825351744),(1655,1687630),(1659,1540279456911474743),(1661,923334691171475592),(1662,16107814976),(1694,224308023312483),(1696,131955220553792),(1701,16175194339),(1706,1121530463741853880),(1719,13355929156955920621615),(1736,109417084343102678267068458),(1805,981897975645864011),(1813,1396163716999208998),(1814,1139541563380875451),(1821,113256140496911),(1827,109412398870107956040917039),(1832,15905988750),(1834,123617277192009961460531234),(1840,837770698042949747),(1842,15089981642828732096546),(1854,1753174),(1947,990895282651873425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577228 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3041948c151531 0x27c4631403f8b96 0xfc48240998b96 0x69414e876304de) (w 0x74442b87cd00e6 0x3084001883500f2 0x2845744079802a 0x2de417831d02fa)) (q (w 0xb8c2f580731ca1 0x33bc05b87b506f2 0x20bc5f1811d015e 0x30840db852d0ff2) (w 0x5401c800302fa 0x20418d40398002 0x1bb465b8be305c2 0x1e44e180390952))) (q (q (w 0x5600a80291842 0xe00a805f0005 0x1e7200acbdf0211 0x46c4d5402989fa) (w 0x147201cc1750056 0xac400940798006 0x20632388ee8027 0x82c36882290331)) (q (w 0x152a057c6b913d6 0xf40088259082a 0x2de2dd87f50046 0x175406080651995) (w 0x67c108400d801a 0x2bc37e80770d6e 0xc6c127824705de 0x1b4c4048027109e)))) (q (q (q (w 0x14dc29186550952 0x9e05f81d10c06 0x1b9405dc19b1cc1 0x1fe40aa8be3004e) (w 0x74403c8aeb0562 0x12a436989c31842 0x45c580bf01e6 0x4d406e8874804f)) (q (w 0x2df403687b500ca 0x17545fb801300d2 0x2405f8001004e 0xc7457580790ff2) (w 0x14c461089c3105e 0x2ebc02c401381e6 0x30840e885230cb6 0x3cc29f8a231386))) (q (q (w 0x38a013ccb7017e 0x4fc5f4815f013e 0x2f7c40080f101a2 0x20bc18e8023007a) (w 0xba02ccaeb0562 0x2fc3da804d026a 0x6dc0798c211386 0x2e2a017c013196e)) (q (w 0x2fdc01780590e32 0x32dc0138be30baa 0x14c429f8a230026 0x74403c87f90002) (w 0x270c05f80f31842 0x2dc04087f08027 0xf43d88800804f 0x10ec1fd80ae805f))))) (q (q (q (q (w 0x214c55084d106fe 0x994170885510b6 0x4d4244831b032a 0x9c65b802f0f6a) (w 0x12a44ad87410da6 0x8c2968be30a7e 0x30840e881b70012 0x20345bf85c4804f)) (q (w 0x2002017c2b10b76 0x40118aeb0962 0x19c006402380f2 0xac44178023010e) (w 0x9c03c800115d6 0x405f89c30026 0x4e066807901e6 0x4c675402399fa))) (q (q (w 0x308405d859e804f 0xcc457582b100c6 0x4c0db8be319de 0x136001851d0002) (w 0xc28e82b10e69 0x1fac3078d5480b3 0x270c02c8cb705c2 0x18c6108aeb0562)) (q (w 0x9c02680030a3a 0x60428e40598002 0x147457582b10006 0x19602c80010006) (w 0x49425280db0f69 0x1cbc65b82e10e02 0x1d24180847307e2 0xa3c14480d90482)))) (q (q (q (w 0x6dc1988aeb0562 0x160c107406986e2 0x1e6116801319de 0x142403c819b00d1) (w 0x1c8c02c80650046 0x270c5f184ad12ea 0xc28e81b719de 0x452011c0130002)) (q (w 0x2bac5c580230366 0x16600080030a3a 0xc28e811115d5 0x66c494802680cb) (w 0x33bc256897500ca 0x16400980011716 0x2e2c0448022804f 0x2f7c2bc813680cb))) (q (q (w 0x57407e8375021a 0x2fcc09282db05c2 0x35bc3bb86a70592 0x32dc29085b70b5a) (w 0x147457587f9005e 0x270c61081d10006 0x1dfc4f740698482 0x157c3da891f0eda)) (q (w 0xd4419385590032 0x1840348b7f00ce 0xa3c14480f10022 0x4c67789c30012) (w 0x169c11f80590562 0xbc65b80651842 0x2e2c01187f9004e 0xc28e8aeb105e)))))) (q (q (q (q (q (w 0x183c42e40198002 0x15e424b84cb0ca2 0x20040a1801d01ae 0x14843da83710f62) (w 0x261c723891f0b26 0x66c5ca86cd1446 0x30840e885a70032 0x33bc4e1823f00ca)) (q (w 0x32dc02c82b10026 0x8c3fc8027005e 0xc28e8aeb1716 0x56200cc31d0002) (w 0x1502011c0bd02d2 0x148c6b782251796 0x270c00c8c2100e2 0x9c5098018804f))) (q (q (w 0x2f8c284833106e2 0x288c40187250a5e 0x1b4c25688ff0a7e 0x33bc04181b70952) (w 0x645a18013009a 0xd404d40278002 0x1ed467d80ab003a 0x30840388379044a)) (q (w 0x20c2848371011a 0x12b43698723010a 0x33bc0db8be30952 0x1b419089c30026) (w 0x1fe457582b10036 0x6401380030a3a 0x28a001c001105e 0x9c3fc80030b92)))) (q (q (q (w 0x600c8001105e 0x2001c0bd12d9 0x4e15c8001863a 0x200cc04b0001) (w 0x168c000401b83c6 0x9e0a28000803b 0x2017c1410001 0xb54000403585a2)) (q (w 0x13616b80008097 0x202cc2f50001 0x4c129406585b2 0x1a612b800080cf) (w 0x2038c25b0001 0x271c000407985e2 0x21e30280008103 0x204fc6090001))) (q (q (w 0x1afc00040ab822e 0x2de36a8000815f 0xbb205dc1190001 0x4c09d40c38026) (w 0x3760918000819b 0x206fc9dd0001 0x47c00040e38d22 0x39e1ae800081cb)) (q (w 0x2076c1530001 0x1f7c00040f3963a 0x3f63f2800081f3 0x2083ca0f0001) (w 0x51c00041098352 0x4060808000821b 0x2088ce2d0001 0x209c00041158596))))) (q (q (q (q (w 0x4663308000822f 0x208ec0130d31 0x6ac000411f978a 0x49e0da80008247) (w 0x2056c0ad0001 0x4c0ec4129835e 0x4c659280008257 0x209ac2a50001)) (q (w 0x107400041378362 0x4ee09e80008273 0x209ec94f0001 0x4c05c40018446) (w 0x6408387f88027 0x2b404889d88173 0xf8408040ad82ea 0xe001877c827f))) (q (q (w 0x2440d680310055 0xc615380dc8057 0xaa048c0c9105d 0x48c1538039012e) (w 0x24441781c519de 0xae05c8009030a 0xcd2018c1750061 0xb8c286835f07b2)) (q (w 0x220c70d83310e92 0x18c458882f0062 0x203c45081b701d6 0x20b445988af115a) (w 0xae04280b90056 0x14a018c0ad0125 0x12b447f8ad10652 0xe404281088073)))) (q (q (q (w 0xc445788b71132 0x30d2018c02b00c6 0x30845f18cef05d6 0x12b447f8109036e) (w 0x30d4011882e8073 0xc4031802b0072 0x220c07b81b68047 0x22b440788a1116e)) (q (w 0x2e40188023115e 0xc09486308047 0xee4316817f002e 0x4040348127015e) (w 0x2e4031852d0046 0xde428640038056 0x1ed4677833107f2 0x2fc0db8c2117c6))) (q (q (w 0x422011c0b900c6 0xac0118085027e 0x3f408f86a88063 0xfc400c8011026e) (w 0x21c65b801702fe 0x14b4458867f024e 0x2e401888a100c6 0x42408083b900d2)) (q (w 0xac0018023010a 0x5e351827c8007 0x6fa001c0ef0005 0xb34431882907f2) (w 0x6640187371cfa 0x20b2011cd9110b1 0x3ac03d402b81fe 0x39f442f882308f6))))))) (q (q (q (q (q (q (w 0xe60ae87f88063 0x132018c03110a5 0x27ec09540538482 0x91414a827680c7) (w 0x11c368819880d3 0x11e25689750f9a 0x11c032c1cd00c9 0x9f4120824d048a)) (q (w 0x202442a81a51c56 0x3ac14e86a110ae 0x1ee5c38002808f 0x9f4372824100c9) (w 0x3ac023818500f6 0x12b44ba851d036e 0x2e2c001829d0d42 0x9f419b8094808f))) (q (q (w 0x69432d859f0aca 0x215443088591102 0x12d4610406590ae 0x83c14d824d00fa) (w 0x38ac03486e504fa 0x8b40c2804300f6 0x6dc00180eb00ca 0x25d4312877f0a3a)) (q (w 0xa7435084ad11fe 0x14e0e680528087 0x69425688ff007d 0x8d201fc00300e6) (w 0x1d7c18181c710aa 0x1962ee882f013a 0x194041803f19dd 0x9ec13e8195048a)))) (q (q (q (w 0x6dc28e80eb034a 0x2f8c001829d0d42 0x1d5a023c047007f 0x29942564069834a) (w 0x146028844a80e7 0x960c980251011 0x14d429b8041117d 0xf409880f28083)) (q (w 0x1cc092805280f7 0x1b1471d832b0372 0x19543fc8cef0f6a 0x6dc40186a501d6) (w 0xc6004803080a7 0x40a042c5750205 0xc042be847707b2 0x205c1fc8889077e))) (q (q (w 0x22ac46a88d9111e 0x200c3a387370d4a 0x9140ce80c2810f 0x2460158e2b0552) (w 0x147432a89891166 0x1bb43828177030a 0x10425486d3019e 0x24e0db86250efe)) (q (w 0xcac1df81330109 0x2e2c3da861108ee 0x245e7801919de 0x200c3a387370d4a) (w 0x21c25486d3019e 0x10414e80550126 0x147407586250efe 0x43408c4041836e))))) (q (q (q (q (w 0x38ec0138073039a 0x6145c5822d0ff2 0x156001808919fa 0x22e467783090f69) (w 0x2e2c610822d00a6 0x1040c28003036e 0xc0448cfd00aa 0x2062020c05f0a3a)) (q (w 0x2062029c0eb1552 0x3ac02981851c76 0x49400181b70a3a 0x3082020c041008e) (w 0x73408340538112 0x22cc71d822d00e6 0xc67e81850ff2 0x216158811480ab))) (q (q (w 0x7241b9842b02c5 0x494120844f0876 0x195402c804b006a 0xd61fc88030e8e) (w 0xd465b830900a5 0x8b403981cd07ba 0x33bc3da88b31c76 0xa744ea836b0ff2)) (q (w 0x5dc0c28009036e 0x17c001805519fa 0x2140c78120806b 0x30d406c84730562) (w 0x1ed407b868b0c86 0x1cdc5f18cef15d6 0xa744ea836b1006 0x29a025c009036e)))) (q (q (q (w 0x2ec01b809b02b6 0x44c076814f000e 0x9c171837101ae 0x6dc00487f915d6) (w 0xd45f180030106 0x12a003ccef105e 0x1c25486d30d56 0x10401a8cef0106)) (q (w 0x4b40a740078006 0x1d201ac5d5004e 0xc9c055840d0042 0x1fe4417803d17be) (w 0x31dc003402195d6 0x11c0ab807a8083 0x1c3fc80270082 0x2064555844e8097))) (q (q (w 0x5ea029c8030e8e 0xca409c85310296 0x175428e80eb0602 0xfe43fc882f000e) (w 0x12c0db80030f6a 0xbc069803880ab 0x8bc400800d00c2 0x55c158808100f2)) (q (w 0x1fe4417800700aa 0xa7c048403995d6 0x24d423d802506d6 0x1b4c37689d50062) (w 0x12a414e88890e0a 0x1ed43fc81550012 0x6dc28e80eb186a 0x18442ba83ec8063)))))) (q (q (q (q (q (w 0xc41ad847b08ee 0x147407580191112 0x1ed4417809d0772 0xa744ea836b186a) (w 0x6600481b71716 0x3401784ef042d 0x20bc09d822f1002 0xbe0ab8aeb0ff2)) (q (w 0x214c11682fd058d 0x5cc2ba84d11276 0x32dc30887790b4e 0x640448c21005e) (w 0x1eac4ea802506d6 0x189414e86d30efe 0xe461a8b8b0952 0x12c00480030f6a))) (q (q (w 0x286408d4019800e 0x17540bd8add000a 0xc041948052800b 0x109c1d281628063) (w 0x16fc150835b0a2e 0x3ac67b81250602 0x1d1c39b851d008e 0xa744ea836b1006)) (q (w 0xfe4004804b0032 0x61c0424039836e 0x195401c805382ae 0x2bac00c80070006) (w 0x1fe40aa804b0f6a 0x1744092803080bf 0x1474021804701d6 0xfe45c58019000e)))) (q (q (q (w 0x17c0db804b0f6a 0x64003800300a6 0x38c072403195d6 0x55c09d80bd1002) (w 0x6400386550072 0x1fe40aa804b0f6a 0x214a01cc031186a 0x184425986cf0216)) (q (w 0x158401c8cb7005a 0x2f8c5c58031186a 0x18943d587a10efe 0x2414e89d506d6) (w 0x6425486d3004a 0x66001804b036e 0x382012c0df0ff1 0xc04285818b01d2))) (q (q (w 0x2016c8030e6e 0x3ec03c822f00da 0x135c01683290182 0x14cc29e858709aa) (w 0x14fc1f18747032e 0x52c57587f91006 0x32dc30881b707f2 0x1540128c21005e)) (q (w 0x2d0c61a80410f6a 0x64003882f0b96 0xb600c803f004b 0xbe2e581650109) (w 0xf8c120813d196d 0x37c610889911d2 0x2f4071804b0f6a 0xa744ea802f186a))))) (q (q (q (q (w 0x945f1802d02ae 0x6dc00187f915d6 0x1e00c882f000e 0x14200cc1a70005) (w 0x63402d40258662 0x119a016c5c7000e 0xbe3ad81030a4e 0x1744003852b0221)) (q (w 0xe600380d48063 0x1f3a012c0250005 0xb46a0403f800e 0xb02016c8530062) (w 0x1fe4429801f0092 0x23ec2e1401f800e 0x1ac409781708063 0x150c00b8767023a))) (q (q (w 0xa8c732875d0a52 0x158401880070532 0x3ac23d8003034a 0x150c4d48cf6802f) (w 0x1d74368852907f6 0xa8c0038e650332 0xc0d280310532 0x11ec2b0801701d6)) (q (w 0x16cc21f866c802f 0x7c00b87b48083 0x2154429802d17c6 0x30d40db85851012) (w 0x1640208b8b007e 0x173c08840178ff2 0xfb200fc0070a56 0x11dc3c18cc30756)))) (q (q (q (w 0xc4159832f0dd2 0x2e1c4758a5b04f6 0xa7c456801f17c6 0x2740758017030a) (w 0x30d40db851d105e 0x1640208b8b007e 0x15a00bc0030ff2 0x19a41eb83db0666)) (q (w 0x3ac677814d0c16 0x6dc23d88551012 0x16543078574803f 0x1dc1f883fb154a) (w 0x5c417482ab00fa 0x9f412082630026 0x1a943a386a11c56 0x1ed426886f3053a))) (q (q (w 0x161467583b90072 0x6dc0758017196e 0x69442988551012 0xc28e808917c6) (w 0x2345c54013800e 0x18a009c013002f 0x1dc715829b052a 0xa743af80690d42)) (q (w 0x14740db8585045a 0x6145c3880f115a 0xc0448be30026 0x3d408b4013802e) (w 0x5e575800701e2 0x4c003801b0269 0x352c05140138ff2 0x1cb200cc0070032)))))))) (q (q (q (q (q (q (w 0x1fc200dc05909da 0x164242807f0a5a 0x6e00480070036 0x22c39f852102f5) (w 0xd40598371078a 0x645c58cfd0baa 0x32dc4178c2115d6 0x1fe400d853f1446)) (q (w 0x4c001851d000e 0x14040548b8a805b 0x33bc12080990a9a 0x2840d2802504fa) (w 0x24016852d17c6 0x32dc42980eb1842 0xa743b187330d42 0xc00387f90036))) (q (q (w 0xb60db851d0026 0x13429081cd0045 0xa4c51a40238a9a 0x2b5c1178105001a) (w 0x361208071003a 0xb6c30780e70046 0x33f431c887f0296 0x2457580191716)) (q (w 0x14fc511882f1842 0x13440db829d0d42 0x6c65b802d0f6a 0x4c00387f90a3a) (w 0x2bc427f401d90a6 0x1ce430780cb01a2 0x9042a685010c5a 0x14b45f181a504fa)))) (q (q (q (w 0x1a8401687b5003a 0x214c00d8cb7053a 0x20bc3fc800915d6 0x3ac00380130006) (w 0x122a00ec51d036e 0x15c40668295016a 0x83c0e981a3033a 0x33bc71d832b00e6)) (q (w 0x25d40c2880f01d6 0x6dc40186a5095a 0x2fec01b836e8047 0x20041c283c5002a) (w 0xf401a80b30296 0x8b42af83610046 0x14ec00c8b8b1382 0x18cc0aa882f15d6))) (q (q (w 0x61400d86250efe 0x308400387f9003a 0x127c001851d0026 0x26430780a4802b) (w 0x90467782fd0a9a 0xcc05080251c56 0x542968be3170e 0x18943d580eb0012)) (q (w 0x1d8c39986a1196e 0x740c2801b053a 0x4c00180070ff2 0x40a00ac1b70a3a) (w 0xefc1ec875903a6 0x33bc70d803b086e 0x32dc40788ad1842 0xa74399853f0e82))))) (q (q (q (q (w 0x200c35284ad0e46 0x8e5c587b5036e 0x13426a82db0c71 0x164423381cd07da) (w 0x2c4368820e804b 0x155439c875b0336 0xc01285210a4e 0x14ec2568975000e)) (q (w 0x17540a580e3001a 0x157c1b080230772 0x2e2c57189c1045a 0x2740048aeb0032) (w 0x1dfc40788ad105e 0x288c6108cb70c4a 0x6c14e86a10a7e 0x1c3fc801d030a))) (q (q (w 0x6dc28e80130006 0x472006c0150f6a 0x98c14d87390162 0x2e1c0198e2b0482) (w 0x1a8400a800d0a5a 0x614456880f053a 0xc00480eb003a 0x1c0db851d0026)) (q (w 0x1642768f368013 0x363fc8027105e 0x1dac2fd86190add 0x148439f84671cca) (w 0x1c29d833d0c0e 0xc3a00ac6250f42 0x14b45f18501034a 0x2f7c1b88357002a)))) (q (q (q (w 0xfc405580db09ce 0x2154429847b19ee 0x2461a8c211012 0x1a8429f8a2301d6) (w 0x4c001829d0e66 0x1fe401381b70a3a 0x660068cb7000e 0xb1c72a8d3d08cd)) (q (w 0x2e2c571822d0552 0x14fc5118c21000e 0x4c00186250e06 0x2461a829f196e) (w 0x6e40788ad0a3a 0xdf402286590eb1 0x1c8c19580b5019a 0x58407c401d895a))) (q (q (w 0xf401a83850042 0x6c2e4801d19de 0x68c0ce81a5170e 0x203c0158e2b0336) (w 0x3400c8185053e 0x20bc610849f004e 0x30d400387f902aa 0xa7435080eb0012)) (q (w 0x4c00188030d4a 0xa2006c1b70a3a 0x157c141862b06fe 0x66c0d1855b096a) (w 0x1c31287a10006 0x6408e827c8033 0x33f42ea80050a42 0x215440486a11842)))))) (q (q (q (q (w 0xfcc1fd860b0652 0xa64151800d0f6a 0x1ccc67b83f1067a 0x1c429847b053a) (w 0x6dc07580130006 0x1bc0048c350a3a 0x472002c6550a3a 0x684715827d0532)) (q (w 0xfec0028be3034a 0x2154429847b19ee 0x3ac0048c351012 0xc14e87330d42) (w 0x343da81b70a3a 0x9940614005800e 0x189438180030552 0x2e2a00cc80f115a))) (q (q (w 0x38ac0ce801900de 0x140c2829f0056 0x30d43fc81550caa 0xc14e86a10012) (w 0x21fa002c1b70a3a 0x2e0db800b0c6a 0x3ec1b883250029 0x2e2c00f85c9018e)) (q (w 0x3084003833d0016 0x202429f8a2301d6 0x1ed41ac84d110aa 0xca40028cb7001a) (w 0x11ec67b83f10c16 0x1ccc0048c3510a6 0x14740db8013053a 0x19c06280648017)))) (q (q (q (w 0x38ac13e8b8b0532 0x2c5f181a5011e 0x214c23d8cf707f6 0x30d4003880910aa) (w 0x1ccc35080eb0012 0x6dc28e8003053a 0x1465b800d0f6a 0x4cc34d802e8017)) (q (w 0x114c21b83bf0eb2 0x6dc0038cef1c36 0x14fc51187411842 0x12b4391829d0e66) (w 0x4c00188030d4a 0x4e40788ad0f6a 0x1ac02e80010021 0x38c03c8aeb009a))) (q (q (w 0x6c2e480130296 0x68c0ce81a5170e 0xa7c0158e2b0482 0x1465b800b030a) (w 0x1fe414e86a1001a 0x6dc28e8003105e 0x5a000c009186a 0x27c05b810f009e)) (q (w 0x844039819b044a 0x73457580070006 0x4d404184ad12ea 0x1fe441780010202) (w 0x3c000c0070006 0xc21e80008007 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h55 h59 h61 h79 h86 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577228 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u86 (R u82 Z1121 82) 86),Z2088,Z2947⟩,⟨⟨Z319,Z4104,Z319,Z319⟩,Z1370,Z2233,(R u63 Z3268 63)⟩,⟨(R Z560 u79 79),(R u16 Z1622 16),(R u63 (R u15 Z2392 15) 63),Z3613⟩,⟨(R u16 (R u15 Z785 15) 16),Z1875,(R (R Z2697 u84 84) u114 114),Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1180 u95 95),(R u34 Z2119 34),Z2991⟩,⟨⟨Z385,(R Z4124 u112 112),Z385,Z385⟩,Z1402,Z2281,Z3333⟩,⟨(R Z616 u80 80),(R u98 Z1735 98),Z2488,Z3670⟩,⟨Z926,Z1905,(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,Z2166,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1464,Z2324,Z3498⟩,⟨Z652,Z1778,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),(R u86 Z2794 86),Z3895⟩⟩,⟨⟨⟨Z275,(R Z4078 u96 96),Z275,Z275⟩,(R (R Z1286 u81 81) u90 90),Z2209,(R Z3200 u61 61)⟩,⟨(R u15 Z524 15),Z1504,Z2351,Z3560⟩,⟨(R Z720 u80 80),(R u40 (R u34 Z1811 34) 40),Z2652,Z3786⟩,⟨(R u86 Z1057 86),(R u40 Z2019 40),Z2872,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3987 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1141,Z2094,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,(R (R Z1389 u95 95) u123 123),Z2249,(R u63 Z3272 63)⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),(R u63 Z2399 63),Z3632⟩,⟨(R u16 Z793 16),Z1882,Z2707,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u34 Z2131 34),Z3003⟩,⟨⟨(R Z402 u104 104),Z4131,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1412,(R Z2299 u61 61),Z3341⟩,⟨(R u15 Z622 15),Z1746,Z2513,Z3691⟩,⟨Z937,(R u40 (R u34 Z1916 34) 40),Z2756,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4065 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,Z2185,Z3117⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1473 u31 31) u61 61),(R Z2328 u125 125),Z3525⟩,⟨Z664,Z1789,Z2623,Z3741⟩,⟨(R u18 Z983 18),Z2000,(R u127 Z2837 127),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4083,(R u86 Z283 86),(R u86 Z283 86)⟩,(R u18 Z1299 18),Z2218,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z530 15),Z1513,Z2363,Z3577⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1839 98),Z2656,Z3799⟩,⟨Z1064,(R u40 Z2028 40),(R Z2907 u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4005,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z2966⟩,⟨⟨Z345,Z4114,Z345,Z345⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3318⟩,⟨Z600,(R u98 (R u65 Z1689 65) 98),(R u127 Z2422 127),Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R (R Z2722 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,(R u98 Z2151 98),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z406,(R Z4136 u112 112),Z406,Z406⟩,Z1430,Z2307,Z3467⟩,⟨(R u15 Z632 15),Z1763,(R (R Z2539 u81 81) u114 114),Z3706⟩,⟨Z961,(R u98 Z1937 98),(R Z2779 u22 22),Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4069 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,(R Z2196 u59 59),(R Z3121 u123 123)⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,(R (R Z1495 u95 95) u125 125),Z2332,Z3540⟩,⟨(R Z668 u79 79),Z1794,Z2636,Z3749⟩,⟨Z1038,(R Z2008 u104 104),(R u127 Z2846 127),Z3912⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4092,(R u86 Z293 86),(R u86 Z293 86)⟩,Z1343,(R Z2222 u123 123),(R Z3229 u128 128)⟩,⟨Z541,(R u86 Z1534 86),Z2375,Z3585⟩,⟨(R (R u15 Z750 15) u31 31),Z1852,Z2671,Z3805⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2064,Z2912,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4019 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1168,Z2112,Z2977⟩,⟨⟨(R Z351 u79 79),Z4120,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1398,(R Z2270 u112 112),Z3324⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R u40 (R u16 Z2450 16) 40),Z3649⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1900,Z2739,Z3847⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4053,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1212 86),(R u98 Z2158 98),Z3091⟩,⟨⟨(R u1 Z426 1),(R Z4140 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1447,Z2315,Z3491⟩,⟨Z638,Z1768,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R (R Z965 u81 81) u84 84),Z1958,Z2787,Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4074 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1277,Z2201,Z3195⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3547⟩,⟨Z707,(R u40 (R u34 Z1800 34) 40),(R Z2644 u123 123),Z3771⟩,⟨(R Z1048 u22 22),(R u40 Z2014 40),(R u127 Z2852 127),Z3918⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4098,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1364 u31 31) u59 59),Z2228,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z548,(R (R Z1549 u90 90) u96 96),(R Z2379 u112 112),Z3595⟩,⟨(R u16 (R u15 Z781 15) 16),Z1866,Z2681,Z3816⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2076,(R (R Z2934 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3959,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 Z1126 86),Z2089,Z2948⟩,⟨⟨(R u15 Z320 15),(R Z4105 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1375,Z2235,(R u63 Z3269 63)⟩,⟨(R Z561 u79 79),(R u16 Z1623 16),(R u63 Z2394 63),Z3614⟩,⟨(R u16 (R u15 Z786 15) 16),Z1877,(R (R Z2699 u84 84) u114 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4035 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1181 u95 95),(R u34 Z2122 34),Z2992⟩,⟨⟨Z391,Z4125,Z391,Z391⟩,Z1403,Z2283,Z3335⟩,⟨(R Z617 u80 80),(R u98 Z1736 98),Z2499,Z3684⟩,⟨Z934,(R u40 (R u34 Z1906 34) 40),(R Z2752 u125 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1236,Z2170,Z3111⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1469 u31 31) u61 61),(R Z2325 u125 125),Z3500⟩,⟨Z653,Z1779,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u18 Z972 18),Z1996,(R u86 Z2795 86),Z3896⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4079,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u18 Z1290 18),Z2211,(R Z3201 u61 61)⟩,⟨(R u15 Z525 15),Z1506,Z2355,Z3572⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z2653,Z3787⟩,⟨(R u86 Z1058 86),(R u40 Z2020 40),(R u40 Z2875 40),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z333,Z4110,Z333,Z333⟩,(R (R Z1390 u95 95) u123 123),Z2252,(R u63 Z3273 63)⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R u63 (R u15 Z2401 15) 63),Z3633⟩,⟨(R u16 Z796 16),Z1886,Z2710,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u34 Z2134 34),(R (R Z3013 u90 90) u114 114)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4132,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1413,(R Z2300 u61 61),Z3424⟩,⟨Z628,Z1751,Z2525,Z3696⟩,⟨Z940,(R u40 (R u34 Z1917 34) 40),Z2761,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4066 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1248,(R Z2191 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1478,Z2329,Z3536⟩,⟨(R Z665 u79 79),Z1790,Z2624,Z3742⟩,⟨(R u18 Z985 18),(R Z2005 u104 104),(R u127 Z2840 127),Z3905⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4084,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u18 Z1303 18),(R Z2219 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z531 15),Z1516,Z2364,Z3578⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1840 98),Z2664,Z3800⟩,⟨Z1065,(R u40 Z2031 40),(R (R Z2909 u104 104) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z1158,Z2106,Z2968⟩,⟨⟨(R Z347 u79 79),(R Z4115 u112 112),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1394,Z2259,Z3319⟩,⟨Z605,(R u98 (R u65 Z1692 65) 98),(R u127 Z2425 127),Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,(R (R Z2724 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R Z1205 u22 22),(R u98 Z2152 98),Z3071⟩,⟨⟨(R u1 Z420 1),(R Z4137 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1441 u84 84) u90 90) u96 96),Z2309,Z3472⟩,⟨(R u15 Z633 15),Z1764,(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨Z962,(R u98 Z1938 98),Z2781,Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4070 u96 96) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1260,Z2197,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,(R (R Z1496 u95 95) u125 125),Z2333,Z3543⟩,⟨(R Z670 u79 79),Z1795,(R Z2641 u123 123),Z3756⟩,⟨Z1039,(R Z2009 u104 104),(R u127 Z2847 127),Z3913⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1349,Z2223,(R u63 Z3235 63)⟩,⟨Z542,(R u86 Z1535 86),(R Z2376 u112 112),Z3589⟩,⟨(R u16 (R u15 Z778 15) 16),Z1854,Z2673,Z3806⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2065,Z2922,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1176 u95 95),Z2114,Z2978⟩,⟨⟨(R Z352 u79 79),Z4121,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1399,(R Z2271 u112 112),Z3325⟩,⟨(R Z613 u80 80),(R u98 Z1730 98),(R u40 (R u16 Z2453 16) 40),Z3651⟩,⟨Z917,Z1901,(R Z2747 u125 125),Z3848⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4054,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1218,(R u98 Z2160 98),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1452,Z2317,Z3493⟩,⟨Z643,Z1769,Z2594,Z3726⟩,⟨(R (R Z966 u81 81) u84 84),(R u40 Z1959 40),(R u86 Z2788 86),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4075 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1280,Z2203,Z3196⟩,⟨(R u15 Z518 15),Z1500,Z2341,Z3550⟩,⟨Z717,(R u34 Z1801 34),(R Z2645 u123 123),Z3773⟩,⟨(R u86 Z1051 86),(R u40 Z2016 40),Z2855,Z3923⟩⟩,⟨⟨⟨Z316,Z4100,Z316,Z316⟩,(R (R Z1366 u31 31) u59 59),Z2229,(R u63 Z3265 63)⟩,⟨Z554,Z1617,(R Z2381 u112 112),Z3596⟩,⟨(R u16 (R u15 Z782 15) 16),Z1867,Z2690,Z3817⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2077,(R (R Z2935 u59 59) u61 61),(R Z3952 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3960,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,Z2091,Z2958⟩,⟨⟨Z329,Z4106,Z329,Z329⟩,Z1381,Z2242,(R u63 Z3270 63)⟩,⟨(R Z564 u79 79),(R u16 Z1625 16),(R u63 Z2396 63),Z3619⟩,⟨(R u16 (R u15 Z787 15) 16),Z1880,Z2700,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u34 Z2125 34),Z2994⟩,⟨⟨(R Z400 u80 80),Z4128,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1404,Z2294,Z3337⟩,⟨Z618,(R u98 Z1739 98),Z2511,Z3686⟩,⟨Z935,(R u34 Z1910 34),Z2753,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,Z2172,Z3112⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1470 u31 31) u61 61),(R Z2326 u125 125),Z3517⟩,⟨Z654,Z1780,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R u18 Z974 18),Z1997,(R u86 Z2799 86),Z3901⟩⟩,⟨⟨⟨Z277,Z4080,Z277,Z277⟩,(R u18 Z1293 18),Z2214,Z3220⟩,⟨Z528,Z1507,Z2361,Z3574⟩,⟨Z722,(R u98 Z1828 98),Z2654,Z3789⟩,⟨(R u86 Z1059 86),(R u40 Z2021 40),(R Z2881 u55 55),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3997,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1153 u31 31) u55 55),Z2097,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,(R Z1391 u123 123),Z2253,(R u63 Z3274 63)⟩,⟨Z595,(R u34 (R u1 Z1668 1) 34),(R u63 (R u15 Z2402 15) 63),Z3635⟩,⟨(R u16 Z797 16),Z1887,Z2719,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u98 Z2145 98),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4133 u112 112),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1415,(R Z2302 u61 61),Z3445⟩,⟨(R u15 Z630 15),Z1752,(R (R Z2537 u81 81) u114 114),Z3697⟩,⟨Z941,(R u34 Z1922 34),Z2767,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4067 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1251,(R Z2193 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1479,Z2330,Z3538⟩,⟨(R Z666 u79 79),Z1791,Z2630,Z3745⟩,⟨Z1023,(R Z2006 u104 104),(R u127 Z2841 127),Z3906⟩⟩,⟨⟨⟨Z288,(R Z4085 u112 112),Z288,Z288⟩,(R u18 Z1306 18),(R Z2220 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z532,(R Z1525 u22 22),Z2365,Z3579⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1841 98),Z2665,Z3801⟩,⟨Z1069,(R u40 Z2033 40),(R (R Z2910 u104 104) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2109,Z2969⟩,⟨⟨(R Z348 u79 79),Z4116,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1395,Z2265,Z3321⟩,⟨Z606,(R u98 (R u65 Z1694 65) 98),(R (R Z2430 u79 79) u112 112),Z3642⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R (R Z2726 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨Z172,(R Z4050 u96 96),Z172,Z172⟩,(R Z1208 u22 22),(R u98 Z2154 98),Z3086⟩,⟨⟨(R u1 Z423 1),(R Z4138 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1442 u84 84) u90 90) u96 96),Z2311,Z3488⟩,⟨(R u15 Z634 15),Z1765,(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨Z963,(R u98 Z1948 98),Z2782,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4071 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1273,Z2198,Z3177⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4164,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R (R Z1497 u95 95) u125 125),Z2335,Z3545⟩,⟨Z671,Z1796,(R Z2642 u123 123),Z3763⟩,⟨Z1043,Z2010,(R u127 Z2849 127),Z3914⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4094,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1355,Z2224,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z546,Z1536,(R Z2377 u112 112),Z3591⟩,⟨(R u16 (R u15 Z779 15) 16),Z1855,Z2678,Z3808⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2067,Z2932,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1177 u95 95),Z2115,Z2989⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1400,(R Z2275 u112 112),Z3327⟩,⟨(R Z614 u80 80),(R u98 Z1731 98),(R u16 Z2454 16),Z3661⟩,⟨Z922,Z1903,(R Z2748 u125 125),Z3849⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,(R u86 Z1224 86),(R u98 Z2161 98),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1453,Z2320,Z3495⟩,⟨Z650,Z1770,Z2597,Z3730⟩,⟨(R (R Z967 u81 81) u84 84),(R u40 Z1962 40),(R u86 Z2789 86),Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4076 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1282 u81 81) u90 90),Z2205,(R Z3198 u61 61)⟩,⟨(R u15 Z519 15),Z1501,Z2343,Z3553⟩,⟨(R Z718 u80 80),(R u34 Z1802 34),(R Z2646 u123 123),Z3774⟩,⟨(R u86 Z1052 86),(R u40 Z2017 40),Z2859,Z3924⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4102,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1367 u31 31) u59 59),Z2230,(R u63 Z3266 63)⟩,⟨Z558,(R u16 Z1618 16),Z2382,Z3601⟩,⟨(R u16 (R u15 Z783 15) 16),Z1868,(R (R Z2695 u84 84) u114 114),Z3823⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2080,(R (R Z2938 u59 59) u61 61),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,(R Z1388 u95 95),Z2245,(R u63 Z3271 63)⟩,⟨Z565,(R Z1628 u31 31),(R u63 (R u15 Z2398 15) 63),Z3620⟩,⟨(R u16 Z791 16),Z1881,Z2706,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,(R u34 Z2128 34),Z2997⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4129,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1407,(R Z2297 u61 61),Z3339⟩,⟨(R u15 Z621 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2512,Z3690⟩,⟨Z936,(R u34 Z1911 34),Z2755,Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,Z2174,Z3113⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1471 u31 31) u61 61),(R Z2327 u125 125),Z3524⟩,⟨Z663,Z1781,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u18 Z981 18),Z1999,(R u127 Z2834 127),Z3902⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4082,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u18 Z1297 18),(R Z2217 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z529 15),Z1510,Z2362,Z3575⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),Z2655,Z3792⟩,⟨Z1063,(R u40 Z2025 40),(R (R Z2906 u104 104) u128 128),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3999 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1154 u31 31) u55 55),Z2102,Z2965⟩,⟨⟨Z342,Z4113,Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3317⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),(R u127 Z2420 127),Z3637⟩,⟨(R u16 Z803 16),Z1888,(R (R Z2721 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R u98 Z2148 98),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4135 u112 112),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1420,Z2304,Z3465⟩,⟨(R u15 Z631 15),Z1754,(R (R Z2538 u81 81) u114 114),Z3704⟩,⟨Z960,(R u98 Z1936 98),(R Z2776 u22 22),Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4068 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1254,(R Z2195 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1481,Z2331,Z3539⟩,⟨(R Z667 u79 79),Z1792,Z2633,Z3746⟩,⟨Z1037,(R Z2007 u104 104),(R u127 Z2843 127),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z4086 u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,Z1341,(R Z2221 u123 123),(R Z3228 u125 125)⟩,⟨Z536,(R Z1526 u22 22),Z2374,Z3582⟩,⟨(R u15 Z735 15),(R Z1850 u104 104),Z2670,Z3803⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u40 Z2037 40),(R (R Z2911 u104 104) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1167,Z2111,Z2972⟩,⟨⟨(R Z350 u79 79),Z4118,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1397,Z2269,Z3323⟩,⟨Z611,(R u98 (R u65 Z1695 65) 98),(R u16 Z2448 16),Z3644⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2729,Z3845⟩⟩,⟨⟨⟨Z185,Z4052,Z185,Z185⟩,(R u86 Z1211 86),(R u98 Z2157 98),Z3087⟩,⟨⟨(R u1 Z424 1),(R Z4139 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1446 u84 84) u90 90) u96 96),Z2313,Z3489⟩,⟨Z637,Z1766,(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R (R Z964 u81 81) u84 84),(R Z1955 u104 104),(R u86 Z2783 86),Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4073 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1274,Z2200,Z3194⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4165,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R Z1498 u125 125),Z2337,Z3546⟩,⟨Z706,Z1799,Z2643,Z3765⟩,⟨(R Z1046 u22 22),(R u40 Z2013 40),(R u127 Z2850 127),Z3916⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4096,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1363 u31 31) u59 59),Z2226,(R u127 Z3260 127)⟩,⟨Z547,(R u86 Z1546 86),(R Z2378 u112 112),Z3594⟩,⟨(R u16 (R u15 Z780 15) 16),Z1860,Z2679,Z3809⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2070,(R (R Z2933 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1179 u95 95),Z2117,Z2990⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,Z1401,Z2276,Z3328⟩,⟨Z615,(R u98 Z1732 98),(R u40 (R u16 Z2455 16) 40),Z3668⟩,⟨Z924,Z1904,(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4056 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1233 u84 84) u96 96),(R u98 Z2163 98),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1455,(R Z2323 u125 125),Z3496⟩,⟨Z651,Z1777,Z2598,Z3733⟩,⟨(R Z969 u81 81),Z1971,Z2793,Z3886⟩⟩,⟨⟨⟨Z244,(R Z4077 u96 96),Z244,Z244⟩,(R (R Z1285 u81 81) u90 90),Z2207,(R Z3199 u61 61)⟩,⟨Z522,Z1503,Z2345,Z3559⟩,⟨(R Z719 u80 80),(R u40 (R u34 Z1810 34) 40),Z2647,Z3784⟩,⟨(R u86 Z1053 86),(R u40 Z2018 40),(R u40 Z2871 40),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4103,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1369,Z2231,(R u63 Z3267 63)⟩,⟨(R Z559 u79 79),(R u16 Z1620 16),(R u63 Z2385 63),Z3602⟩,⟨(R u16 (R u15 Z784 15) 16),Z1872,(R (R Z2696 u84 84) u114 114),Z3826⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2083,Z2946,Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
