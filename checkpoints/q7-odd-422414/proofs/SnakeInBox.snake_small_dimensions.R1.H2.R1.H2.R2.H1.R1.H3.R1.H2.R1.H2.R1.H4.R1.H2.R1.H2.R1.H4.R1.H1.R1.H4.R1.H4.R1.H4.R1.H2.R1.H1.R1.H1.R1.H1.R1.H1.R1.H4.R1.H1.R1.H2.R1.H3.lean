import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s1091628 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139103322218701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 8117414155484147122316) (lf 2039991) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8929043885775664726162) (lf 3178861) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15638143177) (lf 15034171482) (lf 15638143177) (lf 15638143177))) (node (node (lf 13356032135) (lf 1941733) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 3162371) (lf 1368227) (lf 1368227)) (node (lf 3825655833) (lf 15033630744) (lf 3825655833) (lf 3825655833)) (node (lf 15906480331) (lf 16644882534) (lf 15906480331) (lf 15906480331))) (node (node (lf 3154239495) (lf 1630362445917470794) (lf 3154239495) (lf 3154239495)) (node (lf 12416589993) (lf 3359031) (lf 12416589993) (lf 12416589993)) (node (lf 139100905971869) (lf 14362722350) (lf 139100905971869) (lf 139100905971869)) (lf 7852499029)) (node (node (lf 3691175955) (lf 16175136944) (lf 3691175955) (lf 3691175955)) (node (lf 1360113478899417126) (lf 3391835) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1679555) (lf 1966275) (lf 1679555) (lf 1679555)) (lf 136903761928345))) (node (node (node (lf 1597575) (lf 139103053652125) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 16712114409) (lf 1318945) (lf 1318945)) (node (lf 12685090997) (lf 3391859) (lf 12685090997) (lf 12685090997)) (node (lf 1663051) (lf 1876192) (lf 1663051) (lf 1663051))) (node (node (lf 13624254603) (lf 1612345848116297766) (lf 13624254603) (lf 13624254603)) (node (lf 10773348927599370633250) (lf 3449251) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1414163272303001642) (lf 13087506460) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 13893189830) (lf 2064632) (lf 13893189830) (lf 13893189830))) (node (node (lf 113811198713999) (lf 129758144512202) (lf 113811198713999) (lf 113811198713999)) (node (lf 32438747504683) (lf 3506487) (lf 32438747504683) (lf 32438747504683)) (node (lf 466993) (lf 15033876534) (lf 466993) (lf 466993)) (lf 16443449557)) (node (node (lf 6107144219) (lf 1666395641519685682) (lf 6107144219) (lf 6107144219)) (node (lf 96768768655502) (lf 3318163) (lf 96768768655502) (lf 96768768655502)) (node (lf 1876173) (lf 15034073166) (lf 1876173) (lf 1876173)) (lf 1558296054712582170))) (node (node (node (lf 1335443) (lf 15101264032) (lf 1335443) (lf 1335443)) (node (lf 270353) (lf 139104664527069) (lf 270353) (lf 270353)) (node (lf 31339772698647) (lf 3252619) (lf 31339772698647) (lf 31339772698647)) (node (lf 129207314800843) (lf 16242180210) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 13624369291) (lf 1621353596925313064) (lf 13624369291) (lf 13624369291)) (node (lf 1876141) (lf 3408159) (lf 1876141) (lf 1876141)) (node (lf 103366643826858) (lf 133051376877596) (lf 103366643826858) (lf 103366643826858)) (lf 1728595)) (node (node (lf 792713258540826760) (lf 139104396091627) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 129205167055019) (lf 3506491) (lf 129205167055019) (lf 129205167055019)) (node (lf 680003) (lf 15033909306) (lf 680003) (lf 680003)) (lf 123709622509769)) (node (node (lf 50031738707979) (lf 1675403389523623988) (lf 50031738707979) (lf 50031738707979)) (node (lf 132503030849705) (lf 3457383) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211393167559) (lf 1753189) (lf 118211393167559) (lf 118211393167559)) (lf 120960977617050))) (node (node (node (lf 9597689991) (lf 893029) (lf 9597689991) (lf 9597689991)) (node (lf 88521156264080) (lf 139104597409980) (lf 88521156264080) (lf 88521156264080)) (node (lf 1396146124410372118) (lf 14362476560) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8634058123378647646346) (lf 1966309) (lf 8634058123378647646346) (lf 8634058123378647646346))) (node (node (lf 1171471) (lf 136905372803273) (lf 1171471) (lf 1171471)) (node (lf 56628540203047) (lf 3309861) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094124061) (lf 1753251) (lf 4094124061) (lf 4094124061)) (lf 120410819158163)) (node (node (lf 99516071190675) (lf 132507057856689) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 3178821) (lf 11879686315) (lf 11879686315)) (node (lf 1728707) (lf 1835075) (lf 1728707) (lf 1728707)) (lf 123709622493337)) (node (node (lf 120409073868939) (lf 9150688575524852891828) (lf 120409073868939) (lf 120409073868939)) (node (lf 797232803100295312) (lf 3441003) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8486466157489704943750) (lf 1966294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139103322218715)))) (node (node (node (node (lf 1138823) (lf 123709890863261) (lf 1138823) (lf 1138823)) (node (lf 157232310468630) (lf 1990871) (lf 157232310468630) (lf 157232310468630)) (node (lf 1482805) (lf 3244397) (lf 1482805) (lf 1482805)) (node (lf 14564270217) (lf 133055537627226) (lf 14564270217) (lf 14564270217))) (node (node (lf 92918464454791) (lf 2007269) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400995) (lf 3187075) (lf 1400995) (lf 1400995)) (node (lf 136901614280857) (lf 16644243480) (lf 136901614280857) (lf 136901614280857)) (node (lf 13758980237) (lf 16644915306) (lf 13758980237) (lf 13758980237))) (node (node (lf 5301985295) (lf 1630362445917470762) (lf 5301985295) (lf 5301985295)) (node (lf 11879653513) (lf 3408183) (lf 11879653513) (lf 11879653513)) (node (lf 139100905906333) (lf 133052584837166) (lf 139100905906333) (lf 139100905906333)) (lf 14564368595)) (node (node (lf 7969822186296669536392) (lf 1990771) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1360113478899417102) (lf 3440987) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1679561) (lf 16241942642) (lf 1679561) (lf 1679561)) (lf 9150562459341049888920))) (node (node (node (lf 1204363) (lf 15101296856) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 16712016089) (lf 2214830105) (lf 2214830105)) (node (lf 16443187381) (lf 3424627) (lf 16443187381) (lf 16443187381)) (node (lf 58829979639883) (lf 15436873830) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10403045515) (lf 1612345298024710182) (lf 10403045515) (lf 10403045515)) (node (lf 1482915) (lf 3482023) (lf 1482915) (lf 1482915)) (node (lf 1414163272303001626) (lf 14362574876) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 13893189774)) (node (node (lf 113811198697607) (lf 129758144512170) (lf 113811198697607) (lf 113811198697607)) (node (lf 58827831877675) (lf 3359035) (lf 58827831877675) (lf 58827831877675)) (node (lf 466977) (lf 133053121708086) (lf 466977) (lf 466977)) (lf 9003002018649834406036)) (node (node (lf 50031738724379) (lf 1666395090623021106) (lf 50031738724379) (lf 50031738724379)) (node (lf 96218677297294) (lf 3514795) (lf 96218677297294) (lf 96218677297294)) (node (lf 1026937276964864194) (lf 16644685902) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 1558295504352788506))) (node (node (node (lf 1597587) (lf 63229100089443) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 139104664527037) (lf 123705863938201) (lf 123705863938201)) (node (lf 1396146674501828646) (lf 3449251) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 120410416439435) (lf 2031840) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 13624500363) (lf 136905372803303) (lf 13624500363) (lf 13624500363)) (node (lf 1876149) (lf 3440927) (lf 1876149) (lf 1876149)) (node (lf 103366643826842) (lf 16644276252) (lf 103366643826842) (lf 103366643826842)) (lf 63228026200147)) (node (node (lf 14161191059) (lf 139104396091597) (lf 14161191059) (lf 14161191059)) (node (lf 6862972516324592599178) (lf 3522875) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 811075) (lf 16644522042) (lf 811075) (lf 811075)) (lf 136904298930391)) (node (node (lf 120407060603027) (lf 139104933028083) (lf 120407060603027) (lf 120407060603027)) (node (lf 132503030849681) (lf 3506535) (lf 132503030849681) (lf 132503030849681)) (node (lf 113812943986823) (lf 1876182) (lf 113812943986823) (lf 113812943986823)) (lf 120960977551514))) (node (node (node (lf 11208302727) (lf 958565) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 139104597278908) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 15033565200) (lf 1515577) (lf 1515577)) (node (lf 1679437) (lf 16242221170) (lf 1679437) (lf 1679437))) (node (node (lf 3154255887) (lf 136905372803241) (lf 3154255887) (lf 3154255887)) (node (lf 8486322021408760414342) (lf 3408175) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100906021045) (lf 1835171) (lf 139100906021045) (lf 139100906021045)) (lf 8929188018558074372242)) (node (node (lf 954862087250813074) (lf 16175169768) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685025453) (lf 3227973) (lf 12685025453) (lf 12685025453)) (node (lf 1859779) (lf 1835203) (lf 1859779) (lf 1859779)) (lf 136904298930377)) (node (node (lf 837755303000948874) (lf 2040051) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 63225878470707) (lf 3457387) (lf 63225878470707) (lf 63225878470707)) (node (lf 7047028807) (lf 16242098290) (lf 7047028807) (lf 7047028807)) (lf 139103053766869)))) (node (node (node (node (lf 1204359) (lf 139103322218653) (lf 1204359) (lf 1204359)) (node (lf 157232310468622) (lf 1892567) (lf 157232310468622) (lf 157232310468622)) (node (lf 7852171315) (lf 3309933) (lf 7852171315) (lf 7852171315)) (node (lf 15638012041) (lf 16644784218) (lf 15638012041) (lf 15638012041))) (node (node (lf 756688309946753158) (lf 1892455) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466531) (lf 3293443) (lf 1466531) (lf 1466531)) (node (lf 1531963) (lf 10940022812) (lf 1531963) (lf 1531963)) (node (lf 15906611405) (lf 2031856) (lf 15906611405) (lf 15906611405))) (node (node (lf 113809185431691) (lf 1630362445917274154) (lf 113809185431691) (lf 113809185431691)) (node (lf 15637815465) (lf 3424567) (lf 15637815465) (lf 15637815465)) (node (lf 851282596235411612) (lf 16644423726) (lf 851282596235411612) (lf 851282596235411612)) (lf 14832804051)) (node (node (lf 1269787) (lf 1666395641519816786) (lf 1269787) (lf 1269787)) (node (lf 97318524510351) (lf 3473755) (lf 97318524510351) (lf 97318524510351)) (node (lf 1745097) (lf 2031811) (lf 1745097) (lf 1745097)) (lf 51133398278171))) (node (node (node (lf 1335435) (lf 123709823844512) (lf 1335435) (lf 1335435)) (node (lf 270365) (lf 136905641238745) (lf 270365) (lf 270365)) (node (lf 12685058197) (lf 3228021) (lf 12685058197) (lf 12685058197)) (node (lf 120410416455883) (lf 15705309290) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 11476787339) (lf 15503777959) (lf 11476787339) (lf 11476787339)) (node (lf 1482921) (lf 3514795) (lf 1482921) (lf 1482921)) (node (lf 1414163272302936090) (lf 15033663516) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 13893157006)) (node (node (lf 783705509597364358) (lf 1941613) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 58827831894059) (lf 3391803) (lf 58827831894059) (lf 58827831894059)) (node (lf 1441184869865881632) (lf 16644489270) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 123709622509781)) (node (node (lf 6107389979) (lf 16443662563) (lf 6107389979) (lf 6107389979)) (node (lf 1450033) (lf 3408231) (lf 1450033) (lf 1450033)) (node (lf 56630151028807) (lf 14631485530) (lf 56630151028807) (lf 56630151028807)) (lf 121510733373595))) (node (node (node (lf 873787397950750854) (lf 8929260084949279064226) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 123705863938193) (lf 139104127525053) (lf 123705863938193) (lf 123705863938193)) (node (lf 1396146674501828630) (lf 3416479) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 8043708269824413548682) (lf 2064608) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 918828891648401546) (lf 132506789404873) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1026919682631073954) (lf 3490079) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 103366643761306) (lf 1597603) (lf 103366643761306) (lf 103366643761306)) (lf 63228026183699)) (node (node (lf 12013756563) (lf 139104396091565) (lf 12013756563) (lf 12013756563)) (node (lf 8633913991695816810658) (lf 3350935) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 1753155) (lf 1630403) (lf 1630403)) (lf 136903762043081)) (node (node (lf 120409073885339) (lf 139104933028053) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030833297) (lf 3309929) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008023109831) (lf 15436791910) (lf 127008023109831) (lf 127008023109831)) (lf 120410617757850))) (node (node (node (lf 13355786375) (lf 1876195) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 139104060407996) (lf 352291) (lf 352291)) (node (lf 3825655861) (lf 16644177936) (lf 3825655861) (lf 3825655861)) (node (lf 7315497035) (lf 2031845) (lf 7315497035) (lf 7315497035))) (node (node (lf 5301739535) (lf 132506789159081) (lf 5301739535) (lf 5301739535)) (node (lf 7046832169) (lf 3457327) (lf 7046832169) (lf 7046832169)) (node (lf 139100906021037) (lf 16241680498) (lf 139100906021037) (lf 139100906021037)) (lf 6241820755)) (node (node (lf 1237015) (lf 132506990739632) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 3293509) (lf 15906250925) (lf 15906250925)) (node (lf 11953940565911115726914) (lf 1876163) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 123709622395033)) (node (node (lf 981870491076804746) (lf 2040039) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 63225878437907) (lf 3506539) (lf 63225878437907) (lf 63225878437907)) (node (lf 14564270279) (lf 2031830) (lf 14564270279) (lf 14564270279)) (lf 139103053766861)))) (node (node (node (node (lf 1335431) (lf 139103053717661) (lf 1335431) (lf 1335431)) (node (lf 157232310435854) (lf 1761463) (lf 157232310435854) (lf 157232310435854)) (node (lf 12416622771) (lf 3482023) (lf 12416622771) (lf 12416622771)) (node (lf 1044953874296258696) (lf 1835109) (lf 1044953874296258696) (lf 1044953874296258696))) (node (node (lf 900812294652502150) (lf 1612345848116297798) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1859747) (lf 3326211) (lf 1859747) (lf 1859747)) (node (lf 32439015923739) (lf 102265050841116) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906480269) (lf 16913416306) (lf 15906480269) (lf 15906480269))) (node (node (lf 113809185431687) (lf 1630361895557480490) (lf 113809185431687) (lf 113809185431687)) (node (lf 1400875) (lf 3473719) (lf 1400875) (lf 1400875)) (node (lf 499769) (lf 14362787894) (lf 499769) (lf 499769)) (lf 14832836821)) (node (node (lf 3959660571) (lf 1666395641519816754) (lf 3959660571) (lf 3959660571)) (node (lf 96768768688270) (lf 3490139) (lf 96768768688270) (lf 96768768688270)) (node (lf 1745101) (lf 14362984526) (lf 1745101) (lf 1745101)) (lf 1558296054712647754))) (node (node (node (lf 1597579) (lf 15101296800) (lf 1597579) (lf 1597579)) (node (lf 270361) (lf 1121530463204868280) (lf 270361) (lf 270361)) (node (lf 16443220149) (lf 3342709) (lf 16443220149) (lf 16443220149)) (node (lf 129206509478091) (lf 1966304) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 13624270987) (lf 1908841) (lf 13624270987) (lf 13624270987)) (node (lf 1876137) (lf 3547567) (lf 1876137) (lf 1876137)) (node (lf 846779546229620890) (lf 15369207836) (lf 846779546229620890) (lf 846779546229620890)) (lf 5302198289)) (node (node (lf 97317584773263) (lf 1639370194458083372) (lf 97317584773263) (lf 97317584773263)) (node (lf 58827831861259) (lf 3473723) (lf 58827831861259) (lf 58827831861259)) (node (lf 581699) (lf 14362820666) (lf 581699) (lf 581699)) (lf 136903762043093)) (node (node (lf 50031738707987) (lf 2007157) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849709) (lf 3424615) (lf 132503030849709) (lf 132503030849709)) (node (lf 56630151012359) (lf 1835222) (lf 56630151012359) (lf 56630151012359)) (lf 120960977617098))) (node (node (node (lf 4765048839) (lf 860261) (lf 4765048839) (lf 4765048839)) (node (lf 123705863905425) (lf 139104597410012) (lf 123705863905425) (lf 123705863905425)) (node (lf 1396146674501730326) (lf 3383707) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 8634004080183119200394) (lf 15705350250) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 918828892453707914) (lf 132506789404841) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1368103) (lf 3522847) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 1753123) (lf 1548349) (lf 1548349)) (lf 133605361361107)) (node (node (lf 14161240211) (lf 132507057627309) (lf 14161240211) (lf 14161240211)) (node (lf 8633859947400709554314) (lf 3375425) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 1753283) (lf 1663171) (lf 1663171)) (lf 136904298930389)) (node (node (lf 120409073868947) (lf 139104933028021) (lf 120409073868947) (lf 120409073868947)) (node (lf 132503030800529) (lf 3391851) (lf 132503030800529) (lf 132503030800529)) (node (lf 8486466154191170060422) (lf 15705227370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1810525))) (node (node (node (lf 13355835527) (lf 1908965) (lf 13355835527) (lf 13355835527)) (node (lf 811043) (lf 1139544861982818492) (lf 811043) (lf 811043)) (node (lf 3825655849) (lf 14362542104) (lf 3825655849) (lf 3825655849)) (node (lf 14832738507) (lf 133056342933606) (lf 14832738507) (lf 14832738507))) (node (node (lf 3154239499) (lf 9150634525732254580904) (lf 3154239499) (lf 3154239499)) (node (lf 11879653543) (lf 3522863) (lf 11879653543) (lf 11879653543)) (node (lf 139100906021021) (lf 2031779) (lf 139100906021021) (lf 139100906021021)) (lf 7852433491)) (node (node (lf 3691192343) (lf 16175169712) (lf 3691192343) (lf 3691192343)) (node (lf 15906218125) (lf 3342661) (lf 15906218125) (lf 15906218125)) (node (lf 1646787) (lf 15705071722) (lf 1646787) (lf 1646787)) (lf 136904298930329)) (node (node (lf 103914654638235) (lf 2040023) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816485367955) (lf 3539307) (lf 102816485367955) (lf 102816485367955)) (node (lf 15638012103) (lf 2064598) (lf 15638012103) (lf 15638012103)) (lf 139103322218709)))))
set_option maxRecDepth 65536 in
private def p1091628 : Prog := (q (q (q (q (q (q (q (q (w 0x54e0a78153044d 0x26e04d809f0451 0xb2a04fc06d0105 0xaac17842cb862e) (w 0x55c0ad824885e3 0xae01581aa8757 0xada1d6c19303e6 0x33407142b7855e)) (q (w 0xebe048831a81c7 0x96a165c2cb05ad 0xaa416243b184a2 0xb1615682d08553) (w 0xb9a166c3150599 0xd6c00a42c5858a 0x7fc0b5433b8676 0xaac15e43b38402))) (q (q (w 0x55c0ac81ee8557 0xb5c18b82c0857b 0x45c15682c88583 0x88c14b4117856a) (w 0xaa415942c98442 0xace15782be8553 0xad215fc1fd02d5 0xce405a42ad855a)) (q (w 0xb640ae42b586e6 0xb6616682c285af 0x6b218bc3b30415 0x5540bb417582ea) (w 0xed60c082608673 0x3e21dbc3130615 0x55c0d443b98182 0xb2c09543bb82aa)))) (q (q (q (w 0xc2618a83088597 0xef61d0828506f9 0xef413e827f06e9 0xef611d826086eb) (w 0xa8615182a10001 0x46609482d90231 0xb4a094c3150575 0x9fc1b542a3855e)) (q (w 0x87410a42af86ce 0x94412542bb814e 0xb6616c811285a7 0x8521b3c251052d) (w 0xafa1b5c27d04f6 0xefe0f782bf83f6 0x7c2160c2c10229 0xc1c17d407780ee))) (q (q (w 0xa5a1e1c2cf0783 0x39a1e2c29d021e 0x3ec09540bf817e 0x9141e1812c878f) (w 0xf2618a82f68787 0xc4c17c43cb8586 0xc2e13282410616 0xbda1e6c23504b5)) (q (w 0x7e410541298252 0xbbe18982ee85ef 0x8fa189c1c702d5 0x8fe12d825f018a) (w 0xf3e0e681d102d5 0xa5a1e8c1db02d5 0x6440d443d38392 0xf560fc829a8323))))) (q (q (q (q (w 0x85218ac3150561 0x65a10ac283050a 0xf5e0f881ef0062 0xf6608a82a9010d) (w 0xb821edc23304c1 0x7a404f82e1862a 0x7640b5409f80da 0x75c1e841d983ba)) (q (w 0x62c03481e8862b 0xbec18382e487a3 0xb960c5824703ce 0xaa05fc0bf01d5) (w 0xaa408a402b8062 0xb7c0ae42a98106 0xbee02281aa85bf 0x6a2183c0970421))) (q (q (w 0x5dc1eec1ab003e 0xb6c0ae41778352 0xf7e139829685b7 0x5721f0c18f02ed) (w 0xbac173415d85ba 0x7d603c81f485bb 0x92c12480330329 0x8ce119825a832b)) (q (w 0x9e215dc15b0575 0x5540bc42238446 0x296052810082f3 0x352069c0a301a5) (w 0x28c06b40d58146 0x4060ac81ba81af 0x662050c0a10175 0x55c0cb40bb82ae)))) (q (q (q (w 0x666053836a832f 0x8c20ddc0a70429 0x86c1384215842e 0x86e10c824e842f) (w 0x2118c2a50001 0xae40544001854e 0x93e188830c8153 0x8c2138c31105b5)) (q (w 0xba40ae423185d2 0x616a800082bb 0x52055c0ab0029 0x28c00a40a7814e) (w 0x9e619e80148147 0x52152c3250029 0x1c05a4015867e 0x3600680b4800f))) (q (q (w 0x2d2008c0110169 0x56c0cc40b5866a 0x6ee0ad81ba8333 0x2d2053c15b014d) (w 0xd8c13c40b586ba 0x9e619482a482b7 0x4aa152c3650029 0x8fa153c2b1059a)) (q (w 0xbc05d42b984a6 0x83a166c1ad0352 0x35a101c203012a 0x9fc1a042d5805a) (w 0xc19c81ac85b7 0xba605d82e7805e 0x3ec15442eb82ee 0x5760ae82f48553)))))) (q (q (q (q (q (w 0xb8a087c10f0445 0x43c14e4223876e 0x8240b5410f852e 0x71c1e94207840e) (w 0xb8e0bf825a8413 0x40217ac1810761 0x9a2186c1f300ae 0x94c08741b18362)) (q (w 0x15c0cb81f2821f 0x65e1eb81010016 0xec40ca82350575 0x94c14b419584a2) (w 0xc4611c816a84d3 0x73e0ea81cf02d5 0xa6a186c30d03dd 0x292192c2770276))) (q (q (w 0x296098813500aa 0x3e2194c0c104c1 0x7dc105433581b2 0xcf602f80828673) (w 0xafc0b5825307bd 0x5f40bb41b7836e 0x41410b433f8352 0xc4a082c26504d6)) (q (w 0x58c1f04313833e 0xd96104816a86bb 0x97a1b5c25105ea 0x59c08743d384a2) (w 0xb16162812c821f 0x58c0be82f50599 0xf7e13b828e85eb 0xa5a16dc2db0689)))) (q (q (q (w 0xa5e129825b051a 0xd160b581c307ad 0xd21ebc0c70485 0x28407540358346) (w 0x15c0f740bf817e 0x80c0ec405783e6 0x80e11680a08347 0x15609a80550261)) (q (w 0x7c2116c0690109 0x3bc12f43e1857e 0x4ae16c812a87c7 0xe62094c1290489) (w 0x91610f822104b6 0x7d408081c503e5 0x7d611c825a838b 0xe6c006800702b5))) (q (q (w 0x4c6084813082b7 0x4c216cc25507c5 0x3fc0974131820e 0x4be044821081ff) (w 0xf8e13b813b0531 0x7a21f2c0990421 0x50414d43e78316 0xfae066824287d3)) (q (w 0xfb60b180bb0355 0x662045c08b0679 0x8740dd4199843a 0xd601480348377) (w 0xc4a010c0210405 0x5640db420382ae 0x6560af819482b3 0x6520cbc2bd032d))))) (q (q (q (q (w 0x1403d419582c6 0x3cc13040038006 0x87c110825c80f7 0x97601981aa836f) (w 0x1c00680110549 0x62c12342bd873a 0xcf612a825e8627 0x14201bc1a7006d)) (q (w 0x95414e40498092 0x3400880a6834f 0x1f210ec21d000e 0xc602a81350062) (w 0x55619f81550351 0xc219fc0e50355 0xb412e403183da 0xfbe11b8260805b))) (q (q (w 0x28a08ac0fb0229 0x38a051c011000e 0x96a071c0cd0252 0xf0a094c21f0442) (w 0xf2c08943c3819a 0x3ec10980b907d6 0x6740df815c8797 0x99c0bd80bd042a)) (q (w 0x8a4115824704d6 0x84c06683cb01c2 0xb1c1e082f10556 0x3ec08982c30612) (w 0x17c18f40bd8172 0x44003833a80bf 0x17c1a34113801a 0x44e1c4811280bf)))) (q (q (q (w 0x82a0adc01102b5 0x19c045415d840a 0xe5413b839282f7 0x7a616281e8833b) (w 0x8561a3805f0551 0x83a115c19305f5 0x3bc15a42478126 0x68c10842a981e2)) (q (w 0x2341b783190656 0xd5c1b980890122 0x462048c08f063e 0x39c07480c7016e) (w 0x39e11a8260816f 0xf42074c20506dd 0x9ec1be411985c2 0x8d610282468347))) (q (q (w 0x85a106c0930419 0x77c10541bf837e 0xdea10bc36f06fa 0xd1c1a780fb0346) (w 0x3b4160814c848f 0xd1c18f812100be 0xf6401c80b68583 0xd1c02f81210582)) (q (w 0x9bc0d840b7863e 0xc241b683d503e2 0x854161806500da 0x68c1bd836f022a) (w 0x17c09080b7026e 0xd1c1a78217063e 0xb2a05bc24706fe 0xf7c15a411580ce))))))) (q (q (q (q (q (q (w 0x77c07780f10472 0xdf41b783790766 0xdcc076814d0236 0x8e4130414d86ae) (w 0xdf41bc83b30347 0xcac08a814d06de 0x4561ab837301d2 0x45409c80e90655)) (q (w 0x19c153817a822b 0xc7c074832b0272 0xd3c12380b7022a 0x246048837f068e) (w 0xdd205bc2730535 0x6940b540e98172 0x9aa08ac25f076a 0x8c20a6c267037e))) (q (q (w 0x45201fc041007e 0x8d41954041838e 0x3a4095411580ce 0x83a074c0fb022a) (w 0xc641958095040a 0xf6410a803b00ce 0x3ec18f805f011e 0x814106403b868e)) (q (w 0x77c07481390656 0x2a201dc3470076 0x184070803f0192 0xab404180850222) (w 0xf1c16782d10556 0x4540a581470292 0x47c08e8121063e 0xd5413d837b0076)))) (q (q (q (w 0xd1c1a7833706e2 0xdbc1bf80910682 0x95c188403b86fa 0xa6201fc25f04c2) (w 0xea030c10b0212 0x4dc14f403b8502 0xec1be406783ee 0x2a611e816a8123)) (q (w 0xef2064c1950765 0x3405140e981ee 0xe6c0ad40a3816a 0x3ee11d825a816b) (w 0x8b2085c2a10601 0x50c0d341118232 0x47607b83ee822b 0x34003801104f1))) (q (q (w 0x3606d833c800f 0x8ca008c0710461 0x1bc00840db84a6 0x21417083e68023) (w 0x11602281ac810b 0xda003c32f000d 0x5841ae403781be 0xfe058803e81bf)) (q (w 0x102018c0310269 0x3d401f4041836e 0x47e15c816a807f 0x58c0b481a1047d) (w 0x47a090c2cd0352 0x1d4040412b82ce 0x2c03c81c480eb 0x9601281868017))))) (q (q (q (q (w 0x74c0e681d1023d 0x36406880f880f3 0x97c125825b018a 0xe641b0816a818b) (w 0x23e047832081a3 0xcb209cc29104b5 0x45c041408d811a 0x45e0e883b28107)) (q (w 0xccc1a680690115 0x48c1f2408b8646 0x1ec07880b5051e 0x8e40d182550522) (w 0xecc10281db03ea 0xc5205ac3630736 0x1a40414143852e 0x46c1dc830700be))) (q (q (w 0xcc41a1828f0172 0x81405a82910706 0xa041a5827f03f2 0x8e40ed827d073e) (w 0x8cc0bb408381ba 0x76c0978082816b 0x76c0d181f50416 0xe6c1b183168107)) (q (w 0xe6c04183b30286 0x20e13d83a706c6 0x92035c06b03d1 0x640c3402582f2) (w 0x9fc01d4019803e 0xee0298080803f 0x83a013c183004d 0x88c0f540538132)))) (q (q (q (w 0x2a41d8408184d6 0x24419282b48153 0x42e085821a81bb 0x61a0a1c0e50669) (w 0x6e050801b0042 0x6ac0288029006d 0xa607980488043 0x12602781230131)) (q (w 0x1461d4827f06fd 0x424050c00d0225 0xe4405e83488213 0xe1c1ac838b071a) (w 0x51e00680f8817b 0x2cc05780b10225 0xa6409e81128293 0x92a09ec05107c6))) (q (q (w 0x94405483d30286 0xecc0b881ad0242 0x82c0fc81ff0402 0xe9409483bb00f2) (w 0x6ec142827f0726 0x9b414c40a980a2 0x3e4169800d0576 0xd4a0a1c051066a)) (q (w 0x18c09d805d013e 0x9b403080590532 0xb4c15d821d014e 0xb6402580e50132) (w 0x22410281f70286 0x61412f83850422 0xbc0c4825b047a 0xb8c09081a9035a)))))) (q (q (q (q (q (w 0x82c1d983cd03f2 0xe941c981290776 0x494048402f80a2 0x154015807c80b3) (w 0x2a402c8353026a 0x7e40178295040a 0xae1c980510416 0xb406b80e507d9)) (q (w 0xb340bf82610056 0xecc017825504a2 0x4a41dd81f90402 0x1441c983a50416) (w 0x2ec19f80d68057 0x804017c0d9005a 0x67c05a405580a2 0xd6c017816304a6))) (q (q (w 0x1660288055071e 0x94c12d828904d1 0x144105802f071e 0xbe01580a900b2) (w 0x17606b82d504b9 0x94c11c80bb02ed 0x97c13083bb005a 0xac017837907b6)) (q (w 0xde2016c0510152 0x8cc06f402f8152 0xd42031c1f502d6 0x9240c4806b018a) (w 0x4dc19683810332 0xa640fb82070766 0x31c031827506ce 0xeac054802b03ea)))) (q (q (q (w 0xb4028802f04a2 0x292016c02f0252 0x9ec05e83510262 0xca2017c11b0502) (w 0x8e417540638476 0x97c1ed826104a6 0x142035c3bb07a6 0x2a41b7407d8212)) (q (w 0x2fc02482a8813f 0xb3413e81730502 0x7d412a825101f2 0x84410282010766) (w 0xb4031809f0416 0xac03583bb0252 0xe42024c0510152 0x3341c582430426))) (q (q (w 0xd2204fc351071a 0xbfc15980e10172 0x3c416d80cd013e 0xd44089838d0716) (w 0xa4414980a50416 0xa3c140827d04ee 0x93412a825104b2 0x27e028827b01da)) (q (w 0x14414e83c50141 0x2ec0cf820b0143 0xaec11d82e705a6 0x7d4119825b02ee) (w 0x1ac024827b013e 0xac05480510776 0xae0548379005a 0xb61d7805f010d))))) (q (q (q (q (w 0x1260ce8123051d 0x14401582f706dd 0x76c1c7402b8152 0x7e4029405f874a) (w 0x14e01581dd00a2 0x38c1a9813f00e9 0x134056800500b6 0x3b402882db01f2)) (q (w 0xec0f840058072 0xaf40a080ab00e6 0xe8c00280f10096 0x76c0fc81dd00a6) (w 0x57c0b281ad076a 0x6240be8191049a 0x96c12a80350326 0xac02f80510302))) (q (q (w 0xbfc15b802c800b 0x9f41c582130482 0x62401c824d0722 0x5f40d68191071a) (w 0xe4c14081e10152 0x60402f825b000a 0x141c9827b0056 0xe4c031807c800b)) (q (w 0x6a400282f4806b 0xac028817d00be 0xee13d8390800b 0x764025c07f0131) (w 0x72414d8393041e 0x75c1b7404d80a2 0x5ac0e183e1009a 0xac0548129057e)))) (q (q (q (w 0x6340ab8051000a 0x7e41648314809b 0x63402683a5071e 0x136028802b02ae) (w 0xc34107804b016d 0x77c0fc81d703e6 0xac05483a5071e 0xc32025c04d00a2)) (q (w 0x14e0fc81d704f6 0x15c0e181590201 0x14c1ad82bf077e 0x144002802b0152) (w 0x12e0258129009a 0xeec1d680570029 0x12c1c981f907ba 0xdf200ac051009a))) (q (q (w 0x36c0b5404b8152 0x1360eb83bb02ee 0x1341ad827d02ed 0xac00281290096) (w 0x2a41bc80510152 0x8ec0a3829e809b 0x94c035825b051a 0x5401580a900a2)) (q (w 0x15e09582e880a7 0x3441d281d7071d 0xac028818f06d6 0x16e0268157000a) (w 0x17e17382970175 0xe941ce805b00ad 0x5400280a900a2 0x37202bc04d02ae)))))))) (q (q (q (q (q (q (q (w 0x5403580ef01e2 0x14015804d0406 0x14c054805100ae 0xac18a80050406) (w 0xde4026815700ae 0x17a029c2450152 0xe3c0a4820300b6 0x2a4028805700a6)) (q (w 0x13400a80050056 0x1413e804a800b 0xc5406d8378800b 0xeec105805103a6) (w 0x78c0278174802b 0x58c0b3825304be 0x12e1e683648057 0x5f4026c04f0359))) (q (q (w 0xb6a029c16b01ce 0xdc0c483c30052 0xa6126822b03de 0x72414d813b0121) (w 0x12c12a82bd00a6 0xe9408e802b079e 0x14416483bb002a 0x1410780970416)) (q (w 0xa40568026802b 0x2541a981450006 0x82412a8005012e 0x72414d81370746) (w 0xb9c05d83e100ca 0x54107807902aa 0x594164816706d6 0xeec028820b0386)))) (q (q (q (w 0x3dc0104003874a 0xa9415e80470046 0x2ec00180770276 0xb9c1b5829b04aa) (w 0x59c0e481c30412 0x554002809502ca 0x14416483bb00f2 0x54107820b074a)) (q (w 0x5f402683b48007 0xeec03c800303c6 0x82c02882c9074a 0x54002820f012e) (w 0xa5c1dd83148007 0x8e0e98378802b 0xb241058003002a 0x73c1b7400380a2))) (q (q (w 0x94c1ad82c9002b 0xe3c07480510142 0x9e0018393000a 0x11c010801d0359) (w 0x72c17381b90156 0x9fc0b5817700d6 0x9c147823904b2 0xd40a0810d04fa)) (q (w 0x94c089819d0536 0xd6c07480a104aa 0x140018393071e 0xba001c0510592) (w 0x3cc14782db00ba 0x9841d882950522 0x8e40fa803f04fa 0x1402882bf03f6))))) (q (q (q (q (w 0xe3c1ad81490726 0x164017828e803b 0xb6c128829504b2 0x44c0ce827d01e6) (w 0x14400e806b01ea 0xe4c1c7800501d2 0x2ec06982d28043 0x9ec173819f0576)) (q (w 0x840fa83e302ee 0x3d4079811304fa 0xc028801d00d6 0x141c780e906b6) (w 0x761c9827f0726 0x2ac07180ff06a1 0x7b401c804705aa 0x6a40d680450312))) (q (q (w 0x5ac1c6817d05ea 0x9341298251052a 0x44c076814900a2 0xe4c07481c7007e) (w 0x7402080f305b6 0xe3c002800306b6 0x84145825a8043 0x761c9838f003a)) (q (w 0x8612f82e30099 0x94416681710121 0xbd410880210402 0x7409483b303f2) (w 0x14400280030776 0x15402781ab0062 0xa54166817f04c2 0xbd4108802104a2)))) (q (q (q (w 0x1409483bb0766 0x74102820103f2 0xe92001c0510006 0xc1bc800304fe) (w 0xc6a002c3690007 0x6f40a88271035e 0x53409383e703d6 0x3bc12781130206)) (q (w 0x86c16d830301e6 0xc2418980cb019a 0xbcc17682dd0792 0x140c5838f044e) (w 0x7aa00ec2190426 0xc141508011036a 0x33c065821b0602 0xb741e48313013a))) (q (q (w 0x460c582f305da 0x860da80fd0101 0x9e06780cb0215 0xa6096806707cd) (w 0xbfc17e82a305ba 0x62c01080270626 0xedc0e082648057 0xc4c0d982f905ca)) (q (w 0x1bc150802705ae 0x4404d802b00e2 0x740a7816d02de 0x84c00280510432) (w 0x4140e0830a8023 0x90417c83b703ca 0x1c40678028803b 0x860378020804f)))))) (q (q (q (q (q (w 0x6cc0f5801d03cd 0x84000830f05be 0x89c00b816d004e 0xb740a9809b0452) (w 0xbe417e82a305de 0x8ec008824105fe 0x97c12d822f051a 0xdbc0e7819b04a6)) (q (w 0x5241c780510426 0x62c1c3839306b6 0xe4c1c0803b000a 0xafc14b83448003) (w 0xe4c0ea836e800b 0x1441c68001000a 0x5241c783930006 0xec2000c38b06b6))) (q (q (w 0xe4c02880010516 0xa3409e4001871e 0xe3c1c9825b01f6 0x35c019800a800b) (w 0x4612980148017 0x561398291032d 0x41a880110009 0x5241c7839300a2)) (q (w 0x61c9827d06b6 0xa92002c0f50225 0x46004800f0026 0x40eb81cd06f9) (w 0x761e7837c802f 0xaf2010c0110002 0x9e05980af0162 0x9c0108201021d)))) (q (q (q (w 0xc52010c00100a2 0x401081d306ae 0x401081d306e6 0xa410082968053) (w 0x86000802100a2 0x5c0288225023d 0x98c04180270022 0x5e0c080010042)) (q (w 0xe8411b800d0579 0x41318083002e 0x144010829d078a 0x9c00e400d84b6) (w 0x8413180830022 0x14400682530002 0x3408b837c801b 0x98c0418011004e))) (q (q (w 0x3600080510042 0x400680230749 0xde2006c20b0003 0x28a00bc3a504fe) (w 0x4cc14780c1020e 0xa5411c81a3026a 0xa3a00ec2550766 0x4028819d00c2)) (q (w 0x8e1d5835e8043 0x22a006c00d0725 0x8141c283330232 0xe8c00681f703f2) (w 0x322014c39300a2 0xc014820b03f2 0x41c980270022 0xa6141801700a2))))) (q (q (q (q (w 0x65403480850745 0x7e41d983850506 0xccc01e800d03ee 0xc0498097063a) (w 0x9c00882110112 0x14400080170726 0x341438028801b 0x9540fa400d86fa)) (q (w 0xdbc13f800c8023 0xf413f8318804f 0xae13f83568053 0x8e4014807b05b5) (w 0xac09483b30086 0x402880270416 0x352014c00d002e 0xa5413f802f0016))) (q (q (w 0x44c0ce8021051e 0x3d407b82db04fa 0x98413d83b101e6 0x7f40fd816b0472) (w 0x340fc835b0292 0x2e0288001002e 0x61c13f801505c5 0x3e41dc80c3051e)) (q (w 0x8e413083b10006 0x5240fe81fb02d6 0x5c00681f906b6 0x4400580510002) (w 0x5240fe81fb02d6 0x7e400b800d06b6 0xf241eb401180a2 0xb400c82b101d6)))) (q (q (q (w 0xe2c13f8213004a 0x124140827d0036 0x3bc0fa8113049a 0x984005801101e2) (w 0xa400183b1071a 0x5ac11c827b0722 0xd6c0a481fd03f6 0x7e40068001002e)) (q (w 0x6741f4400b80a2 0x82c01340118226 0xdba005c0010016 0x3413f80010416) (w 0x5c031800c802b 0x6409c828e8033 0x5c00680150476 0xd6a00ac0510002))) (q (q (w 0x84200cc001025e 0x98200dc0890002 0x81c11c8049000a 0x3400b800100a2) (w 0xebc0a48019002a 0x1600d808f011a 0x23400281150021 0x5400b80510036)) (q (w 0x9540fa800c800b 0x9e2008c01700a2 0x2400780130222 0x410582050766) (w 0x2c401380050052 0x419c801100a2 0x7d41d94009804e 0x9540048023001a))))))) (q (q (q (w 0x14400b80270162 0x2601380010416 0x3e10f83b1072d 0x8c00781f502d5) (w 0x3e105820103fe 0x3c128827f06ed 0x1b400e8326801f 0xa44042806500d2)) (q (w 0x88410581f7040a 0x14013800f0056 0x400b800d0052 0x49400f401180a2) (w 0xce40424013801a 0x1c1f183268033 0x4c00c806902ba 0x144004800f0022))) (w 0x1400a80290002 0x600b800d004e 0x4006827f06d9 0x182af0016))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091628 : (runProg 5 (evenMask 217) (s1091628,get4 s1091628 0) p1091628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h40 h43 h55 h59 h61 h64 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091628 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2369,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z722,(R u127 (R u123 Z3051 123) 127),Z722,Z722⟩,⟨Z1285,Z3810,Z1285,Z1285⟩,⟨(R u98 Z1839 98),(R Z4124 u48 48),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u82 Z2586 82) 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z3317,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1400 32),(R Z3931 u48 48),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u98 Z1937 98),(R Z4156 u60 60),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z2721 u55 55) u61 61),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u82 Z1007 82),Z3572,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1545,(R Z4023 u43 43),Z1545,Z1545⟩,(R u34 Z2134 34)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z2910 u104 104) u119 119) u128 128),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3735,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u98 Z1731 98),(R Z4096 u56 56),(R u98 Z1731 98),(R u98 Z1731 98)⟩,Z2269⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,(R u123 Z3099 123),Z777,Z777⟩,⟨(R u82 Z1325 82),Z3835,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1852,(R Z4134 u48 48),Z1852,Z1852⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z2616 u55 55) u59 59),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3333,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3948,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z4167 u60 60) u62 62),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩⟩,⟨⟨Z336,(R (R Z2747 u119 119) u125 125),Z336,Z336⟩,⟨Z1025,Z3578,Z1025,Z1025⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z4041 u48 48),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u98 Z2157 98)⟩,⟨⟨(R u15 Z622 15),(R (R Z2935 u59 59) u61 61),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3756,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1740 98),(R Z4105 u48 48),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2486 u104 104) u111 111) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z785 15) 32),Z3220,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨Z1349,Z3854,Z1349,Z1349⟩,⟨Z1892,(R Z4138 u48 48),Z1892,Z1892⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2673 u56 56) u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z912 82),Z3462,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3958,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2064⟩,⟨⟨(R Z402 u104 104),Z2781,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1064,Z3595,Z1064,Z1064⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z4056 u48 48),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,Z2254⟩,⟨⟨Z638,(R (R Z2991 u60 60) u62 62),Z638,Z638⟩,⟨Z1215,Z3789,Z1215,Z1215⟩,⟨Z1777,(R Z4116 u43 43),Z1777,Z1777⟩,(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R u18 Z2560 18) 34),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z3225 u125 125) u128 128),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3907 u43 43),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1903,(R Z4146 u56 56),Z1903,Z1903⟩⟩,⟨⟨Z300,Z2690,Z300,Z300⟩,⟨Z935,Z3495,Z935,Z935⟩,⟨(R u32 Z1503 32),(R Z3996 u43 43),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2097⟩,⟨⟨Z488,Z2898,Z488,Z488⟩,⟨(R u82 Z1103 82),Z3632,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4085 u48 48),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2262⟩,⟨⟨Z664,Z3015,Z664,Z664⟩,⟨(R Z1229 u96 96),Z3805,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1798,(R (R Z4120 u43 43) u56 56),Z1798,Z1798⟩,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2370,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u127 (R u123 Z3056 123) 127),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1288,Z3813,Z1288,Z1288⟩,⟨(R u98 Z1840 98),Z4130,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z173,(R u98 (R u82 Z2587 82) 98),Z173,Z173⟩,⟨(R u82 (R u65 Z862 65) 82),Z3318,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1436,(R Z3938 u60 60),Z1436,Z1436⟩,⟨(R u98 Z1938 98),(R Z4160 u60 60),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z2722 u55 55) u61 61),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u82 Z1008 82),Z3574,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1546,Z4031,Z1546,Z1546⟩,(R u98 Z2145 98)⟩,⟨⟨Z615,Z2912,Z615,Z615⟩,⟨(R (R Z1153 u31 31) u55 55),Z3737,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u98 Z1735 98),Z4098,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2273⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z2482 u104 104) u111 111) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z778 15),(R u123 Z3105 123),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u82 Z1329 82),Z3837,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1866,(R Z4135 u48 48),Z1866,Z1866⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2620 u55 55) u59 59),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z903 82),Z3335,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3950 u43 43),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R (R (R Z2008 u104 104) u111 111) u119 119)⟩,⟨⟨Z345,(R (R Z2748 u119 119) u125 125),Z345,Z345⟩,⟨Z1032,Z3589,Z1032,Z1032⟩,⟨(R u64 (R u32 Z1625 32) 64),Z4047,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2166⟩,⟨⟨Z628,(R (R Z2938 u59 59) u61 61),Z628,Z628⟩,⟨(R (R Z1181 u95 95) u119 119),Z3763,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z4112 u60 60),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2499,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z816,Z3221,Z816,Z816⟩,⟨(R (R Z1363 u31 31) u59 59),Z3861,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1893,(R (R Z4139 u48 48) u60 60),Z1893,Z1893⟩⟩,⟨⟨(R u65 Z239 65),Z2678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z914 82),Z3463,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3959 u60 60),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2070⟩,⟨⟨(R u65 Z441 65),Z2793,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1070,Z3596,Z1070,Z1070⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z4063 u60 60),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,Z2255⟩,⟨⟨Z651,Z2992,Z651,Z651⟩,⟨Z1218,Z3791,Z1218,Z1218⟩,⟨Z1779,(R Z4117 u43 43),Z1779,Z1779⟩,(R (R Z2326 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R u18 Z2561 18) 34),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1394,(R Z3909 u48 48),Z1394,Z1394⟩,⟨Z1905,Z4148,Z1905,Z1905⟩⟩,⟨⟨(R u15 Z308 15),Z2691,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z967,Z3538,Z967,Z967⟩,⟨Z1533,(R Z4000 u48 48),Z1533,Z1533⟩,Z2114⟩,⟨⟨(R Z509 u66 66),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u82 Z1113 82),Z3635,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4086 u48 48),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2266⟩,⟨⟨(R Z665 u79 79),(R u127 (R u123 Z3045 123) 127),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1248,Z3806,Z1248,Z1248⟩,⟨(R u34 Z1802 34),(R Z4121 u43 43),(R u34 Z1802 34),(R u34 Z1802 34)⟩,Z2361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u127 (R u123 Z3061 123) 127),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1297 18),Z3816,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1841 98),(R Z4131 u60 60),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R Z188 u66 66),Z2594,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3325,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1447,Z3942,Z1447,Z1447⟩,⟨(R u98 Z1948 98),(R (R Z4163 u56 56) u60 60),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z330,(R (R Z2724 u55 55) u61 61),Z330,Z330⟩,⟨(R u82 Z1009 82),Z3575,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1547 u96 96),(R Z4032 u60 60),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u98 Z2148 98)⟩,⟨⟨Z618,(R (R Z2933 u59 59) u61 61),Z618,Z618⟩,⟨Z1158,Z3738,Z1158,Z1158⟩,⟨(R u98 Z1736 98),(R Z4100 u60 60),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2283⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2484 u111 111) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z780 15) 32),Z3111,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1331 82),Z3845,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1880,(R Z4136 u48 48),Z1880,Z1880⟩⟩,⟨⟨(R u65 Z232 65),(R u123 Z2640 123),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z907 82),Z3337,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3952 u48 48),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R (R Z2009 u104 104) u111 111) u119 119)⟩,⟨⟨(R Z347 u79 79),Z2753,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1038,Z3591,Z1038,Z1038⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z4048 u60 60),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,Z2250⟩,⟨⟨(R u15 Z634 15),(R u123 Z2940 123),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1182,Z3786,Z1182,Z1182⟩,⟨Z1752,(R Z4114 u43 43),Z1752,Z1752⟩,Z2311⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2538,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z818,Z3223,Z818,Z818⟩,⟨(R (R Z1364 u31 31) u59 59),Z3875,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1900,(R (R Z4140 u48 48) u62 62),Z1900,Z1900⟩⟩,⟨⟨(R Z296 u66 66),Z2679,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3465,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3992,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2083⟩,⟨⟨(R u65 Z449 65),Z2794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1071,Z3613,Z1071,Z1071⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z4081 u43 43),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2257⟩,⟨⟨Z654,Z3003,Z654,Z654⟩,⟨Z1224,Z3799,Z1224,Z1224⟩,⟨Z1789,(R Z4118 u43 43),Z1789,Z1789⟩,(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 (R u82 Z2577 82) 98),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z3227 u125 125) u128 128),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1395 32),(R Z3916 u60 60),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u34 Z1911 34),(R Z4150 u60 60),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u15 Z309 15),Z2692,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z983 18),Z3540,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1535,Z4012,Z1535,Z1535⟩,(R u34 Z2122 34)⟩,⟨⟨Z512,(R (R Z2907 u119 119) u128 128),Z512,Z512⟩,⟨(R u82 Z1115 82),Z3639,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4090,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,Z2267⟩,⟨⟨(R Z666 u79 79),(R u127 (R u123 Z3049 123) 127),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1254,Z3808,Z1254,Z1254⟩,⟨(R u98 Z1827 98),(R (R Z4122 u43 43) u60 60),(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u127 (R u123 Z3063 123) 127),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1316 82),Z3830,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1850 u104 104),(R Z4133 u48 48),(R Z1850 u104 104),(R Z1850 u104 104)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z2615 u55 55) u59 59),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3327,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1464,Z3945,Z1464,Z1464⟩,⟨(R u98 Z1950 98),(R Z4166 u62 62),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z333,(R (R Z2726 u55 55) u61 61),Z333,Z333⟩,⟨Z1023,Z3577,Z1023,Z1023⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z4039 u43 43),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u98 Z2154 98)⟩,⟨⟨(R u15 Z621 15),(R (R Z2934 u59 59) u61 61),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3739,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),(R Z4103 u43 43),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z2485 u104 104) u111 111) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z3123 u128 128),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1332 82),Z3849,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1881,(R (R Z4137 u48 48) u56 56),Z1881,Z1881⟩⟩,⟨⟨(R u65 Z233 65),Z2647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z909 82),Z3339,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1494 u95 95),Z3954,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u40 Z2018 40)⟩,⟨⟨Z387,(R (R Z2779 u56 56) u62 62),Z387,Z387⟩,⟨Z1043,Z3594,Z1043,Z1043⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z4054 u43 43),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,Z2252⟩,⟨⟨Z637,Z2965,Z637,Z637⟩,⟨Z1212,Z3787,Z1212,Z1212⟩,⟨Z1765,(R (R Z4115 u43 43) u48 48),Z1765,Z1765⟩,(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u18 Z2557 18) 34),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z821,(R (R Z3224 u125 125) u128 128),Z821,Z821⟩,⟨(R (R Z1366 u31 31) u59 59),Z3881,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1901,Z4144,Z1901,Z1901⟩⟩,⟨⟨(R Z298 u66 66),Z2680,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z917,Z3467,Z917,Z917⟩,⟨Z1500,(R Z3995 u43 43),Z1500,Z1500⟩,Z2096⟩,⟨⟨(R u65 Z450 65),Z2795,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1072,Z3614,Z1072,Z1072⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4082 u43 43),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2261⟩,⟨⟨Z663,Z3004,Z663,Z663⟩,⟨Z1227,Z3803,Z1227,Z1227⟩,⟨Z1796,(R Z4119 u43 43),Z1796,Z1796⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 (R u82 Z2583 82) 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z3229 u128 128),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1399 32),(R Z3929 u43 43),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u98 Z1936 98),Z4155,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u15 Z314 15),Z2697,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u82 Z997 82),Z3543,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1536,(R Z4014 u60 60),Z1536,Z1536⟩,(R u34 Z2125 34)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1121 82),Z3641,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1730 98),Z4094,(R u98 Z1730 98),(R u98 Z1730 98)⟩,Z2268⟩,⟨⟨Z700,(R u127 (R u123 Z3050 123) 127),Z700,Z700⟩,⟨Z1267,Z3809,Z1267,Z1267⟩,⟨(R u98 Z1828 98),(R (R Z4123 u43 43) u62 62),(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2367⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091628 ok1091628)
