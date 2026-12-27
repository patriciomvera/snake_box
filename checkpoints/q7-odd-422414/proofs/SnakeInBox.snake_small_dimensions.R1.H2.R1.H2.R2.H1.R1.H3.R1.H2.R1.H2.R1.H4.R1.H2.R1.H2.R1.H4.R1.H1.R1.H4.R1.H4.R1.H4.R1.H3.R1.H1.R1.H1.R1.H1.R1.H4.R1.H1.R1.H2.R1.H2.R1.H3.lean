import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2577961 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369355310) (lf 90119) (lf 90119)) (lf 1360113478899417102) (lf 48934106587207) (lf 3162371)) (node (node (lf 3154239499) (lf 131956025983066) (lf 3154239499) (lf 3154239499)) (lf 16980074669) (lf 53332555702301) (lf 3195205)) (node (lf 1269787) (lf 1663051) (lf 15638257863) (lf 3375473)) (node (lf 1876141) (lf 62127843434513) (lf 132506990739664) (lf 13087473688))) (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 6510288983) (lf 3391755)) (node (node (lf 44533509398541) (lf 16241279077) (lf 44533509398541) (lf 44533509398541)) (lf 1859779) (lf 9298154428528259072156) (lf 3539279)) (node (lf 120409073885339) (lf 129207314800843) (lf 132506789159081) (lf 3375481)) (node (lf 1035920284480454790) (lf 123709085556881) (lf 16309313715) (lf 10469531676))) (node (node (node (lf 9740205152083657170950) (lf 15704342595) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482931) (lf 1008925627905638600) (lf 3309861)) (node (lf 10403111059) (lf 43435608825863) (lf 12987084341976450695248) (lf 3539291)) (node (lf 157236471218198) (lf 14027432139) (lf 129758144512170) (lf 3359103)) (node (lf 58827026554891) (lf 102157552558725185994768402) (lf 1990871) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 133054732320846) (lf 10403045515) (lf 10403045515)) (lf 1531963) (lf 990912328639266970) (lf 3309875)) (node (lf 5838675991) (lf 1646665) (lf 827491) (lf 3457383)) (node (lf 319523) (lf 12322848423038629232654) (lf 139104127639757) (lf 117657408552976)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 14020102025498824900700) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 11745444006) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 5301985295) (lf 15369764960) (lf 5301985295) (lf 5301985295)) (lf 2072749) (lf 123709890977997) (lf 3342661)) (node (lf 6107144219) (lf 58829979623499) (lf 15503777959) (lf 3482023)) (node (lf 3154452519) (lf 62127843385361) (lf 132506990739664) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (lf 3959840787) (lf 53332287332377) (lf 3424537)) (node (node (lf 14026940559) (lf 128658296356966) (lf 14026940559) (lf 14026940559)) (lf 1679555) (lf 6510338127) (lf 3359063)) (node (lf 981870491076804746) (lf 8043708269824413548682) (lf 1925227) (lf 3473785)) (node (lf 7046832169) (lf 132505178546321) (lf 2007157) (lf 119857237147676))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825623063) (lf 51133398278171) (lf 3162411)) (node (lf 14161436819) (lf 56630151012359) (lf 15101272273) (lf 3440993)) (node (lf 10537345169) (lf 14832771277) (lf 68727060930667) (lf 3473791)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 8658001977) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 172627285327898) (lf 120410617757850) (lf 3473719)) (node (lf 188423) (lf 5973352521) (lf 1876195) (lf 3211625)) (node (lf 1368227) (lf 114363102478534) (lf 139104396091565) (lf 15369109520)) (node (lf 7315234859) (lf 7852466261) (lf 16980549869) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 113262180548666) (lf 1597579) (lf 1597579)) (lf 26941189365777) (lf 14564384979) (lf 3416479)) (node (node (lf 113809185431687) (lf 133055940280416) (lf 113809185431687) (lf 113809185431687)) (lf 1597507) (lf 121510733455517) (lf 3162443)) (node (lf 6107127827) (lf 58829174300683) (lf 62129454243913) (lf 3391859)) (node (lf 6912598055) (lf 114912858316945) (lf 1666395641519816786) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 14631329882) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 103971162662587912732344344) (lf 3359007)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 1876169) (lf 778331) (lf 3490135)) (node (lf 1286299) (lf 5436448843) (lf 1630362445917470762) (lf 3219847)) (node (lf 15637749897) (lf 8855446076609772716176) (lf 8389566549) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 117661569302606) (lf 1812062219) (lf 1812062219)) (lf 170428060811286) (lf 12765570287955625000986) (lf 3359023)) (node (lf 46731190542357) (lf 118211393167559) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 15100780689) (lf 1695823) (lf 59930564993069) (lf 85771570872336)) (node (lf 102816082649227) (lf 133605361377491) (lf 8657903673) (lf 14631067738))) (node (node (node (lf 42333143965709) (lf 131955757547606) (lf 42333143965709) (lf 42333143965709)) (lf 12550758555) (lf 68725987057755) (lf 3391803)) (node (lf 118207768879239) (lf 14564270279) (lf 1892455) (lf 3441003)) (node (lf 434221) (lf 113813011087502) (lf 1974385) (lf 133050571571216)) (node (lf 1941677) (lf 14564368595) (lf 1056863) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 972895731106496662) (lf 3547567)) (node (node (lf 783705509597364358) (lf 15704342629) (lf 783705509597364358) (lf 783705509597364358)) (lf 811075) (lf 139103322218709) (lf 3408207)) (node (lf 85232590957988797898440714) (lf 99740291233316286277107722) (lf 7584161833) (lf 3539315)) (node (lf 96218610196615) (lf 132506252353743) (lf 16443662563) (lf 10469269532))) (node (node (node (lf 1122313) (lf 1597541) (lf 1122313) (lf 1122313)) (lf 1089970077883973778) (lf 123709622509721) (lf 3490079)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 1026937276964864194) (lf 1843297) (lf 3391835)) (node (lf 6375563279) (lf 6241787981) (lf 130307900334251) (lf 3441021)) (node (lf 58827026571307) (lf 63227623530515) (lf 1135041812513980596) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 15369617486) (lf 5033385995) (lf 5033385995)) (lf 466997) (lf 121510733439131) (lf 3506479)) (node (lf 954862087519248530) (lf 118211393151111) (lf 8634112179769926238370) (lf 3342691)) (node (lf 1843353) (lf 12322848423588720623686) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 6862972516324592599178) (lf 8929188018558074372242) (lf 1693423836420833336) (lf 1335397))) (node (node (node (lf 1140973575) (lf 14630559834) (lf 1140973575) (lf 1140973575)) (lf 1532061) (lf 68725718605853) (lf 3522875)) (node (lf 10330573028832560988168) (lf 14027399305) (lf 1612345848116297766) (lf 3178861)) (node (lf 1482915) (lf 53331750412361) (lf 13577380161132188991536) (lf 10939990040)) (node (lf 26941189349391) (lf 16443449557) (lf 8658067553) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899384334) (lf 48934106488855) (lf 3187075)) (node (node (lf 5301723147) (lf 133055537627226) (lf 5301723147) (lf 5301723147)) (lf 16980074653) (lf 68725987057693) (lf 3227973)) (node (lf 1946378259) (lf 50033081294923) (lf 15638257831) (lf 3408241)) (node (lf 1876149) (lf 62128917192781) (lf 16175169768) (lf 113259898847256))) (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 7717953587) (lf 53332287348761) (lf 3244303)) (node (node (lf 44533509398537) (lf 16242221170) (lf 44533509398537) (lf 44533509398537)) (lf 630857) (lf 9298167940976408625308) (lf 3162451)) (node (lf 120409073868947) (lf 120410416439435) (lf 1080992019110461608) (lf 3408249)) (node (lf 1384489) (lf 132505178579089) (lf 16309182643) (lf 13087506460))) (node (node (node (lf 92918464454791) (lf 15705071722) (lf 92918464454791) (lf 92918464454791)) (lf 12148170901) (lf 977398781112287384) (lf 3326245)) (node (lf 12013723795) (lf 56630687899719) (lf 12987084341976450662480) (lf 3318163)) (node (lf 157236471218190) (lf 14832738507) (lf 129758144315562) (lf 3383707)) (node (lf 58827831861259) (lf 102158438002440724053245970) (lf 1892567) (lf 1597475))) (node (node (node (lf 11476787339) (lf 138552290541646) (lf 11476787339) (lf 11476787339)) (lf 32439015923739) (lf 120960977617050) (lf 3359031)) (node (lf 5838675991) (lf 5436416071) (lf 860261) (lf 3506535)) (node (lf 352291) (lf 114912858300615) (lf 139104127639725) (lf 119856431841296)) (node (lf 1417261) (lf 7852433491) (lf 1711438235534524524) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 138550143057966) (lf 1597575) (lf 1597575)) (lf 11745443982) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 81605370723237347941498886) (lf 126458870415456) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 2072733) (lf 139103322218715) (lf 3162439)) (node (lf 50029725442067) (lf 58829040082955) (lf 1044962122311188646) (lf 3506545)) (node (lf 56628003282983) (lf 62128917192721) (lf 1990771) (lf 10201374744))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 7718002739) (lf 6510288969) (lf 3244315)) (node (node (lf 936828446616682632) (lf 131956831289446) (lf 936828446616682632) (lf 936828446616682632)) (lf 1745091) (lf 794719) (lf 3408215)) (node (lf 1286173) (lf 8634004080183119200394) (lf 59930565173323) (lf 3506553)) (node (lf 7046897705) (lf 132506252353681) (lf 8389566579) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 16241942642) (lf 1138699) (lf 1138699)) (lf 3825524759) (lf 51133398212635) (lf 3260715)) (node (lf 7748434236364146507923) (lf 56630687883271) (lf 123709823844560) (lf 3473761)) (node (lf 1286297) (lf 15906513101) (lf 62129722712109) (lf 3506559)) (node (lf 102816082665643) (lf 133605361361107) (lf 7852597337) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 15369683030) (lf 13624500363) (lf 13624500363)) (lf 1414162721943142426) (lf 1810525) (lf 3506487)) (node (lf 5838659591) (lf 7047094345) (lf 1908965) (lf 3309929)) (node (lf 1400995) (lf 936862535504150670) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 7315267629) (lf 5973385237) (lf 16980549853) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 14564384967) (lf 3449251)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 581699) (lf 139103053766861) (lf 3244363)) (node (lf 3959644171) (lf 58829979607051) (lf 7047274569) (lf 3424627)) (node (lf 56628003266567) (lf 123709085573321) (lf 1666395641519816754) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 133603213598867) (lf 123709622509781) (lf 3408159)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 1745101) (lf 6376054863) (lf 3539287)) (node (lf 1810589) (lf 6241755211) (lf 1630362445917274154) (lf 3375485)) (node (lf 127554691580040) (lf 1728595) (lf 8389566517) (lf 128653330300956))) (node (node (node (lf 2885804043) (lf 119860592590926) (lf 2885804043) (lf 2885804043)) (lf 170428060712982) (lf 12765570287955624935450) (lf 3408175)) (node (lf 86321931657363) (lf 127007486189767) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 1843357) (lf 44535523139599) (lf 68727060930637) (lf 9663963152)) (node (lf 129205167055019) (lf 120410953375891) (lf 8657772601) (lf 15033172003))) (node (node (node (lf 918828892453707914) (lf 133055269191766) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816283967642) (lf 53332555816989) (lf 3440955)) (node (lf 83573018345606) (lf 15638012103) (lf 57731273482311) (lf 3457387)) (node (lf 10773348927599370633250) (lf 1712209) (lf 62129722695761) (lf 138548129792016)) (node (lf 15906218125) (lf 14832804051) (lf 25636634718) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 15369453626) (lf 1543626759) (lf 1543626759)) (lf 62125695672337) (lf 1777753) (lf 3383707)) (node (node (lf 927820697673220230) (lf 15705350250) (lf 927820697673220230) (lf 927820697673220230)) (lf 1630403) (lf 123709890928797) (lf 3440975)) (node (lf 102814874558611) (lf 120410416455883) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 127005338443943) (lf 123709085573265) (lf 16443662547) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 1876163) (lf 13745036271623) (lf 13745036271623)) (lf 1482805) (lf 119311441666201) (lf 3522847)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 1630279) (lf 53332555800657) (lf 3440987)) (node (lf 6375530511) (lf 7315529805) (lf 130307900137643) (lf 3473789)) (node (lf 58827831877675) (lf 63228026216531) (lf 1103514964915290292) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 126457662455886) (lf 5033517067) (lf 5033517067)) (lf 3825541145) (lf 121510733373595) (lf 3522863)) (node (lf 1237015) (lf 127007486173319) (lf 8929260084949279064226) (lf 3359079)) (node (lf 1843345) (lf 100948774286038799349235726) (lf 139104396091627) (lf 9664225296)) (node (lf 8633913991695816810658) (lf 8929206032956583854226) (lf 1693423835615526968) (lf 1876131))) (node (node (node (lf 3154255887) (lf 15369715802) (lf 3154255887) (lf 3154255887)) (lf 2072763) (lf 68725987057749) (lf 3350935)) (node (lf 10268893333) (lf 15638143177) (lf 1612345848116068390) (lf 3244397)) (node (lf 1417385) (lf 62127843434569) (lf 13577380161132188794928) (lf 95667712540696)) (node (lf 26941189316623) (lf 16443482325) (lf 1056881) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 1360112928808026126) (lf 47834326425623) (lf 3195139)) (node (node (lf 3154239495) (lf 138553095848026) (lf 3154239495) (lf 3154239495)) (lf 1482909) (lf 68725718556701) (lf 3260741)) (node (lf 1946378251) (lf 58829174317131) (lf 128108608413863) (lf 3441009)) (node (lf 1026919682631073954) (lf 62127843418129) (lf 16175169744) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 138550948364346) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 5973401625) (lf 3375377)) (node (node (lf 10035389073414974177288) (lf 16912449637) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11953940565911115726914) (lf 6510338139) (lf 3277139)) (node (lf 120409073868939) (lf 129206509461643) (lf 1049465172316979368) (lf 3424633)) (node (lf 3825541159) (lf 132506252353737) (lf 133605898215603) (lf 113260167282716))) (node (node (node (lf 756688309946753158) (lf 16107044931) (lf 756688309946753158) (lf 756688309946753158)) (lf 2007221) (lf 1008925627905540248) (lf 3211559)) (node (lf 12013756563) (lf 56630687948871) (lf 15101305049) (lf 3375457)) (node (lf 157236471185422) (lf 15906480331) (lf 129207784521898) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 102158438020455122562727954) (lf 16242229462) (lf 1597603))) (node (node (node (lf 13624270987) (lf 119861129461846) (lf 13624270987) (lf 13624270987)) (lf 172627285393450) (lf 120960977551514) (lf 3408183)) (node (lf 188435) (lf 5973286983) (lf 893029) (lf 3539303)) (node (lf 417827) (lf 114912858300559) (lf 130307900154029) (lf 123154966773776)) (node (lf 3288703019) (lf 5704933397) (lf 1711438235534524508) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 11745411214) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 113809185431691) (lf 128657893703776) (lf 113809185431691) (lf 113809185431691)) (lf 16980025501) (lf 123709890977949) (lf 3211591)) (node (lf 50031738724379) (lf 58829979639883) (lf 1908841) (lf 3539313)) (node (lf 6912548903) (lf 123709085573325) (lf 64329148555315) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 7717937171) (lf 53332287234073) (lf 3391773)) (node (node (lf 1204243) (lf 133056342933606) (lf 1204243) (lf 1204243)) (lf 1679561) (lf 6376087639) (lf 3424599)) (node (lf 1279072873654468628) (lf 8634058123378647646346) (lf 59930565173291) (lf 3539321)) (node (lf 11342766217) (lf 8265082710607389065360) (lf 7852679253) (lf 10469810204))) (node (node (node (lf 1006739467) (lf 16912449603) (lf 1006739467) (lf 1006739467)) (lf 3422871575) (lf 50033349713947) (lf 3309867)) (node (lf 15944596496403) (lf 98530627489893313900199942) (lf 1859683) (lf 3490145)) (node (lf 15100780697) (lf 15906611405) (lf 68726792478797) (lf 3539327)) (node (lf 129204361732267) (lf 120410819158163) (lf 7852597305) (lf 14362632278))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 12550824107) (lf 53332555817045) (lf 3522871)) (node (lf 712727) (lf 7047159881) (lf 1941733) (lf 3359083)) (node (lf 1466531) (lf 114363102478478) (lf 9298226494919463764140) (lf 128652524994576)) (node (lf 1417387) (lf 7852499029) (lf 16980484317) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 26941189333009) (lf 14430134471) (lf 3482023)) (node (node (lf 113811198697611) (lf 15435874405) (lf 113811198697611) (lf 113811198697611)) (lf 614467) (lf 121510733389981) (lf 3342667)) (node (lf 6107127819) (lf 99739700883462732043010058) (lf 7047274537) (lf 3473779)) (node (lf 6912532487) (lf 132505178595529) (lf 1666395641519685682) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 837768498751226002) (lf 119311441764505) (lf 3440927)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 1876173) (lf 778327) (lf 3277145)) (node (lf 1812127759) (lf 7315497035) (lf 1630361895557480490) (lf 3391869)) (node (lf 1400875) (lf 50033618231379) (lf 112434676543674628493180980) (lf 131951865233436))) (node (node (node (lf 5033287691) (lf 123159127523406) (lf 5033287691) (lf 5033287691)) (lf 170427658059798) (lf 12765570287405265141786) (lf 3440943)) (node (lf 117108525703317) (lf 113812943986823) (lf 106994141370980030466244642) (lf 3260771)) (node (lf 1253521) (lf 44535523106831) (lf 68727060930605) (lf 10939924496)) (node (lf 129204361715851) (lf 133605092909203) (lf 1693423836420964440) (lf 15033720928))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 1532085) (lf 68725718605909) (lf 3473723)) (node (lf 1253401) (lf 14564335817) (lf 56631493189671) (lf 3506539)) (node (lf 1384611) (lf 53331750412365) (lf 62129722695729) (lf 85772107743256)) (node (lf 1433647) (lf 16443416787) (lf 1056893) (lf 13087653934)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 11216124826914660876304) (lf 53332287348821) (lf 3424519)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 1663171) (lf 139103322218701) (lf 3457359)) (node (lf 120407060603027) (lf 129206509478091) (lf 132506789404873) (lf 3342709)) (node (lf 127005338427527) (lf 132505178595473) (lf 134706483716307) (lf 95667980976156))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 3825639475) (lf 123709622493337) (lf 3178789)) (node (lf 10403094675) (lf 47834058006599) (lf 106390194929471084095537232) (lf 3473755)) (node (lf 157231907782670) (lf 5436448781) (lf 129207851638955) (lf 3506557)) (node (lf 32438747488267) (lf 50033618214931) (lf 1135041811574325428) (lf 11678277678))) (node (node (node (lf 80396297311661228071944203) (lf 128656685744206) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 466985) (lf 120410684874907) (lf 3178801)) (node (lf 1677910035) (lf 8486430125394151096454) (lf 8929278099347788546210) (lf 3408231)) (node (lf 123155772539024) (lf 12322848423588720623630) (lf 132507057873101) (lf 13087408144)) (node (lf 8633859947400709554314) (lf 1744981) (lf 2072701) (lf 15435874339))) (node (node (node (lf 5301739535) (lf 126458467762266) (lf 5301739535) (lf 5301739535)) (lf 12550840477) (lf 53332555767837) (lf 3547567)) (node (lf 10268893321) (lf 15638012041) (lf 1612345298024710182) (lf 3342701)) (node (lf 1482921) (lf 62128917192783) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 25841409253391) (lf 9003002018649834406036) (lf 1056865) (lf 123156980039726))))) (node (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 12617996333166656897094) (lf 3227907)) (node (node (lf 5301723143) (lf 15033213024) (lf 5301723143) (lf 5301723143)) (lf 2072757) (lf 123709890978005) (lf 3293509)) (node (lf 3959660571) (lf 43435877294091) (lf 15504007367) (lf 3457393)) (node (lf 1368103) (lf 62128917192777) (lf 16175136976) (lf 119856968712216))) (node (node (node (lf 79187223900077411688054791) (lf 13825065027) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 63225475784723) (lf 6510288981) (lf 3490065)) (node (node (lf 82209907429028706310520840) (lf 16913309820) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1646787) (lf 6510338135) (lf 3342675)) (node (lf 837755303000948874) (lf 129207314768011) (lf 1080992018976014504) (lf 3449251)) (node (lf 3825606697) (lf 123709085524113) (lf 1099011914909499570) (lf 117658213859356))) (node (node (node (lf 900803498022609030) (lf 16107724912) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825623079) (lf 1794139) (lf 3309863)) (node (lf 14161240211) (lf 47834057990151) (lf 15101305041) (lf 3408225)) (node (lf 1288081172219478030) (lf 13758980237) (lf 1941613) (lf 3441023)) (node (lf 90068884478223274941366282) (lf 120410953392339) (lf 8658002025) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 123159664394326) (lf 11476885643) (lf 11476885643)) (lf 172627285393434) (lf 990912328639266970) (lf 3424567)) (node (lf 5838659603) (lf 7047028807) (lf 958565) (lf 3178857)) (node (lf 811043) (lf 113813078204559) (lf 139104396091597) (lf 9664503824)) (node (lf 3020251149) (lf 6241853525) (lf 1711438235534458972) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 119311441748167) (lf 3350935)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 1135009372759752860) (lf 139103053766869) (lf 3342663)) (node (lf 3959644179) (lf 50033081278475) (lf 7584161895) (lf 3359091)) (node (lf 3154436103) (lf 132505178595533) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 92487031319405306755432466) (lf 6510288921) (lf 3490077)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 1745097) (lf 6376087631) (lf 3473751)) (node (lf 1279072873654468620) (lf 1679437) (lf 1630362445917470794) (lf 3187075)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 7852679221) (lf 15369207836))) (node (node (node (lf 2885787659) (lf 16913031292) (lf 2885787659) (lf 2885787659)) (lf 170428060811302) (lf 12765570287955625001034) (lf 3326251)) (node (lf 29139004497941) (lf 98531217785703672605851654) (lf 63229100089443) (lf 3514795)) (node (lf 1286289) (lf 15906480269) (lf 68726792478765) (lf 83572547584016)) (node (lf 129205167038635) (lf 133604958691475) (lf 7852466233) (lf 14630469667))) (node (node (node (lf 24740957921293) (lf 128657222615126) (lf 24740957921293) (lf 24740957921293)) (lf 12550824091) (lf 53332555817037) (lf 3359035)) (node (lf 118207768879251) (lf 14027399367) (lf 2007269) (lf 3391851)) (node (lf 1859747) (lf 114363102445710) (lf 9298240007367613317292) (lf 131951059927056)) (node (lf 15906218155) (lf 7852433429) (lf 139104597410012) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 123157785346106) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688745) (lf 14430134423) (lf 3514795)) (node (node (lf 113811198697607) (lf 15436914790) (lf 113811198697607) (lf 113811198697607)) (lf 680003) (lf 139103053766813) (lf 3359055)) (node (lf 6107389979) (lf 99740291179273090748661770) (lf 7584161865) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 114912858284177) (lf 1666395090623021106) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 1876035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1089973376486105250) (lf 123709622509769) (lf 3473695)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 1876181) (lf 778319) (lf 3359067)) (node (lf 6375563287) (lf 5167996941) (lf 130307900334283) (lf 3416479)) (node (lf 32438747504683) (lf 63228026200147) (lf 139104664576213) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 13825253454) (lf 2885902347) (lf 2885902347)) (lf 3825639449) (lf 121510733439179) (lf 3457327)) (node (lf 810733705035423890) (lf 127008023109831) (lf 133606435250403) (lf 3309923)) (node (lf 15100747921) (lf 43435743043599) (lf 110016824868412175078228012) (lf 95667175669776)) (node (lf 129205167022219) (lf 133605361344659) (lf 1693423836420964408) (lf 1876003))) (node (node (node (lf 1140973579) (lf 123159932829786) (lf 1140973579) (lf 1140973579)) (lf 1532077) (lf 68725718605901) (lf 3506491)) (node (lf 10330573028832560988180) (lf 15638077641) (lf 1612345848116297798) (lf 3539307)) (node (lf 1417379) (lf 62127843434573) (lf 13577380161132188991568) (lf 10200834072)) (node (lf 26941189349415) (lf 14832836821) (lf 8658067569) (lf 113261375242286)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 1466419) (lf 53332287348809) (lf 3326217)) (node (node (lf 26939175837705) (lf 16108003440) (lf 26939175837705) (lf 26939175837705)) (lf 1728707) (lf 139103322218653) (lf 3490127)) (node (lf 120407060603019) (lf 129207314784459) (lf 132506789404841) (lf 3252619)) (node (lf 1035923583082487970) (lf 132506252353741) (lf 16309313747) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 7852204085) (lf 123709622395033) (lf 3195173)) (node (lf 12013707411) (lf 56630151028807) (lf 12987084341976450695256) (lf 3490139)) (node (lf 1288081172219478030) (lf 7315628109) (lf 129758144512202) (lf 3539325)) (node (lf 58827831894059) (lf 63228026183699) (lf 1990887) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 131955220676686) (lf 13624254603) (lf 13624254603)) (lf 466969) (lf 120960977617098) (lf 3277107)) (node (lf 204823) (lf 8486466154191170060422) (lf 1876069) (lf 3424615)) (node (lf 1335331) (lf 12322848423588720590862) (lf 132507057873069) (lf 113259361976336)) (node (lf 8633913990596238000266) (lf 5973385299) (lf 68727329366109) (lf 15436374118))) (node (node (node (lf 43433863553039) (lf 128657491050586) (lf 43433863553039) (lf 43433863553039)) (lf 16980074677) (lf 68725987057741) (lf 3178821)) (node (lf 972861642219094152) (lf 8560262142083443769480) (lf 15638257891) (lf 3285391)) (node (lf 1876137) (lf 53331750412305) (lf 132507057856721) (lf 10201096216)) (node (lf 1360113478899417126) (lf 1761367) (lf 8657969249) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f63b282190ff9 0x22fe1be84a906b1 0x23060b0816709f1 0xdb2461c2f50571) (w 0x802462c37105de 0x1d0c36d48c780f6 0x232e3a186309193 0x222a466c7270ca9)) (q (w 0x10bc3c748cf8a1e 0x223c217879291a3 0x2356031809891a7 0x222a46bc39106d9) (w 0x1c9c39248d191a2 0x236e393870491b3 0x45c40b48dd8e4a 0x10ee21d82b891bf))) (q (q (w 0x1b22470c7430ca1 0x239639288e38e4e 0x1752473c4ab0985 0x45c40e48e98a1e) (w 0x232c36248eb90fa 0x23be3a585f291db 0x514478c6390c2e 0x186c3a085f291e7)) (q (w 0x1c8247bc72111eb 0x23b447348f98e86 0x1b143a1874091f7 0x23fe26188fd8be6) (w 0x23a427b88c90e41 0x1d0c33749018a1e 0x1a1c36186408cdf 0x1762481c2a502e6)))) (q (q (q (w 0x1854370490591ee 0x502484c4fd120f 0x23dc47448fb91f6 0x243647c86629217) (w 0x14fa487c32108bd 0x230a488c29d0542 0x1c02489c36f0682 0xe5c15c49158e86)) (q (w 0xbe401b43918722 0x186431d403786ca 0x1a0c38f86fa8c77 0x189a2abc2a50aae) (w 0x74c10746278d9e 0x24660c881fe922f 0x167622f859d0a7d 0x18da470c8e10e01))) (q (q (w 0xdc248dc6570e12 0xe2c261491d8576 0x248608b8142923f 0x21da489c91306e1) (w 0x802491c4ab0962 0x8cc00b4925837e 0xe6c1b7492782da 0xbcc28285249253)) (q (w 0x24ae2d985e28a0b 0x245436d492d8bea 0x23742bc46db8aee 0x1524287892f8bb6) (w 0xe3c15c49318bea 0x50a499c2ef05ba 0x37c0a249359236 0x24e62ad8580926f))))) (q (q (q (q (w 0x209249dc55b0a7d 0x1b1a49ec28b04f2 0x130449fc7350e6e 0x20b43e680169283) (w 0x251630d87329287 0x1a724a3c6cf0d99 0xd7c3a489498e12 0x2536367869e9297)) (q (w 0x94c4a7c6130ccd 0x254e4a2863092a3 0x4fc4aac8ed0981 0x47c00b49578956) (w 0x1d0c35b4959823a 0x256e30b86768d6f 0x18cc4aec7370ce1 0x256e4ad86be92bf))) (q (q (w 0x1f4641887d1002d 0x5a35bc6b70e65 0x5a4b0c7ef109e 0x5a4b1c7d5106a) (w 0xae23e0c80f0f82 0xb5c1b449658726 0x2596244896492cf 0xae24b4c7470be5)) (q (w 0x11924b5c49d0932 0x10ea4b6c4930636 0x185432b4435886a 0x25be1c682b88877) (w 0x21424b8c4b510e9 0x540934973896a 0x12dc4b949758022 0xae43ed801692e7)))) (q (q (q (w 0xa7414f845e8fb7 0x25e63a1866292ef 0x24362ec890d04a5 0x18e412986170cd5) (w 0x13b427785ee92f7 0x25fe39386ac92fb 0x260e20589818c6a 0x1c844c2c7430d51)) (q (w 0x26262ec840b130f 0x18d24c5c9150c61 0x25ec09e498d929e 0x26463848748931f) (w 0x80c32bc5f30cae 0x196e30c865a9327 0x25fc34d49958406 0x124c15c49978816))) (q (q (w 0x266e4c286c49333 0x1cd24cec4c10816 0x185c31c499f8e6e 0x21ac3e681848c2f) (w 0x268633f82a48f9b 0x1fbe45387ef0309 0x183e0b9860f0c85 0x1302321c32308c9)) (q (w 0x74c10449a391fa 0x269e0e98542934b 0x99c4d4c95d0cc9 0x122c23149ab84aa) (w 0x26be3a18696935b 0x1cdc35c49b18d8a 0x4f2355c6ab1367 0xb441b749b5931a)))))) (q (q (q (q (q (w 0x26e636f84fa936f 0x26ee43183991171 0xe94414885912d5 0x252431b49bd8732) (w 0x26e630989b8937f 0x1fe2466c8cd0ccd 0x19404c49c1896a 0xb7a4e1c36f06d2)) (q (w 0x12d443549c58536 0x1fe44c18144938f 0x272e25b87f69393 0x273625a84b110c9) (w 0x20b24e7c32308bd 0x143c27d49d1896a 0x102c1af885093a7 0x184c30a86ad0d3a))) (q (q (w 0x27560a286350c6e 0x275e3de87f5002d 0x1f2641487c9002d 0x276625a84ab10cd) (w 0x22324edc4ab1115 0x12ac44889dd899e 0x2786255888893bf 0x21da4f1c4ab0fa9)) (q (w 0x222a4f2c7ab0212 0x74410549e78bfa 0x24cc2c349e9812a 0x160c17b85249267) (w 0x41c3d849eb8b0a 0x1b3c3a549ed903a 0x223a31cc6390e97 0x161a4f7c5fb0bfa)))) (q (q (q (w 0x27ce17a89f185f6 0x1fe24fac6150e0d 0x11e443b49f78842 0x150a4fcc7ab1126) (w 0x15ba4fdc1ed03e2 0xec24fec4ed0696 0x1bb24ffc2af0566 0x280e3908a018e86)) (q (w 0x1062502c2db06dd 0x23842bc4a078766 0x2826393871291c3 0x99c2c98a0b8ce6) (w 0x7bc2b64a0d8456 0x161c2c182090696 0x61c0c8888f0ffa 0x175c127850d119e))) (q (q (w 0x186c30887210cca 0x17c42c9870f0e22 0x223444584cf1112 0x1bb2507c8930b56) (w 0x160c4474915922a 0x175a508c5470a92 0x152446785311406 0x1d0c3874a138be2)) (q (w 0x285e2a38582942b 0x286614d829f0831 0x106250dc19110f9 0x11a418d8367086a) (w 0x1cca50ec3d301de 0x28543804a1f9402 0x1c4439b86649443 0x8ac2c9824f1447))))) (q (q (q (q (w 0x25164a2870e944b 0x8ac513c5930bca 0xfdc20c4a298be2 0x28b61b9836e9457) (w 0x28be3b885c10ec1 0x22b2518c4ed0ad9 0x21ca519c5c30b82 0x28cc51ac86d0b7e)) (q (w 0x28de4cf87229467 0x61c0c8820d0ff9 0x814466824e9473 0x28f646682049477) (w 0x28ee11581bf1475 0x9cc51fc1ed03b9 0x9cc0318a3e9483 0x291639786009487))) (q (q (w 0x291e0b980030c7a 0x175a524c1b90382 0x186c39081b30a1a 0x68c52482050ca2) (w 0xbc13b8275030a 0x48c4b180190052 0x16ac52180611246 0x28ec1168223102e)) (q (w 0x1f5444488931122 0x1d42f88833110e 0x12ac10f816503ea 0x28ee255888c8ca3) (w 0x17044ec46518ca2 0x283a328c6511497 0x292c4484a0f89e2 0x161a328c651141e)))) (q (q (q (w 0x12ac3284a0f86ca 0x186c39985e48ca3 0x11ac06f82530cc6 0x48c50e84630f12) (w 0x22442d588350be2 0xf4c25b88550b82 0x293639b87109497 0x258c5258a25102d)) (q (w 0x16ac42a8097012a 0x224c3fe8891096e 0x27842e089df0956 0x194632889d91246) (w 0x28962c98a2304a1 0x284c2b68585111d 0x205c13981b503da 0x37c512821f0456))) (q (q (w 0x11a43c4831b06ca 0x20d44f084f1143a 0x224444985ab111a 0x25404b896307a6) (w 0x12ac3fe84b710aa 0x276449185c113be 0x205a509c6510322 0x404506c123141a)) (q (w 0x25c04a89631426 0x224425b85ab10aa 0x277c25588930ffa 0x6444ec89230b82) (w 0x170c4ed46518ca2 0x21d2328c65113b2 0x162c2e24a138b56 0x293e12f87889497))))))) (q (q (q (q (q (q (w 0x288e2c98a2304a9 0x81432c86170279 0x48c00b80191492 0x8ac1168249102e) (w 0x221c41987d300ea 0x18408087d5106a 0x292432982048493 0x1c4407280e90c22)) (q (w 0x1d412485931446 0x92644388330fa6 0x28360808a0d12c5 0x25c3fe81910491) (w 0x21542678061141a 0x28442f14249896e 0x1ccc36e84f90a1a 0x1c3c388861b0c22))) (q (q (w 0x290c40b4a0d8be2 0x28342c9821f0456 0x133c3ea87fd0322 0x2544b14a0d911a) (w 0x92450e8a0d012e 0x1e2449184b710aa 0x16ac12e825904be 0x170c2e0888b1122)) (q (w 0x2224449888d13b2 0x14ba124c651106a 0x12ac12446518602 0x180c30080028493) (w 0x180e17789c48c03 0x13e4132895d0db9 0x94a36ec4cf0456 0x1bb42994a0d84be)))) (q (q (q (w 0x16ac2ca4a118c36 0x254612f89509447 0x180e1b8860306d9 0x19c4528c7370ca5) (w 0x295610787fc94a7 0x67a099c1330945 0x5f4147419f82d2 0x287c29a4a5782f6)) (q (w 0x9cc0da85e5143f 0x87c5134a598be2 0x11a4235830114b2 0x223a513c5f108c6) (w 0x1bc41ca852f0a92 0xc0418d86130572 0x16441b8836f0e26 0x20d41d98415078e))) (q (q (w 0x29662e088910b56 0x106c21a8a4f0bb1 0x1ec3fe4a4f906a 0x36c019813d041e) (w 0x1ec0c38a5494b7 0x37c12f813d121a 0x106420d84350f12 0xb6441a85f114b6)) (q (w 0x94a486c4b710aa 0x83c12f87fd0322 0x36c07880330f12 0x1c843338a4f0832) (w 0x18c431a861b0c26 0x223c1ce8765121a 0x14d429781b50a92 0x170444885ab0be2))))) (q (q (q (q (w 0xb641b8830106de 0x94a318c4b710aa 0x3c43c4825f1472 0x1994527841901b6) (w 0x1bbc30d86110e42 0xdc418d86310dda 0x48c092896305b2 0x16ac2f88a270202)) (q (w 0x215452c85c11122 0x4041334611896e 0x170444888170456 0x199623585e48c63) (w 0x19cc31885f108c6 0x1c4c30d86130e66 0x205c11585930e1e 0x12dc42a8a590c22))) (q (q (w 0x224c44688910b56 0x277c4f089230492 0x27642e189db0b82 0xe5415c42498956) (w 0xd341b4856f0c23 0x11a42328415078e 0xb406080168c63 0x1c3e115826a8ddb)) (q (w 0x19e2486c1910409 0x1cfc38786198c32 0x289e2d585e48cf3 0x136a51cc19109f9) (w 0x1782527c16f09d2 0x1a42a24a558906 0x151c2f14a5980ce 0x2976190837094b7)))) (q (q (q (w 0x297e2e085ab1121 0x11ac40b86790bc1 0x10544b1845f0246 0x297c08085f105b2) (w 0x6d452c88911126 0xc8429f85470a8a 0x293c49184b710aa 0x170c25588350b82)) (q (w 0x117a33cc24913b2 0xe5415c83c71456 0xda4376834b13fa 0x14fc0f7867906e2) (w 0x215452c83210a8a 0x170c2e084b7149e 0x1f5441a824913b2 0x19e649184ab1112))) (q (q (w 0x151429f81ef0c61 0x170c2e08a4f0642 0x161417b83ac8c63 0x12dc42a46ed8b06) (w 0x248c33c86310fab 0x12ac12488351112 0x18c03285448493 0x92612489d88cf3)) (q (w 0x27f61c582190af9 0x1502515c50f0bb5 0x12ac3ea4a618ab6 0x298e49183210fab) (w 0x82a532c5a90bdd 0x26a41274a6783a6 0x29ae2ad85ee94d3 0x165a536c4ab0f11)))))) (q (q (q (q (q (w 0xa8426d4a6f8456 0x123c4cc4a7182de 0x802539c45f1333 0x17c43fe88bd11c2) (w 0xf4c2f6845e917b 0x248c45e8097002e 0x1f542a381b513c6 0x20d42a2806300ea)) (q (w 0x14fc2ad888f119e 0x298c2e089e114e2 0x22f64ec85c30492 0x238609183d308d1) (w 0x24c04881d9002e 0x278c4918835117a 0x1f54124853f0ac6 0x2784538854500c6))) (q (q (w 0x298c4ec85c30b82 0x123c15c48bd8956 0xa6c20a82d108be 0x15843ea88bd06e2) (w 0x170c2e08a710a7e 0x298c12489d913c2 0x12ac4b148bd9246 0xda417a841894c7)) (q (w 0x922538c2b905a2 0x7b40ef8a7584f6 0x125c4ac846294ef 0x37c4da825092b3) (w 0x3bc20c49b584be 0x26d253cc015086a 0x205c3d5822b020e 0x29b453dc4ab1122)))) (q (q (q (w 0xc6c1b38a7514f2 0x1d42e087d513c2 0x544ec83d312b2 0x92449189e314c6) (w 0x123c2498a7092b3 0x2564234845f0182 0x924531801507a6 0x1f544f0892313b2)) (q (w 0x123c24988c292b3 0x8e2461c45f06d2 0x125c53d8a410482 0x248c45e824908b6) (w 0x29c64ec85c113c6 0x224440b822b1369 0x29d408085c10956 0x10d45368a7108c6))) (q (q (w 0x2c16c88c30636 0x1f5404b824913c2 0x104403a8959000e 0x1c42461c92313b2) (w 0x6fc2cb890d14a2 0x224440b87fd0456 0x1c464ef84ab111a 0x1644532c54714c9)) (q (w 0xecc13d871094db 0x25c01688c30832 0x22f4124895905b2 0x170c4ed85c10faa) (w 0x8e2461c07513b2 0xecc3888a4304fe 0x18404a806508d2 0x92403a88c3001a))))) (q (q (q (q (w 0x1f544f18923117a 0x27642e189db0b82 0x17bc1ca856a8e23 0x1ff2461c5bb0572) (w 0x48c23149598956 0x10640788a629487 0xc6c1b1843514f2 0x1f544f0892313b2)) (q (w 0xb444cc89ce886b 0x441918371082a 0xa6c168899894e3 0x57253dc37108be) (w 0xb441b78435072e 0x29c424784970572 0x1c4453d831b053a 0x248c12489d913c2))) (q (q (w 0x1c2437943978faa 0x14d453ec675086b 0x224440b81bf0e1e 0xe5c23181010956) (w 0x248c1248a7b0602 0x276c4ef87d513c2 0x276438885c10b86 0x29d44ac88bd1476)) (q (w 0x5ec0be88c2872f 0x115c15c8037033e 0xdc41b78a630636 0x105c20a83d3078e) (w 0x170c45e8397053e 0x1f543888a710b82 0x9244ec892313c2 0x67e12285ee806f)))) (q (q (q (w 0x8321cbc1ed0415 0x29dc10544178066 0x1c4453889e3117a 0x276449189e10faa) (w 0x99a01bc0370492 0x1cdc37742498456 0x123c1e5845e8e23 0x9a453e8530891f)) (q (w 0x169c12082348fab 0x230e1ca836e917b 0x14d438987270de1 0x186413247138b22) (w 0x27660c3850a9247 0x11a2377ca510ddd 0x1a8a4edc29d053e 0x277e33f86a38e5e))) (q (q (w 0xc5433f872f0d21 0x16ac4314315854a 0x259624389648d23 0x122c4f0c3990995) (w 0x28ee190846893c7 0x2902528c50d0bb5 0x176a520c27302d6 0x17c45154a63884a)) (q (w 0x29c62a485e69457 0x11a253ac9850e01 0x15242bd4a7787a2 0x29f639386de94f7) (w 0xdb253fc2d706e1 0x122415c4a8180c2 0x2a16244845e9507 0x1a5a543c2d106d1)))))))) (q (q (q (q (q (q (q (w 0x118a47cc5d911f2 0x14b42bc4a898686 0xae2545c1ff09f2 0x1612546c433086e) (w 0x2a3420c4a8f8732 0x2a4e1a184571523 0x1cb2541c4871505 0x29b42974995932a)) (q (w 0x19543708a8a94db 0x186c30986150e02 0x94c33186670cd2 0x6442f8825f0a1e) (w 0x10d429946138432 0x25ba30dc73b0c2b 0xe641b446638726 0x6444ca8a2a8ccf))) (q (q (w 0x1e043bc80168e77 0xc522867e8ef3 0x8a4523496f854a 0x9142de49958442) (w 0x5d400b45eb8bd6 0x29161d282b882eb 0x1fe2545c3f90bdd 0x1e9a54ac7f70966)) (q (w 0x1fea54bc865021a 0x136254cc7f9095a 0x1b3c38544d989d2 0x2a6e19083688e17) (w 0x200c16287f70cc6 0xaec40087f509ae 0x50447684be953b 0x11a2550c46b153f)))) (q (q (q (w 0x9bc0934a899512 0x3840a04aa3818a 0x1cdc3194aa5896a 0x2aa62d58904954f) (w 0x1d12555c8fd097d 0x17cc2278aad9366 0x12942fc8471155f 0x17042e184da9563)) (q (w 0xc0c187896e89b7 0x2ad64af82689567 0xcaa55bc107154a 0x2ae6231845f00d2) (w 0x2aee128898d0289 0x9ca2b6c34d0ad9 0x1524297453d8a7a 0x102c4cd84c2957b))) (q (q (w 0x2afe08b81409337 0x2afc553caa70d71 0x25ba560c11708a6 0xae2561c3bd076a) (w 0x161a562c43f087a 0xe7c5224ac78a1a 0xc340848452948b 0x1bcc38486bc9593)) (q (w 0x1bce1868535089e 0xdfc0a188ed0985 0x41c0a048ed80fa 0x2b3611189029597) (w 0x2a02567c47108a5 0x18e40a14a8180d2 0x1b3c38b46398be6 0x1a5238bc6bf0b22))))) (q (q (q (q (w 0xc18b860d0cf6 0x2b4e2b0853e95a3 0x15da385c70b0d99 0xd6256ac511070e) (w 0x1e7256bc4c31362 0x23c40a040d581aa 0x26364c6825095b3 0x156c4054adb8282)) (q (w 0x17ec2fa8add900e 0x1ab447184be95bf 0x10244c0814491c7 0x2b8e1be857695c3) (w 0x260e07689830281 0x201a572c3790985 0x156c573c4c306fa 0x11c43a1880b0d8a))) (q (q (w 0x2ba62f98aab0e82 0x13da575c46b1555 0x2b62576c6d709aa 0x1d2c3584aef822e) (w 0x2bc6205874b8be6 0x1cd439b86c7097d 0x17ca363c4710bc2 0x120c5554af38e8a)) (q (w 0x249c0f781d895eb 0x2be657787f095ef 0x11cc40582830f39 0x1b1c4054afb88e2) (w 0x2aaa363c5a90b6e 0x1c2c2bb4afd88e2 0x2bfe1be870b897e 0x1cd639a87370e89)))) (q (q (q (w 0xa92580c5e10be6 0xdf456e46898d12 0x1b1425f84c308e2 0x26443704add8e86) (w 0x143c27b86e18be6 0x1d242f94991900e 0x200a581c7090e93 0x1b6c27b49919322)) (q (w 0x1cf6367873c8db7 0x11c425e893f0bc1 0x24fe2d485b71016 0x16842a2806315ed) (w 0x1841398af895ef 0x112425e4af98132 0x1abc36581470812 0x15dc38387090c6e))) (q (q (w 0x2be41ce88070a1e 0x1d4401854701da 0x2bdc2d3853906e6 0x151c3de89f7127e) (w 0xda41b983710ff2 0x512224c7f505be 0x24fe03a86cb81da 0x16642b781ef0a89)) (q (w 0x24fa57bc2b30b6e 0x15dc38387090c6e 0x1ff433388070a1e 0xdc41b483730892) (w 0x17043fc8a9905be 0x1fec40185470fea 0x2ba62578ae88893 0x2be6287837d0db5)))))) (q (q (q (q (q (w 0x2bc2582c6cf0d61 0x1cd42f34af181da 0x27dc57447358be6 0x11e406a83fc960f) (w 0x12bc57840d588d6 0x1fdc2e087f9058a 0x2c2640187fb0892 0x17cc13586190e99)) (q (w 0x2c360ac877a9617 0x1ff45848b0f884a 0x1fdc2e087f9160e 0x2a82224c7fb0892) (w 0x17043fc89f701da 0x40424387fd12b2 0x1126224846908be 0x15da363c5470d8d))) (q (q (w 0x143c46ec8e911ba 0x178a4acc803100e 0xb141ac869f0e7a 0xdcc4ac83990fee) (w 0x151c36387fd0996 0x1fec3fc83011006 0xfe42d485c11532 0x1a7e2db880b07f6)) (q (w 0x27dc2128b0d0ff9 0x17043fc869f0e7b 0xe2c0aa87568d3f 0x2a86380857712b3) (w 0x2a82583c27b0fe1 0x156c403850f11ea 0x151c2228afd1016 0x11163fe85c11006)))) (q (q (q (w 0x170454c8afd0ff5 0x2bac1fe4aa18ffa 0x1fd43de8017017e 0xb141be8ad69613) (w 0xc0458483250fee 0x201c2d385c10ff2 0x1114550880b0ab6 0x2a643fd88030ffa)) (q (w 0x112429b869f0b82 0x19b633e866c888b 0x19f62f982510e9a 0x1fdc550c2c515e1) (w 0x97c33e4ad7864a 0x11ac2f34b0981c6 0x2c243bd843d07fa 0x1ccc56b8017017e))) (q (q (w 0x1ef42f987410e86 0x87c2e087f90fea 0x15da56bc8030b4e 0x10f438084cb06e6) (w 0x2c243a0877b0e86 0x156c403850f0be6 0x111456b880b12d6 0x1fe440185471002)) (q (w 0x87c2e08a990fea 0x112429b869f0b4e 0x11162e087f90e7a 0x2a543fc873d15e1) (w 0x111419087f7058a 0x200c22485c10ff2 0xdb40188368888b 0xdcc47e84bc8063))))) (q (q (q (q (w 0x1b6a56bc0310893 0xec404883710576 0x1b6e287803106e6 0x1b6c3fb82c515f1) (w 0x1fda36dc7fd100e 0x27dc3634af98062 0x2622363ca990ff6 0x1dec21280e304be)) (q (w 0x27843fb82c502b2 0x2a6457b86c70ffa 0x1fe440188010d3e 0xfec1fc85a90b82) (w 0x1b1e4fb8af08d3f 0x200c4c4c7f9058a 0x1094071899695ef 0x5641b9877b06b2))) (q (q (w 0xb1457b87fd0996 0xc0419087f7152a 0xfe41fd869f08be 0x1a7e2e087f91006) (w 0x1c2c1b9837d15f1 0x15140f781d915f6 0x201c36d850f099a 0x1440185470f7a)) (q (w 0x2ba43fb46db8ffa 0x156c405847115ae 0x1fe454c89f70db6 0x1ff415984450b82) (w 0xaec57846db8ff6 0xe2c3ab809106de 0x22f24cbc80706e6 0x1c2a45ec7bd15f6)))) (q (q (q (w 0x151c40389970a1e 0x22f4555470b9006 0x1ff44fb86db0a6e 0x1fec222869f000e) (w 0x1c1a36dc5c11532 0x265e2bb88bd9606 0xb143fb803106e6 0x151c4038af10a1e)) (q (w 0x2a6422287f91006 0xe640184ad78b82 0x170455087f895d3 0x200c56b8ae90fee) (w 0x1b6c2e08a99088a 0x1b6c2e087f9161e 0x2bde0a5877a95af 0x1fe457ccb091619))) (q (q (w 0x170454c821f0b82 0x1b6c56b85370b4e 0x3b447d46db8d3e 0x2b5e39b8af291f7) (w 0x121c40580370e69 0x151c22f848f08d6 0x1b1c3fc448f8db6 0xff421e877a8d8f)) (q (w 0x9bc11a82431612 0x1b1c3fe848708c6 0x1fdc54a821f058a 0x123c29b83210b4e) (w 0x17043fc869f0db6 0x1ef44018445000e 0x1302222cadf0b7e 0xc416f448f86fa))))))) (q (q (q (q (q (q (w 0x40447d42df86d2 0x11c44fb8afe8a6f 0x2c3c578469f8bee 0xb1434f87fd0d8f) (w 0xb7c3fd87f70a1e 0x170422f87f91532 0xd341a285471006 0x157440385f70696)) (q (w 0x111415c85611016 0x11162df88010fea 0x101a34fc9410bcd 0xdf4162857714ea) (w 0x2b7435446db8bfe 0x23ee3fb82c5080e 0x1b6c3fb85ff0e15 0x200c25288070a1e))) (q (q (w 0x3b40a0470b8a8e 0xd341a584ca9283 0x1b4c397867e94eb 0xdec2d884d5054a) (w 0x1b8c2bb88e909ee 0x1d0c36787010e42 0x143c20386a90d62 0x1b0c38d467f858a)) (q (w 0x8fc15285b50d0e 0x15dc2ea85db0706 0x17fc380872115aa 0x143c27b46b18a1e) (w 0x1ab446d857695bb 0xb1433f840706ee 0x25fc204467f8a1e 0x1a0e34182a491b7)))) (q (q (q (w 0x9a4338cad70ce1 0x2a5439e867e95af 0xd2c16f880b0fee 0x1eec3f983450ac2) (w 0x151c29487f50ffe 0x201c56f87f91006 0x11c438580168cff 0x158c2a2880b064a)) (q (w 0x1c2e3fa87bd03de 0x15bc2ee88f50d61 0x27dc36d87f70e16 0x151c40087ff0fe6) (w 0x201c2878adf0ff2 0x97c58646b19006 0x1b6c58785da8db7 0x15dc38387090e52))) (q (q (w 0x1ac43fe84cb06e6 0xfc41f987fb1532 0xae41ee83cf0796 0x2004403850f0cfe) (w 0xecc2a3858b0fea 0x16fc40184450b3e 0x19fe56f85c10ff2 0x113c1b9830105bd)) (q (w 0x1c9c36286bb097a 0x1ac635486ad0e86 0x1ac435dc0ed0811 0x23ec23887f90fea) (w 0x2b7c3fc880313ee 0x1fdc16286c68d63 0x2a6435887fd13c2 0xf2c1f883f30ff6))))) (q (q (q (q (w 0x156c2ae880b0572 0x200c3fc8adf0cfe 0x11141d985bf0b82 0x2bf2222c7f51002) (w 0xc042a1467f894a 0xc7416f46b1836a 0x2a12363c2b90cc6 0x1b0c5764707863e)) (q (w 0xc561860b0a22 0x102c18783bd0036 0x1aa445f835f080e 0x1b3c3a186e30d2e) (w 0x129c25e86cd0d8a 0xa92187c37d058a 0x12c42f946878d0e 0x155e0f585568e13))) (q (q (w 0x2aca385c8e50ba9 0x144c01083bd076a 0x13dc27e8359080e 0x1d0c37186970d52) (w 0x267436686c50d9e 0x8616285fd097a 0x1afa1dac9df0549 0x49423446978d9e)) (q (w 0x1a76581869c8d53 0x201a35fc0ed04a1 0x2c3c366c8031216 0x2b3c08a8ac28e7b) (w 0xe0c16f83011562 0x1b1435c84bd06e6 0x1d043a287430e6e 0x26442f982c30596)))) (q (q (q (w 0x1ffc3dd87f3100e 0x11c43fc88030fea 0x12f633882668587 0xca2338caab0ff9) (w 0x1ef62a0853f00d6 0x23ee23886c9097d 0x129c48784870ff9 0x17ba4cec7f91532)) (q (w 0x2a162db89df8932 0x17d42fe880b0ffa 0x2bb62f7880a9563 0x8457fc46b08e2) (w 0x863ff87bb0fe6 0x2bf44058aeb0bdd 0x13344c84aeb9562 0xacc3fa84470f7a))) (q (q (w 0x2bf640187f7058a 0x2c3c08082c51305 0x2bf43fd848708c6 0x17043fc87f7088a) (w 0x1f44a54afd9006 0x1fe43fb82c50e12 0x1a741ac494b8b82 0x1fec243845f0602)) (q (w 0xeac1b987571296 0x1fdc1628afd0b0a 0x11142e087f91006 0x182c08a80028d3b) (w 0x35418086c308a6 0x6543bd853f0dae 0x109426684d5077a 0x264420684fb0836)))))) (q (q (q (q (q (w 0x1ffc3dd87f315e2 0x200c403850f0a52 0x1d1439b86b901da 0x1d1c39386df0d5a) (w 0x5343ce46ad8e12 0x1dec06a84510212 0x1fe420d84250802 0x35436d85da81ab)) (q (w 0x1cdc39086b90d5a 0x1c243a087450e86 0x200c403850f0ff2 0x17cc556845081ab) (w 0x17042c580d48d5b 0x35622289df1016 0x35235cc487121d 0x1a7435c87fb151e))) (q (q (w 0x27dc57540d5888a 0x11142e080d50ffa 0x1ae616289908d3b 0x1b7e40185c11311) (w 0xc84235844905bd 0x1fd436f87f7121e 0x170406a87fd13ee 0x200a06ac69d0ff6)) (q (w 0x25ac2f744499542 0x112658784488d3b 0x29142c246df8fee 0x1fe436386de8e13) (w 0x20043fa80d50b82 0x17bc161880a8dbf 0xb7c29f8349099a 0x2bfc18787f7063a)))) (q (q (q (w 0x1fd43ff87bb0fe6 0x201c19787f90a52 0x1ae43fb42c39006 0x117c266834905be) (w 0xb0c3fd831f0a7e 0xb0e3fc88030fea 0x117c26680210ff5 0xd041a487f70a7e)) (q (w 0xb0c2c28373071e 0xae436f87fd13ee 0x162c3fa880101aa 0x17043fc8803088a) (w 0x2a544ce86c68043 0x3563fa8801006e 0x1fe2161c2c506b1 0x35401085a90e7a))) (q (q (w 0x23e41ac430f8b82 0x1fdc16286db161e 0xc3c2c283730732 0xc042d487f91006) (w 0x35401085990a7e 0x22fa187c4450b82 0x23ec40546b9858a 0xc8415c87fb0b6e)) (q (w 0x1a6c35c87f7063a 0x200447487250e4e 0x1ae618085a90fea 0x1fd4194853708c5) (w 0x175428685828a6f 0x23ec39387250dbf 0x202c29b83210ff6 0xd0415c85b707f6))))) (q (q (q (q (w 0x1ae4403858506e6 0x1ac18787fd13ee 0x16a42cc85410a7e 0x11143fa88010042) (w 0x170406a87f91006 0x201c38487fc8043 0x842fd85fd1562 0x16fc22287f51002)) (q (w 0x35603e81428043 0x293a187c07d0ead 0x5bc26c45378542 0x16ee27785ba89b3) (w 0x8e226ec16f09b9 0xa7c1ed423982da 0x7660b581d887b7 0x77a0edc16b03b5))) (q (q (w 0x5ac0ee41df82d6 0xca614e832883bb 0x6821ecc29f07b1 0x13ac28241a182d2) (w 0xb7614d82dc8a0b 0x8da2dcc4ef0b71 0x5b411a423782da 0x16f627785bc846b)) (q (w 0xcb20f0c16b03c1 0x13b42b5432d853a 0xcae14e832a8ad7 0x149a291c4eb0a45) (w 0x13b42b7452789d6 0x149627585248adf 0x136a2f5c3fb0bd5 0x58c0e344db82de)))) (q (q (q (w 0x1ae62fd88e8838f 0x16d228dc4e30a35 0xa5418c45b589ce 0xc5e14a83168633) (w 0x8ba0e4c1630391 0x13942ac422f82ca 0xf1614b83c48ab3 0xf0a1e0c2970781)) (q (w 0x58c0e243c3852e 0x65e0b08196838b 0xb32167c293059d 0x59c26942cd8526) (w 0x13460b384d089a7 0x24da26ac16709a9 0x12c455f47258956 0x1d0e2528ace8e83))) (q (q (w 0x24023a2c5ff123d 0x12ac49047478bf6 0x18c64ed8630917f 0x2922474c29515a1) (w 0x276c50e48f982c6 0x2406253899a91f7 0x2a4a48fc2951565 0x12dc4764937853a)) (q (w 0x252e14b8ac291db 0x28fa499c29b1265 0x27044e4498982d6 0x26764b989d49337) (w 0xa305c60b0005 0x1814001460d8c1a 0x181e30380028c0b 0x9a001c6090005))))))))) (q (q (q (q (q (q (q (q (w 0x188402e40278c3a 0x182631e817280bb 0x5ca30ec63f02e5 0x1a0415241738c82) (w 0xa9634282a48c43 0x18b22f9c74d0be5 0x1cdc02e462d8e6e 0x18a6393862880bb)) (q (w 0x18ba013c727004d 0x1cbc369462f8d9e 0x18fe397868a8c7b 0x1812320c72f0c91) (w 0x1cc430e46058e62 0x188639886208c3b 0x1a0a303c71f0c0d 0x1bfc36a46498e3e))) (q (q (w 0x192e37f864a8d03 0xa92001c6ff0005 0x1b0c30542a58dfe 0x1a0e36186868c17) (w 0x193a30fc67b0c3d 0x19ec306464f8cf6 0x5a60b480168c1b 0x5a0bcc179002d)) (q (w 0x57c00b416f82de 0x5ae0b5801682bf 0x5a0b6c16d002d 0x1f6400b417782ee) (w 0x1a163ef80168cf7 0x5a343c7eb002d 0x1e6c00b468b8fce 0x1b3e3f180168d87)))) (q (q (q (w 0x61200bc755002d 0x3c0c240098012 0x4e0098184801f 0x134a0c2c7c50309) (w 0xa6426844d38532 0x135614c84d489a3 0x1342269c4e109a5 0x138426a44d189c2)) (q (w 0x1b4e15084d889ab 0x141226ec4e909b9 0x13bc2f54505835e 0x136e15084da8bd7) (w 0x57a0b7c2a102dd 0x20e433d415f8f86 0x61641d81848cf7 0x1a1a342c83f0d09))) (q (q (w 0x211c34546879096 0x1b0e3d186c28d17 0x5a367c8430d9d 0x12d44a040178eba) (w 0x1bfe2588ac08dab 0x2bc233fc5f90cfd 0x177c2bb471f896a 0x1cf44d989f5089e)) (q (w 0x201c2878af30e92 0xdcc2fa830113c2 0x167c265853f0f7a 0x2a643fc869d1016) (w 0xf241f883f50ff6 0x1fd415c83cb07e6 0x841d984451002 0xaec1b443c99006))))) (q (q (q (q (w 0x103409a83608e4f 0x26cc4bf894908aa 0x1cbe57989690e92 0x2a543fb85f50891) (w 0x1a743fc86c71016 0xf24159859b0b82 0x8422288010fea 0xc3416140218b7e)) (q (w 0x202a1e4c7f70587 0x15dc2a385490d3a 0x201440087f50a1e 0x257413344458042) (w 0xdcc1cc83c88893 0x5ec29285868d3b 0x1cc62c286c79462 0x1d244a4869d0e79))) (q (q (w 0x200c3fd87f91532 0x1cde265880b0bea 0x1cf6007800902d9 0xe7c222c445100d) (w 0xe341e4474d86e6 0xc3455743c986e6 0x1e6e1a685848eab 0x1f1628985151205)) (q (w 0x1f6600680c71481 0x19823efc07d1335 0x261c20446618c16 0x1d2c20447e38bb2) (w 0x1f9e2fd88068e97 0xc6c16f47eb873e 0xdcc34e84449077 0x1fec3fc8021100a)))) (q (q (q (w 0x2be2222c5c11532 0xfcc1fd85a7043e 0x200415c87f909b2 0x842e08a990fea) (w 0xfe42db87369283 0x170401088050b52 0x1dec10f8b088e6f 0x132c1f8843d0b4e)) (q (w 0x1c044a48737088a 0x13644a088f50e92 0x200415c87f91006 0x842e08a990fea) (w 0x87c1d985a6888b 0x26cc186826708aa 0x1a8434c87f70c32 0x17043fc869d0732))) (q (q (w 0x87c22486328d33 0xfc43bd85a7154a 0x43434c84cb02b2 0x9ec14587f10f3a) (w 0x202c403896b0b6e 0x2a6422285f50bf6 0x136440188050ff6 0xae42e087f90042)) (q (w 0x176a222c7f51002 0x2a94212863511b2 0x143c36d81590ef6 0x1fe44018399100e) (w 0x185c55244498b82 0x38c10f82510cd6 0x10f41fc877b0b4e 0x136422484cb0db6)))))) (q (q (q (q (q (w 0x8455c85c10ff2 0x121c1e584630202 0x11143fa88010572 0x9ec06282348893) (w 0x202c2db85a7050e 0x121c23184490bea 0x200415c84450796 0x111601087f509b2)) (q (w 0x6541bd80511295 0x15dc1b08453089e 0x1c044a4869709f6 0x23d43a488ef14fa) (w 0x143c18682c512d2 0x202c40387f70a92 0x25ac1a4858505be 0x1fd4235834d0686))) (q (q (w 0x200c3dd87ff1002 0x2a64222832f0ff2 0x8440287fb0b82 0x19ae08486d48893) (w 0x132c221814d0f3a 0x1d2431d89490792 0x1fe440184490be6 0x170454c84450566)) (q (w 0x8601088050ff6 0x201c0a6c5670b09 0x1fac2fa85fb1016 0x22f43a643c9888a) (w 0xe3422f8a950b36 0x112624485c10682 0x55c3ab80ed0fbd 0x1fdc20d8443058a)))) (q (q (q (w 0x1224224883b0996 0x111415983c90042 0x200c3fa85c10ff2 0xf26032832c8043) (w 0x1d22222c36f06d2 0x20144038abd086a 0x1a660f8856a8893 0x39c306469d93be)) (q (w 0xaf44b7473781d6 0xc3c1ae474d858e 0x1a9a187c3730756 0x244eb47df8c1a) (w 0x24123f5c00f0026 0x42455248bd84be 0x5640a9877b0f3a 0x201c2a487349283))) (q (q (w 0x109446d4735900a 0xecc23148db8c6a 0x266e1a0845e930f 0x824e4c8f11549) (w 0xefc48f40218b7e 0x247e257845108a6 0x4244eac0df15b1 0x277e3ce81590ef6)) (q (w 0x121c3fd849b0962 0x126e3fa88010572 0x38422886ab0811 0x151c58046ab884a) (w 0x1f8e07187e2943b 0x5643bd81090d55 0x164429585e08d57 0x2b6a295c99f089e))))) (q (q (q (q (w 0x7bc2b74a3f8456 0x293e29f85451493 0xeec4a080e111b5 0x277a46dc1590ef6) (w 0x38c20449df82a6 0x2a562a385769527 0x1f8a54cc02f02d1 0x38457047e384be)) (q (w 0x1f431c4aa1884a 0x2ac62e18802955b 0x133c35c8a031579 0x27543bd4a038b56) (w 0x126c26583af02ae 0x2a4406d8ad893ab 0x118c08089d506c6 0x200415c83c708be))) (q (q (w 0x275624d84cb0fea 0x18ec0ac8aa50ef5 0x2ace23181010be6 0x1d2a55fc07506e1) (w 0xecc0ac877b01c2 0x27543fc8b0f1566 0xc44eb474b8936 0x1fea22ec45d1502)) (q (w 0x17623a5c9df0e96 0x236436d82510b1e 0x2a945508635129e 0x1dec21280e100fa) (w 0x252418749d582b2 0x1d5c03e81430c6e 0x4044ea430f8756 0x1fdc010880908c6)))) (q (q (q (w 0x132c1d5875713c2 0x1f455049d58936 0xecc552c1590ef6 0x27843fb89d51567) (w 0x126c26583ab0eae 0xc04080830e93ab 0x1fe41e3845f08c6 0x278426587f713aa)) (q (w 0x1fd440082b90e96 0x1d2e4ef87fb0936 0x272245ec5ab1179 0x1fe43bd84630202) (w 0x1d2c21983f1087a 0x200415c89df0ff6 0x1fea3a5c49b0fea 0x9d406b49c98962))) (q (q (w 0x6342a58a4693ab 0x4f4129852f00ee 0x88c31d866d1402 0x28943968721045a) (w 0x27541fe85a90bae 0x3cc28784cf0032 0x30440186db024e 0x270454885c301b6)) (q (w 0x20043fa815902a6 0xc043dd87f30ffe 0x117c1b1810100d2 0xe6c3ab89e1100e) (w 0x272c48788050996 0x275a36dc9c908c6 0x20224eaca7901e2 0xf1c4e046db8db6))))))) (q (q (q (q (q (q (w 0x270236dc9c90db6 0x843a586db0866 0x126c3fa88010572 0x15542a989028937) (w 0x1d2e07088f28db7 0x117a548c6990bdd 0x2b0e1d98ac18602 0x762527c321149d)) (q (w 0x16ac5764acf84e2 0x9142dd4ad18b52 0x1c5e38b844e95b7 0x1faa56dcadb0bdd) (w 0xed41e147eb9002 0x2b860d5851a8787 0x2bb64828aeb8baa 0x1bf2578c60d0d1d))) (q (q (w 0xfdc54546fd8c1e 0x15242f04a8b95b6 0x10bc57b879c95f3 0x50c00d891e95ef) (w 0x5243ce810915b2 0x1ffc260837f0eae 0x109c217877b0f76 0x251c34b86170856)) (q (w 0x22fa48fcaab11de 0x5243f8875700fa 0x1dec239879d15f6 0x247c4778617085e) (w 0xdfc0a78756917f 0x23bc4a384c315f7 0x247c57ec4730f3a 0xdf44d148bf917e)))) (q (q (q (w 0x1704404491f900e 0xbcc177858095ff 0x22fc57f89f69607 0x161417b8582917f) (w 0x2c3e45f8aaa961b 0x17542ed823f0b69 0x5260a4877a9623 0x2c4e40485bf1005)) (q (w 0x22fe45f8afd161d 0x1fd42ad85671571 0x92c2ed4afd86a2 0x1ffc152851309f6) (w 0x2c3e46c8a7d0fe6 0x1e740a580e10ef5 0x1fec57e880b0906 0x101c20583b308d6))) (q (q (w 0x2bf6162896912fe 0x2c5619c833306b1 0x1b7e2f785a90dbd 0x183258bc3730b09) (w 0xd7c1ac80550036 0x101c05a8b171633 0x1fe416289f70816 0x144c34487f30f76)) (q (w 0x1b7c40585ab0baa 0x2c5458786a5078a 0x102c1f080b515fa 0x25fc46c894d080e) (w 0x1ffc162896911de 0x1fe423588bf0fe6 0xa1c3f54afd93ee 0x15a42c3851f0fd7))))) (q (q (q (q (w 0x2aa2587c3731006 0x1ba458985ab15d6 0x2c3c405847b0c42 0x1fcc3ff837906ea) (w 0x236457e857113ee 0x251c4fb84c312d2 0x23645764aeb91de 0x2bb631086e912d2)) (q (w 0x202c23f85ab15ca 0x1fcc3ff8b130dbe 0x2bf42b889f708d6 0x23bc4a3896911b2) (w 0x1b7c4054afd95d6 0x23645758afd08f6 0x2bae4fb846b12d2 0x1ba42ea8ae10bb1))) (q (q (w 0xdf447f46e98c42 0x27dc575880715c3 0x164405d83c095d7 0x1b5c2684afd8b26) (w 0x157418f853e961f 0x120c57d879c9627 0xd6402a831895f7 0x2bf427984cf06be)) (q (w 0x268434986a315f6 0x16ac2ea85130c92 0x236450487f30ffe 0x11fc477894d12d2) (w 0x3740a444f388f6 0x50c0a080830c1a 0x1fcc3ff83790d12 0x1e7423d847f0f76)))) (q (q (q (w 0x1d5c26180190906 0x1a408e89d711da 0xf4422f84630202 0x376241879d08d6) (w 0xde41be84f315d9 0x11ec23f87f30ffe 0x37440484c30b56 0x2bac1ff88bf0ff6)) (q (w 0x23bc4a385f30c76 0x130c1a9814281bb 0x14bc18084650202 0x20142e18803099e) (w 0x11ac36f85470ab6 0x23642f9863b15d6 0x251c579871112d2 0x1fec06e880b11de))) (q (q (w 0x23bc4a38ae7117e 0x2bda06ecaeb15fe 0x2ac457541498906 0x15f419f855689e7) (w 0x118a2abc50f0aee 0xfd40f68327159e 0x29ac56d853f0a82 0x14a42ab88070ab6)) (q (w 0x202c23587f30ffe 0x2c1a36fc4f10a6e 0x63429881730376 0x172c56884f90a8e) (w 0x26843518afd0b5e 0x1eec3f987ff0d06 0xccc29748ed899e 0xffc4764ad1867e)))))) (q (q (q (q (q (w 0x1c444b48a0914fa 0x133c568880515e6 0x27d427986df100a 0x202c57987490e22) (w 0x2bac235858b0292 0x109c21588bf0ff6 0x170440480dd0976 0x52655580dd95d6)) (q (w 0x289a279c3b515f9 0x202436fcaf3133e 0x5244fb80dd0b82 0x9c40f681d891db) (w 0x275420c4ae788c6 0x1fd457389991606 0x115c56d49d59002 0xc7c19389d5078e))) (q (q (w 0x170c29b853f0a82 0x154429749d58ab6 0x712575c609060a 0x14bc29a855100a6) (w 0xa941ba830506ba 0x2bf411586a50c96 0xc163f987ff0b26 0x1802325caeb1341)) (q (w 0x19f44eb822d0096 0x1fcc06d80ef01e2 0x116456d4aeb8f76 0x262429782730a8e) (w 0x18043f8804b0622 0x165c10f822d0456 0x2bac20c83b3078e 0xaec164818d0c96)))) (q (q (q (w 0x173c2d784f709f2 0x200c26783050b96 0x2824388894d0b86 0x25a457988ef14fa) (w 0x1ffc40489d5100a 0x10ac20d87bb0fe6 0x1dec4fb84270842 0x22fc3fd8149085e)) (q (w 0x27dc2e088ed1016 0x16ac57c41498292 0x3740a4891e860b 0x494193846481bb) (w 0xc46180835c8293 0x150456d83f515cd 0x12fa22cc55b14d6 0x4843ce864b8906))) (q (q (w 0x9cc1208238917f 0xbd417d893891db 0x3c407789d685eb 0x119406383d881df) (w 0x173e2e785e4923f 0x5643bd84251179 0x3243ec48bd9016 0x26262a985768fb3)) (q (w 0x1652573c51d0b0d 0x23ca575c4630766 0x1d5c03e8aed81be 0x1ff40ac815b0ef6) (w 0x159c56d40dd81ba 0x1ef428e853695ef 0xd7228ec55b1272 0x124415c4af9937e))))) (q (q (q (q (w 0xd345244491892a 0x1a7a24ac53f0a8a 0xc04536469f8906 0x292623184650766) (w 0x15142b2806703b1 0x247c22f45658a7e 0x29b618f8ad2923f 0x190630486410389)) (q (w 0x2b4e4b48a090b21 0x126a57dc50d09f5 0x14fa57fc2af0566 0x291449c4b1b8a6e) (w 0x2c761b985869273 0x117a58fc0df0281 0xae2590c34d068a 0xc043934b238692))) (q (q (w 0x1254159891e964b 0xfc448f4b27949e 0x16c18a4b29921e 0xda417882de862b) (w 0x2cb603a81429657 0x50a597c31b123d 0x101c1d984690202 0xda41b682bb00ea)) (q (w 0x2cce0f781d89663 0xaec40184cf09ed 0x275a59ac36912ce 0x243a59bc091011a) (w 0x2a4a59cc3fb07ea 0xc8459344238846 0x2c9e0808b2c9527 0x2b6a59dc49108c9)))) (q (q (q (w 0x2aaa2b0c2b90ac2 0x31c22e4b3d93ee 0xc84487846508bb 0x101c596891c967f) (w 0x243c23283b30202 0x239425f491d8642 0x1a341c1862091cb 0x2d06310868c965b)) (q (w 0x942608b2d0599 0x201c4c8850f09f2 0x2cb606e87f30ffe 0x13023f5c2890fd5) (w 0x1dec47a86c512b2 0x202a4acc807085e 0xd8c2c24b438dbe 0x10641d98aae968b))) (q (q (w 0xc0419280ef168a 0x156c4ea853f0ff6 0x10bc3bd841b1686 0x1ff4404867112b2) (w 0x3743fb880109b6 0x133c1ff8b2c81df 0x25a453e88f50d8a 0x200c55584270856)) (q (w 0x63427c46718b86 0x1534566418d8a2a 0x16ac2f085930a9e 0x256612385d68a2b) (w 0x202c2c9822b160d 0x109c53e818d0a2a 0x25a45048aab0856 0x200c26788f50e66)))))))) (q (q (q (q (q (q (q (w 0x1ffc3f987bb0b86 0x1d405387568a2b 0x7941b48371073a 0x14c41808331066e) (w 0x187c2a880410a5e 0x1a3434786210c3a 0x13e415d8025059a 0x14542d785cb09ee)) (q (w 0x109c2178671031a 0x29f43888aab0856 0x23d44b48af30c4a 0x200c0778805099e) (w 0x1fcc3ff83ff0b86 0x1ff406e87f70f76 0x163c12840419012 0x1ff40208b3c814f))) (q (q (w 0x3be180836c8083 0x11a228ac01f059d 0x235a2a8c3d70246 0x94166461d863a) (w 0xc741b4461f89f2 0x18461c786108c43 0xdba312c395150d 0xf2616b89670792)) (q (w 0x1112338c0ed0e81 0xd1436348d785a2 0x8d612082348d8f 0x160a363c6c70b09) (w 0x8cc13949d58a3e 0x1042e08b3c955f 0x1a0c38d40418ffa 0x14c456a83148e37)))) (q (q (q (w 0x1d24224871113ea 0x1fcc3ff84cf15e6 0x2014403854901ba 0x102c28a88f2862b) (w 0x50a224c96912fe 0x70c089853300aa 0x18fc39b84488a2b 0x12ec1c386891342)) (q (w 0x2402224c47f08f6 0xaec5164737963a 0x51420584c300ea 0x1cac31d8985128e) (w 0x1cda395c72d0e42 0x1ba42ea850d05ce 0x1fdc3f987ff0e56 0x2ac2374c57101ba))) (q (q (w 0x1594527472b862a 0x119409085c30a6e 0x11ec235872b0642 0x1fec241879d08fe) (w 0x1ff4020880b08e2 0x48640480dd0fee 0x275c59b82db06e1 0x14dc063811f13fe)) (q (w 0xc845498465123e 0x261a2b2cb3f121e 0xb3c3f88407117e 0x268400085150c7e) (w 0x1ffc26183870892 0x11ec23587bb0fe6 0x10423887fb08fe 0x1b142a480dd0ffa))))) (q (q (q (q (w 0x23bc582861711ea 0xc544fb8af30e22 0x4843fc8565100a 0x11ac06e87f7100e) (w 0x11c43fd847f08f6 0x1ff402084830f3a 0x2472000c80b1012 0x1b44362863b130a)) (q (w 0x2cfc1b987fd0986 0x3743fb804108d6 0xf1c3fc89f70243 0x243c1c783950572) (w 0x11ac40087f5167e 0x1ff402084710ff6 0xed218ac0dd0fee 0x16ac2ea8afd05d6))) (q (q (w 0x1b143908a4d0986 0x200c26788f515e6 0x11ec3f987ff0b86 0x1ff4020847108fe) (w 0xed63fc88051016 0x29342d5842b09e5 0x170c40184cf15e6 0x1fcc3ff87f9076a)) (q (w 0x104238847f08f6 0xed6402880b0ffa 0x13c42d580ed0dd1 0x1ff4020847f08f6) (w 0x44058315076a 0xbac4d044499012 0x101402984f70c02 0x40456c814301d6)))) (q (q (q (w 0x164405d83b308c6 0x14d429785df0b26 0x130c1b98b310602 0x2c143888a4d14fa) (w 0x2bcc4b486c50c2e 0x200c26788f511de 0x1eec3f987ff0892 0x1fec23f847b08d6)) (q (w 0x1fdc3fe804108e2 0xc541da880501ba 0x27dc40480011016 0x418a83b507fe) (w 0x640588090ffa 0x205dc5b907f9 0x40436a40018b82 0x1aec1d9846301d7))) (q (q (w 0x1fe44778617160a 0x202c23887fb0002 0x27dc020846b0ffa 0x1e72000c7fd0002) (w 0x1ff402084730516 0x1c2c26142eb8002 0xbae17587fa862b 0x23fa1dac2b315ed)) (q (w 0x23c436a440586e6 0x4042e187f90893 0x10423583b308c6 0x2c1435d44f385d6) (w 0x24fc1b7451591de 0x14543fc456591e2 0x170c4fb84f30b86 0x160440344f38ffa)))))) (q (q (q (q (q (w 0xaec27b850d0ae6 0x14bc1b9836f0a8e 0x1c4453e84c3164e 0x2bcc4b486c50c2e) (w 0x201426788f511de 0x117c231890f0602 0x1fdc020846b0ffa 0x13cc40182eb01ba)) (q (w 0xdcc22e45159012 0x1c4452684c31492 0x133c47a8af30d8a 0x18ec59345b9900a) (w 0x130c20a86d106e2 0x4841b984650ff2 0x11ac3fe8b3f0642 0xbac06e87f70082))) (q (q (w 0x1ff428a85b90a2a 0xbac000804108d6 0x13cc40180dd0fee 0x296456744c39012) (w 0xc844fd84650a8a 0xbac06e87f708d6 0x145602084f30a6e 0x2bf42e5861f09ed)) (q (w 0x10ac4d0863f0d46 0x2b4421087f30ffe 0x25a43888a4d14fa 0x145440284cf15e6) (w 0xbac06e84470ffa 0xf9c40484f31006 0xae2261c0410986 0x17042614515829a)))) (q (q (q (w 0x25b422e845e8b73 0x23c459345cb8636 0x18fe1a585ca8c3f 0x9be062826f0469) (w 0x1592374c4630b4e 0x119419189d705aa 0xf2c1eb845d0572 0x18fc40087f50dd2)) (q (w 0x10142f780dd0fee 0x1364020846b0ffa 0x426181210fea 0x13cc17585b90ff2) (w 0x118c08084488003 0x1fe4020846b0b36 0x130c00082eb0b72 0x10616a836e8003))) (q (q (w 0x1ff42dc89f70001 0x4861dd84088003 0x1fe2175c3bb080d 0x16ac36644058e96) (w 0x11260a98000880f 0x1c01683db0831 0x101a22ec2d11386 0x2bfc33182d70b0a)) (q (w 0x200406e87f70002 0x1b32203c41b0fea 0xd142c244c38b86 0x287420344f386d2) (w 0x2a342d584c309e6 0x1fdc0008aff0cc6 0x11e43fa880101ba 0x11243ce880b0ff6))))) (q (q (q (q (w 0xeec35544078836 0x420384c38ff2 0x1e7440587fb08f2 0xc1440244078892) (w 0x201c579899f0a7e 0x1e7440587fb08f2 0x259c2c5853714ea 0x132c22484a10686)) (q (w 0x200457f8663080e 0x3743fb80010fea 0x259c2c58b1a8b73 0x20040008aff0cc6) (w 0x18fe06e87f70fea 0x18fc40286e11669 0x29d42dc85810a1a 0x132c22484a10686))) (q (q (w 0x200457f8663080e 0x406e87f70fea 0x16064ad8268880f 0x1fec23c84070985) (w 0x202c224879d0002 0x103c30f8460880f 0x122418d836906da 0x457f8663151a)) (q (w 0x1fd440080dd0fee 0x1fe445e800088c3 0x2cba230c40708c2 0x36c47944c38912) (w 0xdbc1b4893700ea 0x1fdc57f866305a2 0x126c3fa880101ba 0x1fe22dcc0010912)))) (q (q (q (w 0x118426585b9117a 0x1fd44008aff0cc6 0x420380dd0fee 0xdbc03a8404880f) (w 0x10dc21f82f10ef6 0x198c25084cb087f 0x200406e87f715fe 0x8415684490fea)) (q (w 0x112600084071012 0x10fa230c0e10289 0x3743fb8aff0cc6 0x202401087f51002) (w 0x112221fc001080e 0x198c21f84cb0b72 0x1fdc3fa880115fe 0x26422dcc00101ba))) (q (q (w 0x16fc52784cd153a 0x20242248021055a 0x3743fb8aff080e 0x1cd42dc87f90002) (w 0x198c265846b1016 0x10fc3fa880115fe 0x10fe06e87f70002 0x10fc2c382f30ac9)) (q (w 0x202401085b90ff2 0x200457f8663080e 0x406e87f70fea 0x10fe4b58560880f) (w 0xab417882f50889 0x44ef87fa8893 0x159647b85da8ac3 0x2b143bd8a8d0809))))))) (q (q (q (q (w 0x126c178836f00ea 0x158424584cb0b96 0x200457f8663080e 0x406e87f70fea) (w 0x3762fe87fc8003 0x4202c5f51015 0x15862fd8000880f 0x201a2dcc0df1575)) (q (w 0x53454645618ac2 0x202446d87f9029b 0x20043fa82fb0042 0x2b7c2c2461f8b0e) (w 0x18cc4d98ac9100a 0x1e743ab810901aa 0x132c0a9815b08d6 0x3743fb87fb0c3e))) (q (q (w 0x187e2b084070002 0x160c3f5851f0a6d 0xc344028adf0f7a 0x54c3ce8109061e) (w 0x187c1cf83a50042 0x1fec3fa84070ac2 0x37600080dd0fee 0x2a32187c5fd0001)) (q (w 0x202446d87f9076a 0x1fec40087f50042 0x42fd8807080e 0x11244b5830f0ffa) (w 0x1fd42fd88070732 0x1ff406e80011002 0xdba224c407061e 0x236c3fc82d108ba)))) (q (q (q (w 0x25ac24c87fb1012 0x2004224815b0996 0xc3c3fe87f5080e 0x2c94205445d81ba) (w 0x18d44d9897f08a6 0x10944a080e10c66 0x42422e85c10ff2 0x127c3ce81590ef6)) (q (w 0x11243fd84cb08d6 0xc3c3fe80dd080e 0x101c1cc87e6880f 0xc3c3fe80dd0002) (w 0xae41f88ab881bb 0x8454585670ab6 0x101e24588010fea 0xbd455c8ab30ff1))) (q (q (w 0x1d5c20382ad086e 0x1fd42fd880702b6 0x1ff42fa880b0916 0x37400087f7061e) (w 0x147c4e289c285eb 0x9ec0938587000e 0xfc44e784630fd6 0x2a340ad81530572)) (w 0x1fd424583990b96 0x202c40389f31002 0x17f42fa85fb0ffa 0xbd606e800105ea)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95666102321198),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,1094498417932353582),(19,127242025229758921382625287),(24,114363102478471),(27,1835103),(32,936862535436583047),(46,126033247002113479417102347),(83,11437508310083813441558),(93,623994927929458630678025765012),(106,1288081175776280593),(110,119858445140014),(117,19194404951),(119,114363101986891),(144,103367400751576146292432918),(153,1135030266232471756),(164,1058466873409495179),(166,626470506071762927345888526530),(175,80273610948643),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(194,107214464712872),(198,196819494387753),(203,10847144907794660253702),(207,139104060407989),(208,126455112851590),(226,10994520702001000833034),(227,10994736874783114616842),(228,10994736881380184383498),(236,837765199746654346),(237,1053944579064430763),(238,1053937981860438154),(239,1053944578930204810),(240,1053944579064422538),(279,11289920815357093109778),(282,12483715218),(283,133053390684339),(284,133052988022930),(292,172631043563546),(311,1466523),(338,14794739153262386675778),(353,826976288808761382545797021775),(358,12027664488512367419398),(359,12027736546106405347334),(366,1035941177416278150),(367,69521130771167260737863874),(373,103367400751576146292432966),(378,119308689326126),(386,114852675792885824166387804),(392,12323339323644752551950),(394,38689906340720928076005456),(395,12175328513094859710474),(396,12175328519691929477130),(404,981897982156300426),(405,1053955576194228362),(406,1053962173263995018),(456,8412670175645416308881),(459,11745468558),(474,1139543762806735053),(480,12470404365078758055954),(481,2312442308819152052944432278290450),(482,12470512453668838203410),(484,70730683825120790760251596),(492,1089988771796639890),(493,1089990970819895442),(514,138550143098926),(523,96217402032263),(529,12618009847264073891865),(538,3481963),(541,3481903),(543,626470808561485763231843156162),(546,8634058125577939419334),(556,5132048865549338360742233779847306),(560,1288081176313143310),(583,106390195001530327535157327),(584,8412710713539151020189),(586,9298240006267967611082),(589,8301953677456122576942),(606,576512433309761562),(609,73148314107924214735036621),(616,194620672491619),(617,194621209362531),(618,194621209395299),(620,128658297348290),(621,15302680791),(622,133056612294850),(633,1085481873298792646),(642,15637995687),(650,76473450448206100537344194),(653,13282160193960348811304),(654,42041744306580179555998423604816060610),(657,131957033582760),(658,128108541313192),(659,131957033337000),(661,4650209049288385189583074884517069763633700946),(667,16242229475),(670,8670992143371883397274),(680,1094495119531794579),(683,4103511361706824287961695936856609728141787202),(684,13429788193594314162220),(690,576517933217022008),(693,1080994218401956012),(694,9298226494919463903404),(695,1135039063399170220),(704,190769227186202),(718,74055672631994579234283722),(730,13724936101522781667380),(732,423369154654052366),(733,134706416484532),(734,138554908508340),(743,14020102025497214132281),(757,2007261),(761,28992077918),(768,14351864145614343323654),(769,8486466158039661658246),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,8892357580805304344770),(777,279806791444627780446594449425),(778,1914089222441615402),(779,3514655),(780,3547451),(781,1715930838837313578),(782,1058459725644046478),(784,1058460275534569670),(786,1085485721589465289),(787,3514641),(788,3449113),(790,3416349),(791,3514653),(792,76170997632377407489564826),(796,70375052623886),(797,3547423),(798,3187043),(800,2028384577127457100133599765872650),(801,990912328437547147),(804,14647165200672710262850),(805,106390195055573523063570461),(807,3350827),(808,1630414672786972770),(811,20335034462),(813,3547439),(816,11326598117525976858630),(817,8412728724089973891266),(818,1711489363026616436),(819,1085491219147604166),(821,157236270391325),(822,3547447),(823,3383611),(824,157236270391355),(828,129207784038539),(829,80273610948709),(830,576512433108434966),(831,68725987041368),(832,3285347),(833,14942313105852063088706),(834,1035908187906162790),(835,1089951383434608754),(836,15052993570294320398402),(837,1080944184179867760),(840,1135020363647705166),(843,3514715),(844,131957302051020),(846,76473561182725834091962572),(847,38690238400128653357350941),(849,3187027),(852,986403780672577675),(854,4722789871818260496410),(856,129758143275051),(859,3121499),(860,1693417239149863000),(861,1540282755513507922),(863,170430141235250),(865,702641815480746012),(867,76171219020333936612565192),(869,157236471717902),(871,1053922586415644778),(873,15705358563),(874,19193847834),(877,20771479616325677961960456857401491490),(878,34760565385583352671977510),(879,576529479498448988),(886,8892393616199191724176),(887,2973999),(889,264948790558054204299589312554),(894,13466573562360965169186),(895,414381198463688726),(899,1058469622188753101),(900,8892393618399490113730),(903,1414193508872699930),(904,3416427),(905,35063092001900240965287978),(907,287236849347507371761057022026),(909,13761721485134651785282),(911,70374650470470),(914,157236672536590),(915,114363102478407),(919,316941063171517573827779969094),(920,76171219020333936612573384),(925,279805582223628740390021357582),(926,68915929865480813025755282),(928,157236270161942),(929,12765709902292852490266),(930,12987016787982040104977),(931,4280153588489935061062),(932,28455207006),(934,16617114724944771795730637837180223498),(938,38689574254288856049926223),(956,684627416971264024),(973,132505983910093),(992,837749804301860922),(994,2129908054257763068531062230843426),(996,927821796849270862),(998,963869287847886934),(1000,981864992377716826),(1002,3984978658961421320218),(1004,1053958323832209555),(1005,64080595611984007657504902),(1007,12507189738243388162054),(1009,38689906295679983530164249),(1015,1135006073687965820),(1053,569518614656042153484305891522),(1120,196819561537571),(1121,1085481323140268174),(1122,113813011112078),(1123,1360113478899417105),(1124,3383655),(1125,3383583),(1126,2548015),(1127,1035951067181686880),(1128,1035951069798907993),(1129,1080987066072694873),(1130,783720353071489158),(1131,70730204196260227071967433),(1132,3449209),(1134,316947713075276781219874537552),(1135,1008908577555570715),(1136,986406529451647123),(1137,12655042948649678766168),(1138,13909421545661928276056),(1139,1585337444088873040),(1140,262466865186225991416331452422),(1141,1035947773545725979),(1142,1089973925570625682),(1143,28723642462),(1145,70375052591118),(1146,27717009502),(1148,2170465435547780508135207559380998),(1149,564566854535789587791952896143),(1150,23690477662),(1151,576514084926324816),(1153,2028448957264014187371642338213922),(1154,576524530286788664),(1155,3481959),(1156,1914086473058533414),(1157,4722888962555740143704),(1158,1360143715469180942),(1159,1058466873409683663),(1160,15839617219),(1161,68916778559838786648817806),(1162,3023211),(1163,1058448728514674830),(1164,1360143715536330794),(1165,2482463),(1167,8929215044004330766538),(1168,1288081176581857294),(1169,238048227246122),(1170,11142315338119512449038),(1171,8965991420966902775942),(1172,1013423728900579470),(1173,1711438235534458933),(1174,208915598770229),(1175,38689795678274732215959600),(1176,37783101309059610951745584),(1177,72846340956984881857486982),(1178,166582320054286),(1179,564568668145934015354218528918),(1180,626470506330048875623198916802),(1181,1139543212648317130),(1182,10537107514),(1185,963850593868234838),(1186,3121523),(1187,3514721),(1188,3481935),(1189,2028466291749516060052333485178886),(1190,3514703),(1191,3449143),(1192,231449747988502),(1193,3121439),(1194,10589007612394208985168),(1195,38689205310393581171818510),(1196,13872528067960540389415),(1198,3416379),(1199,2580767),(1200,1134987379708313724),(1201,1008886590141939808),(1202,68917073748282960456048834),(1203,1040449725382910154),(1204,28186771550),(1205,9335079445721964413122),(1207,2028448957264014187361744988487686),(1208,138552827412575),(1209,14362984543),(1210,107214867234971),(1211,14765744323),(1212,3383607),(1213,157783676993558),(1214,16980418780),(1215,3449175),(1216,2810143),(1217,423386749323493402),(1218,3383639),(1220,111225898334040836526440525),(1221,3023135),(1222,157783677091862),(1223,252222471598686222),(1225,4722789847626051534862),(1226,2028404386283890317982686632820742),(1227,4722875449008146071632),(1228,9335079443522806939842),(1229,990912328639324365),(1230,64685131804301781553561614),(1231,3416445),(1232,14315123807345938333762),(1233,576514084926357584),(1234,129205167055014),(1235,1062978718233223343),(1236,2580791),(1237,265739868355903510),(1238,1139534415481421978),(1239,3383631),(1240,2892111),(1241,3416411),(1242,27489535729678),(1243,968388282987126926),(1244,1896072624640409638),(1245,9298172437973059895374),(1246,9335137992517120303182),(1247,2744607),(1248,117659421892654),(1249,7674777888649368436870),(1250,1035945575462789254),(1251,15369683039),(1252,119858445148206),(1253,113261375381550),(1254,14631485535),(1255,990912328639307915),(1256,14362894431),(1257,1612350795918393382),(1258,132506990731433),(1260,1044962122311188519),(1261,14698438810),(1262,8634085096041432768608),(1264,1085491220020134095),(1265,9335137992516986142927),(1266,1008926173768187931),(1267,126458870636646),(1268,113812004266123),(1269,1085497268005273768),(1270,1035930179346415643),(1271,16107962497),(1272,132505715474633),(1273,16175014089),(1274,3481969),(1276,9298167939323382202461),(1278,111225898279992692725637137),(1280,3383659),(1281,37783175123059703584325706),(1282,1040445877024571527),(1283,972895730300797011),(1284,3449203),(1285,3039547),(1286,170426852646934),(1287,1085495067438309519),(1288,1860046026913169450),(1289,1135024761694216278),(1290,3383667),(1291,16175136877),(1292,118761685803158),(1293,1035947767102824487),(1295,1715930288477519914),(1296,3039601),(1297,1666400589322010674),(1298,4280162592937591848982),(1299,1711438235534516316),(1300,37783212025550101919006779),(1301,13872460506818700574776),(1302,113812742193233),(1303,79172488314896),(1304,1135037413930401964),(1305,7651246166),(1306,117655395418198),(1307,3121529),(1308,1612345298024710191),(1309,1058466323049865370),(1310,1400645325454360590),(1311,4243174507757521027094),(1312,8633918497494601515146),(1313,990912328639144083),(1314,8892357587952331268290),(1315,2028404384168011861222355525255174),(1317,15436791923),(1318,3416435),(1319,76171182131347190535807180),(1320,1693481561586597944),(1321,2580783),(1322,114852675792886373586575389),(1323,138550948733084),(1324,129207784136843),(1325,1711498159119638644),(1326,1058466322848465038),(1327,1008924522420543584),(1328,1139543212648317098),(1329,13872528061362329813017),(1330,139102985822317),(1331,129205167054990),(1332,173176839880742),(1333,1139544862318485724),(1334,1139539913509396685),(1335,1666395090623021115),(1336,14020102025498623565916),(1337,76472970792326687528386754),(1338,130307229155533),(1339,1094495120404332698),(1340,68916704763853643288092819),(1341,111225898334040836727767088),(1342,3449191),(1343,1040449725315760270),(1344,114363102093451),(1345,8412728729038447247554),(1346,1139544312227045589),(1347,968388282987135177),(1348,120410617782426),(1349,1139543762471190745),(1350,8412728726839155589314),(1351,132506990682319),(1352,9335151511563212128460),(1353,623994928667413969166757707983),(1354,13577871061738245128272),(1355,8043744272225300602907),(1356,873790146729861258),(1357,1058466322915647686),(1359,38689205319407381657108502),(1360,423386199231766542),(1361,98416760938634),(1362,557125609419954104183961272337),(1363,2842911),(1364,4722929496051294076984),(1365,576514084926357592),(1366,576512434651742225),(1367,1094477525197996179),(1370,157783878352922),(1371,391845605993062425),(1372,70730278001252019864174786),(1373,423369154654027790),(1374,13356005721448725102666),(1375,113813011087375),(1376,120960977616971),(1377,120960976576587),(1378,8412728726838417309849),(1379,16174940265),(1380,104576031423286146071388189),(1381,1288081174434127894),(1385,4722888963654916227154),(1386,111225898279994892151955529),(1387,576512433309696026),(1388,70375052623894),(1389,1139543762471190740),(1390,1612350795918622790),(1392,4722875442960160981071),(1393,111225898279994892219064399),(1394,106390194929471083827028041),(1395,132506654998729),(1396,1085491219147604103),(1397,111833755868118619438080050),(1398,70375052615694),(1399,576512435457318934),(1400,12064467880474358923270),(1401,27918336094),(1402,4722929486155689426973),(1404,10588854480660022771726),(1405,1612416766616059942),(1406,916177787583101432530488442964),(1408,4722929496601989464156),(1409,132506990485703),(1410,3514711),(1412,576512435188809753),(1413,4722789853673566847002),(1414,16175169737),(1415,222108463186019),(1416,931043344366755119139971072084),(1417,1085496717980950733),(1418,12322848430735546228806),(1419,16175169617),(1420,67963555842068352477073370509482319890),(1422,16175136849),(1423,157236471218201),(1424,130306826453197),(1425,8412710709691464351938),(1426,114363101438023),(1428,599234011523580212577161568458),(1429,69521241478653850850771138),(1433,1067455377946534026),(1436,1103511116020621519),(1437,68916852301775236653883546),(1440,12064621030353373036610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577961,get4 s2577961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff4265848b0809 0xbd406e80010bfa 0x117c4a48310861f 0x2a9423083b30c6e) (w 0x1f40ac877b06e6 0x3742fa880b0916 0x201c1d587570fee 0x17f43fe830f0bf6)) (q (w 0xc9c22c43118002 0xf1c26d8ab908be 0xe9401083110ff2 0x201c2458a45073e) (w 0x17d42fd87fd1016 0x20043fa830f0bfa 0x201a010c0dd0002 0x17ec3fe880b13c6))) (q (q (w 0xbd401085fd0bea 0x1142000c00101ba 0x74c1394021821a 0xbd626b854481bb) (w 0x1b6a187c1b50415 0x2aaa188c5170a32 0x44c3064405885e 0x4543054407821e)) (q (w 0x90413944498222 0x1176281820888b3 0x2ca2047c08f0419 0x31c22f44618642) (w 0x77c10444d788ca 0xfdc1f884628a07 0x11a40e9832a87ef 0x171228cc2731512)))) (q (q (q (w 0xcb226cc4d90b4e 0xd1419445618682 0x2c422e5c5450a82 0x24c106461f8e36) (w 0x1aae0d781a08c7f 0x50a366c19b0411 0x16ea36dc1090962 0xdba2ddc59b07ea)) (q (w 0x118a370c2d90122 0x27c436346e99332 0x1c6e51085768e17 0x5b2395c3410759) (w 0xfcc59140c38186 0xbbe177846908ca 0x175a2b0c56106dd 0x744476473591b2))) (q (q (w 0x5ac0b4820e8e6f 0x1d5e53482668e97 0x9923cec34d0add 0x2ccc29f47bb94a6) (w 0x233412a47bd8a8a 0x13f23f3c191121a 0xbbc1b647eb8576 0xc842a242ef86e2)) (q (w 0x64c0c58a468fe3 0x64e26785908317 0x150a3fac22b0b29 0x2d0416647f78a8e) (w 0x29342ca47fb8526 0x200632d81fe8fff 0x291a401c22b049d 0x175a402c29909c2))))) (q (q (q (q (w 0x22f6513880b946e 0x7c42b748bf8b56 0x1eee3dd8204919b 0x1aa41ec83f308c9) (w 0x23c651b85e291b7 0x230a47bc1911115 0xbcc1b748c385aa 0x2b1a480c3950b0e)) (q (w 0x884132491d86e6 0x2506169896a927f 0x27124adc5f114c5 0xbc44e2496d85e6) (w 0x1b40378a46930f 0x42c066812c80db 0x336267859280df 0x42e2a083450a89))) (q (q (w 0x2646044807b0ebd 0xd7a4ebc9cb0001 0x195c10249df858a 0x278e04488f28caf) (w 0x1e924c9c1911325 0x1ed24f8c811020e 0x15024fbc821020e 0x17dc2bb49fb8abe)) (q (w 0x28761be835c93ff 0x1502510c5ff15c5 0x1a6a466c10b119a 0x248c2f9469b9372) (w 0x714305864c9247 0x3c0048686838b 0x243e049b99146 0x822524c81b001e)))) (q (q (q (w 0x3c004816b02d2 0x18454c4a53830a 0x2922531c20b0412 0x4c5294a498026) (w 0x23c647885d694a7 0x1cd639c850f0e69 0x160c2c3834b1461 0x239647285d894d3)) (q (w 0x150254cc1f10bdd 0x1ee254ec1cd0ac6 0x27aa552c47108e6 0x1dd2558c1810abe) (w 0x29142c34ab3885e 0x205c239879e959b 0x26be4d7835c959f 0x2072568c55b0b05))) (q (q (w 0x1b642694adf8b86 0xc341ac4ae38c1e 0x2bfe103827295ef 0x2a262348a890655) (w 0x2a943d484831109 0x1dcc2d58770960f 0x2c6e2d588829623 0x172a471c8e30241)) (q (w 0x74c2a245cb83a6 0x2c9e2df84d89647 0x128615682af0941 0x29a24fccb0713f1) (w 0x23a596c20903a6 0xe9c15c408f8332 0xb420b43a18742 0x105e2878578874f)))))) (q (q (q (q (q (w 0xa9c573ca4515cd 0x9145354b2f855e 0x2cce03481269663 0x114a59aca450995) (w 0xea415c4b37861a 0x17dc2a489968753 0x2cf60df8530932f 0x16d23f1c4250fc5)) (q (w 0xf448145b58e3a 0xc841b6403d807e 0x17d42fe8892807f 0x133c48487488e3b) (w 0x2cfe212877c9213 0x2d060c081f113d5 0x2d0e21084250f11 0x2d16433842f0f09))) (q (q (w 0xebe15782b3075d 0x178a5a1cb431689 0x18c1044945928a 0x2d1e1b984ca968b) (w 0x26425a2cb450419 0x8325a4c3990756 0xcb44624b4b835e 0x66c529432d855a)) (q (w 0x27e25a6c4e90da6 0x1a525a7c46b08c6 0x17c039464f8c9e 0x137615084dc96a3) (w 0x15b226dc4e909b5 0x17dc53d456d89da 0x1cf6009873c94f7 0x29c2513c5f5144d)))) (q (q (q (w 0x12d435d4a718bee 0x48625681208d77 0xb0a564c4af1591 0x12dc06a42c3895e) (w 0x2486258892081ab 0x2012365c4b50d95 0x17fc247480582ce 0x2d4e4bb8ab8891f)) (q (w 0x7121e1c2970785 0x5ec55841c582c6 0x242e2fd890a9563 0x1bca554c5f51551) (w 0xab441d46f3895e 0x2a8625a8aa09077 0xc4228ec2a70a39 0x5840c5431189c6))) (q (q (w 0x1f1627187c48317 0x1cba18ac5fd0629 0x1ac194472f896e 0x1cf25aac53f0a82) (w 0x17fc56a473d830a 0x108e253842295ab 0x2872175c4ad05d5 0x12a424744a78952)) (q (w 0xc162fd8304891f 0x1d52256c00d0e6d 0x17e434f4737895e 0x1476156851c8d3f) (w 0x22a2abc5fb0aad 0x2922045c6070c46 0x1c09346239036 0x11ac2314755800a))))) (q (q (q (q (w 0x292626784f8943b 0x1dca5abc32105dd 0x1e925acc86306fe 0x77a5adc75106fe) (w 0x2d761048b4503de 0x13ea5afc2ad1461 0x61c1064b61858a 0x13525b2c07516c7)) (q (w 0x13b42c14b678db2 0x2d7c2924b6989d6 0xcb619689c496bf 0x298a5b5c06b0c05) (w 0x143c4574b6d80ce 0x14fc03581d896df 0xe0442a41d98a82 0xc8446243818eca))) (q (q (w 0x1504085856e96e3 0x2dd628788ac96e7 0x180a3a5c0130e95 0x219a192c005064a) (w 0x2dde44888770242 0x14d2509ca1310e5 0x104c1b44b79861a 0x4fc1868af896f7)) (q (w 0x12617e804895f3 0x1ca17ec3410d8d 0x14141b74073869e 0x9d4529434f841a) (w 0xd9429f4b7d84ee 0x16ac4534b7f8b0a 0x16ac4dc4b819146 0x24007801312c2)))) (q (q (q (w 0x74c2a04b839702 0x3c009816e970b 0x22da5c3c4e90012 0xda25c4c8b90b56) (w 0x1324595cb2b0536 0x2e3628785d69717 0x2e3e08281030c19 0x4825c8c3270d51)) (q (w 0x2d7c5344b93884a 0x28761d98a1c96bf 0x1ae031806b06d9 0x298a36fc5f50dbd) (w 0xa6c16f4b958246 0x1b325cbc3211536 0x8ac1284b9983a6 0x2e76054809a9737))) (q (q (w 0x1e124a2c9450b25 0x1e125cfc4b50b86 0x287c5134ba1896a 0x28a43be8273036a) (w 0xc8c01680c30b56 0xdbc180893708b6 0x122c3cb846b06d2 0x1e3c2e08795099e)) (q (w 0xb4454d8791173e 0x1e3424382b91742 0x24de01b84890f02 0x24dc50fc4b10f0d) (w 0x1e0a49bc037098e 0x24de49b8a29896e 0x1e3400780130ef1 0x5aa3bcc78d0012))))))) (q (q (q (q (q (q (w 0x216a5cfc0130012 0x41c3d44ba38322 0x2e9e0a18921174b 0x294a5d2c1171749) (w 0x6d41044ba996d2 0x1fc4304bab830e 0x3b406f8784975b 0x2ec62fe89a2975f)) (q (w 0x22443ca85fd0809 0x244b14405806e 0x23fa5d9c00f0026 0x77c1054bb58bfa) (w 0x1e7a5dbc005005e 0x3844094bb98212 0x37c3c74bbb8efa 0x3c00b4bbd8322))) (q (q (w 0x2ece4448bb2977f 0x3c00980090d09 0x5643be4bc1912e 0x2f160ac87909787) (w 0x17ca4dcc0131371 0xe742c348019002 0x17040768812978f 0x2f2e2fb87489793)) (q (w 0x2c7a5e6c0ed04a5 0x8a412a4bcf820e 0x8fc0b94bd18162 0x21525e9c4e7034a) (w 0x2240a24bd58112 0x2dde5828b7697af 0x2cf23fac3bb0fe9 0xfe42214b3d8a92)))) (q (q (q (w 0x16062c0845287f3 0x142a51fcbaf147d 0x664106419d833a 0x2f6e2fa85e697b3) (w 0x5640838baf0279 0x1e9c5ed873f0c76 0x2c0c2a3807502a6 0xae41788b3508d6)) (q (w 0x20b4522836d0cce 0x11ec3414bdd90d6 0x2f861c1868897bf 0x1f124c4c3831311) (w 0x11ec34447c588fe 0xc9c2a24be388fe 0x2b962158ae497cb 0x134a5efc47f17bd))) (q (q (w 0x16cc5714be78dae 0x9643074ae38b56 0x17342f14be984ba 0xf5c52145cd8af2) (w 0x2fb60488a0497d7 0x1e9a077c07501dd 0x10d42984bef829e 0x2fce23884c097e3)) (q (w 0x135a5fac14b0f4d 0x120c3d34bf78642 0xc25fcc27914e2 0xc8c1b64bfb8642) (w 0x44c3004bfd811a 0x2ba61908ae897ff 0x2f2e2a48bf11795 0x1d0a600c3ab0b09))))) (q (q (q (q (w 0xc041908865022e 0xb7c1578bdc9807 0x285a5eec399105a 0xbcc54d4c058a1a) (w 0x157418f8542980f 0x25cc19089cc863f 0x273408b84bc9813 0x5644334c0b90ca)) (q (w 0x303e0a987a6981b 0xc3a608c159175d 0x50c134830f80ea 0x28345b287249827) (w 0x1e9c0a58785175e 0x19b431d8c13020e 0x303a60ac5f30c32 0x304456c4c0f820e))) (q (q (w 0x17d460a8867181e 0x305e0a78760982b 0x204a60cc1550ec1 0xe3441d4c15982a) (w 0x9a44d48a0c9077 0x82c10681b5030e 0x30760c382089837 0x253c1348bab04a5)) (q (w 0x4f4319863512ba 0x1e145d78c1b00ea 0x305401b8c0f02b2 0x56401b4c1f9026) (w 0x307c12f8785182a 0x18ec30c8c12982b 0xacc2614c138be6 0x9a44af81468987)))) (q (q (q (w 0x17dc1c58bf2983f 0xe2c24189a297e7 0x30862fb803710ce 0x1802611c47910c9) (w 0xba44b74c2581d2 0x1341f780af0036 0x12fc26085e5067a 0x4bc09681430282)) (q (w 0x18bc30b89470e66 0x120c13386770cde 0x2be2fc84ab020e 0x1c22133c5bf10d9) (w 0x26621f7c5b70bd2 0xbc35544ab961a 0x175c53285788e13 0x198c2654a658a1e))) (q (q (w 0xcdc06883c2984f 0x4bc096806f0042 0x2baa037c62d1366 0x2bcc25e8a4d0202) (w 0x61c12740d19816 0x3a40268600866f 0x41c565814301ca 0xdc24589cc809b)) (q (w 0x2bae11584bc8787 0x302e12f81590f09 0x30a660a828b10e9 0xdc08385fd1825) (w 0x204c61487a710ce 0xfbc53581de9827 0x2a521f7c209168a 0x16a426585ef06e6)))))) (q (q (q (q (q (w 0x143c2ed85d70836 0x61c1f788710bf6 0x253c4fa886d04a6 0x18d431b85bf11b2) (w 0x21ac51f8b1f10e6 0x2ebc4098107105a 0x1e1412f828b0f4e 0x305443a828902b2)) (q (w 0x77c60e43ef9826 0x135c4a78c0904a6 0x25c09e89430c6a 0x273460d8075012a) (w 0x204c08383ef12e6 0x97c14587a7175e 0x21d414481590f0a 0x2e321f7cc13182a))) (q (q (w 0x28fc0374a958bf6 0x2c7c5d786330dfe 0x1e1423588690786 0x219454b8c0b02b2) (w 0x25ac24587a705c2 0x21ac1f78c13093e 0x305443a8813105a 0xcf417489a080df)) (q (w 0x12fc26083eb009a 0x185c4a3812d025e 0x12f2026c1070c5e 0x17cc336822917a2) (w 0x1b5c26a818c825b 0xcf6300860b0c12 0x120c134804d0ced 0x52c3d385f9020e)))) (q (q (q (w 0xdc3e588691056 0x291a026c87510ce 0x7ac52343eb84ba 0x8142f3818f0312) (w 0x119403a846b0402 0x45c089886505de 0x24fc13482290202 0x21ac434882b04ca)) (q (w 0x1f121f7c82d0f96 0x179c49684f90b62 0x151c26681910bc6 0xbd42a1854510da) (w 0x300c1f781b5036e 0xfbe2fc87cb1056 0x98c0a380e90679 0x9641f541478442))) (q (q (w 0x51c12a824f01d2 0x23bc30b8191025a 0x25a453e85f30cda 0x13451981b7037a) (w 0x214404487250f0a 0x1f2c434882b07de 0x23bc34b86170ff2 0x1ccc2f986190cb6)) (q (w 0xdc4b48a7d11ea 0x162c43a88670bf2 0x1ec60b404d8a52 0x51e4368191040a) (w 0xcf612e8189049d 0x136409806f0099 0x41c3d385bf028d 0x13443781bf04d2))))) (q (q (q (q (w 0x186432d806f0ff2 0x21d443385f90be6 0x952026c813006e 0x3420a3c205026a) (w 0x34611586df08d6 0x204c02688731426 0x21d443385f9006e 0xfae0878bfe809b)) (q (w 0x10ec3fc890d04cd 0x1d821f7c06f0cea 0x1d403d836d0736 0x25cc3fc8c0907de) (w 0x21d42fa895d15e6 0x21c21f7c06f009a 0x18be2a38549151e 0x84437fc15b0ec1))) (q (q (w 0x18bc3ea85e315c6 0x243410082050312 0x10ec2fa87cb10d2 0x9a433787330cea) (w 0x1f5603d86fe8f8b 0x25cc1f7886f0f8a 0x1fe4134895d15e6 0x204c0268c0f00de)) (q (w 0x18e21f7c8750bea 0x18e660787d50bea 0x1bfa3e2c0e51849 0x232438084170432) (w 0x2f74438850f09f2 0x20ec26685470322 0xbd42a2854310da 0x18e44b989cd1812)))) (q (q (q (w 0xfbc0da81bf10de 0x21d43fc882d0bea 0xfbe409806f009a 0x6f40c781891329) (w 0x18bc4374639836e 0x178c1d9846b121e 0x28243998595144e 0x8ac13286730cde)) (q (w 0x248c4b989cd0bea 0x8ac43a85f51426 0x344439462f90e6 0x34650988750bea) (w 0x15142a384cd1289 0x284c0688c090a86 0x21cc11588750bea 0x18bc0da81bf10de))) (q (q (w 0x1fe4409804d07de 0x11c42f2404d80de 0xfbe0df892281a3 0x26543068b670319) (w 0x2b44438462f8452 0xa2c08387a6925b 0x24b24a2c269127f 0x13ec496c50d0a1e)) (q (w 0x24b427c4a3f8046 0x94c5f486d909aa 0x6f40db862f147e 0x21a4415886f128a) (w 0x2512317c1910f96 0x28fc5234945837e 0x9540de81b704b2 0x20ac132833d049e)))))))) (q (q (q (q (q (q (q (w 0x6f60c887cb10d2 0x21bc0de822b0c5d 0x25743368a7d128a 0x2bcc2f98969025a) (w 0x4b62fe82670322 0x5cc26885af0b25 0x24fc12441bd8dae 0x2bcc4ae812d10e6)) (q (w 0x13403787f91026 0x4b643385fd006e 0xcf604280810c15 0xcf22d7c55b0b09) (w 0x9a249fc7cb1056 0x2516329895d181e 0x19b4134813504a5 0x28fe57985f312ba))) (q (q (w 0x156c2d78a851489 0x85c49f8172952f 0x7fc54b88710426 0x21ac4348945040a) (w 0x8a4110882d0f96 0x28ca0ffc22b10e6 0x3044129493f8322 0x2b8e49f85f30cda)) (q (w 0x2a5e416886b152d 0x2996380872114c9 0x25e433788c90c5d 0xf0c532462f8456) (w 0x21bc54b88710c5e 0xbd21e1c22b10e6 0xbd6439886d1812 0x175c30783e90b69)))) (q (q (q (w 0xf0c39082171456 0x21c417a892d0c5e 0x6d40db8ae3152e 0x21a4437893f03fe) (w 0x21cc11085dd0f96 0x26a412941ff8456 0x28fc09c813b04d2 0x4e60df8945040a)) (q (w 0x4e40c8822b1469 0x1f54102413983fe 0x99a09dc1bf128a 0x2a5c437813b0322) (w 0x21cc09c85fb10e2 0x106c26541398456 0x204c60581388277 0x4b4026806f0ff2))) (q (q (w 0x4e603d89b4809b 0x5640ad87850ec2 0xe642c341ff981e 0x1340ff87f884cf) (w 0x136096806f1026 0xbba037c91b0401 0x4b62a2867900ce 0xd620ffc3a30751)) (q (w 0x1a2418c82bf06f2 0x2d1428142f58d2a 0xea637e85588747 0x133c57987110a69) (w 0x140e29082b88787 0x1ee2077c0ef0a65 0x288a2dac7b70b56 0x1984117462f8776))))) (q (q (q (q (w 0x19be28f8bc68cc3 0x466303862b0231 0x18ae0a2891b0409 0x103234ac0970419) (w 0x237ec293052e 0x1d40c381fb041a 0x59405b866083f7 0x3b44c686d48cc3)) (q (w 0x246e04a820a8fab 0x82a496c41b01fd 0x24fe0e985870152 0x1d424a2c0750d95) (w 0x42454f498d80f6 0x26d604284489353 0x27ea51ac3ff175d 0x3c5cf49fb839e))) (q (q (w 0x3c0944a3f830a 0x36407f4a658026 0x26a623989a881ff 0x1d8a4dcc8a31371) (w 0x9ca54bc77308e2 0x1a22532ca3f14ca 0x1fd223ec48108fa 0x2b623fac2491416)) (q (w 0x2192505c9e313e2 0x4444b74a9f81da 0x2e7e0da820495c7 0x114a5e8c6170db5) (w 0x2bcc4d189b30662 0x1c0944bdd88de 0x1cf45324129800a 0x240098bbe94cb)))) (q (q (q (w 0x2ffe24187b6977f 0x2d8251eca3d04a9 0xb1427e4b618322 0x21742a4885e9807) (w 0x2400986c2981f 0x4c3454c13801e 0x240a60ac00f0012 0x240e3f2889d108a)) (q (w 0x305e2c181f114d1 0xa84008829d0f79 0x45418984549837 0x30a60c88a48984b) (w 0x1eaa615c14b0f65 0x2e344584c2d8296 0x2e344104c2f9152 0x255436d4c31903a))) (q (q (w 0x2244084c3388e6 0x1eee0df87ba986b 0x1d4261bc10701a9 0x5d261cc759020e) (w 0x275261dc29d064e 0x227c60a4c3d8ab6 0x30fe16288aa982b 0x1d3a620c42f0f05)) (q (w 0x1304620837f085e 0x1da45df4c43897e 0x2efe03d87588ed3 0x1d8a622c42f0f2d) (w 0x3845654c47829e 0x1e9424188629893 0x22e424187b49897 0x31041be88d2989b)))))) (q (q (q (q (q (w 0x23f425c84bf0982 0x23f6607886291a7 0x31060a18aa7166d 0x1ef2627c14f1321) (w 0x53c3b54c518642 0x23641f6861e98a7 0x143c48583870672 0xfb65da8aab12d2)) (q (w 0x14dc0ecc55b03b1 0x169424a461f8512 0x17ba2d2c46508d2 0x45c4424c5588d6) (w 0x45c3ac4c57904a 0x5140a0807b0ec6 0x31361be8c4c98b3 0x316e430837f0ee1))) (q (q (w 0x26ba5f7c48317dd 0x15124d7c6c506fe 0x143c2b24c5d83ae 0x2b3e567881498bf) (w 0x31860bd851f14d1 0x1e7c631c1091029 0x27f628789fc98cb 0x22dc4588b890199)) (q (w 0x31a60aa875898cf 0x31ae56587410f51 0x802636c16b0a89 0x1ebc6094935926a) (w 0x2d642418b5a9827 0x2d6e538888096b3 0x1225d6cbad0ee1 0x7cc03940498362)))) (q (q (q (w 0x7ce0b08bd280e7 0x277a597c2b1165d 0x12bc57b44b38966 0x2bde2588c2493bf) (w 0x2b924c4c5f71311 0x17e452a4ae58952 0x105e2fd841694ab 0x2fca41dc2a91075)) (q (w 0x17ec4fe4bd3894a 0x27ae5b489ea93fb 0x18e2320c1630c81 0x12d44c1463982ca) (w 0xea627283a89307 0x24ca59dc9db1675 0x17d4478493396d2 0x26560b2899491e3))) (q (q (w 0x278a4d4c4a51351 0x129447149e3896e 0x12962528c3291c7 0x2b92556c4b71559) (w 0x17e40684ae58bfa 0x12be2578b3681a3 0xbd234ec5b70d39 0x319c45542f58952)) (q (w 0x7be0f78a3e8953 0x21f43b189fd1101 0x2cde2a4888c93fb 0x14ae4d98a4d0a55) (w 0x1d92052cb1d0149 0x1d3a58ec07b029e 0x11ac5a34bf3884a 0x2cfe59f8812968f))))) (q (q (q (q (w 0x224444989f90dbd 0x1ee403d86da984b 0x26e2619c773110a 0x20aa633c27704ea) (w 0x186c53846fd8dfa 0x22ec45b88b30a92 0x204c21088168c37 0x2d7e5af89ea9027)) (q (w 0x179c2f184790b69 0x1ec22dac5e31636 0x21b440e878f1892 0xe261c486829637) (w 0x312652b8b4116bd 0x1fee27c80250ff5 0x31be45582190ed5 0x2f0257cc10915f1))) (q (q (w 0x30545c185d70a1e 0x31ce34782cc98e3 0x12162d884850bc1 0xe160b983850711) (w 0x2eca1c4cab30f55 0xb322d8c7cd0842 0x10844474ab395e2 0x52c3c74af190e2)) (q (w 0x31de0b58b7298eb 0x31e6190849509ad 0x31ee4088aef10a5 0x118a5f2c1d517c9) (w 0xb144304c7d892e 0x5940b3859698ff 0x102c63f88ac82cb 0x13cc2224c7f8242)))) (q (q (q (w 0xacc1c7851489e7 0x29840f681d8871f 0x12ae2f684aa9903 0x18441b44c8396d2) (w 0x31b64bb8c6c990b 0x1a603480610c05 0x2de2643c3650651 0xe745fe4c89899e)) (q (w 0x62e112818a97fb 0xc8c04a8a770c05 0x322e1e58662844b 0x214a646c4b510dd) (w 0xbfa647c4b1096e 0x54c3aa4c91898a 0x325625b88589927 0x217a64bc4b710b5))) (q (q (w 0x198c0184c99896e 0x21f264dc00b006e 0x12c44424c9d8962 0x3286258887a993f) (w 0x1f22112c0690449 0x12dc43147c9896e 0x329625887d09947 0x21ca653c4b11101)) (q (w 0x12d44a14ca99406 0x32b625a886c9957 0x236a657c4b510e1 0x220a46dc00d024a) (w 0x32745018cb18962 0x12c443f4cb3994e 0x32de2588762996b 0x2ae41e3869915b5))))))) (q (q (q (q (q (q (w 0xbfa34cc0370916 0x2182022c523008a 0x2af42678cb9896e 0x15242bb87011402) (w 0x12dc42e4cbb8be2 0x28541d98192997b 0x15dc180870108be 0x17c428785ab1976)) (q (w 0x32ee65c8cbd0a92 0x280c3a3cb250e8d 0x228c44d8b81099e 0xa6c14e8368997f) (w 0x2e042a488dc9983 0x143c2f8889b114e 0x4400a8ca491bb 0x14bc48a8576994b))) (q (q (w 0x1c6c0c949158be2 0x32da38dc5f10a92 0xda65bcca70432 0x7c454544c5898a) (w 0x11842b54cc38916 0x130c2458a8b1986 0x30243854461806e 0x2e2e01b83991716)) (q (w 0xdc333840f08bd 0x13ae2758586998b 0x1cc2663c3990299 0x13cc1688585069a) (w 0x2cac190870a9993 0x257e4af813c8e17 0x2cae1918a8108c9 0x1f22665c3d31485)))) (q (q (q (w 0x2042666c011002a 0x12dc3af4ccf896e 0x2d4c193845e896f 0x2a341a58a8a99a3) (w 0x86425a876099a7 0x2c6664cd5995e 0xecc363845e999b 0x17643908a150326)) (q (w 0x17c41da8ca30b56 0x333454684370836 0x10e4514825f192a 0x32f44b980370996) (w 0x275a0c9cc971972 0x266c55c4cd783a6 0x2b6c53a86989337 0x5645144699806e))) (q (q (w 0x280a55cc03704be 0x106c2088c991582 0x32e401b84cb0326 0x32f44b985c3192e) (w 0xf1c5228c988327 0x64c1b9899b1976 0x325c6668c95006e 0x2c820c9c9730b86)) (q (w 0xdc5468a8b0822 0xf1c52286989407 0x328c50184cb1336 0x333464a80370326) (w 0x1044383419392e6 0x30420c4411951a 0x1a664b982dd0f92 0x266e01b82611925))))) (q (q (q (q (w 0x9d4501c1b30011 0xae64a80350056 0xac20c80db131d 0x2e544e58b490322) (w 0x25cc2bf855f0a76 0x333401b81011572 0x94c06f8a288057 0x243432a894f02b2)) (q (w 0x74c4e58b490322 0x333c0158541036a 0x325c1d286991336 0x117c2318ab90996) (w 0xae01b870719a2 0x272c10c815b096d 0x6d43878ccf03a6 0x15dc2be85470a82))) (q (q (w 0x1cb4394861913ea 0xac64c850f0bae 0x325c2f884630202 0xdc55c84cb06e6) (w 0x335c2a0402b8b56 0x8ac2a38219199e 0x27d451185770afa 0x175c3908729142a)) (q (w 0xe8464c84b70a1e 0xac1d983c7148a 0x32544b985f10b56 0x132c1b98c97199a) (w 0x1d52015c0371572 0x298434c82710262 0x9221d0c037074a 0xeba25bc70d0c32)))) (q (q (q (w 0x15dc2a38adb02b6 0x132c1b985f1096e 0x9ec66743af806e 0xe8464c850f075e) (w 0x325c2318cd10202 0xac6518a6d0996 0xdc64a8ccd0822 0x25cc26d8cb90b86)) (q (w 0x280c3e443a18326 0x6444eb8be5050e 0x19b46678803030e 0x143c2bb870d04f6) (w 0xbdc17c85470ac6 0x291421f8adb1932 0x328c1d083d3078e 0x132c1b98ab90056))) (q (q (w 0x170c64b81930822 0x325465c8ccd09b6 0xae01b85f112e6 0x64e14e831b1519) (w 0xbe644b88dd113d 0xdc66284eb0325 0x227c65f88a68743 0xdc20d8193112e)) (q (w 0x103c1b443af8b86 0xe841d784b788be 0x64c25b43a18056 0xac01b83a112fa) (w 0x2a6c207890e8743 0xdc265802b0742 0x16ac2f885e28743 0x103e2a38584875f)))))) (q (q (q (q (q (w 0x1754391899f075e 0x28ca25bc5f10b56 0x143425b853b896a 0x106c5c5858709e2) (w 0xebc3ca44b792e2 0x24bc381825f133e 0x142c66a850d0af2 0xb6c04b802f1382)) (q (w 0x13742f88a0517da 0xebe6468caf0a92 0x32b42b1c4b51951 0x32ac25b8caf075e) (w 0x130c4bb8ac50836 0xe846468971138e 0xc0401589cf006e 0x12d402643af88be))) (q (q (w 0x12dc52183ae896f 0x2bfc3ec43af8742 0x31c064850b06de 0x32ba063c2f105f6) (w 0x31c656870b0ac6 0xf6448f84430602 0x106c25b83af07e2 0xac2618977158a)) (q (w 0x13744b889c7006e 0x2ca2063c3a1191a 0x1d521d7c02b1812 0x147c004828d04fe) (w 0x281416d802f0a16 0x118466184dd0b8a 0x271c01b83af018e 0x9fe231802b0742)))) (q (q (q (w 0x9fc6558a43096d 0x9fe01583a11656 0x9fc1f889f30885 0x2b141d780c708c2) (w 0xe8426189c712ee 0xdc26580370056 0x293c2e182f8818f 0xdc20d8a8d09d2)) (q (w 0xdc0a9812684ff 0x1ec4c7428d8182 0x1dc09e42f98322 0x1bdc352863b0006) (w 0x6d438985350782 0x8b417c8807041e 0x1dbc267825f144a 0x22c43f288450f26))) (q (q (w 0x262c09e43a19156 0x1dac637807b14f6 0xf66106849a875f 0xdc2f888a9075e) (w 0x15242678914875f 0x97c17c83d888c3 0x143c23087910eda 0xbe601b85f1075e)) (q (w 0x227c1d083dd0cc5 0xe641b985ab05f2 0xdc1c683930736 0x1dcc30983d885f3) (w 0x22d445787971172 0xe6c1cc85f105f2 0xbe601b838d0726 0x83c38081b51421))))) (q (q (q (q (w 0x184c2a4849b0aee 0x1e545ba88b31176 0xbe445b88ad145e 0x17c407980190066) (w 0xe4c1cd839906e6 0x6606d8037071a 0x3ec0bc80bb0fb5 0x1064060801901e2)) (q (w 0x404180836506c6 0x111c4e7846308be 0xe3413f83ff0726 0xe642e1897706e6) (w 0x660158037018e 0x226c44b850f0e35 0x227c45388a31702 0x641d983c70cc6))) (q (q (w 0xe641b989770b86 0x660158037018e 0x293c1e384e90cc5 0x641c68399121e) (w 0xdc0158977018e 0x273c13d828c8033 0x334c22f83630832 0x25f433183c708c6)) (q (w 0xac01b80c70032 0x6744e0401992ee 0x29ec2bb8cd50a1a 0xce65785490be2) (w 0x178a05dc4b51425 0x32ac0198703133e 0x117c52183630067 0xe6c1b985f1139e)))) (q (q (q (w 0x32bc646854909ba 0xdc06383990032 0x236c65540c18056 0x236a078c2db06c6) (w 0x3c401940fb8646 0xdcc2f880c1079a 0x25dc4e386630736 0x32bc646854909ba)) (q (w 0x3ec01b80c70732 0x1c6a019c02b0032 0x143c43984611586 0xe646578373096a) (w 0x25c40158037018e 0x30600c8c8d0176 0x3046568033096d 0xce00c80bb12e2))) (q (q (w 0x8042bd81b50fed 0x1c6438a865b13ea 0x164429d40c18be2 0x25c4e08cd50182) (w 0x3c40b78a5d00ea 0xe6c1b984b70292 0xdc0638399195e 0xecc00c8c0909ae)) (q (w 0x13c4266802b121e 0x2ec0198a930a6e 0xac01b80c70732 0x6425b402b8032) (w 0x161200cc02b04f6 0x1764391899f14b6 0x106c21c8a1f04be 0x273401b85f113c2))))))))) (q (q (q (q (q (q (q (q (w 0x6465885ab191e 0x323c3a38cb28057 0x32742678ca70b56 0xac2e1813b1962) (w 0x6465a89cd006e 0x13e44ac80cc8057 0x1c144648a1511b2 0x143c26785770e02)) (q (w 0x329c2e18549193a 0x32d401583730732 0x323c4e680370be2 0xae00c8cb10b56) (w 0xce14e831d1519 0x161414d855d1519 0x3064f080330cce 0x273401b803316f5))) (q (q (w 0x2052063cc8f1942 0x31c26540f18962 0x6464f802b006e 0x642e189cc818f) (w 0x97c0ac8a1e81f7 0x200c078413b806e 0x15040e9820d030e 0x32dc4e4853f06ca)) (q (w 0x27d42bb857d0a8e 0x175c39687290cda 0x143c29b85f10276 0xdcc1cd80fb193a) (w 0x32c464f85ab0056 0xdc0638399194e 0x13ca015c019191e 0x31e01b8cc70536)))) (q (q (q (w 0x11141b483451515 0x1c844648add0576 0x133c0638ca71456 0x106c09d85c3193a) (w 0x32c465089cd0996 0x32d401b802b191e 0x2c65240c78032 0x5e613d80f08293)) (q (w 0x1c8450a80cd0456 0x17c454885a90bae 0x32d4015838d0276 0x170c64e850f1962) (w 0x31c1cc8ca7139a 0x31e00c8c8f006e 0x132c2198437087d 0x8ac132419d806e))) (q (q (w 0x1c3413d861901e2 0x15142a381b50aee 0xdcc65885f10a7e 0x3ec64e850f0a6e) (w 0x31c0ce8399194e 0x2734650802b0292 0x9fe00c8c8f006e 0x3c412481371735)) (q (w 0x1c3413d866d0c32 0x17c42f785470aee 0x3ec64e850f1962 0xdc1cc8ca70276) (w 0x32840a4819d06e6 0x2734647802b018e 0x299c4e4428d8032 0x2e6c12980f10322))))) (q (q (q (q (w 0x106439680db0cda 0xa342d483f50bae 0x143c13f836506c6 0x17c409d80fb193a) (w 0xe6465386631962 0x2734063819d19a6 0xdc65081490056 0x170400cc019191e)) (q (w 0x97c0ac8ba08057 0x56c66a40c7806e 0xc465540fb806e 0x6764b98b2b09ae) (w 0x94c5f58a350099 0x82404b81871956 0x280429981b50416 0x1cb439089c10cda))) (q (q (w 0x15244988a2b01f6 0x31c1808caf158a 0x674656870b1076 0x25dc01b85bf1656) (w 0x32344e389730032 0x132420d802b12e2 0x90c06b427f806e 0x5641fe84d9017a)) (q (w 0x23642eb85a902a6 0x32b428785770e0a 0x31c1e584630b7e 0x17c426583730cc6) (w 0x15244e3801912ee 0x25cc13f89e1195e 0xac6468971006e 0x25f44f98514817b)))) (q (q (q (w 0xdc05e84cb12ee 0x13640988aa281af 0x16fc1e585b707ee 0x32bc66a873a8487) (w 0x32ac5f584b684ff 0x6413f89c1012e 0x56c063807512e6 0xae406b82f11226)) (q (w 0x2cac656883b0486 0x25dc265841b0b7e 0xdc05e801912fa 0x198a06bc02b12e6) (w 0x35c1cc838d0d3a 0x2f44be802b12e6 0x2f600c8977006e 0x30244878c8b0339))) (q (q (w 0x2f40158973138e 0xae00c803712ee 0x6401585c11399 0xae0ad89908033) (w 0x1c8c4cf840f0bc1 0x17c42c3850d0bae 0x328c05ec01908d6 0x326439a830481af)) (q (w 0x16ac2e18c9701ae 0x122c651846b0be2 0x32e401b8019197a 0x16ac05e40d79572) (w 0x236456385d6817b 0x328a0cec5e10e72 0x6401b848b017a 0x6440158204817b)))))) (q (q (q (q (q (w 0x4dc387402b806e 0x275c0e98ccf1736 0x151c2a081b50056 0x19b430c899f0bc2) (w 0x175c39687230cb6 0x325c05e8c990a1e 0x17c42d584db0b86 0x122c6518cb908d6)) (q (w 0xdc00c8ab901ae 0x2645be8c488057 0x56449b40bd82b6 0x1e3206bc03704be) (w 0x90e12f813782b2 0x2f206bc0d70031 0x123424585870a42 0x9fe2628018817b))) (q (q (w 0x13ac00c80bd006d 0x121c24484eb0572 0x170c66080370032 0x10641b7802d1536) (w 0xc8c13f82d108ae 0x122427582b90c4a 0x330401b8019090e 0x28dc18240bd8056)) (q (w 0x229c451889b18e2 0x60c0bf8181113e 0x133c2a488aa851b 0x236461785350a66) (w 0x16ac39987391402 0x8240da861b144e 0x186a17cc5f1035a 0x6bc10481b5117e)))) (q (q (q (w 0x17c417c82ff0a1a 0x4140ca8ab285f3 0x29f409e825315ba 0x1bdc378863b0cda) (w 0x6d4139828e827b 0x1ee4267813d0a6a 0x1fb442688af1172 0x5ec17c88bb116a)) (q (w 0x56c04c804502fa 0x64246848b08d6 0x2b403a82e1006e 0xa3415c835101e6) (w 0x12242f8846b0916 0x116c1808037090e 0xb406180db0032 0xda41918cc106de))) (q (q (w 0x5d429182fe808b 0x26620c8a7901fa 0xb404c83ff0089 0x115c191836f0832) (w 0x121c15c82d106d2 0x35c26d8a4f051a 0x2f42f8846b0916 0x9fc01585c31982)) (q (w 0x170400c80370912 0xae00c8037098e 0x87c19b402d818e 0x12dc28682730a16) (w 0x14cc0da802d0bae 0x1ce43368a0111b2 0x15242f0873f0e66 0x2cbc180845b195e))))) (q (q (q (q (w 0x2a6c1b484dd191a 0x17c42e280bb05a6 0x2594245897108d6 0x12244e382b912e6) (w 0x274401b8019090e 0x1fac1b440458056 0x2af42c98301048e 0x1ccc4648a01142a)) (q (w 0x152426785f10bc2 0x87c5d782508133 0x1c0407d8416815b 0x27040c889d31192) (w 0xaec16a8cab044a 0x12244e382b912e6 0x274401b8019090e 0xac6578cad008a))) (q (q (w 0x11ac2f885e68177 0xdc00c848b12e2 0x2b42d340bd8056 0x23642eb85a902b2) (w 0x17c439f87390cda 0xac0168045006e 0x2b420780bc815b 0xbcc33384570a1a)) (q (w 0x271c15c89650b0e 0xdc4e884870912 0x1b4c00c802b12e6 0x29c205ec0450b7e) (w 0x2ec1eb80ad815a 0x32b428786d308d6 0x32bc2a480450b7e 0xac4b88c8d017a)))) (q (q (q (w 0x2ee00c80370916 0x2ec1b484570159 0x1b4c05e8caf0a1e 0x122c4b8846b191a) (w 0x274400c89c712ca 0x16fc656803712e6 0x24ca056c02b008a 0xae454d82f31936)) (q (w 0x2b419084870912 0x644b280450b7e 0xac4e3897313a2 0x256c49b40bb806e) (w 0x32ac2a8804d02b2 0x11a44648a810e42 0x143c266859f09ee 0xaec05d8caf149e))) (q (q (w 0x2b41908a9b1936 0x122401685bf195a 0x271c4b2848b090e 0xac4b989d10032) (w 0xf22015c045006e 0xe6466489670686 0x323c4e68019006e 0xb444b5402d8056)) (q (w 0xdc1cc802d09e6 0x5246508c8f0032 0x202a016c02b139a 0x17c42d583050132) (w 0xac647801908d6 0x127446b40458a1e 0xdc0228c9f12d6 0x328464789cd0032))))))) (q (q (q (q (q (q (w 0x131c0158cb50292 0x6401b802d194e 0x27342e18c9d1962 0x16ac0ce402d8056) (w 0x25ac2c28c9f0a8e 0xe6400c846b0be2 0x323c0a48ca10276 0x1282022c02b006e)) (q (w 0xac01b801902a6 0xe6402285af0133 0xac6588c8f006e 0x16ac09d88bc808b) (w 0xdc2f8896b193e 0x524650801908d6 0x2b60158ca70a1e 0xac0c8880302f1))) (q (q (w 0x36c50340bb8cda 0x27341158b9b0b2a 0x17b42a040bd8056 0x3c4063c1d30187) (w 0x285405d89c9017a 0x175c39687210cda 0x143c0158cb10be2 0x56c65b40bd8032)) (q (w 0x35e334843b0406 0x19cc4a780df1735 0x24dc06181b504ca 0x8ac04c801902b2) (w 0xb402280ad0276 0x327401b8cb109b6 0x3c401589cd0b86 0x35c12740c38056)))) (q (q (q (w 0x2ec37284f90b1a 0x2ee01580370322 0x30c05d80c71391 0x4ec03a8099017a) (w 0x2b421b82d106de 0x32c46478019006e 0x114653850f09b6 0x27342e18c9d005a)) (q (w 0x6401b84c70056 0x6601589cd0b82 0xae15983cb16a5 0x13ca016c4250f05) (w 0x5dc63b40378826 0x2661e98a88808b 0xf2022c16f0089 0xf607b80f9019e))) (q (q (w 0x2b627484ed0a7d 0x14fa05dc55b16a9 0x17d445c40bd8696 0x2d6c43f40c38bf6) (w 0x33e5ae8584818f 0x2bbc479807d0ec5 0x35e00c8c7b0032 0x2a9c00c811708a1)) (q (w 0x4342c040f18e82 0x26bc26040f38032 0x3ee00c837f00fe 0x195a07ec99f0b9d) (w 0x35209dc0190322 0x35600c837f12aa 0x268a09ec3490f35 0x2cdc44741498032))))) (q (q (q (q (w 0x214c1be888082ef 0x67600c8aaa82f3 0x502112c01911e9 0x2c3213fc01912f6) (w 0x17ec42f428d8ab6 0xbe62fd8880851f 0x2eca17fc5fd10a9 0x17f4446431d8bfa)) (q (w 0x6400081bf066f 0xe362fe88768697 0x12fa1c9c5fb1155 0x22409d43a18032) (w 0xf260c8876a875f 0x1e0a1ecc0191881 0x14c21fbc01915da 0x103e431885d181e))) (q (q (w 0x5aa0bbc1771125 0x644455445b83a2 0xebe1d788aa88c3 0x2ec2244c14b0ef9) (w 0x644b4449b8032 0x644bd8bd68943 0x109c48144b181be 0x12de00c88d2896b)) (q (w 0x239225fc0190d59 0x640a044c38032 0x51600c81448283 0x4fa0a1c0190285) (w 0x643a2413f8032 0x114e00c8452898b 0x113a228c01908a1 0x64260444f8032)))) (q (q (q (w 0x102e00c840a8983 0x1022206c0190819 0x6422a44098032 0xd7600c835c88ab) (w 0xd6a1afc01906bd 0x641ac435b8032 0xd8600c836086b3 0x2aea291c01911e5)) (q (w 0x64554453b8032 0x160600c8aca8ac7 0x2c222c6c0190cf9 0x6448245918032) (w 0x173e00c85f28b2b 0x23ba2ecc01915e5 0x643a445e78032 0x17c600c87168bdf))) (q (q (w 0x2c622f9c0190fc5 0x6458546138032 0x195e00c8ad88c37 0x1a7a334c0191629) (w 0x64000467d8032 0x1a6600c88fe8003 0x265a010c0190041 0x64484469d8032)) (q (w 0x1ab600c8ad28d3f 0x242a18ac0190629 0x6458f46f18032 0x1c1600c8b008e07) (w 0x1b7a383c019174d 0x6425e46df8032 0x1c2e00c8bce897b 0x2f2a386c0191769)))))) (q (q (q (q (q (w 0x641f7470f8032 0x1c4e00c892287df 0xf0a38bc019183d 0x6440043c38032) (w 0x1c8e00c89928e37 0x2f720fdc01903f5 0x6456b47298032 0x1cd600c8c428e5b)) (q (w 0x2baa2dcc0190b71 0x641f647398032 0x1cee00c893487db 0x2be239fc01918bd) (w 0x6461247458032 0x18ae00c862a8e8f 0x31623a4c01918d5 0x6458d479b8032))) (q (q (w 0x192e00c864a8f93 0x282a2b2c0190ac9 0x6457a47db8032 0x1bf600c86fc8fc7) (w 0x31fa295c0190a55 0x6457047eb8032 0x200600c8aee8fef 0x179a00cc01917ad)) (q (w 0x82c000480797a2 0x225e582840a9017 0x2453c47901e5 0x260420648bd841a) (w 0x23264ba89da917f 0x686105802f0341 0x234e40e8ab70f61 0x235e1cf857f16a9)))) (q (q (q (w 0x1142469c8d30f1d 0x82a228c6331366 0x2ee2384c2090e12 0x1d8246dc1410e82) (w 0x1f40a248dd80f6 0x10a4216868891cb 0x130419f857a885b 0xcfe1c186c50e02)) (q (w 0x50a2bdc9bf06bd 0x1bc0a248ef820e 0x2e44b7406f80f6 0x26c426048f387c2) (w 0x23fe30b814091eb 0x4fc482c63b0b9d 0x242e31c82529213 0x1762486c6390405))) (q (q (w 0x345b64913933e 0x247e0df861a922b 0x231a491c341190d 0x15841b848c78432) (w 0x24be2218a748ac3 0x24c62a0855f1199 0x145249ac3bb097d 0x24de15682b3073e)) (q (w 0x115249cc5031271 0x2a9c22a49558776 0xca61a1832892b3 0x1a86350863b0285) (w 0x3e00780090e95 0x15ee03e857b11c9 0xdb4055805f00e5 0x1404a8b6a80bf))))) (q (q (q (q (w 0x11120edc1db03be 0x8223a5ccc11282 0x256433541a18342 0x83c000466b8212) (w 0x250624e83b4841f 0x159e2b3855b16a5 0x62e05b80590315 0x27624adc9111085)) (q (w 0x1a841ae49678576 0x1ba418081010d43 0x5400b496988be 0x256449040178022) (w 0xdcc1ae4959822e 0x18dc23589490996 0xf66186814307b2 0x195a4b8c07b0285))) (q (q (w 0x236c40a49738202 0xd045aa47498e92 0x11ac26043418a7e 0x2606017809a91b7) (w 0x262e21280e10811 0x71a4c7c1590f05 0x10320e3c3170c9e 0x19b42e74317960a)) (q (w 0x264e48985e28c9f 0x2242f386170285 0x1ffe3ff85d8932f 0x11d422a8af715c5) (w 0xb1c15e89b308ee 0xc3439785d90e6e 0x266e0ad8758857b 0x268e27384e10d59)))) (q (q (q (w 0x26be0b181670a69 0x1cbc4d182930579 0x176438889af0776 0x22409f42bd861a) (w 0x4fc1ab840c8e5f 0x42438149a388aa 0x1ade35b8452935f 0x16124d8c9490bdd)) (q (w 0x23740a149bf873a 0x185630a85ee9383 0x161a4e3c4710741 0xdcc47349c98a3e) (w 0x9d413b87cc9397 0x273e21a85ee939b 0x27462a485f71325 0x13e44ebc9070bdd))) (q (q (w 0x2806084865693e7 0x1e9c61084b91819 0x17dc2918baf0296 0x280e3fc88dd0ec2) (w 0x280c502c27b10e9 0x2e3c5f04a03809a 0x5241748429010a 0x120c3f185230cae)) (q (w 0x17fc3d3827b10ea 0x219c0a78785175e 0x134501815b02aa 0x1fe441587cb10d2) (w 0x280e06482388853 0x93a503c38b0981 0x2eba327c1910c9e 0x308460c4a0b8296)))))))) (q (q (q (q (q (q (q (w 0x1e9c5d78159140a 0x253c02682531416 0x2fe443a4a0b8942 0x219a508c86f04f6) (w 0x1ccc5058a111816 0x282e2fd804d044a 0x18ec03a86db10c9 0x1b941058b950f4e)) (q (w 0x143c06e84f904f2 0x21b45b985a1099a 0x74c2b885bf04f6 0x20b42148a0b04ee) (w 0x2e6429b4a11809a 0x74c13d89cd16e6 0x15c45058a1104ee 0x10a2505c04d0852))) (q (q (w 0x282c0c3804d134a 0x1a7410d83848853 0x21b43b0850f082e 0x284c2d985bf02b6) (w 0x2fe42f1848510ce 0x17bc11289f50e66 0x1e9c0d185f70a92 0x9ec13c89cd10ea)) (q (w 0x1f2c434842910de 0x298210dc04d1056 0x9ec026438583a6 0x25ac24c8ae6882f) (w 0x1b344e6804c8853 0x2732242c04d03a6 0x21c4026848518c2 0x12162e284170436)))) (q (q (q (w 0x27022cac25f0b29 0x17d44c94a0b8202 0x27542a38a131327 0x86c438804d139a) (w 0x284620b88750a6e 0x52413d8bef10e9 0x21c402683ab10ce 0x1e9a50ac3730436)) (q (w 0x52450fc48304f2 0x28961b988671447 0x146a514ca0b08c9 0x4ec10085d7042a) (w 0x10c40da8a1304be 0x21bc37586b50a8a 0xc0c1868683054a 0x131c1ee8a2910ca))) (q (q (w 0x21d451284b9148a 0x21ac415882d10d2 0x196c112872110e2 0xd7418085cf0c76) (w 0x1d8403f835f05ca 0x21441b985e7129a 0x276443642a584f6 0x235c0da813b040a)) (q (w 0x2194186886f0a8a 0x1d8403f84c71452 0x1a62181c30110a2 0xaec1818867054a) (w 0x1d8403f835d06be 0x196c31d894d142a 0x13442885cf0bce 0x12143fc821b10e2))))) (q (q (q (q (w 0x21d2152c3731422 0x1340a48417143e 0xa941cc886706e6 0x178a152c21b10e2) (w 0xc0e2a388751426 0xa9410d858710e1 0x1a0e28f89cc8863 0x13410d88710862)) (q (w 0x1b6c5fa8bae8d6b 0x275c61449d9828a 0x16124ebc87310de 0x89439985af0606) (w 0x143435a886d13ae 0x86c43882a50862 0x2812152c4850ff2 0xa9602682a50bea))) (q (q (w 0x2e3a181c30d0c29 0x10c60a1814501d2 0x8bc26a86810cbd 0x93c12984f90166) (w 0xc8437640b38322 0x11a2117c31f0a86 0x3ec06a83010202 0x8bc2bf8b9710a2)) (q (w 0x20b418f82b90796 0x3563b0886710d6 0x21d42fa890513b1 0x10c45b340fb882e) (w 0x196453e861709f2 0x3540da82050caa 0x237424180fb10ca 0x1e140ac815510ce)))) (q (q (q (w 0x162c41587cb04be 0x105c43a85f5054a 0x21b40c885210a1a 0x21bc10d88710a3e) (w 0x175c2d980b281ab 0x2ce46c894f14fa 0x5544338b430c95 0x2cc250422f82b6)) (q (w 0xa942c5826101aa 0x143420b88750bea 0x21c428f886d009a 0x24ac30440b38436) (w 0x5143e282110a5a 0x23740828203040a 0x8bc27c89c10ec2 0x1ccc32d863b120e))) (q (q (w 0x8942e785ef0d8a 0x1e9c43681910166 0x273413c81a30a3e 0x17d441587cb10d2) (w 0x86c438841710ea 0x3fa059c50d009a 0xf5c1e581590882 0x148c43280db175e)) (q (w 0x74c13684d901f6 0x14845a5870900ea 0x9d413c851f0362 0x17d4152882d139a) (w 0x86c438841710ea 0x35602680b30002 0x21c4026868310d9 0x308c2f240fb8436)))))) (q (q (q (q (q (w 0xfd43d3873308c6 0x16f42f58279044a 0x2cc000870904e2 0x13420b88750bea) (w 0x13c406a82450b52 0x304412a40b381f6 0x21d42fa85cf0cda 0x35610f8191082e)) (q (w 0x161c2fa83731445 0x21d406a886701f7 0x13410d8871082e 0x17d42e740d58166) (w 0x105c07d887481ff 0x2cc026821b10e2 0x6d446e820481f7 0x196c31d8a0b04e6))) (q (q (w 0x916180835c845f 0x17d404e822f0b9d 0x3ec43388750dfe 0x644026841701aa) (w 0x356152858b1466 0x105c059893f182d 0x3543fc821b10e2 0x245404d40fb809a)) (q (w 0x168433c422f8416 0x3ec11780dd124e 0x74c104820b005e 0xa9420b80b3182e) (w 0x1fe410d8871105a 0x1e9a07dc04d01aa 0x9cc08d8865094a 0x249c4a188670aa2)))) (q (q (q (w 0x17d44f4826706ca 0x1d42c3837310ea 0x74c104820b005e 0xa9420b80b3182e) (w 0x1fe410d8871105a 0x13607d804d01aa 0x2ce20e841f0d11 0x50a06ac9b10585)) (q (w 0x137428540fb956a 0x120c0a4411b8b7e 0x6d4396421b8bf2 0x131c648896a854b) (w 0xc7e44b85e68587 0x16ac3824365858a 0x10761d28a82882f 0x118a20fc55b134d))) (q (q (w 0x9a220c45f1666 0x3052013c03b032a 0x273c29a403b84ea 0xbac54f840a890b) (w 0x220408b882085d7 0x166c2f58462894b 0x7c42f6856c8b67 0x27bc2b489ea8b7b)) (q (w 0x17ae2df817b0e3a 0xb2c10b80511329 0xfbc4e9871b0e5a 0x223c0df81910276) (w 0x7c40d089eb0ffa 0x205c0f684a114fa 0x221c41981e302f6 0x16fc44585c110ce))))) (q (q (q (q (w 0xb2e13b85eb111a 0x13e430acc1d0001 0x12842428a7d037e 0x27ac44789ef119e) (w 0x95232fc88b099e 0x8240c3868181da 0xfbc341c66d0002 0x1c7235ac22b0b9e)) (q (w 0x219c35a86ff8512 0x9dc40b865f0b86 0x22340bd81f103da 0xb2e16588910602) (w 0x170c43386b51119 0xfbc0c582688d6b 0x61c10487fd037e 0x233c4ae890709f2))) (q (q (w 0x133c44785d90bde 0x1ad444589eb0cbe 0x20cc0f1817b0dfe 0x7b40f8888d110e) (w 0x62c13b88168317 0x15dc29682048317 0xda41b8837300ea 0x13e44e988550576)) (q (w 0x27d421d890716c2 0x78e3fe81910bde 0x233c0f181ed0341 0x219c2f582cb02f6) (w 0x22442df888b0b82 0x223a0f1c88d0316 0x22442df81e31682 0x186a0c5c17b0316)))) (q (q (q (w 0x97c3a741e38456 0xa6429788408597 0x864391452d852a 0x564448457780f6) (w 0x197e2e188728bd7 0x197a35ac9051241 0x52c3db465f81da 0x1e160a787b68dff)) (q (w 0x18444cc8b3914d5 0xc8409647cb872a 0x1fe606f8800825b 0x248a39dc07b0e75) (w 0x22fc36547fd80ca 0x156c4ad485181da 0x219e4ee888a90cb 0x25fc0ce8a1d0811))) (q (q (w 0xd1c5a848698942 0x21b64898a70868f 0x1e3a261c5fd0985 0x3840a2487582aa) (w 0x1d448288ee81c3 0x22fe2fe8816912f 0x14e408d434b8696 0x66c28f86cd0a16)) (q (w 0xd42b0411b93aa 0x1a60028068806b 0x14e614d829d06e1 0x1dd43d3807b01c1) (w 0x17ec60a40e18ea2 0x244e2fa87ee919f 0x2372070c8ef01c1 0x22ea46ec07b17e6))))))) (q (q (q (q (q (q (w 0x3845dd49218bea 0x17f43b240e1828a 0x1cee083873a9247 0x13aa495c2751225) (w 0x9c45ca493f8732 0x140e2818acc92b7 0x1dc2249c4930769 0x10841d049a782aa)) (q (w 0xabc1e386e89383 0x7be27681ee939b 0x2452325c5f90c95 0x17fc50349158022) (w 0x271e2fc89c6939f 0x24aa19fc5ff067d 0xadc4e6492b84f6 0xb7e66082de856f))) (q (q (w 0x24e2060c3990181 0xad449b493982fe 0x3e0c2800e926f 0x23ca0c2c5f90fc5) (w 0xffc17545f9852e 0xffe2fa85b485d7 0x1cfa2dac99912d1 0xaa449b473f8bf6)) (q (w 0x105e2fa84168fc7 0x1fda096c0110259 0xaa41c745ff8bfe 0x1fde1cc88d6871f) (w 0x169a46bc1d31261 0x1f442845b38b66 0x25c5ec48f3858a 0x2c9c15085a69263)))) (q (q (q (w 0x130e21084c2926f 0x1bbe29986ef0409 0x25a647781071569 0x1dba4e6c5fb13ed) (w 0x17d444249d78bf6 0x27762fa877293b3 0x1ed2502c5f51049 0x2e946314a078bf6)) (q (w 0x28462fd88209417 0x1a6e162869b0965 0x222c448886713e5 0x1a645ac819c90cf) (w 0x172c33c8a6693e7 0x15741a085848cf3 0x285606f87869427 0x1e2412f80df0b19))) (q (q (w 0x287e06f8018943b 0x288e42981171021 0x28965d28ab50e0d 0x50a0e6c1cd0341) (w 0x18aa383c70718ca 0x3404d4a2981be 0x37c32b4a2b800e 0x28d61bf8148945f)) (q (w 0x198251bc0df0a45 0x298612a8253047a 0xe02509ca130175 0x218a1c0c35d094e) (w 0x22442f4a7988e2 0x29e653c885294f7 0x15f42bc837d11f9 0x14fc0f785449503))))) (q (q (q (q (w 0x2a4615d84fa83df 0x217a549c39900d5 0x6441074aa3987e 0x21c0a24aa7830e) (w 0x41408187c50c16 0x2aa61be88208207 0xe84473837917c5 0x2ace2e1804c9557)) (q (w 0xd7255ac15b0ed5 0x15244ff4ab7861a 0xca6032832893ff 0x127c3d787a312d5) (w 0x2ae65d28c648f47 0x922228c4510281 0x24e255dc63312ba 0x13da542c55b150a))) (q (q (w 0x97c3ba47fb8ff6 0xa8414e8544957b 0x104c3104ac183a6 0x29c2044413951a) (w 0x14ba053c98512f2 0x13e2198c3310676 0x2072310c1ab034a 0x24624bcc81f099e)) (q (w 0x136c2a24ac3837e 0x2b1e4a68360958b 0x3720e4c64d0391 0xb244b7464d924e) (w 0xefc1db8b7900ae 0x12bc1b0833105c6 0xc3455b8737099e 0x1a5c2f784351292)))) (q (q (q (w 0xdfc34c43318bce 0x1d54248890e86ff 0xede1578b570796 0x1dca248c6c706d9) (w 0x1dba317c7630c5e 0x1a645bb490f80f6 0x2c14204496f8bce 0xd241a685889597)) (q (w 0xd363e280188693 0x6f2569c4210e7d 0x15242aa8311047a 0x6ac28b8bdf0bc6) (w 0x1e643d686f10baa 0x1c8423d85ab0f42 0x128450482250e66 0x15545f441ab8bf6))) (q (q (w 0x6ac2158be30bc6 0x1e643d682250e66 0x6ae2d585fb0f42 0x282457e89d109a1) (w 0x8943908b8d0942 0x2f7c4d086d70d46 0x6ac2b184210856 0x1eb4552847b08fe)) (q (w 0x16ac2ee85fb0f42 0x6ae0ac86df0f56 0x1c845c685c30f61 0x1e9c2d585fb044a) (w 0x2af42b18775084a 0xcf45f341ab8356 0x6f60df89251232 0x18f419e813b09a5)))))) (q (q (q (q (w 0x84c10b860902e6 0x6f60df8b3d037a 0x1f82188c0df0e81 0x11ee0b1816716f2) (w 0x5140a0807907d5 0x58c0b3853087d7 0x1c341c38be289a7 0x97c2584555833a)) (q (w 0xf41f280f68963 0x3de0e988cc807b 0xf962fb827b1175 0x5643ca825f0b71) (w 0x3d413c815c8c7b 0x24962fe85228f4f 0x2d3c2ec80fd0309 0x314064827b1176))) (q (q (w 0x3f63db88910bfa 0x14ec32f864f1159 0x1e9c3ca814b01fa 0x87c31e88910bfa) (w 0x3f6404877100f6 0x220c231846b0809 0x17f44828795135e 0x56c0a787b71122)) (q (w 0x31406480fd02aa 0x22442fe858c81fb 0x16e403d877102b6 0x202412f863d81be) (w 0x1084325464f843e 0x18223d3ca330cbf 0x81410081890422 0x41447687c5036a)))) (q (q (w 0x173c32d863b0286 0x228442487e9124a 0x1dc403d87b70bfa 0x56444881550296) (w 0x8ec404864f0f2a 0x1e5207ec0fd0472 0x195c06f823b82aa 0x24144b8464f8202)) (q (w 0x20242fe864f0ee2 0x1dc2327c0fd0202 0x5643ca815b0272 0x87c404864f1122) (w 0x94207ec0fd0202 0x1c0c31a894f04be 0x13981be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,107212048482320),(12,157235464757270),(16,12765561280206010277917),(19,1042376645500802040572101640199),(21,8966171583096624423118),(22,927825092095434830),(24,114363102478471),(25,71032804631086303169601739),(26,70730204160208885702017159),(27,72846414689911934054695119),(29,1080966726450217072),(30,25577393810343913037974723889035387714191533195281),(31,1058466322915647630),(32,936862535436583047),(34,76171182131329593450250374),(36,128103306305670),(38,1753174),(46,126033247002113479417102347),(47,71636529590032336279421064),(52,1035945575932190859),(53,114363102224523),(54,16616688715103144019930474951534026758),(55,216198623455789073),(57,130302598029450),(69,1582191371073917348503010435743750),(71,96218610016391),(76,70730241089747271422206090),(82,82215848109282772222312456),(83,124825907931286051821649942),(86,15772459210),(87,309515236545801054768156917789),(89,123314123386405015691821122),(93,76473450479738995181469900),(94,1058470171273437386),(96,72846451628440476129616079),(97,16913399937),(99,114856808354507320143347802),(102,13651113095330943262770),(103,8892384600202501546150),(104,1711436585662947419),(106,38689574294820702671994959),(107,65894058065304362475282454),(110,1058448728716075162),(112,708166386865478340437516607502),(117,19194404951),(119,109415461452963107158966287),(120,414381199000559638),(121,3394610777814538207261),(123,9298240006267967332527),(125,32438411804686),(126,1089973926174769266),(127,3539069),(129,1002849010409008976174122246171),(133,129207784546474),(140,1825580289944514897476308764278790),(141,1085494517078286505),(144,12618090910408166268950),(148,119857237680263),(150,8670996659618042208395),(153,1135030266232471756),(155,15369773080),(156,3355656217),(157,576517380306714638),(158,16175046861),(159,157231907782670),(160,19193348118),(161,19193348110),(162,19193315342),(163,93702893078760104319565851),(164,70375254491216),(166,626470506071762927345888526530),(175,80273610948643),(178,203417369329699),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,9298240005718076661856),(188,8855419053355559501905),(194,68725987016733),(197,128657894252640),(198,196819494387753),(201,68917073739274662092333259),(203,10847144907794660253702),(206,70375254491224),(207,139104060407989),(208,126455582638248),(213,702630269064978460),(222,270908146740281344097336323645859752025176091763425298),(226,163425616307353245215308726278),(227,262466865186225998015146319882),(228,14905446625006609326090),(230,1058472368014729384),(236,76473450479738993033724076),(237,70730646913613845308473515),(238,1053937981860438154),(239,1053944578930204810),(240,1053944579064422538),(241,576523978181787674),(247,1058470170803470504),(249,1819518574713471015),(253,3288653839),(255,8892357580805304238225),(263,93469629595694),(269,68725986951197),(274,3383424),(279,62266837835077405484646534),(282,12483715218),(283,133053390684339),(284,133052988022930),(285,133050638680088),(289,15369773113),(290,1504313881341321230),(292,172631043563546),(307,132506722246863),(311,1466523),(319,30788875927574),(326,139104396075209),(327,131955220815950),(338,94016834592794),(347,9335038907827223019674),(350,38690238431659348105814095),(353,626467785988668796628127727752),(357,83572547854352),(358,12027664488512367419398),(359,12027736546106405347334),(366,1035941177416278150),(367,8486466158589753508040),(373,12618554794363924963398),(375,68916852324294334302339214),(378,4549806655356813774617112663118893514687528970),(380,131956026122330),(382,76171219020333936411238600),(383,123159127793742),(385,4722852930459380867114),(386,14020088509202183315548),(391,11744403471),(392,157236270161945),(394,522474737889902672),(395,1932092074401251350),(396,12175328519691929477130),(398,1008905284121591937),(399,576509136654090262),(402,8671005660219421343883),(404,995415378242396303),(405,1053955576194228362),(406,4746653365566915461945481910894726),(408,174243681686432774924282416076835116040206),(411,128657893892202),(414,14942159963120948363279),(415,1855545175393804336),(416,8707921672962785812686),(419,111611974221965),(420,132506722214093),(421,8634085135078860529707),(422,117578587850953506704080906),(423,1049453076279582862),(428,1504246261309063238),(429,12322785372643846045710),(430,1504246261309063182),(431,1504246261309030414),(432,1504245711217672206),(434,4722830402015615115286),(447,576514084523597841),(448,827011653689239581708784320526),(450,9335137998015013806255),(452,1008892088639234076),(454,123159933100122),(455,9335137994165448188104),(456,8412670175645416308881),(457,131956831428710),(459,11745468558),(464,1585337444088905816),(465,1053944579131539622),(467,11745288327),(468,307042983687456028022492430370),(471,72544035255673987132678186),(474,1139543762806735053),(475,40380067302790532244005400549629476999),(480,12470404365078758055954),(481,4722884455657577725994),(482,12470512453668838203410),(484,1035907082286850064),(492,68010046828697926813040654),(493,1089990970819895442),(498,1089973922818834545),(501,117578587792402862385053713),(502,2596455472855711875676756696039490),(503,576519580135342127),(507,927825094712606734),(508,1103501220080320664),(511,114857251112393888272195692),(514,1089994265327452252),(515,15089733922307694616582),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,896344759624742151614636867626),(520,71032804631087402815512770),(521,581900735537858995565444587714),(523,68727195140188),(526,72846193360510446223368386),(527,9335137998013403193519),(529,1540284404713799705),(532,76473450461725696653500610),(534,123314123386405014953541657),(536,15090724718074006839310),(538,3481963),(541,3481903),(543,626470808561485763231843156162),(544,8117553796211801292946),(546,8634058125577939419334),(548,14942272563556993163270),(551,1558296054712647754),(552,414381199000289302),(553,1558296054712582170),(554,1558295504352788506),(556,102816485294234),(557,7158178969948368552070),(558,128108608217258),(560,1080990361922691111),(573,1630431714076123171),(574,123314123386407213708361757),(578,576519582752784426),(580,102265117949976),(583,1585329197751697487),(584,623994626214575608730402488462),(585,1139543762806726861),(586,9298240006267967611082),(589,6510313552),(592,3440768),(594,1080983769819512859),(595,12322934001327489499150),(596,916151800327122249307646722098),(597,9335137994166387826882),(598,1089973925906169995),(599,12765628834750780792858),(600,43433863725081),(601,12322888959833724805134),(602,4868055632764935815341953088061480),(603,8855364980475297538140),(606,70372704010266),(607,576511335945879578),(608,1585337444088905808),(609,522470889263652920),(610,1585329197751664657),(616,194620672491619),(617,199018853261347),(618,194621209395299),(619,120960977551507),(620,73753109108664451861070002),(621,1859799),(622,16242262243),(629,16175112400),(633,8892384605701536342214),(641,72846193360505497414287529),(642,15637995687),(650,76473450448206100537344194),(652,542281213413427157804422217866),(653,13282160193960348811304),(654,626470808782878213465190285513),(657,8590114830),(658,128108541313192),(659,131957033337000),(661,8458081755156015649691427482067026),(662,199027308986435),(667,16242229475),(668,13893132430),(669,30789681201166),(670,8670992143371883397274),(680,1094495119531794579),(682,1010197762295292952618648404034),(683,500916249433730844048614312445708524388418),(684,13429788193594314162220),(688,8634058125027579117706),(689,68727194976312),(690,70375724220472),(691,76473450488742895968469198),(693,1080994218401956012),(694,1135037413930541228),(695,1135039063399170220),(699,576522881622990865),(701,360331405596737553),(704,157234122432534),(710,70372502683670),(712,70374583058457),(714,70376529526809),(718,74055672631994579234283722),(722,623995230898868868974619549850),(727,139104396075216),(728,8265105214309727010905),(729,8966135553749245378714),(730,5132014196578223907902497374199822),(732,30789681225742),(733,16443400372),(734,15906717917),(741,71032730812578761746538634),(742,940945655755223049760129097776),(743,3539072),(748,3408000),(755,3506304),(757,133051175551072),(759,3473536),(760,35063091961364546388115530),(761,576524529816977433),(764,2028471242300489109506482273075206),(767,62128917250127),(768,14351864145614343323654),(769,8486466158039661658246),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,8892357580805304344770),(777,8296332496021207130562548075782162),(778,11408883751),(779,3514655),(780,3547451),(781,576493191252230170),(782,1058459725644046478),(783,76473487400253688972263598),(784,1612345298024603689),(785,837768498281513018),(786,1085485721589465289),(787,3514641),(788,3449113),(789,211692274780913678),(790,3416349),(791,916151799441246122774821748752),(792,76170997632377407489564826),(796,30225580726323877744304167),(797,3547423),(798,8928737572822624624665),(799,113811198886033),(800,247605539200129040543652315146),(801,990912328437547147),(804,14647165200672710262850),(805,1585335794821431325),(806,601709890642776143012215996550),(808,1630414672786972770),(811,8590147606),(813,3547439),(815,1585335794821423133),(816,282270278373146871828672757766),(817,8412728724089973891266),(818,1711489363026616436),(819,1085491219147604166),(820,1504253408134668358),(821,409875400350056477),(822,3547447),(823,1085494517682217105),(824,157236270391355),(828,8670987648019868377263),(829,80273610948709),(830,563009333559427101),(831,68725987041368),(832,170430141186086),(833,1950152102978666542),(834,1035908187906162790),(835,1089951383434608754),(836,15052993570294320398402),(837,1080944184179867760),(840,1135020363647705166),(842,113811198886023),(843,3514715),(844,70375254458448),(845,31435871731116696058249230),(846,563012083009781840),(847,4722884455657577693222),(848,360331405865205774),(849,3187027),(852,986403780672577675),(853,128108541042822),(854,576524531696156754),(856,129758143275051),(858,70374851567630),(859,1715922041670549530),(860,1693417239149863000),(861,188022394642514),(863,170430141235250),(865,702641815480746012),(867,76171219020333936612565192),(869,19193847822),(870,127005338452137),(871,1053922586415644778),(873,15705358563),(874,19193847834),(877,157236269916174),(878,34760565385583352671977510),(879,8389550172),(880,968388282986668167),(884,76472970792326687394119834),(886,8892393616199191724176),(887,32644945066118975328665614),(888,63779258556504),(889,32342381650910976496230442),(894,188030850195478),(895,133051175551004),(897,19193348121),(898,576529479565672540),(899,1288149352678916110),(900,128108541108394),(901,157234122432537),(902,6510280784),(903,563012083009732650),(904,3416427),(905,70372704010282),(907,265735469504053262),(909,576487143736950822),(910,16913268865),(911,70374650470470),(913,576517380373864462),(914,157236672536590),(915,114363102478407),(916,576514084724908058),(917,8265082710607321956496),(918,70372703944730),(919,1288072927291588630),(920,76171219020333936612573384),(922,106393072869272052497653852),(923,4722848418613416312911),(924,70376462180378),(925,2176931999321182937105),(926,1026919683100868776),(927,62129319903288),(928,157236270161942),(929,12765709902292852490266),(930,32342123342444148407058446),(931,9298249007419370995808),(932,1288149352678916118),(933,42041582022542434195056071352195342540),(934,16617114724944771795730637837180223498),(938,102265051635847),(939,265743167696191514),(948,810742502202146832),(956,810742502202212376),(962,133050638680092),(973,10552519497144875737110),(974,1135039063399309484),(977,1139534415615557660),(979,12987070840523954331677),(989,3947868971642804027406),(990,8670987639222433071242),(992,837749804301860922),(994,1751936541212729354),(996,86446682568592477694132326),(997,626470506330030856275813327042),(998,963869287847886934),(1000,981864992377716826),(1002,47832514314266),(1004,1053958323832209555),(1005,7600896313669523464214),(1007,12507189738243388162054),(1009,139104395993293),(1011,3800254485006878162958),(1013,846824135369716858559388114966),(1015,1135006073687965820),(1016,1058470171944542378),(1018,4280162589091381600282),(1019,72846451650959024357851345),(1020,70374851567641),(1021,59485062437019639940397353020015870024),(1022,119860794843279),(1023,576524531696025650),(1024,70374851567638),(1025,1396179110363332646),(1026,29922832695026112912244742),(1027,70374851321870),(1029,11409670190),(1033,1008923976758140986),(1053,8486515704233438339277),(1064,47834259308558),(1074,1139543212648063082),(1075,599233709661082659456545456166),(1076,66194370797589734380724246),(1078,576529479364337756),(1082,126453568815128),(1099,78623671803933),(1107,4612095886679368613917),(1118,11141234734),(1119,123157785616442),(1120,196819561537571),(1121,1085481323139809415),(1122,113813011112078),(1123,1360149213027319825),(1124,120409610993820),(1125,3383583),(1126,1135039063265132714),(1127,1080962878159519873),(1128,1035951069798907993),(1129,69520097519281709098131498),(1130,783720353071489158),(1131,9298217483319410811053),(1132,3449209),(1133,1585388573460013136),(1134,7895891089861858680847),(1135,1008908577555570715),(1136,986406529451647123),(1137,316947410253454002462005059606),(1138,157235464552465),(1139,1585337444088873040),(1140,262466865186225991416331452422),(1141,1035947773545725979),(1142,1089973925570625682),(1143,157234122432526),(1144,563013732344332344),(1145,463918595878543377),(1146,1508776250423607376),(1147,1035951066040360999),(1148,2170465435547780508135207559380998),(1149,564566854535789587791952896143),(1150,9298240005716868702286),(1151,28789915670),(1152,132505044328590),(1153,594245071879327059109264850984),(1154,2351232),(1155,3481959),(1156,70370489188366),(1157,6287794585089327899150326666977302),(1158,6125535308260114513239101252395022),(1159,1080943082922696719),(1160,15839617219),(1161,1135006073687965825),(1162,11745321099),(1163,1058448728514674830),(1164,1360143715536330794),(1165,113811198918795),(1166,16174096465),(1167,4722848400468722704410),(1168,138554706501746),(1169,123154967044112),(1171,8965991420966902775942),(1172,1013423728900579470),(1173,102815881298049),(1174,689133216292995161),(1175,71637156810886830148354200),(1176,113811198910599),(1177,8892375605099619737734),(1178,4722884447410435317786),(1179,9003105611336935686322),(1180,626470506330017341628304867497),(1181,1139543212648317130),(1182,10537107514),(1183,132506520920271),(1184,1139543762806776013),(1185,963850593868234838),(1186,19194306647),(1187,3514721),(1188,3481935),(1189,2028466291749516060052333485178886),(1190,3514703),(1191,3449143),(1192,231449747988502),(1193,3121439),(1194,12765664862997775466522),(1195,38689205310393581171818510),(1196,409872651033993230),(1197,986394983572824219),(1198,3416379),(1199,173174826385422),(1200,1134987379708313724),(1201,1008886590141939808),(1202,68917073748282960456048834),(1203,1044962122310148135),(1204,32438411829262),(1205,9335079445721964413122),(1206,1049465171377447046),(1207,599230686903766729117231874070),(1208,157233317101585),(1209,10402922518),(1210,107214867234971),(1211,14765744323),(1212,8634112156672665083962),(1213,157783676993558),(1214,16980418780),(1215,3449175),(1216,927833342124089482),(1217,48384350666778),(1218,3383639),(1219,1035947225669755014),(1220,13577366650333038387277),(1221,188022327492633),(1222,702640709861343247),(1223,123708883189784),(1224,113259361722383),(1225,8389558380),(1226,247607957310045204831870730246),(1227,70374046162970),(1228,9335079443522806939842),(1229,123707540848656),(1230,64685131804301781553561614),(1231,3416445),(1232,14315123807345938333762),(1233,7018560560291902968519433935601686),(1234,129205167055014),(1235,133051175550992),(1236,4722803382067185033238),(1237,265739868355903510),(1238,1139534415481421978),(1239,157236269916185),(1240,2744448),(1241,3416411),(1242,122407096840666035289022479),(1243,968388282987126926),(1244,1089970077414260850),(1245,9298172437973059895374),(1246,9335137992517120303182),(1247,132506990534801),(1248,1585337444088905815),(1249,7674777888649368436870),(1250,1035945575462789254),(1251,1585335794821455960),(1252,132506654998697),(1253,1585381976390246488),(1254,1080966175620341787),(1255,1585329197751697425),(1256,68727262290027),(1257,1612350795918393382),(1258,132506990731433),(1259,131951060066320),(1260,138553095888986),(1261,14698438810),(1262,138548129832976),(1263,12322906976431257542726),(1264,1085491220020134095),(1265,70374046162966),(1266,1008926173768187931),(1267,126458870636646),(1268,113812004266123),(1269,132506990723240),(1270,1035930179346415643),(1271,16107962497),(1272,927843788289327131),(1273,76169927396920721639481432),(1274,3481969),(1275,1080966175620202523),(1276,1135030266030686301),(1277,1085496717980688557),(1278,911196412949700897872745807919),(1279,13577366650333239771216),(1280,70374851321878),(1281,133055068405939),(1282,138550948405306),(1283,131951865372700),(1284,3449203),(1285,981886983817371675),(1286,170426852646934),(1287,1085495067438309519),(1288,131953878638650),(1289,9335137998015014060238),(1290,119856968712215),(1291,16175136877),(1292,118761685803158),(1293,1035947767102824487),(1294,1008889888005423154),(1295,157235464757273),(1296,13577312604388730871887),(1297,981897980947316763),(1298,981870484633501710),(1299,208915598827612),(1300,211692274780938254),(1301,113259563843727),(1302,113812742193233),(1303,8590147609),(1304,1135037413930401964),(1305,7651246166),(1306,576514084792033297),(1307,8590139406),(1308,1612345298024710191),(1309,1058466323049865370),(1310,1844886099645736075278),(1311,1026919682631098536),(1312,8633918497494601515146),(1313,990912328639144083),(1314,8892357587952331268290),(1315,2028404384168011861222355525255174),(1316,13208386729564038815782),(1317,15436791923),(1318,3416435),(1319,76171182131347190535807180),(1320,1693481561586597944),(1321,1026919682832433320),(1322,14020088509751603503133),(1323,138550948733084),(1324,129207784136843),(1325,1711498159119638644),(1326,1058466322848465038),(1327,1008924522420543584),(1328,6287829247410390915231887313158150),(1329,873794546387083410),(1330,68916815340722098231640220),(1331,129205167054990),(1332,1135039612953886892),(1333,1139544862318485724),(1334,1139539913509396685),(1335,1666395090623021115),(1336,1711436585461702748),(1337,76472970792326687528386754),(1338,130307229155533),(1339,1094495120404332698),(1340,9298140911124588765262),(1341,1080977167783157775),(1342,3449191),(1343,1040449725315760270),(1344,61149599567608198992587028488545640496),(1345,8412728729038447247554),(1346,626471111014333120970506125481),(1347,968388282987135177),(1348,8634062630277010899082),(1349,1139543762471190745),(1350,8412728726839155589314),(1351,132506990682319),(1352,1612398074985766950),(1353,1085491219147350155),(1354,1693417239149862968),(1355,9298140877039728304144),(1356,139104597278893),(1357,1058466322915647686),(1358,1139539913509036205),(1359,119861129461783),(1360,47834258939918),(1361,8855473096552094556231),(1363,93468018663463),(1364,8855274878243026100282),(1365,8276094666767776804783863443873858),(1366,70374045990929),(1367,1094477525197996179),(1368,132506923614381),(1369,1892438),(1370,126458937524240),(1371,12322906976431257542670),(1372,119859250954267),(1373,157787636588570),(1374,85772107980828),(1375,113813011087375),(1376,129205704024239),(1377,11142315362309506465839),(1378,129207046324394),(1379,1932087675817869326),(1380,12765628834750780792861),(1381,1932092624492707862),(1382,8892375604000980631746),(1383,8265123232005697019962),(1384,139104396075240),(1385,508963389251969080),(1386,13577312604388663763017),(1390,1612350795918622790),(1391,118209983070266),(1394,193520556695625),(1396,8892389113150192607367),(1400,1080987070233444441),(1405,1612416766616059942),(1409,132506990485703),(1410,3514711),(1411,1135026963334570077),(1415,222108463186019),(1416,1135040156668960784),(1417,1085496717980950733),(1419,16175169617),(1422,1008892634636607503),(1425,1058470170803527855),(1426,114363101438023),(1430,76171219011303095642980518),(1432,1139543212648267957),(1434,72846193360509896266252482),(1437,8412701696994047139994),(1439,963872585039945786),(1441,123159664853081),(1442,11745411211),(1443,123709554401361),(1444,1085491219280551951),(1445,128104850071694),(1446,8634098642579275219111),(1449,8634067138824709456076),(1451,71032804604059206437519502),(1454,1067481767030939814),(1455,9298244509318107201704),(1456,13208337187767973437487),(1457,11745214503),(1458,11744370703),(1460,1974501),(1463,1135033558256984169),(1464,1058466322848489614),(1465,9298240006267967209642),(1468,13355924648408021327914),(1470,125356876357800),(1471,8892393622247847878799),(1473,9298248983227028275317),(1474,1062978719843836079),(1475,124806650757288),(1476,1135040163111411824),(1479,15089733908563463725062),(1480,1058466323049701515),(1481,12618090910408098652182),(1482,8080547705428576125083),(1483,71032878391039350506381512),(1485,1396179110363332630),(1486,941365581415792774),(1487,1360181098864492558),(1489,1035941169227751463),(1490,119857236893723),(1492,1085466477988249768),(1493,11744403495),(1494,8929151952371149299727),(1495,14362542103),(1497,1008905284121591904),(1499,8633913992245572591751),(1502,1035911480333361175),(1503,837748699420811279),(1504,1035926881885814886),(1505,123707540848664),(1506,128657960812568),(1507,132506722099345),(1508,133603145498647),(1510,170430141235238),(1513,12987070839973862924305),(1514,1008919572671488015),(1516,96218609991815),(1517,208915598770268),(1519,122408351372412926619615298),(1521,123315045737123898500644930),(1522,1058470171944280203),(1524,1842027227001487394),(1528,1914089222441812010),(1531,1058466873409659027),(1533,1058466322915647623),(1534,1085487920612253835),(1535,8928926761944420720733),(1536,132506990682257),(1537,13208332681419566997542),(1538,16174129257),(1539,8671019173767150166217),(1544,15101247511),(1545,810742502202245148),(1547,138554640253160),(1549,129205704016046),(1555,68917073743777711762563266),(1556,13208386729564038815791),(1557,128653128974364),(1558,123155570753564),(1560,931003453578122858288237723704),(1561,86447494243329625943932975),(1562,927843781712404495),(1563,1288072928096919569),(1564,837755302261776400),(1565,8670956114573656211590),(1566,1139543212648358057),(1570,1134990677303369817),(1571,119857304256528),(1573,9298086840441269624910),(1574,76171181775491893016797263),(1575,113260234137615),(1576,71032730817082911062605962),(1577,126454374121488),(1578,139104597409885),(1579,1135026965348057115),(1581,8929151952371149709393),(1582,1058470170803527819),(1584,1135039612953878697),(1587,133053457694834),(1588,102264849514512),(1590,581900130890490747562029564038),(1593,15052930516600733884422),(1594,126454374121496),(1596,76171182131347190535807123),(1598,1139531116342124698),(1600,9335137998015013798062),(1601,1139543211708735682),(1602,72846193301955953345216706),(1604,109412029908202684592807978),(1632,13960339651),(1635,626470506071762927345888518338),(1637,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec13d80ff1175 0x20244b889a681ff 0x4ec519464f81fe 0x1dc403d85f50d96) (w 0x55407f8273036a 0x40413d88bb1012 0x1e5207fc0fd0c9e 0x1ba327c0ff146e)) (q (w 0xf9432749258432 0x21b445943e5916e 0x22ec4b9848316ae 0x17f445b884b1146) (w 0x2804441464f84f6 0x22443db85fd0c9e 0x1dc4430815b029e 0x1d403d80df0112))) (q (q (w 0x3fc3ca880907ca 0x220c4d7878487cb 0x2242327c5cf0c76 0x193c3ca486d82b6) (w 0x1e5403d8a368c9f 0x202407f864f0ee2 0x1e5406f89e28c9f 0x25ce404886101fe)) (q (w 0x3fc44884830809 0x9ec45d82790f6e 0x147c2908b96934f 0x99c1cc8a410c62) (w 0x319c4d389731526 0x3f4451827b04e6 0x1e5207ec64f07ca 0x3f408080ff145e)))) (q (q (q (w 0x3f413d892081fb 0x9fc31c8a2481fb 0x45c31e807b01be 0x56c0a9825f0ee2) (w 0x228442481590f2a 0x17f444888831046 0x22da07fc0fd1012 0x1fe411d43e58bf6)) (q (w 0x220c07e882301fe 0x1dc403d86b48c7b 0x3f441188090c7a 0x28da07fc0ff1106) (w 0x1bfa31ec0890bfa 0x1e542f3861711de 0x208c2fe80890c7a 0x1cea31ec80901fa))) (q (q (w 0x23bc31b843b121a 0x109401e898a8c9f 0x2654036805d060e 0x63c0fb82471466) (w 0x37c08387e90322 0x18d44bf86290c66 0x854110822911de 0x2124450864f0422)) (q (w 0x1edc08381390962 0x56c0a98771175a 0x18f444881590f2a 0x3f4411880906a2) (w 0x7de14389b880db 0x22b428f82478512 0x22dc0c882671242 0x17f446382051122))))) (q (q (q (q (w 0x1ec45985cf037e 0x1fc42838536860f 0x2ba4333803f11aa 0x14ea01fc3210732) (w 0x231c101863904be 0x10ec45088490432 0x37c03d81450c6e 0x2d0c4e58a9a8a77)) (q (w 0x17f429b84db0a0e 0x4b462845079122 0x22dc01f85070c73 0x10ec36283070a76) (w 0x51431b88cb0c76 0x202445180df00f6 0x1b443080fd1046 0xfe04e80f501fe))) (q (q (w 0x3ba07ac5fd10d9 0x3be2f78523086a 0x3d4482870b0f09 0x3f4411803f0ee2) (w 0x4ea07ac23b007f 0x18e445981bf00f6 0x202445188ad0a6e 0x1b443080fd1046)) (q (w 0x1b607a877101fe 0x25c446586c50f4d 0x52c44887b7020e 0x3f4411880902b2) (w 0x3d43b8803f0f2a 0x91a07ec06d09e2 0x1a6445b83731392 0x28cc4a38421098a)))) (q (q (q (w 0x22ec0ac88910bce 0x1e5403684f101fa 0x1b607a8771007e 0x1e5403685fd0bd5) (w 0x2d422a403f807e 0x179c34b81110cae 0x11ac47a835c80db 0x3d623484630602)) (q (w 0xc0436288db08bd 0x4040a186a11196 0xa9410540f581ea 0x24843db8107007e) (w 0x1edc49088971046 0x1c40e340fd9046 0x9a422981e7009e 0x18b44ae89b3025e))) (q (q (w 0x1c61be821a809f 0x26e45be828901f9 0x29aa07fc03f1146 0x17ec396412f8956) (w 0x208c080820b036a 0x3f20e3c8b7007e 0x8ee09881e7850e 0x71c123cb4b15a1)) (q (w 0x14dc54e823b1372 0x71e09880fd007e 0x1d542d78b7f1739 0x14dc0e38a590ab6) (w 0x54c07e41c78262 0x8ee03a814281fb 0x56430b870b0f29 0x54c3db82690cee)))))) (q (q (q (q (q (w 0xa9639685fd1122 0xc1e0bd81af0745 0x26e428f81c708c5 0x26645988ad10512) (w 0xa3415c812f07ea 0x268a0e3c84b1146 0x29821dec3bd01ce 0x14403c820d030e)) (q (w 0xfc424852300ea 0x1e5222ac4a1129e 0xa92283c42f0296 0x10c44d087c500a6) (w 0x11f42408581020e 0x9ec0a588230f6e 0x185c45088490fd2 0x10ac0a483e70bce))) (q (q (w 0x17f434c842f0f2a 0x86c28387b680a7 0x17f434c80531176 0x14244e988ac80a7) (w 0x18fc1b781870576 0xe2c43087710126 0x5261b9803f06fa 0xdcc2c2856903ed)) (q (w 0x2ffc20241f780a6 0x22ec25c8155029e 0xdf445b8c5b03ee 0x1e520fbc05310c2) (w 0x1d40aa82a58e4a 0x22dc2c381f71696 0xfc4308c5b06fa 0xdcc2fe85e70c2e)))) (q (q (q (w 0x52445b41f780a6 0x8341b785050b0e 0x128453e803f0126 0x7dc02983730bfa) (w 0x42447d88828293 0x404451814b0f6e 0x25c04a86870476 0xa9401f8587069e)) (q (w 0xd3c03a86cb10e6 0x1dc41c588b70b0e 0x14c1b981f70292 0x17f401f85e70c2e) (w 0xb6404b837080a7 0xd3c2c341498642 0xbc3558a0e83ef 0xa964d28a671646))) (q (q (w 0x2242202c4f11465 0x3fa240c05301fa 0x228c5be815303ce 0x3fe0298891007e) (w 0x22da0f3c03f0336 0x102c2fd82bb0236 0x5643ca84250a46 0x25fc07680531122)) (q (w 0x83403a86cb0c6a 0x3fc202803f03ce 0x195c083845481ff 0x119448a81268237) (w 0xd74441830109ae 0x252401f807d0e8a 0x1edc41185810c6e 0x21841cc83e483cf))))) (q (q (q (q (w 0x46c490827b03ce 0x1edc3ca877101be 0x54c0ac815b098e 0xdcc45980531122) (w 0x149413d830683cf 0x1dc406f811b1242 0x5640ad87b70f2a 0x14c44880ff02a6)) (q (w 0x79e0f3803f0b0e 0x208a202c9210235 0x17ec32b810704f6 0x1dc43db80df080a) (w 0x5640ad81530f2a 0x14c44881e7116e 0x1edc06f811a83cf 0x22440ad81530ee2))) (q (q (w 0x22440ac879500a6 0x9c4a5411b80a6 0xaec168807510e6 0xc4c1848369118a) (w 0x2b2422988610602 0x18cc31a84511366 0x1dc406f89af0212 0x224445087e902b6)) (q (w 0xb8407f88ad00a6 0x21cc22287ea804f 0x25fc20d843705e2 0x26bc23586350996) (w 0x22cc07f8447004e 0x1e5406f81530f6e 0x14c44882ad02b2 0x132c21b85c4804f)))) (q (q (q (w 0x3fc01388830916 0x9e02988911242 0x79c01383a507c9 0x9e02988910236) (w 0x224401f80f701f9 0x3f607f853700a6 0x208a08dc21f01b9 0x9ec3ca87b70e16)) (q (w 0x224407e815902a6 0x18ec2b8802700a6 0x1c0a07ec5fb0b9e 0x1dc413080df08aa) (w 0x5640ad84810f2a 0x173c31d80531122 0x25040e387f683cf 0x22441c285af15a2))) (q (q (w 0xfc07f853700a6 0xfc49081e6807f 0x9e01380fd116e 0x192411383b90b2d) (w 0xea437c86fb0c02 0x7ac0d485750ab2 0x1c6c1738055003e 0x173c32d8a49040a)) (q (w 0x176452685ef120e 0xfe2678485066a 0x1e0c3c687810825 0x241c3938adc80a7) (w 0x1e0c33185fb0bde 0x156219878d0f02 0x264a07ec7330bc5 0x16143cb85470b56))))))) (q (q (q (q (q (q (w 0x1e5a07fc78d071e 0x16ac1a183451516 0x3fc3c986f100aa 0x1e3c2e08027099e) (w 0x198c54684370836 0x10cc3c687810f06 0x198c02985c30f22 0x10cc3c687810f06)) (q (w 0x1e5c2d586f080a7 0x1e043c68027087e 0x10cc21b841b0b82 0x15742c240558f1e) (w 0x2a3402a8793148a 0x170c219878d0f02 0x3fe2d589d080ab 0x16ac0e3c27b0f2d))) (q (q (w 0x9c3c9841b0de2 0x79e2e1878f0b82 0x89e2a581bb0a61 0x2b7415f86890c1e) (w 0x8fc31085ad086a 0x159437885ef14fa 0x133c0f3877d0942 0x17ec28785c1004e)) (q (w 0x1e2c3bf87770f26 0x1e04546832f0836 0x14c02a87910f1a 0x532029c5c30f1e) (w 0x1e042198053148a 0x296c2c440558f1a 0x1c8439985d50a1a 0x14c522841b044a)))) (q (q (q (w 0x17d43c687810866 0x9a029c0550f2e 0x79e2d5814d8b82 0x14e02a879700a6) (w 0x8440e0834d0c11 0x1ddc03f87230276 0x56c3a7878b0efe 0x1e0c33289e080ab)) (q (w 0x79c029877b00aa 0x89439985cf0c76 0x1e3c3c887970bea 0x50a02ac25904ba) (w 0x18240b983f70206 0x151c2a78075151e 0x305c2f187751696 0x15413a827914a6))) (q (q (w 0x1ddc12e825904ee 0x79c3c6878b0efe 0x89439985cf0c76 0x1563c887970bea) (w 0x175c2868a170bc5 0x894390873300aa 0x1563cb81e70bea 0x16ac112854701f9)) (q (w 0x170426d8027170a 0x2b1207ec7970bea 0x4ec1ae81b50602 0xdcc1d5874f00fe) (w 0x1e3406084cb0f06 0x3062f7894900a6 0x161420e83990681 0x30423585e10a8e))))) (q (q (q (q (w 0x1e3426d82250e66 0x1dec3cb85f50f02 0x1543cb81e701fa 0x30dc3a740558f1e) (w 0x54c0ad87830eea 0x18ec399866513c2 0x17d402985cf044a 0x79c02a877d0f2e)) (q (w 0x277a02ac5c30f2e 0x1a5c56440c19362 0x2c0c2a3852f0dea 0x133c24f877508d6) (w 0x1e4418680270f1e 0x1704522896b0a3a 0x2cd424587870f06 0x1543c0878d00a6))) (q (q (w 0x56c5158aa681fb 0x171c0da890709f2 0x17c437987370d7a 0x133c1d983db089e) (w 0x1d3a081c30d004e 0x1b0431d815b11ca 0x40c20c80db1592 0x1e0c28e879101fa)) (q (w 0x25ac2358a450f1e 0x1dd42e0848b0f0e 0x1e340298b35093e 0x13ca07ec0550f02) (w 0x122c07e82d1051a 0x1545228b3512d6 0x3f602987810f1a 0x45c3ba82830ef9)))) (q (q (q (w 0x2ec3c883d90212 0xacc2e085370f0e 0x132c1d5874f00fa 0x3f424c89e10f06) (w 0x16d2081c05300aa 0x1e3403e8103078e 0x1e0c1b982af0f02 0x132c1d5874f13c2)) (q (w 0x14c02a80fd0932 0x2d1c18240558b86 0x1c0439981c713fe 0x17ec0298791044a) (w 0x1e3c28785c1004e 0x3f602a87930b86 0x9ec07b85770ef5 0x170c26d878f01fa))) (q (q (w 0x1d3c02a87930bf6 0x17dc25e40fd82b6 0x418781e28207 0x1d3c10c810711de) (w 0x15f40a9815b0eea 0x8942e787010c76 0x1e3c28785c1004e 0x3f43be83730b86)) (q (w 0x71e02a87930bf6 0x23bc4b58075136d 0x173c081863b0f2e 0x132c2fd878d0456) (w 0x1df40a98775020e 0x1e0402981c701fa 0x14e0a680550f26 0x41c0298aad0f05)))))) (q (q (q (q (q (w 0x54c0ad87750e9e 0x1e4c07e877d0bf6 0x2eac132405380aa 0x8ac33686191006) (w 0x71e2df80268207 0x79e236846f1341 0x8ac11082290379 0x17bc1f7865b086a)) (q (w 0x17ec3c941bd8b9e 0x15ac156892e8443 0x6762fe819c8453 0x1d8a156c5fd0f11) (w 0x94a15fc881124a 0x17f447342f18596 0xc3e27f853e8613 0x1d2a053c0a70d89))) (q (q (w 0x2364528432f8916 0xaec31a81870a16 0xcd64c186d504fe 0x195c2918107177d) (w 0x4e21a0c523131a 0x253c083825f1216 0x1ecc38580df0c6a 0x2234420889902a6)) (q (w 0x223440f8bc50bfa 0x17d445a41398bfa 0x4e609c827b0687 0x213a1a5c1f50695) (w 0x5fc489434d8bea 0x17d443143858306 0x8b411188f8871f 0x94c1288189031e)))) (q (q (q (w 0x284413d80c28753 0x20721dcc139037e 0xea40c880270b7e 0x51431a894f04a6) (w 0x1df43ac807b04be 0x20341a5815902b6 0xea609c81bf1032 0x31841ecc5f5115d)) (q (w 0x9ec1edc2771256 0xea41dc82530322 0x1ec0a28635129e 0x17d43cb43b984be) (w 0xfde38e815907cb 0xfda07ec15901f9 0xee61d483b904f6 0xea4202c27b0e39))) (q (q (w 0x104c0ad89dc8827 0xea61d483b904f6 0x13406f80fd0809 0xd2a07ec3a901da) (w 0xea406f80fd1786 0x264207ec139037e 0x14a09cc07506de 0x1ec2dc434b81be)) (q (w 0xea60ad89dd07ee 0x26aa1dcca251421 0x1341c980ed0322 0x17042df8a11139a) (w 0x87c13d828b046e 0x382202c0c30482 0x97c1fb441382b2 0x1d4220ec21f0752))))) (q (q (q (q (w 0x252455b443382b6 0x18dc40f88151022 0x10f454680e1144a 0x29144b585b707fa) (w 0xe641cf837301fa 0x234a1cfc3ab074a 0x5640268baf0fce 0x87c1cf89c90b82)) (q (w 0x1cf44d680bf002a 0x3f414580c516d2 0x9ec11b82350192 0x90420e8289080a) (w 0x56c16587d4873f 0x1ec2e08159009a 0x3244d68ab9073e 0xa2c11a8237018a))) (q (q (w 0x90410f841d04f6 0x17044c38138818b 0x1cc28a80ab07fa 0x14840d885bd0bd2) (w 0x5fc4e485870b0a 0x5400680c9017e 0x8d411b831d000e 0x90413d828b0512)) (q (w 0x248a039c075018a 0x22403d82ff073a 0x1ce062871d00e6 0x170405fc6cb0099) (w 0x99433b8617046b 0x8dc45f821f01fa 0x1cc062824104f6 0x3144f780c50e3a)))) (q (q (q (w 0x3162fa87b880e7 0x27740c8807b1451 0xe7e07e82cb87ee 0x1ec08380df0e2d) (w 0xfde0a983f70f72 0x28121fec07b12d1 0xf6c4ee85f507ee 0x56c38e80fd073e)) (q (w 0xe641b6439f8e3a 0xa74333882886db 0xbcc49943db8536 0x122c222832f05aa) (w 0xe7c24e896b0932 0x18ac2148ba285ab 0x1e0c0ad899101be 0x3f416a83db02b2))) (q (q (w 0x13ac1cf89bd07b6 0x267216ac39f137a 0xaec2e1804d084a 0x151c29884cd0a16) (w 0x61c5d185830e22 0x37c0a2862b0c66 0xdcc4c881590f06 0x99c42e85870756)) (q (w 0xc2c02e432f81fa 0x3e401e8995013e 0x1094550881113e2 0x215c413804d04f6) (w 0x97c2dc87a50f8e 0x51431a86290c66 0x63c5d185c301be 0x1bc3158211042a)))))))) (q (q (q (q (q (q (q (w 0x1e0c3af899101be 0x21740ac815302b6 0x331a01ec39f01fa 0x270a02ec9e112fa) (w 0x171428f80090a02 0xfc449b8a99050e 0xbec02e844307f2 0x5641cc815b13c2)) (q (w 0xb544be832f007a 0xe7c03981f507b6 0x176143831c807b 0x27242c2806f8ad2) (w 0x13ec59286ee813f 0x161c2c2850d0a8e 0x644102865514fa 0xcdc07e809f13ce))) (q (q (w 0x27e01e82ff073e 0x14c20c7c19f0639 0x9c2678c29180a 0x1c4453e8617046a) (w 0x81432986550cb2 0xcdc07e89e70322 0x67e01e892300f6 0x1ea20c7c9d5031d)) (q (w 0x45c083814b08ca 0xd8c16d80470202 0x61c28581b301f6 0x3b445f822b147a) (w 0x1bc2e1804d04f6 0x1374144818f0afe 0x67c1ca80fd004e 0xe7c491807b013e)))) (q (q (q (w 0x67c2df803d05fe 0x1be143839e808f 0x17a04fcabb0281 0xab406f862b00ea) (w 0x279c0c88155029e 0x1bc18e866f0362 0x2f1c4df839d0ad2 0xbfc1cf80fd008e)) (q (w 0x17f441a4047807a 0x176144805c80df 0xe7a07dc50d178d 0x13620c7c03d00ba) (w 0x161430883fb07e6 0x1bc2e085bf0b7a 0x1b7445f419f82fe 0x14344f3827b0322))) (q (q (w 0xcdc2de858313aa 0x11c0c7819f004e 0x1cc1cf803d05fe 0x2243dd403d81fa) (w 0x1a6a023c1910456 0x14341b9804d0112 0x9c2c185850b82 0x27544f38191008e)) (q (w 0xf419b827b117e 0x24742594047873e 0x25342e0804d16c2 0x81432a865914fa) (w 0x64401e80fd0112 0x1cc2df89e680e7 0x1eec4b3835e80e7 0x147c4e483730112))))) (q (q (q (q (w 0x10d429884cf13ce 0x8ac13286751292 0x9c26e827b117e 0x3f4023854700e6) (w 0x1741cf8337007a 0x55c3bc4047873e 0xff438b876901be 0x304c3118089020e)) (q (w 0x9ec1458289050e 0x11c01e839f01fa 0x185c50f805480e7 0x8143158659175e) (w 0x14c070415782b2 0x8ac0e340e1943e 0x1c5c13289ed031f 0x15406f8adf033f))) (q (q (w 0x97c01c80f880ab 0x147c3be8b3f0366 0x1345d788d3033e 0x18d44ae862900aa) (w 0x61c0c880e10c66 0x5640ad808902ae 0xf407e827b0516 0xe6039839f008e)) (q (w 0x275a01ec48b12ed 0x27bc07e815b07fa 0x281c13d8a110072 0x11e01c89ef02a6) (w 0x1561448287119d 0xe601c80470185 0x37c0a289510c69 0x56c4ee804780f6)))) (q (q (q (w 0x211a039c28707ca 0x14a41a685fb10ca 0xd74180830e81c3 0x26ec50f86371292) (w 0x15c42c2858306e6 0x3e61f285f50072 0x9d4502822b0751 0x16fc01383e504be)) (q (w 0xa1c039819107b2 0x2e1c13d81d880e7 0x154144803903ea 0x3e455840fd80e6) (w 0x16141cc838f00fe 0x244c2af8c0113ba 0x3f4061803900e6 0x2524122854280e7))) (q (q (w 0x23943158637036a 0xf644ee83730322 0x30042c2838f1322 0x30c01c8a8f13aa) (w 0x3e61f280df00e6 0xf941ec81910961 0x55e1d98aa081fb 0x2e4c4ec8a8308be)) (q (w 0x51431a897f02fe 0x170c02683e501be 0xdcc013835d0602 0xabc07e89c90b7e) (w 0x5fc07c855d0a06 0x1cc061803901c2 0x37c0a286371292 0x2a6c09440f987ca)))))) (q (q (q (q (q (w 0x87c15d82731386 0x295c0da825509f6 0xf640a982cb0322 0xe6413389c90a1a) (w 0x18d41c7894f14fa 0x37c03d814501f2 0x56c4ee83e503ea 0x3e601c80c300e6)) (q (w 0x1ec20989cd1575 0x28442e185bf004e 0x30f44eb828b04f6 0x56c01c807301f2) (w 0x56c02389d681fb 0x11e07e83930322 0x1f8c542827b0c3d 0x4a402382208253))) (q (q (w 0x38403980f901fa 0xe12023c03903ea 0x56402340738302 0x1c7461e805c808f) (w 0x3e602389ef0072 0xe40fa827b1901 0x3f6023871d13de 0x11c094c5fd0f55)) (q (w 0x9a43588452833f 0x11ac255838d021a 0x9ec45f84e900de 0x1b8c34b86e50c32) (w 0x156c2c1850d09f2 0x13340c889ef0072 0x67c07c89e701fa 0x67e023871d0516)))) (q (q (q (w 0x1cac03f8b9f0a85 0x7fc308892305fe 0x196c0cf8a6b0b6e 0xa3428684f90dca) (w 0x156c03785af0b06 0x6444f780390e3a 0x13a4266804713ce 0xe607c80fd0a6e)) (q (w 0x27ba023c34b175d 0x22fa037c49d027a 0x1d413d828b144a 0x126449c83b880ff) (w 0x1d413d828b00fe 0x2b4143828914a6 0x42f6891100de 0x122c4f7407f8072))) (q (q (w 0x2b403f80f98956 0xee203fc5ed1222 0x9ec14587fd0b5e 0x1bb44f740ad80ea) (w 0x17b4056848b0642 0x3f61dd866a815b 0x6d403780ad00fd 0x3e40bf831c80df)) (q (w 0x1fe14382890916 0xa2418e824713dd 0x2b601c8001050e 0xc4403e804f0c65) (w 0x275c17c8221021a 0x16bc1dc8a071422 0x1fc0568159098e 0x9ec14581b500de))))) (q (q (q (q (w 0x17b4488846b0a52 0xd9c161404f8072 0x1fc2c1832913de 0x13a45c381af035a) (w 0x82410585430a82 0x17b448882870512 0x2892037c0390002 0x1fc05688bf00ea)) (q (w 0x17b4488827b0516 0x1bc027815b036a 0x14fc2cc8026809f 0xe343fe810d0fea) (w 0x27bc2ad827b117e 0x1674249406f8b52 0x1bc3e583ad0e56 0x156c53580e112fa))) (q (q (w 0xeb2037c0a913de 0x16bc1da853716fe 0x4a203fc28d0ab6 0x1fc2e0804d00de) (w 0x16bc1468c3d0152 0x294c14580ad13de 0x4144804f12fa 0x1102037c2870072)) (q (w 0x2d2c29b80bb1456 0x2a3c5428c010b76 0x29ac2ad8ad1187a 0x294c13d828b0fc6) (w 0xa1c144804f12fa 0xe4000806f01c2 0x61c12f827e809f 0x257413481b50412)))) (q (q (q (w 0x1fe38581070c66 0x28441458a0701be 0x564027822104f6 0x13e01c800100de) (w 0xe4c4eb88f3051d 0x4515820a80df 0x315407840ad8072 0x166c13382f90452)) (q (w 0x77c5d780ad060e 0x341eb83d5079e 0xecc027827b0512 0xe4000815902b6) (w 0x246c5db8168815b 0xe400081db0412 0x2ee027827b0512 0x25fc070c5d30d75))) (q (q (w 0x13436a827f0c6a 0x2b34263802b174a 0x82438481870b0e 0x2ebc14f804f0516) (w 0x56c026806f02b2 0xe400085bf0766 0x9a447f867681e3 0x2b34263802b174a)) (q (w 0x3c418381b50b0e 0x1345d780bb00de 0x16fc027827b0516 0x5640ad83b3053e) (w 0x2b40bf80390002 0x2ea402a402b8b82 0xa1c14480390002 0x1fa015c02b00ab))))))) (q (q (q (q (q (q (w 0xa2c5038221008e 0x1be01c800102b2 0x61c5d2821f1355 0x17a45ae85670b4e) (w 0x161c2c18baf098e 0x1bc18385c104ce 0xa2c2df86d30056 0x1540ac804f04f6)) (q (w 0x1062015c0390002 0x26ac16e85c501b6 0x61c5db819b174a 0x13242638b5d0ace) (w 0x99c2c38583074a 0xa2401c8001060e 0x154027827b0516 0x1be01580270456))) (q (q (w 0x281c0238107013d 0x564145806f00ff 0x1d5a037c02b004e 0x14c1e38ba504be) (w 0x2d740c3819b0b8a 0x1fc1838583159a 0x9c115806f053e 0x1540bf81590056)) (q (w 0x9ec14580390002 0x8fc523402b809e 0x8c0e181bb016a 0x14b42cb859309c6) (w 0x292427e853109a6 0x19cc48384351412 0x9243ab89ab0cea 0x8ac0c385470346)))) (q (q (q (w 0x66c4f38337099e 0x27bc183858316ba 0xe4000804f04f6 0x2922011c02b00ba) (w 0x164a02ac9070ba2 0x133c02a87150b92 0xecc233838c80ab 0x14bc2cb8301089a)) (q (w 0x15408186f70e32 0x8ac26780230202 0x61c2de8547066e 0x160c5ae819b13ce) (w 0x13c13d89ef060e 0xac02e80390002 0xac08381288047 0xecc07040558516))) (q (q (w 0x18d410f897f0b4e 0x3b436a89ab04fe 0x9c2e0804d00aa 0x2d740c38b4d0046) (w 0x17418385830bd2 0xa2401c800113de 0x13c015827b050e 0x11c4bd81448047)) (q (w 0x20445ae807d030e 0x1df4133858304be 0x56c0ac83070eb2 0x8c3118a11117e) (w 0xa24143827b009e 0x295a011c0390002 0xae011871d02a6 0xbc117811b04a9))))) (q (q (q (q (w 0x99c53381d3030e 0x5ec1a68c17165a 0x5640238635129e 0x56c01c80010186) (w 0x13e011871d0056 0x18d44a78a0d07c9 0x8c38e8159008e 0x2764541846480ab)) (q (w 0x1c7429a8b790602 0x1760118073069a 0x16144ec856d08c9 0xd841b98301061a) (w 0x15402e84f50af6 0x2524319871102f6 0x27740ac80470c6e 0xf64290871d02b6))) (q (q (w 0x9c40da8b4b00ea 0x147c38481d30686 0xe4000804f0186 0x29d202ac0230056) (w 0x135c16f8037806e 0x5ac36387310ada 0xe3c4988399151e 0x1c245a281d300aa)) (q (w 0x13c290851f035e 0x30c1a6871d0056 0x5ec01c80010046 0x1d402381448057) (w 0x5641cc8267069e 0x401180c30e3a 0x2392027c02b0072 0x5640ad89dd008e)))) (q (q (q (w 0x13c1c7802b0e3a 0xe640fb402b8046 0x1c7403a807d071e 0xe400080230186) (w 0x8c0f88912809f 0x11740d040558056 0x17601580390002 0x54c38b81070189)) (q (w 0x11c0ad89dd009e 0x952037c0230e3a 0x6841048187031e 0x9d4502806f036a) (w 0x253c01580390002 0x277402781450c6a 0x8c38e804702b6 0xac5be404f80aa))) (q (q (w 0x8c01c800100e6 0xac0378a048057 0x160c02e8023036a 0x56401180c3009e) (w 0x2414011c0230e3a 0xe603a820a8057 0x173a027c02b0da9 0x17633680558046)) (q (w 0x8c556406f84aa 0x1fe557802680e7 0x3b404fc0230a45 0x2d60118996815b) (w 0x8c1dd85ab0d59 0x11dc2a987048177 0x4441de40c38046 0x3860448828818b)))))) (q (q (q (q (q (w 0x9a078c3d1004d 0x169c01340f98462 0x46e49380268207 0x9a094c58b09b9) (w 0x1684013413d8b3e 0x63e2c5823882d3 0x176a0cfc0230741 0x8c2ea41a38046)) (q (w 0x6be01185d6835b 0x9a0d9c3cb004d 0x168c01341c387ae 0x7c6011857883b3) (w 0x13020ffc0230bc5 0x162c11b42118046 0x8861198026842b 0x9a114c02312ad))) (q (q (w 0x162c29b423194ee 0x8d6011858c8467 0x1c7a11bc0230b21 0x8c11242398046) (w 0x91601184a0844b 0x179a123c0230bb1 0x8c2f742698046 0xa3e011873684ff)) (q (w 0x186a156c0230be5 0x8c32b42af8046 0xb2e2a880268587 0x12b216ac58b11d9) (w 0x8c34f42db8b16 0xbe62c58b1085bb 0x2e0a17dc58b1711 0x2f2401342ff8b16)))) (q (q (q (w 0xc3e01184bc8617 0xf0a188c0230e25 0x8c38d431d8046 0xcbe01189a88653) (w 0x179219bc0230e45 0x8c4f143438046 0xd3601187288697 0x238a1a7c0230e59)) (q (w 0x8c39a43638046 0xe160118c3086cf 0xfb21c6c0230e71 0x162c3a3438f8046) (w 0xe562c583fe8727 0x12a21cfc5a5004d 0x8c2b243a18b16 0xea601187da874b))) (q (q (w 0x20021d5c0230a55 0x162c24943ad8046 0x4ee011813a876b 0x35a1dcc023097d) (w 0x8c1d740d78046 0xef60118934875f 0xd920f1c02303c5 0x8c15e43658046)) (q (w 0xf0e0118806857b 0xc0a1e5c0230909 0x8c06a43038046 0xf3e01189c081ab) (w 0x24221e8c02310d1 0x8c18f43d58046 0x8c2c58866863f 0xf6601189f287af))))) (q (q (q (q (w 0x9a1edc0230ffd 0x8c25b43e58b66 0xfc6011891e87db 0x28721f9c0230b29) (w 0x8c35a43f78046 0xfee0118aaa87f3 0xcc21fec0231501 0x8c51a43318046)) (q (w 0x1016326802687ff 0xdfa209c58b1405 0xedc013437f8046 0xede0118554804f) (w 0x1076011858b12dd 0x3d2077c02301dd 0x8c03640f58046 0xfe011803e80db))) (q (q (w 0x1732060c0230181 0x8c4d844298046 0xfbe01183ee886f 0xcd20dec0230379) (w 0x8c1a043358046 0xd0611286c48047 0x1cca21ecc451125 0x8ac11a443f844a)) (q (w 0x9fc2678bf08883 0x113e42d885d0887 0x2072228c42110ed 0x11a22ac81f05ba) (w 0x143c524445f82b2 0x11b603a8a2c88cf 0x11be40f8c291039 0x208440b85ff1021)))) (q (q (q (w 0xfc611583f088ef 0x7fa1dec10d0779 0x25fc12244818a8e 0x126a090c121090b) (w 0x177c24d449388e2 0x28c41a2836a8933 0xe745e389bf0a0a 0x9fa1a2c093041a)) (q (w 0x108418a436b920e 0x127603d8336862b 0x68224fc14d0099 0x8520d0c17b0396) (w 0x16ac15642158482 0xab650482448483 0x29c218bc31704d1 0x9ec40d443f887e))) (q (q (w 0x25f21dec3bd0943 0x109409b44a98916 0x12ac1f981368957 0x60c0c0817f05fe) (w 0x12b60a5878c826f 0x170c5e082431529 0x91446c813710d6 0x6040bf818305fe)) (q (w 0x12ac121873e826f 0x71c0a68bc1009a 0x60c0c0817f026e 0x4dc5b4889e826f) (w 0x12bc08684a0826f 0xac43d182471366 0x12a443d897d08d6 0x1112121c89b026e))))))))) (q (q (q (q (q (q (q (q (w 0x133c56e82bb098e 0x5fc0c185c31782 0x29f44be82b50302 0x216449f889f048a) (w 0x4dc254889b0486 0x90c1de87cc8487 0x1e8c0c0817f0306 0x21ec4be846b0562)) (q (w 0x1282121c1370952 0x150418081b501e6 0x13a40c1824303de 0x13b415887a302fe) (w 0x12a443d897d08d6 0x87c08140f3826e 0x8408683b3061e 0x91c4d9827b1036))) (q (q (w 0x12a4235887b01e6 0x13a409b897d0f46 0x672010c4ef0562 0x5fc0c1814d0b62) (w 0x3ce01088890302 0x1ebc086c1070719 0x25f423580f30516 0x110a079c27b1036)) (q (w 0x12ec51341378a92 0xbfc12386f1133e 0x6040bf80f30fde 0xdcc275889f0306) (w 0x10a20f7c0211112 0x27d45f4853303ca 0x2b4c1db8711133e 0x226c2a4824704fe)))) (q (q (q (w 0x19fc180887b172e 0x5343e685b105be 0x137c1588bc103de 0x3cc3f788370fae) (w 0x21640c1818102fe 0xdcc275889f06fa 0x1eba0f7c0211112 0x16c40c283f3095a)) (q (w 0x7bc0e385c305fe 0x3cc3f780211112 0x6160c1818102fe 0x1c343d7842f0959) (w 0x1fbc01088890436 0x5fc0c0818501e6 0x86424e40218306 0x25d4246897681e7))) (q (q (w 0x606242840882ff 0xb0a015c02b0f35 0x2a5c108418393ee 0x6f43b941858eca) (w 0x1d6c3b387530eda 0x198c1b741ef8eb2 0x90e010829f078e 0x205c44782191585)) (q (w 0x196c44687651116 0xae210cc0550936 0x8431842b18042 0xae601088fa856b) (w 0x4a16fc0210cc5 0x8400440138042 0xbbe01082ee8013 0x29ca17fc0210e79))))) (q (q (q (q (w 0x84374430f8042 0x10a60108964877b 0x294a222c0210c21 0x845be449d8042) (w 0x12a60108a648943 0x2cea255c021147d 0x8420844ad8042 0x12be0108c848823)) (q (w 0xca0c9c0210325 0x8454140338042 0x3e010800e8963 0x1f2a1c8c0210721) (w 0x8409644b38042 0x12de0108502825b 0x309a25ec02116ad 0x8431c44bf8042))) (q (q (w 0x4be010812e8983 0x2832010c021004d 0x5dc221402781c6 0xf5c12581ae82ef) (w 0x514026814d0b56 0x185c46c80750d96 0x9a4122850d1696 0xf5e4498c1716be)) (q (w 0x131e36a838d093d 0x1eac13481070c2e 0x132613d828b102e 0x305c1eb81ed0e11) (w 0x6d41a741ed8992 0xa143d5810708ba 0x31842508bb3102e 0xa160c581ed182e)))) (q (q (q (w 0x2ecc4ea819b16b9 0x62c142828704f6 0x297c026418b83da 0x70c08141ed8d96) (w 0x6d4136845b026e 0x7b403a820b17b2 0x9a42d489f90c2e 0x9e444989d1087e)) (q (w 0x223c41a827b0942 0x222c369888d0316 0x223c07f888c8207 0x40c0e3818b1126) (w 0x1d9403e83808207 0x9ec08141ed90aa 0xa160c380268207 0x1eac0a58789041a))) (q (q (w 0x27c4a7810700ea 0x13407682450586 0x89a1a7c103102e 0x95c0cb8609099e) (w 0x8ac5cd825504b6 0x1e43028645029a 0x53c3c4876507d6 0x44c08787ab0296)) (q (w 0x1f4c161809f0b02 0x185c40b88871066 0x1c44122894f04d2 0x89e446888f048e) (w 0x41c0a6838d102d 0x37c3c4814b0f56 0x40c0fa8817044e 0xf12081c34f0316)))))) (q (q (q (q (q (w 0xc5c1ef80b90fbe 0x14404382c506ca 0x20ba0c5c09f0586 0x20aa113c07512b2) (w 0x3b418b42578b86 0xa5c14c8a6e84b7 0xa5c149825a869f 0xab41a7425784ae)) (q (w 0x2034338882e855b 0x1d40808917097a 0xa4414988510282 0x2f340c380ed052e) (w 0x1bf4359863b0cda 0x13da1a7c82b01da 0x25244838359123a 0xa4c07686fd0d5e))) (q (q (w 0x20f44158299052a 0x10dc1ac438184ae 0xd3c1c0882687af 0xe06156834f829a) (w 0x20340e987090b0d 0x20321c0c2570702 0xf5c41342ad855a 0x8cc14a8293054a)) (q (w 0xe0415682a586e6 0x13f2156c257069e 0x1fcc1a7c19106d6 0xa6414982ad06d7) (w 0xd3a156c257107a 0x95c41e82990526 0xa940a6882a869f 0x1c2403a858710a2)))) (q (q (q (w 0x95c14b829314ce 0xa961a787f303a6 0x229c2928c07105d 0x52c0da87a114ae) (w 0x16bc2c38709109a 0xa944068257052a 0x19f4426434f904e 0x12744f582870a8e)) (q (w 0x12cc1138b4a850f 0x1e841438a5715a2 0xa4414a8ab10296 0xa944068257052e) (w 0xd3c1cc883306e6 0x97c3bf4227904e 0xd82113c2ad044e 0x29f44a484fd16ca))) (q (q (w 0xa54149824504fe 0x95c41e82270532 0x20f414c829306d6 0x3014297422784ae) (w 0x9fc53e843509ee 0xa6414a8293048a 0x95c41e82271082 0x91453e8adc844f)) (q (w 0x89c42282990526 0x2d4a113c257107a 0x55404d42578946 0x20c08a81428137) (w 0xc8405e8bfa850f 0x135c09340bd949e 0xf1c187412788ca 0x5543c142918562))))) (q (q (q (q (w 0xe7437042938ebe 0x7360bd81cc852b 0x13214bc5f90811 0x8e615d82d70472) (w 0x89c05a80570f89 0x5144da81408533 0x188412842a5844e 0x7a40e2864101d2)) (q (w 0x163c22683cb0a5e 0x253c1238711099e 0x44408a824514fa 0xb940d64251844e) (w 0x68a0d6c51309ee 0x300c3ee41a38a1e 0x79a156c16102ce 0x185c1bc82870f8a))) (q (q (w 0x89c134870d033a 0x79c17280c085af 0xaba187c2270976 0x89c3a6434f836a) (w 0xe064a98bda86d7 0x48c41081010719 0x53402788708247 0xf44091c1230202)) (q (w 0x2bc4447887101da 0x12340c143d7829a 0x48c23183d701da 0x60e0a688710386) (w 0xf921a0c341079d 0x54003811b0a7a 0x48c0e184690306 0x71c36943d7801a)))) (q (q (q (w 0x1c08d83d707ca 0x48c0e18183002a 0xd543864183801a 0x1b7c45c4355863e) (w 0x85610a818287af 0x9540f981950c15 0xfae11380ed0d7e 0x11ac13d83d70305)) (q (w 0xf5e06482151486 0x9a430b8a7b0d95 0x106c25f8af0886f 0xecc1e684570d76) (w 0x22aa21fc871002a 0x115c177445d8a16 0x61c17b845c88af 0x165c12a836f099e))) (q (q (w 0xc5c526894f0576 0xecc0768247048a 0x4a445883d310e2 0x60c0918015097a) (w 0xf3400a831b0562 0x223c578830885ef 0x26141b982df0d8a 0x22ac169843f06de)) (q (w 0x208413981b5063a 0xc6c15882f70456 0x3241e683d30602 0x5403a84bd1162) (w 0x115c23281830246 0x27c091801500ea 0xb4e1e9887101da 0x411583ef1041))))))) (q (q (q (q (q (q (w 0xb4c51d88b10306 0x60a17bc8210246 0x1e4c06f88210882 0xb4c10a80cb01a6) (w 0x34c3c9825f0246 0x85416981230196 0x52c12f87928197 0x60c06580db0882)) (q (w 0xe447740cb9042 0x9a41578617036a 0x27dc3da88210456 0xe617b81830196) (w 0xb4c521846b0dbd 0xe413d88b90306 0x9cc0da83ae8073 0xe442f81230b86))) (q (q (w 0x32c07688708197 0x32e01c885f0696 0x3406585190001 0xea065c1230072) (w 0x66c106403b84ee 0x27c069c00100ea 0x2a8c01d80ed086e 0x21c41d980ed081a)) (q (w 0x9a458280cb07a6 0x22c201cc3d70072 0x89c47c403b899e 0x48e11386068197) (w 0x182a001c2270005 0x89c3064183844e 0x85611385568337 0x1a22157c2271341)))) (q (q (q (w 0x89c30042d3844e 0xc76113860485ef 0x11221d7c2270c25 0x89c20343cd844e) (w 0x71611381c487af 0x2f7a203c227171d 0x89c5f1440d844e 0x2be11380ae886f)) (q (w 0xcf217ac22705e9 0x89c3e2433d844e 0x11061138994887f 0x462224c22708f9) (w 0x89c3304119844e 0xe3e113838e88af 0x10c2216c2270859 0x89c0594431844e))) (q (q (w 0x22e113808a8167 0xcc21fdc22707f5 0x89c1db4331844e 0x6f611381bc876f) (w 0x79a01fc227007d 0x89c0c541e7844e 0x89e04a868a8317 0xe52095c12b1415)) (q (w 0x2a7446b43958bba 0x35e13080d688bb 0x11f6008832305dd 0xbbc04a80670415) (w 0x25604a83230022 0x126a0f7c1ef0edd 0x304404f448d86e6 0x2a1c23e849d80ea))))) (q (q (q (q (w 0x4432184b10852 0xb5410c44a38646 0x34257836906e6 0x4b41e38063011a) (w 0x11ac00885c30466 0x128c191823108ca 0x105404a800108fa 0x2b2031c32308d2)) (q (w 0x18c026847d00ea 0xc8c562832480c7 0x19e031806100ce 0x1db41e482dd0ed5) (w 0x534134861712e2 0x2ff41b886030576 0x1840808323000a 0x254000806700c6))) (q (q (w 0x1db41f88758811b 0x4134861712e2 0x1340768022825b 0x47c080812d029a) (w 0x40338063024a 0x534034411f812a 0x31cc16e406980c6 0x11bc0c8819b0a22)) (q (w 0xfc4410881d0f7e 0x8640aa87908433 0x6c07680e501be 0xb0c30b8a7d0286) (w 0x47c0348269048a 0x4080804b06a2 0x494033808d012a 0x404027404b80c6)))) (q (q (q (w 0x12c53f804d00cf 0x12e03180610646 0x5bc0258bf718d9 0x22e2030c4d70096) (w 0x3c423140638bfe 0x2360f481c480d3 0x2561868b790a5e 0x2b2a078c6690165)) (q (w 0xfcc11a82690b1e 0x17e208fc25f01c6 0x2642092c2e30672 0x97c3c1415182a2) (w 0x2fec190806083d3 0x61c02e86808433 0x1f040e3820d0456 0x26e04d878080bb))) (q (q (w 0x16ac478823184be 0x24ec2bf89611982 0xa7429f85470a1a 0x8dc04d432382de) (w 0x257c135409b8456 0xec401e87d1022e 0x15bc04d809306d2 0x5ec18380ed0a7e)) (q (w 0xa6c153816f0a4e 0x1f0411582a9053a 0xc544b1403d80ea 0x2364122409b8cce) (w 0x16ac04d8231035e 0x33c144837312c2 0x143401e832303be 0x6d402e82070a16)))))) (q (q (q (q (q (w 0x5ac14e829b02de 0x1763de81e0807b 0x5bc02e803d1565 0xf60e3816b053a) (w 0xf202ec46b0919 0xdf407a403d84f6 0x170c02789428137 0x3d60b589db0202)) (q (w 0x250c076842106c5 0x258c23885c3038e 0xf44b080f50fa2 0x9040ac878082f7) (w 0x170c4a187d10776 0x3d40b5803d12c2 0x110a01ec1c702f6 0x384000403f807e))) (q (q (w 0x4ea07ac0010276 0xa6c0da80f5157e 0xa74000803d0d0a 0x5344a140f582d6) (w 0x9a430b86cb02f7 0x20a429c807503bf 0x4044ed41e182d6 0x8c613486170286)) (q (w 0x2c5c24c423782d6 0x112c33383ab12c6 0x4dc1e58847089a 0x28c40a184cf0886) (w 0x203c56081cb0d9e 0x185c11b87d107f2 0x6d44b08269048e 0x784154829d0536)))) (q (q (q (w 0x5ac414803d0d0a 0xa0c36141e181ea 0x9a440786170db6 0x7840b587d107f2) (w 0x20a455f816b0462 0x7860b5829d0536 0x74c3e0811703c5 0x9fc21a8c891086)) (q (w 0x78407a816b036a 0x8de3e8803d0d0a 0xc5a0bdc0ed02f5 0xd9419d82e91296) (w 0x250c18180d5058a 0x203c560814d0d9e 0x57c0da8135022e 0x1a1407a816b0cf6))) (q (q (w 0x7840418087007a 0x57c0bd82c282bf 0x28620afc2370fa2 0x53c12b42378836) (w 0xa7c560815b04f6 0x1f43ae82a90556 0x3d40f0835102be 0x3ac4ed425782d6)) (q (w 0x9a430b816b02be 0x67406d823681d7 0x25dc080846b0586 0x57c075894313b6) (w 0x5fc4ed40eb82d6 0x95c075883502ff 0x2322075c16b02be 0x50a0afc977092e))))) (q (q (q (q (w 0x3ac11842378202 0x2b1c134423182d6 0x133c0ef4257858a 0x1a1418681b50796) (w 0x1b3c07581e1007a 0x1f4407a816b1582 0x78c0bd403d8462 0xf43e08117027e)) (q (w 0x8c43e882690c2e 0x79a01ec1b501d6 0x251c1438ae5087e 0x11c43f688a50c2e) (w 0x3d633b824881d7 0xefc16983130335 0xee41a684530036 0x1a5c08483c30586))) (q (q (w 0xccc24d401b84d2 0x9a44a6837506ba 0x21c1648360827f 0xb9417b81e682d7) (w 0x112c1ac835d003e 0x105a0bdc2870222 0x47451d41df88e2 0x97c39f411d87a6)) (q (w 0x1b7c23c81aa83c3 0x92619e817283c7 0x1a32037c8f700dd 0x6ac3da426b863a) (w 0x120c20b41ab8f72 0x16ac24183428507 0x22d461582250e66 0x43413d881e854f)))) (q (q (q (w 0x436153814b0f66 0xcbc61542a7829a 0xa9c43780ed10fe 0xaa6153886f0842) (w 0xaae153804f10dd 0xaae15581071855 0xba6153842110dd 0x207a181c4831855)) (q (w 0xc0c45a827b0556 0x111435c88b08557 0x210c162885d06de 0x71c45443038576) (w 0x1d436488d90606 0x1a941e283e307ba 0x7c3f080510006 0x2e4086840b0d96))) (q (q (w 0x111c368863b0daa 0x1b144c284090552 0x21bc07682ab033e 0x4041e840b9854e) (w 0x2e617480b8821b 0xa9e05c842f0f21 0x952154c08707ad 0x19b4155c07516c6)) (q (w 0xe92174c055013e 0x22c4181c70d123a 0x97c454873f060f 0x170c15380b90f22) (w 0x19b45cd881e8627 0x90435988b504f6 0x1e44071825f0846 0x40419a42418172)))))))) (q (q (q (q (q (q (w 0x97c12083b308c6 0x4a4189886f01c6 0x2e43c882a7038e 0x67c05384c28253) (w 0xa9c0e3812908d6 0xc4c43780e304be 0xc1a053c0b90f22 0x21bc05388a915a6)) (q (w 0x1e4412f82a70626 0x97c18140a78172 0xe2c45880b90f22 0x11cc3d9814f0eda) (w 0x29c43f819d0e1a 0x44416140a7854e 0x7400f82dc8173 0x15c02c83ca81c7))) (q (q (w 0x39c20183ae8223 0x4a60e5800081cf 0x21f20e5ca670001 0x27a120c7cf0316) (w 0xce414b42a786aa 0x2c14171801f00a2 0xc7c161809f033a 0x21e420e887704d2)) (q (w 0x492090c1210f9e 0x67438688570f8e 0x27c028801f054e 0x9a458284090586) (w 0xd9458288550816 0xa9c445412584d2 0x2092c12510b6 0x60c32342979646)))) (q (q (q (w 0x237c43b42a7832e 0x20c08983d485c7 0x9740cb8645063a 0x19b41158b9b04aa) (w 0xf42a2419780aa 0x123a181c015053a 0x1c32073c0e701e2 0x58410240f1870e)) (q (w 0x10841c7430782c6 0x49621081248627 0x1b6218ac23f03fd 0x252a18fc4d50336) (w 0xd4c2294323822a 0x50c16180eb0936 0x127a075c2690c2e 0x10fc304432581da))) (q (q (w 0xcce2e18812865f 0x89a19ac0ed1565 0x11fc1084227812e 0xfd41de421186ea) (w 0xed414682b1025e 0xde4160835a825f 0x1b5c0c1840d010e 0xecc180859709a2)) (q (w 0x14a4235846308ca 0x11940988126851b 0x4c602583210916 0x205c410837d0935) (w 0x139451042c19022 0x109c1fd433d89c6 0xd0e1088ae505a6 0xb0a1aac0e90289))))) (q (q (q (q (w 0xd66210810d821a 0xaa4161435b81da 0x3940cd42a9813e 0x132154c2a901d2) (w 0x5441d4435d86b6 0x5461348617028a 0xa42034c0690099 0x20c0a142918c4a)) (q (w 0x109c215821486c7 0x89416085ff0e02 0x2084408837d1032 0x2b9421382148583) (w 0xcf41be85ff091e 0x1a5c08b80ea86d3 0x1ccc06840eb84d2 0x5243e04375844a))) (q (q (w 0x123a08ec04b023a 0xdba0a4c37d02f6 0x26dc1584379888a 0xc9416143878722) (w 0xe3e1b982188717 0xe6448086c706d9 0x139c27281fe8723 0xe96189849e83ff)) (q (w 0x85615183390429 0xd52151caa91021 0xa1c17b4339810e 0x185c18782c900da) (w 0x1c34060849b061a 0x2044151881f04d2 0x30640c87bf103a 0xa1e1bd83771295)))) (q (q (q (w 0x1192164c14d153d 0x39c2ff4355892a 0x208415182c50316 0x8943628819103a) (w 0x29f41568269129a 0x1c3c3f640e7848a 0xab60b181670fc2 0x2ae21d5c1530e91)) (q (w 0x58415343af82a6 0x1f44cd41a5834a 0xa9e0238811013e 0x5e21d8c8e51335) (w 0x1d220bcc309138e 0x274184c741188e 0x276134861701ae 0xd8a06bc1030001))) (q (q (w 0x22141a182a907ae 0x1b1407587cf10f2 0x3ae1348617044a 0x1dda154c1550ef9) (w 0x65a1b1c7990296 0x21c087825502c2 0x27c161834b129e 0x586278822b048a)) (q (w 0x94c0cbc25f0551 0x43ac820d030e 0xd2c4a7807500fa 0xcd40b08245013e) (w 0x27c40a581e882c3 0x8ac19a82c3046a 0x5860e381611022 0x1e2c3bb80af0ee9)))))) (q (q (q (q (w 0x69412a40af8f2e 0x6961158b9b021e 0x48211acc4f0751 0x13416182e30842) (w 0xcd416185c3075e 0x27c236870c8753 0x61c0138bc28773 0x40c174820d0456)) (q (w 0x1d40808539097a 0x91404f82c3129e 0x8e41dc4027809a 0xba411583330773) (w 0x170c0b080270972 0xfda013c3350752 0x205c1158107185a 0x56c0ac88dc8667))) (q (q (w 0xe644d681ee877f 0x1aec1b789290766 0x12f419983bf0472 0x1d403d81010a72) (w 0x9a404f82c3160a 0xea42e1804d02c2 0x9e0138001066a 0x5841dc84210099)) (q (w 0x71c01383350b86 0x5860a58ab8804f 0x314a053c0a71119 0x11840c887b1118e) (w 0x8ac1f88147020e 0x9144a780a7037e 0x7be01380550cb6 0x6f644a81bd115d)))) (q (q (w 0x95422081ff1149 0x2b0c0c882170426 0x6f608982ad037a 0x29c0de8359111d) (w 0x9144a782250e66 0x1b5407680550cb6 0x9a430b86cb010a 0x84c22041bd8002)) (q (w 0x9544fb81ff842e 0x1ec43d68ac30322 0x44c04281bd0516 0x3b436a86cb0b02) (w 0x7bc0a6804d014e 0x253c13486170002 0x9c02a865b048a 0x37b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(4,98967590600839),(7,810744151738220686),(9,98967590600851),(11,107212048482320),(12,157235464757270),(13,19109822904853084104540081897697722397),(16,4766908538978287266514120997920882),(17,837755302261940246),(19,1892538),(21,981886983012212758),(22,927825092095434830),(24,114363102478471),(25,8670983143871089336523),(26,70730204160208885702017159),(27,4888647568789136306613495990444237),(28,1080984319642722416),(29,8855491060922825105507),(30,94018043199622),(31,20605366676720917908702815054700265506),(32,936862535436583047),(34,76171182131329593450250374),(35,15100739607),(36,128103306305670),(37,14698537099),(38,1753174),(39,712730),(41,123709487775768),(42,432),(46,14832771169),(47,71636529590032336279421064),(48,8670960626971927199878),(49,9298239945236414136399),(51,1269847),(52,990912324880449622),(53,114363102224523),(54,6107512851),(55,8486511133002838695958),(56,563012082338488349),(57,5301813265),(63,842266599142613106),(69,193132550029904561722414415878),(70,32945368614000418885812230),(71,96218610016391),(74,60149737269758787654810196241998233606),(76,70730241089747271422206090),(77,8080619722335448588302),(78,981897980947161110),(79,180238),(82,82215848109282772222312456),(83,15705309290),(86,712718),(87,76168082704473109020688408),(89,15052993577442018517068),(90,5301985306),(92,6107086867),(93,563013181917323351),(94,76171182131347190535807111),(95,19194888206),(96,594281949503860105449023692858),(97,563013732679770189),(98,104584702257691367991533587),(99,114856808354507320143347802),(101,264949393471234821048244518918),(102,13651113095330943262770),(103,8892384600202501546150),(104,1711436585662947419),(105,127004934782991),(106,3948067152569081397327),(107,128657893621806),(110,1058448728716075162),(112,113262784274447),(113,517972787932028935),(115,39881505337843831513795020644764213306),(117,9298140851199996813318),(119,7674777839166848057366),(120,62128917250121),(121,62129319567377),(122,235303206346778),(123,9298240006267967332527),(124,102816485367922),(125,132505043869801),(126,517963990765748253),(127,68727195181163),(129,128657894269024),(133,129207784546474),(134,986341650614378518),(136,58830448975883),(140,222846737750257574251306500102),(141,7158178972145177116786),(142,581898015085784929234203156538),(143,63227824889881),(144,67707889642668919230226454),(145,1787947744971800582),(146,8486511193479132667926),(147,8117553791813754781834),(148,102815948431406),(149,119859249913883),(150,8633913991693937303578),(151,76473450479735145279733875),(152,9335110970919221846202),(153,1135030266232471756),(155,4612203994514123972650),(156,936857583808274447),(157,56628003291150),(158,15235440754),(159,53331616178190),(160,19193348118),(161,19193348110),(162,19193315342),(163,93702893078760104319565851),(164,479173073694554328114105986992266096689179),(166,1761394),(168,1013423178338656278),(171,116004315406350),(175,139102919352506),(176,119859250929691),(178,203417369329699),(180,15235178610),(181,1504258905692782599),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,5111761502069503036140275435831338),(188,106394327545140724812750936),(189,454664764135704246773196207125198964801563),(191,123709756563642),(192,48384350765078),(193,1823976541990764550),(194,106394770294026689950908432),(197,34458186293667916167790614),(198,196819494387753),(199,98968060182643),(201,8302021240799134081227),(203,102264312643641),(205,1841990940500246534),(206,6510313560),(207,193520556802136),(208,126456387985581),(209,1693415589211209784),(210,6287831734170838792041044121829382),(213,1135039057962623004),(214,13873563895874768879689),(215,206715971502136),(217,120410819158130),(222,72544183262030972090433595),(225,120410684416114),(226,17531121683048928624328710),(227,1892466),(228,14905446625006609326090),(229,129205166784558),(230,129208052736173),(236,14161436786),(237,70730646913613845308473515),(238,1053937981860438154),(239,563013182588461147),(240,62129319903257),(241,702630269064978523),(243,14315123814493904920648),(244,113259898847289),(246,100953571006987253626699850),(247,72544183262012825382903855),(248,1657386792527921200),(249,1819518574713471015),(251,1085481873298546830),(253,3288653839),(255,279804674200931819076481794054),(263,93469629595694),(264,1585335794821357645),(266,7464233777429623068103407508815949),(268,1058466873409667279),(269,68725986951197),(272,102816350888050),(274,413),(275,8855369496720516964464),(276,3579082725447581220878),(279,62266837835077405484646534),(280,986382336437338246),(281,15436898419),(282,927843780974002191),(283,19194404878),(285,19194306586),(288,69521277921717156292714518),(289,68010157995617108115374222),(290,420),(291,416),(292,247603725626923168463912583183),(296,159271257541911482531857003821347065151515),(299,463918595677175822),(301,5839142982),(307,132506722246863),(308,428),(309,1472695771055865862),(311,1466523),(319,424),(321,563013182588461085),(322,170435510198297),(323,18777373906753686220848848906372595718),(326,18582268726655054913111449876323181348351141124942262748463114),(327,481935743771099215),(328,626470505739676492524546506946),(329,113254932348944),(330,1085485721588998279),(331,1058470170803527726),(332,14351922699558002638871),(337,8855364999164914704442),(338,14943150779229098229782),(339,1013423178339516474),(340,102264312643608),(341,1396212095107907599),(342,138554169499683),(343,1747451636638908488),(344,116561924391106),(346,9298217479472999424154),(347,9335038907827223019674),(348,66196621656182437952249999),(350,4612203991214515216463),(351,72543592605861715365937174),(352,4868332964280543209563952390086714),(353,213014),(356,119854418575383),(357,986399381619105906),(358,12027664488512367419398),(359,12027736546106405347334),(361,1837523629186318408),(362,842266599142604915),(363,30226724568591978924883991),(365,842269347921617011),(366,517972787932479526),(367,1013426478418354370),(369,1008926175781453851),(372,11744460822),(373,12618554794363924963398),(375,8080606260471344087182),(376,11437665952010669834256),(378,555396320233986056471815510634630555992074),(379,1751918947952836614),(380,1134986278787244048),(381,1135039055345377392),(382,76171219020333936411238600),(383,98968060395688),(385,1058470170333364358),(386,14020088509202183315548),(387,166029410197518),(388,10552519497139171278864),(389,102262232268823),(391,960673812940915499691307376719),(392,3959832618),(393,37480906774665699647037527),(394,1711436585125748789),(395,47834259308566),(396,12175328519691929477130),(398,1769933346462318598),(399,34458297014635613919461382),(401,2028466291749516060052333485318150),(402,933911),(404,26391433527334),(405,1053955576194228362),(406,4746653365566915461945481910894726),(407,30225064149929771279769610),(408,2332742054721878788405404268511246),(410,1892375),(411,56628070440974),(412,19193782279),(414,1657386792058101839),(415,1855545175393804336),(416,6510313559),(417,15054128499942016950351),(418,76171219020321290013999249),(419,111611974221965),(420,132506722214093),(421,5301985302),(422,53332421484570),(423,94012204007450),(426,76171182131347190535766170),(428,120403033514006),(429,14697635927),(430,14698594401),(431,1504246261309030414),(432,1504245711217672206),(433,2349039640),(434,463919145969901590),(435,12987435652987310841948),(436,911230258961467465012020518991),(437,2028456387322359838346022978994186),(438,1085491219147604110),(442,68727262158939),(444,8892285520461749043342),(447,53332220174353),(448,157788308078684),(450,113647882516860699668856888),(451,64987585156130857062375566),(452,1008892088639234076),(453,933914),(454,7718002714),(455,1058466873409658961),(456,76171219020333937753448590),(457,9298167939323382358112),(458,14020507366508322513004),(459,11745468558),(463,623994324019964650324212531314),(464,916151800253308249208303517746),(465,1053944579131539622),(466,4575306002766809038945),(467,11745288327),(469,1288153203117342742),(470,6107389974),(471,123709689380891),(472,10552551022337905344534),(474,1139543211574403187),(475,15053106176229534081112),(476,1040445319886340118),(478,9335038905077571535002),(480,12470404365078758055954),(481,6107144206),(484,1035907082286850064),(485,58830449360938),(486,1824007879146037254),(487,193520556802135),(490,1745010702),(491,1842004685469474822),(492,9298086840444423774296),(493,63779392602162),(498,8338914725095779025010),(501,6287836686234260424157673910583306),(502,1080977170467922012),(503,58827831918639),(510,7464550728467797728579036809797680),(511,53332488609809),(514,581890458266250536891381235826),(515,1841990941238583302),(519,896344759624742151614636867626),(520,8670983144970735247554),(521,116010557792371),(527,9335137998013403193519),(532,8302030249097497796802),(534,15052993577442018426905),(536,1842129480039243790),(537,123705527336976),(538,3481963),(539,15053106169082507141192),(541,3481903),(542,1135030261601239129),(543,213857293492234),(545,517973337956999210),(546,1085484072456282306),(548,15052993577442286829597),(551,70730646877534465519370282),(552,1008926169338945623),(554,70730646787462470421659686),(555,34456525915544701768908806),(556,102816485294234),(557,7158178969948368552070),(558,1058470169796796589),(559,1843223),(560,1080990361922691111),(563,13208386732862775025702),(567,886435798775119739300476305455),(571,8855446074959296397370),(573,1630431714076123171),(576,208923115102324),(578,343),(580,102265117949976),(583,1585329197751697487),(584,623994626214575608730402488462),(585,68725987041360),(586,9298240006267967611082),(589,6510313552),(590,15101247631),(591,933974),(592,12550791336),(594,1080983769819512859),(595,12322934001327489499150),(596,8043622688235273388188),(597,98967590625448),(598,986399382491603098),(600,1013431426891710658),(602,4868055632764935815341953088061480),(603,8892344070006086582441),(606,8670956116774357254286),(608,8670987648569691291822),(610,1585329197751664657),(611,19193618458),(616,194620672491619),(617,199018853261347),(618,194621209395299),(633,8892384605701536342214),(653,13282160193960348811304),(668,13893132430),(688,8634058125027579117706),(689,68727194976312),(704,157234122432534),(727,139104396075216),(741,71032730812578761746538634),(767,62128917250127),(772,14315123789751604543522),(778,11408883751),(779,3514655),(780,3547451),(782,1058459725644046478),(784,1612345298024603689),(787,3514641),(791,916151799441246122774821748752),(797,3547423),(805,1585335794821431325),(808,1630414672786972770),(813,3547439),(815,1585335794821423133),(822,3547447),(828,8670987648019868377263),(831,68725987041368),(833,1950152102978666542),(837,1080944184179867760),(840,1135020363647705166),(842,113811198886023),(843,3514715),(846,563012083009781840),(849,3187027),(852,986403780672577675),(859,1715922041670549530),(861,188022394642514),(869,19193847822),(870,127005338452137),(873,15705358563),(874,19193847834),(879,8389550172),(880,968388282986668167),(899,1288149352678916110),(900,128108541108394),(902,6510280784),(904,3416427),(919,1288072927291588630),(920,76171219020333936612573384),(927,62129319903288),(929,12765709902292852490266),(932,1288149352678916118),(973,10552519497144875737110),(974,1135039063399309484),(996,86446682568592477694132326),(1004,1053958323832209555),(1016,1058470171944542378),(1021,59485062437019639940397353020015870024),(1022,119860794843279),(1025,1396179110363332646),(1026,29922832695026112912244742),(1029,11409670190),(1053,8486515704233438339277),(1082,126453568815128),(1118,11141234734),(1120,196819561537571),(1121,1085481323139809415),(1123,1360149213027319825),(1126,1135039063265132714),(1128,1035951069798907993),(1136,986406529451647123),(1138,157235464552465),(1140,262466865186225991416331452422),(1141,1035947773545725979),(1147,1035951066040360999),(1150,9298240005716868702286),(1152,132505044328590),(1153,594245071879327059109264850984),(1155,3481959),(1159,1080943082922696719),(1164,1360143715536330794),(1174,689133216292995161),(1182,10537107514),(1186,19194306647),(1187,3514721),(1190,3514703),(1191,3449143),(1194,12765664862997775466522),(1197,986394983572824219),(1206,1049465171377447046),(1208,157233317101585),(1211,14765744323),(1212,8634112156672665083962),(1216,927833342124089482),(1220,13577366650333038387277),(1223,123708883189784),(1224,113259361722383),(1238,1139534415481421978),(1247,132506990534801),(1250,1035945575462789254),(1252,132506654998697),(1255,1585329197751697425),(1257,1612350795918393382),(1261,14698438810),(1266,1008926173768187931),(1268,113812004266123),(1270,1035930179346415643),(1272,927843788289327131),(1275,1080966175620202523),(1276,1135030266030686301),(1277,1085496717980688557),(1278,911196412949700897872745807919),(1284,3449203),(1286,170426852646934),(1287,1085495067438309519),(1289,9335137998015014060238),(1290,119856968712215),(1292,118761685803158),(1293,1035947767102824487),(1297,981897980947316763),(1299,208915598827612),(1301,113259563843727),(1304,1135037413930401964),(1308,1612345298024710191),(1309,1058466323049865370),(1312,8633918497494601515146),(1313,990912328639144083),(1316,13208386729564038815782),(1317,15436791923),(1319,76171182131347190535807180),(1322,14020088509751603503133),(1324,129207784136843),(1326,1058466322848465038),(1329,873794546387083410),(1332,1135039612953886892),(1334,1139539913509396685),(1338,130307229155533),(1340,9298140911124588765262),(1342,3449191),(1348,8634062630277010899082),(1352,1612398074985766950),(1354,1693417239149862968),(1357,1058466322915647686),(1370,126458937524240),(1371,12322906976431257542670),(1372,119859250954267),(1374,85772107980828),(1376,129205704024239),(1377,11142315362309506465839),(1383,8265123232005697019962),(1386,13577312604388663763017),(1390,1612350795918622790),(1394,193520556695625),(1400,1080987070233444441),(1405,1612416766616059942),(1410,3514711),(1411,1135026963334570077),(1415,222108463186019),(1417,1085496717980950733),(1422,1008892634636607503),(1430,76171219011303095642980518),(1441,123159664853081),(1444,1085491219280551951),(1445,128104850071694),(1455,9298244509318107201704),(1457,11745214503),(1463,1135033558256984169),(1464,1058466322848489614),(1465,9298240006267967209642),(1474,1062978719843836079),(1475,124806650757288),(1480,1058466323049701515),(1482,8080547705428576125083),(1485,1396179110363332630),(1489,1035941169227751463),(1495,14362542103),(1502,1035911480333361175),(1507,132506722099345),(1513,12987070839973862924305),(1514,1008919572671488015),(1516,96218609991815),(1522,1058470171944280203),(1538,16174129257),(1544,15101247511),(1547,138554640253160),(1549,129205704016046),(1556,13208386729564038815791),(1561,86447494243329625943932975),(1562,927843781712404495),(1564,837755302261776400),(1565,8670956114573656211590),(1570,1134990677303369817),(1573,9298086840441269624910),(1574,76171181775491893016797263),(1579,1135026965348057115),(1582,1058470170803527819),(1588,102264849514512),(1594,126454374121496),(1596,76171182131347190535807123),(1598,1139531116342124698),(1600,9335137998015013798062),(1601,1139543211708735682),(1637,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fa109c6d5093d 0x4ec43c8147010a 0x44c2528ac30322 0x253c0df88eb022e) (w 0x84c02a865b048a 0x29c01382690c2e 0x51e0de800103de 0x9c0decc7513d9)) (q (w 0x164c1f183c083df 0x7bc26782178b2e 0x3a406f83d70d4e 0x45c1228a0901da) (w 0x7be156822b021e 0x7cc2a581bb0885 0x60c0d284cf0b26 0x27c5cd8255003a))) (q (q (w 0x253c0fa82ad03de 0x43c08982451412 0x282411583a10456 0x40a00ec027048a) (w 0x740a6804d06b6 0x31a00ec147014e 0x21e41128733086e 0x27c03c8308818f)) (q (w 0x2b5406383d701d2 0x129462b87cf0a92 0x29c08b801d11d6 0x89438081470206) (w 0x131c01382690c2e 0x27b200ec2690c2e 0x1fea063c0270516 0x6ec19d857307d6)))) (q (q (q (w 0x14d4297849b091e 0x1e64170830108d6 0x31f41de846908c6 0x164c1d984e707c6) (w 0x1b1411584cf0b2e 0x282453e894f044a 0x6961238711048a 0x6940ddc14d06b9)) (q (w 0x41c0af810f0226 0xa2c4fb415f8202 0x31e063815f034b 0x31c0afc28b1571) (w 0x9a430b801d098e 0x760a38103014e 0xc8442d828d091d 0x404119822b06aa))) (q (q (w 0x1f7444a810f0226 0x253411286c51156 0x22bc1228a0904d2 0x23ac4f681bb0516) (w 0x74013888b004e 0x8ac0da8264818f 0x7345b980550c32 0x51e00e80270466)) (q (w 0x135421584270ff5 0x3ac1eb86d9076e 0x21e43e7824514fa 0x1c042878989022e) (w 0x7c4e940eb844a 0x29f40748195013e 0x2cc1db401f848a 0x262400f83d701d6))))) (q (q (q (q (w 0x315c3e788790a1e 0x45c29481bb094a 0x51c1128701018e 0x85424d40b3803a) (w 0xfa415780eb8706 0x13841258a950e7e 0x1a9c166821713a6 0x230421f83d70d1e)) (q (w 0x45c074850f06d2 0x1b142ee810f0226 0x29f411287210e02 0x51e11582451412) (w 0x14a40a382ab013d 0x6941158245129e 0x13415b82b105c2 0x29b408089db018e))) (q (q (w 0x7401382330166 0x51e059815f06b6 0x6ec25288790625 0x17740a3814d009a) (w 0x2ce06381170166 0xc04190814f03d9 0x1eac447810106aa 0x1eac119828b020e)) (q (w 0x51e134894d020e 0x62c03a84bd10a9 0x53402680ed0d96 0xb8c1348617028e) (w 0x9c05988350fa6 0x31c08b8101003a 0x2cc1c5838d0167 0xd2c5d182548167)))) (q (q (q (w 0x69c12c8804818f 0x4ec19b8803036e 0x1a9c10b84d10322 0x4d418383d70db2) (w 0x28242948113021e 0x3a422380550cb6 0x8cc26080c701da 0x9144a7822b003a)) (q (w 0x51e01380b30002 0x51c05a89710525 0x7426080c701be 0x253c13486170002) (w 0x9c11980b3048a 0x55450a41478456 0x286c07982550ec6 0x408b88eb094a))) (q (q (w 0x8ac0138245129e 0x51e0598147071a 0x57e13181ff1231 0x31c42d885710be) (w 0xd2c03a8085097a 0x44c4ed8325013e 0x196c122894f0202 0x9a430b821300aa)) (q (w 0x73608b82c8834b 0x27c12a808502bd 0x129450d8879039a 0x253c08b811311d6) (w 0x9c02a865b048a 0x59e0b3831e82bf 0x51c0d2815f0425 0x9a430b8001003a)))))) (q (q (q (q (q (w 0x3c200ec0270166 0x844e240b38856 0x14e45b88a5d0562 0x85c26781bc8043) (w 0x37c1b183d70d4e 0x8ac01380ed01d2 0xba40878117020e 0x29c11582451412)) (q (w 0x1d41a7820a81e3 0x3c407a86170286 0x49402640f18456 0x9c0788325029a) (w 0x51e0b08a1481eb 0x82c1cb814d03b5 0x9c07a809f00ea 0x110a078c0f1064a))) (q (q (w 0x55455e40f5980a 0x8340c38253029e 0x91404f894f00ea 0xe7404981f682bf) (w 0x58611583ee8127 0x6960a683590099 0x9a430b83250f36 0x288a0dec00102c2)) (q (w 0x9a430b8019034a 0x3ba00cc161064a 0x641ce89bf0a8e 0x84c0b081bf064a) (w 0x9a430b8161037a 0x7405380f10002 0x82c4c082088033 0x4bc15a8265036a)))) (q (q (q (w 0x51c1158be513b6 0x6400e80ed009a 0x15430c81170202 0x2ba078c0270466) (w 0x2be115814f02aa 0x2bc50989db025d 0xba406f80f10126 0x7400c82330456)) (q (w 0x1c32049c0270202 0x7dc25e837308a2 0x13403a81250a72 0x24c192814d013e) (w 0x404013801d0032 0xa4415a4093822e 0x2be58989db0642 0x24c1c580930719))) (q (q (w 0xf7c1f0819c8127 0x5cc11f83db0782 0xcdc40181b7034e 0x138426881910276) (w 0x60c36c86a7042e 0x3a409a830707ae 0x43c08981170456 0x196c1228a09129e)) (q (w 0x130450d40f180aa 0x31e00080c704aa 0x253c06380ed01e1 0x42948117048a) (w 0x24c1c6822b0466 0x13e2063c0270032 0x288c50d876301f6 0x12f411a40f191d6))))) (q (q (q (q (w 0x59c078809f00ea 0x27c53e808500f6 0xd2c2948027048a 0x45c089810f0202) (w 0x31c1928c1b0002 0xb0c00e80190126 0x200cc0c7064a 0x24e053810302c2)) (q (w 0x52c3c480df05d1 0x18242a38314818f 0x6dc40181a70a82 0x1ccc4a78337036a) (w 0x9145ea843f0622 0x1bc47b8893044a 0x31c0008c810982 0x41c08982e30f56))) (q (q (w 0x8cc44587d3110e 0x64049822b004e 0x200ec38d003a 0x1eac081809f163a) (w 0x6400e8325020e 0x28ec03a815680df 0x1341b28855097a 0x52c0a687891686)) (q (w 0xc94013888b106a 0x41c17187ab00de 0xe2c00e80190202 0xb942244019803a) (w 0x11dc247811906be 0x206440880c10546 0x253411286c5102e 0x66c09a882104d2)))) (q (q (q (w 0x25e408880e501d2 0xb3200ec7bf103e 0x207422a8a4905ce 0x7141e5406f903e) (w 0x85c128844d02e2 0x1bc12685930b2e 0x1a94346801d06a2 0x3a40728003063a)) (q (w 0x20743df881901da 0x4441228a0914fa 0x232001c81f12f2 0x165c1e5852f045a) (w 0x118c23283b30602 0x304247881508d6 0x89436288171022 0x91c38882451412))) (q (q (w 0x27c07189791042 0x9c00c881d103e 0x273c1738448803b 0x66c08c84551492) (w 0x83411681870116 0x1efc40c844705d2 0x91453e82250d8a 0x1d44bc811103ea)) (q (w 0x207440f809f01c6 0x10ac0f3406f86a2 0x22c17b84c5139e 0xd4403788150172) (w 0xc04f80e3003a 0x1efc40c89790222 0x1b1440f8817103a 0x644108027044a))))))) (q (q (q (q (q (q (w 0xc2a001c10103ea 0x1be001801d8032 0x11ac40a80e700d1 0x20442ff848f0292) (w 0x89436287bf1032 0x2084134894d0c2e 0x69440b40698202 0x7c045408d8032)) (q (w 0xe9411286c517a6 0xd4404688150172 0x1bc04f805100d2 0x20743df88190006) (w 0x644108027102e 0x1cc634400383ea 0x119c40e401f9022 0x91453e8b63103e))) (q (q (w 0xc0a180751042 0x9c00c82690c2e 0x6400182c30616 0x39413582cc8007) (w 0x32a034c0ed01d2 0x954042822d0446 0x1be122894f013e 0x91453e8467103d)) (q (w 0x24e013881d0322 0x3cc3ac80df0551 0xc0008027103a 0x115a060c0191042) (w 0x21404080c7847a 0xb0c04f825504a6 0x64404980c101c7 0x253c40e80030002)))) (q (q (q (w 0x644108027048a 0x64400e80e28007 0x64122894f103a 0x31c1294093804e) (w 0x1d640c380790183 0x1d4028815f041a 0x27c04682e90256 0x24c000801d0586)) (q (w 0x7600c8245129e 0x2f1c03481150259 0x2ada046c7bf06a2 0x30d416b83310976) (w 0x1efc40c808d1022 0x9a44a6881f102e 0xb9c28681f50006 0x11bc40e819108aa))) (q (q (w 0x9c00e824514fa 0x444096408d8032 0x1efc1a88bc700d2 0x14340fa8979103e) (w 0x20740c8845505ce 0x9c1228a7d08de 0x87422483fe8127 0x6a408c819b0cba)) (q (w 0xcdc08881b90532 0x204461a80b50276 0x1154173808d0126 0x1efc40c819108de) (w 0x29f440f8817103a 0x25e40018571048a 0x3940748027003a 0x86c412408d8032))))) (q (q (q (q (w 0x33c1d183730512 0x112402d819a8127 0x151c24d84430a5e 0x14342c3858306e6) (w 0x61c22a8a4905ce 0x40a5879f0126 0x37c072877d011a 0x20743df881901d2)) (q (w 0x91453e881f102e 0x25e400182470e22 0x16e00c8027003a 0x1ec2868bc70eb1) (w 0x236013846f186a 0x61c0da80f51491 0x234000820d0416 0x7402d809f00ea))) (q (q (w 0x91453e881f103a 0xe00180270032 0x64404280c104a9 0x60c0e4405b80a2) (w 0x4ec19b805703ca 0x15e07280e9026a 0xf741a680b3055d 0x10fc2608387102a)) (q (w 0x1d40408c350c3a 0x3cc3ac80570286 0x1efc40c880f03ea 0xc2948817103a) (w 0x185c410801d0466 0x3b4026802704d2 0x1a44e9408d8032 0x24e1228a7d0166)))) (q (q (q (w 0x30640a811d0f3d 0xd440498115020a 0x9c40b881d0f7e 0x64076804d1042) (w 0x31e001808d0002 0xf9c02c819b05e9 0x123c253813f0292 0x4d4063881108ee)) (q (w 0x205c40e87bf1032 0x1b1441080030a52 0x9a44a68617044a 0x6407280e9004e) (w 0x24c03b8c68818f 0x205c40e87bf06a2 0x50c06f877d1042 0x641348617018e))) (q (q (w 0xd0c1604077804e 0x31c03b801e8127 0x7e00c80df0efa 0x1de112870101d5) (w 0x1efc20381150181 0x50c03a820c8183 0xb4c21f80c1018f 0xfa42d58077055e)) (q (w 0x20641c280b30e7e 0x14a440b881d0f7e 0x8943908821003a 0x3a401382690c2e) (w 0x23400080ed009a 0x7c12581870006 0x16425340778032 0xc6202cc0830286)))))) (q (q (q (q (q (w 0x4d40a484a7027e 0x253402c82250d8a 0x1a4c06382690c2e 0x204423b80590246) (w 0x400f818700ee 0x206407480e5011a 0xc29488170f7e 0x9a44a686171042)) (q (w 0x10b4244401f8032 0x22c0cd833f098a 0x1efc40c819503f6 0x6440b8027103a) (w 0x1d2202cc1f50d8a 0x12f413486170296 0xc03a8101101e 0x7c00c809f0586))) (q (q (w 0x1dc12f877c80ef 0x894410805904a6 0xd440288245129e 0x2e413486170e92) (w 0x203c00184bd102a 0x27c03a82c30202 0xaa02cc01f0032 0x1d2402c8001029e)) (q (w 0x185c001880f097a 0x27c03a810104d2 0xae00c801f0586 0xba4116819b0125) (w 0x204461a83390002 0xb0c04f80510056 0x20743df8819003e 0x740018529102e)))) (q (q (q (w 0x9a430b82250d8a 0x2ba00fc0270032 0xae0a187070202 0x11ac5678321024d) (w 0x7dc0ea83730936 0x52c01580750416 0x7c00e8233102e 0x9c13486170006)) (q (w 0x37c3be80ed009a 0x204474402b8032 0x20940a1834d0e86 0x13046408057102a) (w 0x1efc1a8802b0002 0xc2948817103a 0x185c00f801d0466 0x3a401382690d2e))) (q (q (w 0x2092015c01901ca 0x10c4080812f0686 0x206440781430e0e 0x31a2028c79f0f7e) (w 0x205c0a5805100fa 0x1b1400f801d0006 0x1df41348617044a 0x64015881101be)) (q (w 0xdcc249893c803b 0x12f40fb88150e92 0x9a430b8817101e 0x27c03a82c30202) (w 0x7c00e80190006 0x23940cb87588007 0x61c12980031022 0x253c1348617041a))))) (q (q (q (q (w 0x7404f8075048a 0x2a441b740038032 0x1d645e3839d0a1a 0x40c88c3500f6) (w 0x7404f80750006 0x9c40e824514fa 0x512001c01f0032 0x18ec336814100b6)) (q (w 0x7622f80028033 0x40403a84bd0755 0xc00e82c3013e 0x7e1348617101e) (w 0xae408801d0761 0xc1348617003e 0x4c453a8a4e803f 0x292a028c3210a7e))) (q (q (w 0xc0bf80510822 0xa028c0270466 0xebc001405982b2 0x14402dc01d0586) (w 0x2ebc03a809e80a3 0x20ec0ac802100ef 0xc028814d004e 0x22e60880028043)) (q (w 0x23ac3c3842503c1 0x13416183ad094a 0x534010808b00b2 0x86028801f004e) (w 0x544000822b05d1 0x1e640c540518006 0x1640a987c90f4a 0x185c083814d009a)))) (q (q (q (w 0x111c01382690586 0x274028c0510006 0x7e00f8021003a 0x10ca010c1530005) (w 0xb40d1405980fa 0xb642f885b03d2 0x86425882f304cd 0xa9a03ec3991536)) (q (w 0xc0bf807d02b2 0x117c028408b803e 0x7c0bf807d0116 0xc0a00fc05b0006) (w 0x1942028c00b0022 0xaec0b983710a96 0x115c4bc84550c42 0x56c3ac80790306))) (q (q (w 0x8340c38253047a 0x27c05b810500ea 0x19b400e82e90586 0x1c441228a7d00aa) (w 0x1efc40c8003048e 0x7c40f8027103a 0x2084010879f0056 0xae00182690c2e)) (q (w 0x53410682850099 0x160411580750eea 0x185c00e82e9013e 0x56402a866d04d2) (w 0xae010802b0006 0x840ad801d0045 0xac011c0010006 0x7dc10387088057)))))))) (q (q (q (q (q (q (q (w 0x7c01380cf04ce 0xac01180030732 0x27c44728c38803f 0x7413486170586) (w 0x84001801f02b6 0x7622f82c28007 0x18a00fc46b0935 0xf3c53c842102f2)) (q (w 0x216c34880cc8043 0x9e2e188d08047 0xae386821b1889 0x1c34235838f13f1) (w 0x16e1348947033e 0x1d441c4837f0f49 0x3114241836680c7 0x2d0a031c3d900c6))) (q (q (w 0x109408f4027804e 0x1f60e9800080f3 0x2045c0970001 0x824000408d8332) (w 0x25e0fa81dc8127 0x204ec1d10001 0x7d43ec40af840e 0x30616d8000816f)) (q (w 0x2063cb2d0001 0x172c00040cd94c6 0x38e1d38000819f 0x2073cb4b0001) (w 0x2f6400040eb8942 0x3d65ca800081e3 0x290207dcbe50001 0x1c24000410383ea)))) (q (q (q (w 0x3e0078000820b 0x206ec0dd0001 0x8bc000410788ba 0x44e5c28000821f) (w 0x208bc41f0001 0x256c00041198d9a 0x47e33c8000823b 0x2047c08f0001)) (q (w 0x27a40004123880a 0x3de07b8000824b 0x2093c6950001 0x116c000412b9582) (w 0x4be0d08000825b 0x2098c3450001 0xa840284001844e 0x2f424a806080a3))) (q (q (w 0xec45540618642 0xaec57d85868077 0x158205ec44506f2 0x126c1c9413f865a) (w 0x153c481414793f2 0x546472876c8293 0x3da0abc2610005 0xb520afc00304f6)) (q (w 0x57a0b0c003046e 0x9ec001415f8466 0x374193839e82cf 0x24c07a808d0246) (w 0x1f413b8275170e 0x57c0b3800301ee 0xa5c045816e82bf 0x494190880b0596))))) (q (q (q (q (w 0xa5c119800300fa 0x11220b7c0030642 0x5c624783570862 0x8c20bcc2790005) (w 0xaec1b888e10116 0x133c1e58add0602 0x2740da827f120e 0x1524141417f8006)) (q (w 0x5fe1ae817f115e 0x15342a781ad0969 0xbec325818d0446 0x22e401d83a10886) (w 0x5e40d5817f1156 0x1c8436280a701ae 0x282413f8907044a 0x5c20bfc1b5048a))) (q (q (w 0xf2c56e84e50fda 0x133c2218137081e 0x15431d82250d8a 0x2cc13f8435120e) (w 0x22bc038885a8167 0x10c2059c0b300e3 0xd0c10d83cb06a6 0x227442f88b90076)) (q (w 0x89436280b30fca 0x6ac059c0550c76 0x6d405380d702f2 0x5dc445413782fe) (w 0x5de30a846682e3 0x5fe0bb80ff115d 0x5fc01c80011015 0x6001827f120e)))) (q (q (q (w 0x27c05881110389 0x79410780750286 0x2b741fe8187004a 0x1c04267850f08ce) (w 0x241c02a863b044a 0x2cc038815704fe 0x29542138148804b 0x2b94325818d0446)) (q (w 0xec1d082fb0422 0x9442f88ab1172 0x241c11287330d8a 0x6ac1228a0904fe) (w 0x29c06b800102f2 0x60af8167026e 0x2a22012c1550f2d 0x116413980c10826))) (q (q (w 0x5c444640398006 0x2c607c800280e3 0xa059c2750005 0x73c00140f984fa) (w 0x4de0eb80028223 0xa03ec07d0005 0x9cc001411b8236 0x4a609480028293)) (q (w 0xa04ec09d0005 0x9b400141718442 0x62e138800282ff 0xa05bc0b70005) (w 0x290c001419584ee 0x1fe03f8002832f 0xa0ccc6a90005 0x304001419b85aa)))))) (q (q (q (q (q (w 0x31e06380028183 0xa067c0cf0005 0x3ac001419f9722 0x3d607a800281d7) (w 0xa081c1030005 0x12a400141a198ba 0x37606e80028347 0xa083c1070005)) (q (w 0x45c00141138226 0x6960e58002822f 0xa0d3cccb0005 0x27ec001411d823a) (w 0x6de1408002835b 0xa08fc11f0005 0x49400141238246 0x3de07b8002824b))) (q (q (w 0xa0dec4590005 0x4b4001412b8256 0x4be0978002825b 0x252001c8e10005) (w 0x55c02b409582ae 0x660ab801880af 0x4b408d81c307c9 0x55e36a804c8237)) (q (w 0x534026835b01ad 0x39a000c15f0002 0x29a4525815d0572 0x59c0bc80eb0262) (w 0x1f4000812d025e 0xdbc02e846281d7 0xac452582d9078e 0x22c46182ef0636)))) (q (q (q (w 0x1aea02ec00101d6 0x1192075c04d0842 0x1f41da832b1906 0xbf41584131813a) (w 0x12ac60b8521095a 0x1f454483c701f2 0x3e60978131013a 0x24b2004c0b30011)) (q (w 0x38c1ec80630052 0x5f404780d901e2 0x8c409880f90012 0x2c1407583d3078e) (w 0xecc11282690d8a 0x4bc06b805d1512 0x62c03e809d0002 0x35c24280ea8013))) (q (q (w 0x240a683e50766 0x134033807d0da6 0x260bf8009029a 0x161a014c11d0291) (w 0x6940cd8a2b0152 0x4082802904de 0x68202ec16f0012 0x48c61d819f027a)) (q (w 0xbfc04980cd011a 0x17401480b102e2 0x283a02ec009025e 0x3244058469020a) (w 0x3d40cd80390292 0x17602e80090002 0x6cc64183490265 0x5d4032819908ca))))) (q (q (q (q (w 0x3344058105011a 0x2c40b882ff0126 0x4bc004805d0052 0xd409340018002) (w 0x109c00d40098116 0x1fb444288a50856 0x2c1c0d58a27033a 0x29c112873302f2)) (q (w 0x3dc0da80710002 0x77a014c1670466 0x5dc43e88af0a92 0xbec06888b8806b) (w 0x29c06b80351102 0x894399823301ee 0x59c014827f120e 0x251409f40298002))) (q (q (w 0x4004814d009a 0x18ec014807d024a 0x22c405403580aa 0x17603f814902da) (w 0xd60148125006a 0x127a031c33d10ad 0x89436280290042 0x8601a800102ce)) (q (w 0x1d40bc89e50285 0x15431d80d7034a 0x62c010c0010042 0x18ec11d880a8053) (w 0xa4010810100aa 0xa652c80ce8043 0xd602a863b02ad 0xa601480c1019d)))) (q (q (q (w 0x17fc247847b02f5 0x1b1402a863b06fa 0x10d4134894d044a 0x894380806304fe) (w 0x19e47e844e80c7 0x16ba038c24110a5 0x1f408b880b0ffa 0x6943fe8586811b)) (q (w 0x1f41198545020a 0xdcc0768228811f 0x161c03a8b07009a 0x6940828179029a) (w 0x174080808d00fa 0x8403e808f024a 0xe040a140b18002 0x160c03a89f90a8e))) (q (q (w 0x1f40d2810502f2 0x494047805d0202 0x2c4046889300fa 0xa2046c0010042) (w 0x43c06e40298466 0xbc08f80a902d2 0x24c0d281050b0e 0x4046802900fa)) (q (w 0x6c3dc408d8042 0x109c3f68885114a 0x2c1c0ce8a270856 0x89439980a702f2) (w 0x6000808d02ce 0x53407389450099 0x18ec0978b5f14d2 0x840b3800100aa))))))) (q (q (q (q (q (q (w 0x604680d7011a 0xc34267816b0129 0x1d406d809e8037 0x12c4168836f0832) (w 0xc0d381930852 0x4b4525800107a6 0x86023809e8007 0x202c046c07502b2)) (q (w 0x118a001c0010006 0xb641b782430852 0x4001808b1496 0x1f404c812c8007) (w 0x121c25b879c811f 0xf4c0d38013135a 0x6f40858113020e 0x30404780390336))) (q (q (w 0xc11980011496 0x3e078800e8007 0x3a010c0750041 0x4a400080b3011a) (w 0xe00180070336 0x5443b780ff0ee5 0x56402388e502b6 0xb7c02082b0800f)) (q (w 0x121c0d984628073 0x20ec04580388083 0x174369814d0236 0x4020804b02de) (w 0x67c09e80fa8073 0x48c01780928083 0xbe03e81a50082 0x522020c09d0235)))) (q (q (q (w 0x1b4c020805d83b2 0x202a047c003005e 0x5b4047846900ca 0x1b4c020807f0292) (w 0x3a020c003005e 0x127402081290166 0x1740008003029a 0xbc02080051512)) (q (w 0x292a001c0030072 0x162f684cb0066 0x1407b810504cd 0x6942a281130ffa) (w 0x16119807d0052 0x22f40c3845f1419 0x5141e18a14801f 0x3a014c2690c2e))) (q (q (w 0x564029802900ea 0x19b40bc81ab1496 0xc000816700aa 0x25b401b8a30801f) (w 0x22c05780c70b0a 0x3c1cc839109e6 0x4a40008003000a 0x39c5af400f82ce)) (q (w 0x14003402994d2 0x6d403382690c2e 0x840144007800a 0x59c007800702b2) (w 0x400180050252 0x87c22f8254800b 0x19b410781870292 0x4002808d00aa))))) (q (q (q (q (w 0x2403b813e800b 0x1e04e807d029a 0xb0c08480590059 0x1345d78071013e) (w 0x8943908179029a 0xc0028159000e 0x185c05f40038002 0x59c014807504d2)) (q (w 0x1f40948003029a 0x1a0c24f4003800a 0xc0a4821f00aa 0x740004003800a) (w 0x1d82000c0030202 0x34c36540038c5e 0x185c09480b30956 0x42e1804d04d2))) (q (q (w 0x11441dd825a800b 0x9a4582804d05d6 0x5fc0028148800f 0x66c0ca8012800b) (w 0x140008119037a 0x6dc0de82fe800b 0x400281c68013 0x3e280836e800b)) (q (w 0xd2004c0090291 0x40400080138b86 0x231c1e44001800a 0x10ec4c8820508c2) (w 0x244055400584fe 0x4243a1401d8086 0xd1c00e8c3313fa 0x126c1b980310602)))) (q (q (q (w 0x185c0d5839313f2 0x89438082690d2e 0x861cd86e0803b 0x289c23c8a15057d) (w 0x84619802982b2 0x185c399801d1496 0x12ac0d58269044a 0x4440308179008a)) (q (w 0x6d40008233026e 0xe6c0a3401d82ce 0x40c035804b06e6 0xa40a3402182f2) (w 0x1ac02583731866 0x6d40bc81030356 0x89439982690c2e 0x40c7801d0042))) (q (q (w 0x289c21e401d82ce 0xe4c02d815513f2 0x56c0bc82250e66 0x289a010c23318f2) (w 0x185c0bc8c3313f2 0xa4112873304d2 0x185c0bc81ab1866 0x84112873304d2)) (q (w 0x860da823318f2 0x340108195012d 0x360b38001003a 0xfb40158c4d1895) (w 0x222c5ea813a803b 0x56c0d58155003a 0x53c002401d8002 0x740024021836a)))))) (q (q (q (q (q (w 0x59c0068021036a 0x8cc46640058002 0x21fa006c00502ce 0x30a200ec0ff03c6) (w 0x8645788b516de 0x7436f846b032d 0x2dc10f83a10042 0x59c0bc819b0292)) (q (w 0x282413f8907000a 0x16000800d048a 0x50a006c1fd04a9 0x17a00ec09f00ae) (w 0x2f1c14a814f0092 0x1dcc0aa839d137e 0x6c402f402190c6 0x2f1c1ce89bf0346))) (q (q (w 0x117c1784029829e 0x1d8c1ba876502b2 0x9144a784bd0052 0x7a406f82528057) (w 0x2244c881550f06 0xa417c802a805b 0x1ec010802d097a 0x253c09d80750112)) (q (w 0xae0008191048a 0x862a383950041 0x22403d802d0642 0x15142a0817900ea) (w 0xac0b181b5003a 0x6b429480010322 0x89439982690c2e 0x292015c245129e)))) (q (q (q (w 0x143410d80a10146 0x6bc44587b10ed6 0x92c0ac814b02aa 0x27c1008205177a) (w 0x89439082690c4e 0xa2017c27f0876 0x1ec42d876b097a 0xa600080750112)) (q (w 0xbc0da84810a81 0xac45785ab0052 0x6b400082250e66 0x1452581670466) (w 0x185c183801c8053 0x7613f843b04d2 0xae1118259049d 0x7040dc832f00dd))) (q (q (w 0x133c16e818d007e 0x241c3f688a5116a 0x253c0c8802b04fe 0x138c0b9402f848a) (w 0x133c6148183031a 0x39407481c10372 0x27c183813b003a 0xac13f89070876)) (q (w 0xc6122894f0322 0x164c025821f0205 0xdcc1ce84cf030a 0xe441598731014e) (w 0x9a44a380bd1202 0x914504827f120e 0x1f1c12440338002 0x32c221832903d6))))) (q (q (q (q (w 0x215c267822d031a 0x1ec019885d0046 0xc403a80850112 0x241c015802f0b56) (w 0x914504894f04fe 0xf02011c0010322 0x1b9c37586a3079a 0xf6c1ef82ed0a36)) (q (w 0x92c1268563035e 0x16ac11287210312 0x6a40d7402f81d2 0x80c10280cb04ba) (w 0x394074802f0056 0x185c04f86cb0286 0x10ec112872104d2 0x1f74122894f04fe))) (q (q (w 0xae2d588a9112a 0x1dac480839d0921 0x1d4044807b10b6 0x401188af0056) (w 0x59c00280290ae2 0x2d241ce8184800b 0x12011c36f06e6 0x56c05340058166)) (q (w 0xb9c03440298eda 0x37c43a876a8057 0x1ada017c14112e2 0xc0443e839508f2) (w 0x15143f887b10a8e 0x216c0c581790a82 0x40400088af016a 0x82018c233000a)))) (q (q (q (w 0x62c0bc85410fe2 0x64436a804d005a 0x253c11287330466 0x1d44b880b5048a) (w 0xc413486170286 0x8600281010002 0x84119818b1199 0xba010c167000a)) (q (w 0x40400082690c2e 0x1d4c2898068805b 0x29c1ce8c2905ba 0x24040c883910e62) (w 0x9fc48380bd0566 0x1a2017c0010322 0x1d4c61482dd0a22 0x13e2018c1910eda))) (q (q (w 0x1f9401d8a390056 0xce0c8827f120e 0xc40aa84670f21 0x9fc483802f0066) (w 0xb0c06f8971016a 0x185c0a1808100ea 0xb40c8810104d2 0xbe00080050042)) (q (w 0x1f1c614802b05b9 0xb40c8802f10ba 0xb0c05a827f120e 0x9a430b81430102) (w 0x400281010042 0xcd404f400582ce 0x2152015c0050043 0x13432f8079131e))))))))) (q (q (q (q (q (q (w 0x53c4a385c30f4a 0x218c4c8800504d2 0xac000808902ce 0x1dcc03c80248057) (w 0x170c02686cb00f6 0x9600082690c2e 0x2e4167816504d5 0x1c22882e50802)) (q (w 0x1341228a090242 0x2ec1528b0e805b 0xb40ad87530ec6 0x4d425e85c3009a) (w 0x9a400986170202 0x1d4012835109e2 0x8403d80850102 0x14a400081670056))) (q (q (w 0x7e4077402f800a 0x152434e81f106e6 0x14ca018c2250e02 0x40c180821f001a) (w 0x1d4000804b05de 0x91c38880550cda 0xbdc23a82ae801b 0x8b418285170186)) (q (w 0x56c00182f90ec6 0x138c269800d005a 0xd4427880310a92 0x89439980850102) (w 0x91c38882451412 0x4d403d80290202 0x8401785c30026 0x140b3802b004a)))) (q (q (q (w 0x2bc41dc40038002 0xc487815b111e 0x842e18013026a 0xe002802b0002) (w 0x361ce800f178d 0x1ec00683590ec9 0x27a006c09f00ea 0x161c0ad85010272)) (q (w 0x134076800d0732 0x4002802b0b86 0xaec011400d8006 0x1c362807500f6) (w 0x1340768225013e 0x3f43b140078b86 0xdb40ad87510602 0x54c056807500f6))) (q (q (w 0x170c026800d000e 0xac0b380010006 0x160e38003800a 0x2eba003c01900a9) (w 0x1ec55a400d829a 0x222c33f887c801f 0x222a009c8af004e 0x2ebc5a18019021a)) (q (w 0x154001814d009a 0x62011c0050002 0x1540118013001a 0x140b380030002) (w 0xc0038000801b 0x1c007809e800f 0x14000800d008e 0x222c07680068003))))) (q (q (q (q (w 0x1e0a58000800b 0x71c00280030375 0x36001814d009a 0x1340e383410009) (w 0x1c4fc8003029a 0x40ac800d02ce 0x2001c00b0003 0xa6c0004005853e)) (q (w 0x2e0088000800f 0x2006c0150001 0x1f0c000400f853a 0x4e41c80008023) (w 0x2c001800d0079 0x1404d8834802b 0x40405a40198002 0x20a4007800508d2))) (q (q (w 0x13c41640238002 0x423481010b86 0x82012c005001e 0x602010c00101c2) (w 0xdac191828f07ce 0x4541bd8377058e 0xc341ea8ab706c2 0x185c062894d01da)) (q (w 0x441348697160a 0x1d440540278026 0x210c41680270053 0x20c4010812b0b86) (w 0x43458829004a 0x3400580150006 0x9602880008043 0x9a44a68ab70039)))) (q (q (q (w 0x20d400c883106fa 0x8441f868b1052 0x34001800b0002 0x5e0ad8016803b) (w 0x74001800101e6 0x8441f868b01c2 0x34001800b0002 0x6455b8830803b)) (q (w 0x66000883506fa 0x441a801f12ed 0x50421f830e803f 0x20c42ff849b00c6) (w 0x253400c8083003e 0x20d41be82690c2e 0x4ac421868b1052 0x40098011003a))) (q (q (w 0x6600680030016 0x11a40808073002d 0x3c00280030002 0x11c21c8a18802f) (w 0x9c416809f01b6 0x6c0a6401f8002 0x9a44a6882d00da 0x210c18682470e22)) (q (w 0xc5a00dc0010256 0x3b416280d5050e 0x7c04180870036 0x5c418812b1086) (w 0x6400080110026 0x20fc3458829003a 0x2c00680010042 0x5840a640038006)))))) (q (q (q (w 0x3441682690c2e 0x46000800b802a 0x11a2009c0150051 0x16002800f046e) (w 0x5e00080e10021 0x71c39781010335 0xc3412b883f01da 0x9a430b80231062)) (q (w 0x9442180e1002e 0x400a800d1052 0x340098010801b 0x213c08080088023) (w 0x27240e382bd12aa 0x2adc12b8373107e 0x1a5c0028831061a 0x441348617129a))) (q (w 0x94421800d0026 0x400a88290006 0x1d4007800706e2 0x6000800b0007) (w 0x80030159 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h31 h55 h59 h60 h61 h79 h80 h91 h94 h95 h96 h123 h124 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u80 Z1644 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u128 := (R u96 (R u94 (R u80 Z1648 80) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577961 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4027,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1153 u31 31) u55 55),Z2172,Z3317⟩,⟨⟨(R u15 Z314 15),Z4129,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u94 Z1535 94),Z2344,Z3633⟩,⟨Z618,Z1852,(R u123 Z2628 123),Z3826⟩,⟨(R u82 Z912 82),Z2021,(R (R Z2906 u119 119) u128 128),Z3927⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z1236 27),(R u60 Z2229 60),Z3363⟩,⟨⟨Z369,Z4147,Z369,Z369⟩,(R u98 (R u65 Z1695 65) 98),Z2380,Z3688⟩,⟨Z654,Z1892,Z2692,Z3858⟩,⟨(R Z967 u91 91),Z2052,(R u123 Z2953 123),Z3947⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4093,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u94 (R u82 Z1319 82) 94),(R Z2270 u124 124),Z3495⟩,⟨(R u65 Z443 65),Z1753,(R Z2459 u16 16),Z3741⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z1039,Z2086,(R u127 (R u123 Z3056 123) 127),Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4111,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1447,(R Z2324 u111 111),Z3560⟩,⟨(R u15 Z519 15),Z1799,(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),Z2787,Z3907⟩,⟨Z1075,(R u34 Z2122 34),(R Z3198 u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2193 u59 59),Z3323⟩,⟨⟨(R u15 Z320 15),Z4134,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 (R u94 Z1541 94) 96),Z2357,Z3641⟩,⟨(R u15 Z622 15),Z1860,(R u123 Z2640 123),Z3830⟩,⟨(R u27 Z922 27),Z2030,(R (R Z2911 u88 88) u128 128),Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1247 27),Z2236,Z3434⟩,⟨⟨(R u80 Z388 80),Z4153,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u98 Z1731 98),(R u63 Z2390 63),Z3716⟩,⟨(R Z666 u79 79),Z1900,Z2700,Z3862⟩,⟨(R u18 Z983 18),Z2056,Z2965,Z3951⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u27 Z1344 27),Z2283,Z3517⟩,⟨(R u65 Z452 65),Z1765,(R u80 Z2479 80),Z3760⟩,⟨(R u80 Z814 80),(R u98 Z1942 98),Z2755,Z3884⟩,⟨Z1048,Z2093,(R u60 Z3084 60),Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R u27 (R u15 Z529 15) 27),(R u34 Z1810 34),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2005 u111 111) u119 119),Z2794,Z3911⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),(R u94 Z3221 94),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4053,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1185,(R u123 Z2199 123),Z3331⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,Z1659,Z2362,Z3661⟩,⟨(R u15 Z631 15),Z1868,Z2653,Z3835⟩,⟨(R u27 Z935 27),Z2041,(R (R Z2933 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1268,Z2245,Z3460⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u98 Z1737 98),(R u63 (R u15 Z2398 15) 63),Z3722⟩,⟨(R u94 (R u80 Z700 80) 94),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u82 Z1012 82),Z2063,(R u60 Z2977 60),Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4103,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2299 u61 61),Z3536⟩,⟨Z472,Z1777,Z2511,Z3764⟩,⟨(R u80 Z818 80),Z1958,Z2763,Z3896⟩,⟨Z1063,Z2102,(R u60 Z3089 60),Z3998⟩⟩,⟨⟨⟨Z262,Z4120,Z262,Z262⟩,(R u94 Z1481 94),Z2332,Z3591⟩,⟨Z547,(R u98 Z1827 98),Z2594,Z3805⟩,⟨(R u18 Z894 18),(R (R Z2010 u111 111) u119 119),Z2859,Z3915⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2145 98),(R u63 Z3235 63),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1192,(R Z2218 u111 111),Z3339⟩,⟨⟨(R Z347 u79 79),Z4143,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2367,Z3682⟩,⟨Z643,Z1877,(R u60 Z2665 60),Z3841⟩,⟨Z949,Z2045,(R u123 Z2940 123),Z3941⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R Z1285 u91 91),Z2256,Z3465⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u98 (R Z1745 u66 66) 98),Z2435,Z3735⟩,⟨(R u15 Z739 15),(R u34 Z1916 34),Z2733,Z3876⟩,⟨Z1027,Z2074,(R Z3013 u124 124),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4107,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u60 (R u27 Z1398 27) 60),Z2309,Z3542⟩,⟨(R Z510 u66 66),Z1790,Z2537,Z3774⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1979 u55 55),Z2779,Z3902⟩,⟨Z1070,Z2114,(R u60 (R Z3094 u59 59) 60),Z4003⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4125,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u96 (R u94 Z1529 94) 96),Z2339,Z3596⟩,⟨(R Z590 u16 16),(R u98 Z1838 98),(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨(R u82 Z903 82),Z2016,(R Z2881 u55 55),Z3921⟩,⟨Z1132,(R u98 Z2157 98),(R u63 Z3267 63),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2179,Z3318⟩,⟨⟨(R u15 Z315 15),Z4130,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u94 Z1536 94),Z2345,Z3635⟩,⟨(R u15 Z619 15),Z1854,(R u123 Z2629 123),Z3827⟩,⟨(R u82 Z914 82),Z2025,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1239 27),Z2230,Z3385⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,(R u34 Z1719 34),Z2381,Z3697⟩,⟨Z663,Z1893,(R Z2695 u124 124),Z3859⟩,⟨Z970,Z2053,(R u123 Z2954 123),Z3948⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u82 Z1322 82),(R Z2273 u124 124),Z3496⟩,⟨(R u65 Z446 65),Z1754,(R Z2460 u16 16),Z3756⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨Z1043,Z2088,(R u127 (R u123 Z3061 123) 127),Z3990⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4113,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1464,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨(R u27 Z522 27),(R u34 Z1800 34),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z2788,Z3908⟩,⟨Z1076,(R u34 Z2125 34),(R (R Z3199 u30 30) u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2195 u59 59),Z3325⟩,⟨⟨Z323,Z4135,Z323,Z323⟩,(R u96 (R u94 Z1542 94) 96),Z2358,Z3642⟩,⟨Z625,Z1862,(R Z2643 u119 119),Z3831⟩,⟨Z924,Z2031,Z2912,Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1248 27),(R u60 Z2240 60),Z3445⟩,⟨⟨(R Z402 u88 88),Z4154,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u98 Z1732 98),(R u63 (R u15 Z2392 15) 63),Z3718⟩,⟨Z671,Z1901,Z2706,Z3863⟩,⟨(R u18 Z985 18),Z2057,(R u60 Z2966 60),Z3952⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,(R u27 Z1349 27),Z2285,Z3522⟩,⟨Z455,Z1766,(R (R Z2482 u111 111) u128 128),Z3761⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1943 98),Z2757,Z3885⟩,⟨Z1051,Z2096,(R u60 Z3085 60),Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4117,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3578⟩,⟨(R u15 Z530 15),(R u34 Z1811 34),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z2802,Z3912⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),(R u94 Z3222 94),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,(R u123 Z2204 123),Z3333⟩,⟨⟨Z336,Z4140,Z336,Z336⟩,(R u34 (R u1 Z1663 1) 34),Z2363,Z3665⟩,⟨(R u15 Z632 15),Z1872,(R u60 Z2655 60),Z3837⟩,⟨Z936,Z2042,(R (R Z2934 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1280,Z2250,Z3462⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u98 Z1739 98),(R u63 Z2399 63),Z3724⟩,⟨(R u94 (R u80 Z713 80) 94),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨(R (R Z1021 u88 88) u92 92),Z2064,(R u60 Z2978 60),Z3956⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2300 u61 61),Z3538⟩,⟨Z486,Z1778,Z2512,Z3765⟩,⟨(R u96 (R u80 Z819 80) 96),Z1962,Z2767,Z3898⟩,⟨Z1064,Z2103,(R u60 Z3090 60),Z3999⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4121,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1499 u95 95) u125 125),Z2333,Z3593⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1828 98),Z2597,Z3806⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2871,Z3917⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1198,Z2223,Z3341⟩,⟨⟨(R Z348 u79 79),Z4144,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u98 (R u65 Z1689 65) 98),Z2368,Z3683⟩,⟨Z650,Z1880,Z2670,Z3848⟩,⟨Z950,Z2046,(R u123 Z2941 123),Z3942⟩⟩,⟨⟨⟨Z146,Z4090,Z146,Z146⟩,Z1288,Z2258,Z3467⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1746,Z2446,Z3737⟩,⟨(R u15 Z742 15),(R u34 Z1917 34),Z2736,Z3877⟩,⟨Z1032,Z2076,(R Z3015 u124 124),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4108,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u27 Z1402 27),Z2311,Z3543⟩,⟨Z512,Z1791,Z2538,Z3784⟩,⟨(R u96 (R u80 Z823 80) 96),Z1980,Z2781,Z3904⟩,⟨Z1071,Z2115,(R u60 (R Z3096 u59 59) 60),Z4004⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 (R u94 Z1530 94) 96),Z2341,Z3613⟩,⟨(R u80 Z592 80),(R u98 Z1839 98),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u82 Z906 82),Z2017,(R Z2883 u55 55),Z3922⟩,⟨Z1135,(R u98 Z2160 98),(R u63 (R u60 Z3269 60) 63),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1155 u31 31) u55 55),Z2185,Z3319⟩,⟨⟨(R u15 Z317 15),Z4132,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u96 (R u94 Z1538 94) 96),Z2348,Z3637⟩,⟨(R u15 Z620 15),Z1855,Z2630,Z3828⟩,⟨(R u82 (R Z916 u66 66) 82),Z2027,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,(R u60 Z2233 60),Z3392⟩,⟨⟨(R Z375 u16 16),Z4151,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u34 (R Z1729 u2 2) 34),(R u63 Z2385 63),Z3703⟩,⟨Z664,Z1894,(R Z2697 u124 124),Z3860⟩,⟨(R u18 Z972 18),Z2054,Z2958,Z3949⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4095,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2274 u124 124),Z3500⟩,⟨(R u65 Z449 65),Z1763,(R u80 Z2474 80),Z3758⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨Z1044,Z2089,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z3992⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨(R u27 (R u15 Z524 15) 27),(R u34 Z1801 34),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R u18 (R u1 Z838 1) 18),Z1988,Z2789,Z3909⟩,⟨(R u18 Z1077 18),(R u34 Z2126 34),(R (R Z3200 u30 30) u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2196 u59 59),Z3327⟩,⟨⟨Z330,Z4136,Z330,Z330⟩,(R u94 Z1545 94),Z2359,Z3644⟩,⟨Z628,Z1866,Z2647,Z3832⟩,⟨(R u27 Z926 27),Z2039,Z2921,Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1251 27),Z2241,Z3452⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,(R u98 Z1735 98),(R u63 Z2394 63),Z3719⟩,⟨(R (R Z694 u16 16) u30 30),Z1903,Z2707,Z3864⟩,⟨(R u82 Z999 82),Z2059,(R u60 Z2968 60),Z3953⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4101,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u27 Z1355 27),Z2294,Z3524⟩,⟨Z460,Z1768,Z2488,Z3762⟩,⟨(R u80 Z816 80),(R u98 Z1948 98),Z2761,Z3886⟩,⟨Z1053,Z2097,(R u60 Z3086 60),Z3996⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,(R u94 Z1478 94),Z2330,Z3579⟩,⟨(R u27 (R u15 Z531 15) 27),(R u34 Z1813 34),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2008 u111 111) u119 119),Z2804,Z3913⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2134 34),(R u94 Z3223 94),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1188,(R u123 Z2210 123),Z3335⟩,⟨⟨Z342,Z4141,Z342,Z342⟩,(R u34 (R u1 Z1666 1) 34),Z2364,Z3670⟩,⟨(R u15 Z633 15),Z1874,(R u60 Z2656 60),Z3839⟩,⟨(R u27 Z937 27),Z2043,(R (R Z2935 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1282 u91 91),Z2253,Z3463⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u98 Z1740 98),(R u63 (R u15 Z2401 15) 63),Z3729⟩,⟨(R u15 Z735 15),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨Z1023,Z2065,Z2990,Z3957⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4105,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2302 u61 61),Z3539⟩,⟨Z498,Z1779,Z2513,Z3771⟩,⟨(R u96 (R u80 Z820 80) 96),Z1965,Z2768,Z3899⟩,⟨Z1065,Z2106,(R u60 (R Z3092 u59 59) 60),Z4000⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,(R u96 (R u94 Z1527 94) 96),Z2335,Z3594⟩,⟨Z565,(R u98 Z1836 98),Z2610,Z3808⟩,⟨(R u82 Z901 82),Z2013,Z2872,Z3918⟩,⟨Z1129,(R u98 Z2151 98),(R u63 (R u60 Z3265 60) 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1208 u32 32),Z2224,Z3343⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R u98 (R u65 Z1692 65) 98),Z2369,Z3684⟩,⟨Z651,Z1881,Z2679,Z3849⟩,⟨Z962,Z2047,Z2946,Z3943⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u18 Z1290 18),Z2262,Z3488⟩,⟨(R u65 Z437 65),Z1751,Z2456,Z3738⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1918 34),Z2745,Z3878⟩,⟨Z1037,Z2077,(R Z3017 u124 124),Z3982⟩⟩,⟨⟨⟨Z218,Z4109,Z218,Z218⟩,(R u60 (R u27 Z1403 27) 60),Z2320,Z3545⟩,⟨(R u15 Z513 15),Z1795,Z2539,Z3786⟩,⟨(R u80 (R Z825 u79 79) 80),(R Z1982 u55 55),Z2782,Z3905⟩,⟨Z1072,Z2117,Z3177,Z4005⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4127,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u94 Z1532 94),Z2342,Z3620⟩,⟨(R u80 Z596 80),(R u98 Z1841 98),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u82 Z907 82),Z2019,(R Z2884 u55 55),Z3924⟩,⟨Z1141,Z2166,(R u63 (R u60 Z3270 60) 63),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,(R Z2191 u59 59),Z3321⟩,⟨⟨(R u15 Z318 15),Z4133,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u96 (R u94 Z1539 94) 96),Z2356,Z3639⟩,⟨(R u15 Z621 15),Z1856,(R u123 Z2634 123),Z3829⟩,⟨Z917,Z2028,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨Z113,Z4079,Z113,Z113⟩,Z1245,(R u60 Z2235 60),Z3397⟩,⟨⟨Z376,Z4152,Z376,Z376⟩,(R u98 Z1730 98),(R u63 Z2388 63),Z3706⟩,⟨(R Z665 u79 79),Z1898,(R Z2699 u124 124),Z3861⟩,⟨(R u18 Z981 18),Z2055,(R Z2963 u125 125),Z3950⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4096,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u27 Z1343 27),Z2276,Z3505⟩,⟨(R u65 Z450 65),Z1764,(R u80 Z2476 80),Z3759⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1938 98),Z2753,Z3883⟩,⟨Z1046,Z2091,(R u60 Z3082 60),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2327 u125 125),Z3575⟩,⟨(R u15 Z525 15),(R u34 Z1802 34),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,Z2793,Z3910⟩,⟨(R u18 Z1082 18),(R u34 Z2128 34),(R (R Z3201 u30 30) u61 61),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1181 u95 95) u119 119),Z2198,Z3328⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,(R u94 Z1551 94),Z2361,Z3651⟩,⟨(R u15 Z630 15),Z1867,(R u60 Z2652 60),Z3833⟩,⟨(R u27 Z934 27),Z2040,Z2922,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1260,(R u60 Z2242 60),Z3456⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u98 Z1736 98),(R u63 Z2396 63),Z3721⟩,⟨(R (R Z695 u16 16) u30 30),Z1905,(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R u82 Z1000 82),Z2060,(R u60 Z2969 60),Z3954⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4102,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2297 u61 61),Z3525⟩,⟨Z471,Z1769,Z2499,Z3763⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1950 98),Z2762,Z3895⟩,⟨Z1058,Z2100,(R u60 Z3087 60),Z3997⟩⟩,⟨⟨⟨Z261,Z4119,Z261,Z261⟩,(R u94 Z1479 94),Z2331,Z3589⟩,⟨Z542,(R u98 Z1826 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),Z2805,Z3914⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4056,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1189,(R u123 Z2212 123),Z3337⟩,⟨⟨Z345,Z4142,Z345,Z345⟩,(R u34 (R u1 Z1668 1) 34),Z2365,Z3680⟩,⟨(R u15 Z634 15),Z1875,(R u60 Z2664 60),Z3840⟩,⟨Z940,Z2044,(R (R Z2938 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,(R Z1283 u91 91),Z2254,Z3464⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u98 Z1742 98),(R u63 (R u15 Z2402 15) 63),Z3733⟩,⟨(R u15 Z737 15),(R u34 Z1912 34),Z2732,Z3875⟩,⟨Z1025,Z2070,Z2997,Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u27 Z1397 27),Z2307,Z3540⟩,⟨(R Z506 u66 66),Z1789,Z2525,Z3773⟩,⟨(R u80 Z821 80),Z1971,Z2778,Z3900⟩,⟨Z1069,Z2109,(R u60 (R Z3093 u59 59) 60),Z4002⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4124,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u96 (R u94 Z1528 94) 96),Z2337,Z3595⟩,⟨(R Z588 u16 16),(R u98 Z1837 98),(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨(R u82 Z902 82),Z2014,(R Z2880 u55 55),Z3920⟩,⟨Z1130,(R u98 Z2154 98),(R u63 Z3266 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,Z2228,Z3359⟩,⟨⟨Z365,Z4146,Z365,Z365⟩,(R u98 (R u65 Z1694 65) 98),Z2371,Z3686⟩,⟨Z653,Z1886,Z2680,Z3854⟩,⟨(R Z965 u91 91),Z2051,(R u123 Z2952 123),Z3945⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,(R u18 Z1303 18),Z2267,Z3489⟩,⟨(R u65 Z440 65),Z1752,(R Z2458 u16 16),Z3739⟩,⟨(R (R u15 Z746 15) u16 16),(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨Z1038,Z2083,(R u127 (R u123 Z3055 123) 127),Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4110,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u60 (R u27 Z1404 27) 60),(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨(R u27 (R u15 Z518 15) 27),Z1796,Z2541,Z3787⟩,⟨Z830,(R Z1983 u55 55),Z2783,Z3906⟩,⟨Z1074,(R u34 Z2119 34),Z3194,Z4006⟩⟩,⟨⟨⟨Z310,Z4128,Z310,Z310⟩,(R u94 Z1533 94),Z2343,Z3632⟩,⟨(R Z615 u92 92),Z1850,(R u123 Z2622 123),Z3823⟩,⟨(R u82 Z909 82),Z2020,Z2897,Z3926⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,(R u63 Z3272 63),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
