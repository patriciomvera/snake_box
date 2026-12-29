import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569485 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126453501706256) (lf 141838208024582) (lf 141838208024582)) (lf 128654538793098) (lf 120410953392339) (lf 64329148424243)) (node (node (lf 114910844690577) (lf 131954281152576) (lf 114910844690577) (lf 114910844690577)) (lf 11289920815357093109778) (lf 8120901705) (lf 16980541676)) (node (lf 720660063086346376) (lf 1414163272302936090) (lf 5973352481) (lf 3457327)) (node (lf 106113677893777) (lf 14564270279) (lf 1630362445917274154) (lf 3375457))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 7852466261) (lf 68727597867123)) (node (node (lf 12013707411) (lf 133055269191766) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 50033349713947) (lf 1056833)) (node (lf 6107389979) (lf 68723570860061) (lf 57731273482279) (lf 3506491)) (node (lf 56628540203047) (lf 129207314768011) (lf 1941613) (lf 3309929))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 1761367) (lf 139104933028053)) (node (node (lf 1677910035) (lf 136355146301546) (lf 1677910035) (lf 1677910035)) (lf 1396146674501730326) (lf 999920078253801626) (lf 3162383)) (node (lf 51131384569883) (lf 1581232) (lf 1044962122311188646) (lf 3227973)) (node (lf 1035923583082487942) (lf 14832771277) (lf 131957302051020) (lf 3391859))) (node (node (node (lf 9887797121270329483274) (lf 138550679928886) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 864788446912512144) (lf 122609976631447) (lf 136905641238745)) (node (lf 118207768879239) (lf 35737953542169) (lf 121510733455517) (lf 3473695)) (node (lf 1318945) (lf 1468220762355195910) (lf 136904835915977) (lf 3260753)) (node (lf 1400875) (lf 131955422757064) (lf 13577380161132188991536) (lf 3539325)))) (node (node (node (node (lf 9799024774) (lf 136349106503696) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 133605361377491) (lf 1666395641519685682)) (node (node (lf 936845490254913676) (lf 1753174) (lf 936845490254913676) (lf 936845490254913676)) (lf 102816485367955) (lf 136903762043093) (lf 3129472)) (node (lf 972865490711134344) (lf 12550815914) (lf 1585337443484827680) (lf 3309875)) (node (lf 105563922071696) (lf 15638143177) (lf 131407546245291) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 102265050841116) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688294) (lf 7852433429) (lf 68727329415221)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 1558295504352788506) (lf 3227907)) (node (lf 120407060603027) (lf 68723839311901) (lf 1612345848116068390) (lf 3309885)) (node (lf 10847144912192706764806) (lf 5436448843) (lf 68726792478797) (lf 3457387))) (node (node (node (lf 352267) (lf 133052584837166) (lf 352267) (lf 352267)) (lf 62126769446953) (lf 47834326425623) (lf 1117027414004367540)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 12282380454) (lf 6241869909) (lf 3211543)) (node (lf 121506840682651) (lf 630857) (lf 66528037642343) (lf 3162439)) (node (lf 3825541159) (lf 14832738445) (lf 16175194343) (lf 3277173))) (node (node (node (lf 112159850864778) (lf 119859250413626) (lf 112159850864778) (lf 112159850864778)) (lf 1080969475564830864) (lf 999917878962176150) (lf 136905574121688)) (node (lf 819738705199775878) (lf 66524816023577) (lf 139103053717661) (lf 3195173)) (node (lf 2214797329) (lf 127008023044231) (lf 136905372803241) (lf 3293523)) (node (lf 32438747488267) (lf 1728595) (lf 132507192107217) (lf 3441023)))) (node (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 7315365933) (lf 981902380739747986) (lf 134706483585203)) (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 136903762043033) (lf 8658067569)) (node (lf 1946378251) (lf 102816283967642) (lf 194621209362531) (lf 3506487)) (node (lf 160532187676712) (lf 1663051) (lf 131407411962027) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 119857237147676) (lf 110512261111943) (lf 110512261111943)) (lf 130853629149350) (lf 14295916693) (lf 13724936101522781667380)) (node (node (lf 10182981059645284720658) (lf 138553095848026) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 134152566751380) (lf 121510733439131) (lf 3326211)) (node (lf 120409073868947) (lf 1581121) (lf 131407277777095) (lf 3408193)) (node (lf 100616656707719) (lf 7315529805) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 5033517067) (lf 105565330604086) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 1540278906820018198) (lf 66528306077785)) (node (lf 3691175943) (lf 100617260679318) (lf 68725718605853) (lf 3277083)) (node (lf 990879889489084564) (lf 1679561) (lf 66527500754985) (lf 3162443)) (node (lf 7046897705) (lf 5436448785) (lf 16040911023) (lf 3375481))) (node (node (node (lf 385041) (lf 133053390143546) (lf 385041) (lf 385041)) (lf 63225878454323) (lf 1777753) (lf 68727329235005)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 1135028616763703452) (lf 3326245)) (node (lf 270353) (lf 5436416071) (lf 1080992019110232232) (lf 3490135)) (node (lf 10994520702001000833034) (lf 63227623530515) (lf 132507057660081) (lf 83572547584016)))) (node (node (node (node (lf 4765048839) (lf 119856968712216) (lf 4765048839) (lf 4765048839)) (lf 3288719403) (lf 1744981) (lf 134156727763122)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 1089973376486105234) (lf 1117012018828214424) (lf 1056889)) (node (lf 3959644179) (lf 68723839311931) (lf 16242229475) (lf 3277113)) (node (lf 30239724216359) (lf 1486246156249423882) (lf 1071986469458690218) (lf 3506535))) (node (node (node (lf 110512261243017) (lf 133051376877596) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 16443482325) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 122610245001371) (lf 3514795)) (node (lf 981886983818403986) (lf 11806492703664571351072) (lf 131407143526567) (lf 3522881)) (node (lf 127005875364007) (lf 14027432139) (lf 139104396091627) (lf 3441009))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 122610110881991) (lf 13872528070710125199448)) (node (lf 84023517546404981246148614) (lf 35737953558553) (lf 6241755165) (lf 3522845)) (node (lf 270363) (lf 1630279) (lf 13282196226605859799080) (lf 3293515)) (node (lf 11879653513) (lf 7583965201) (lf 62129722695729) (lf 3219847))) (node (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 5973401625) (lf 14020102025498824769596)) (node (lf 119307817394327) (lf 32439015923739) (lf 14967062742) (lf 3162411)) (node (lf 4362346521) (lf 7047094345) (lf 59930565173323) (lf 3490139)) (node (lf 129205167055019) (lf 63228026183699) (lf 1085498367650955440) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 128655344099466) (lf 133605092925651) (lf 63228563054643)) (node (node (lf 792721505079361672) (lf 133053792796736) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619602099) (lf 5973286937) (lf 16980541660)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 1585337443753328720) (lf 3522863)) (node (lf 106113677861009) (lf 15638012103) (lf 1630361895557480490) (lf 3408225))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 131403519221931) (lf 5973385237) (lf 66528306159701)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 1558296054712647754) (lf 3162371)) (node (lf 50031738707987) (lf 68723839311925) (lf 56631493189671) (lf 3522875)) (node (lf 56628003266567) (lf 119860459298954) (lf 68727060930667) (lf 3342697))) (node (node (node (lf 106507) (lf 119858445107246) (lf 106507) (lf 106507)) (lf 35737416605713) (lf 48934106587207) (lf 139104933028021)) (node (node (lf 1677910023) (lf 138554169589866) (lf 1677910023) (lf 1677910023)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 1581216) (lf 1071984270166769830) (lf 3260741)) (node (lf 1035927981128999046) (lf 15906513101) (lf 138554371817676) (lf 3424627))) (node (node (node (lf 86321394720907) (lf 105565599039546) (lf 86321394720907) (lf 86321394720907)) (lf 1080969475564880040) (lf 118211661586583) (lf 136905574121688)) (node (lf 118209782161559) (lf 66524816023605) (lf 139103053766861) (lf 3490079)) (node (lf 2214830105) (lf 1468229558448218118) (lf 136904835915945) (lf 3342673)) (node (lf 32438747504683) (lf 114912656949392) (lf 13577380161132188794928) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 120410953375891) (lf 1666395090623021106)) (node (node (lf 936845490254913672) (lf 1785946) (lf 936845490254913672) (lf 936845490254913672)) (lf 133603213615283) (lf 119311441764505) (lf 1958111)) (node (lf 972865490711117960) (lf 12550815898) (lf 1859683) (lf 3326259)) (node (lf 105563922038928) (lf 14564270217) (lf 130307900334283) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 1071953480082866342) (lf 14564368595) (lf 68727597867093)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 122610379350227) (lf 3260675)) (node (lf 102814874558603) (lf 95507501207548606221221916) (lf 1612345298024710182) (lf 3326269)) (node (lf 100617059377319) (lf 6241755211) (lf 68726792478765) (lf 3539307))) (node (node (node (lf 614411) (lf 136351119769646) (lf 614411) (lf 614411)) (lf 62126769446929) (lf 1540279456911474758) (lf 1135041812513849524)) (node (node (lf 3691175955) (lf 136355683172466) (lf 3691175955) (lf 3691175955)) (lf 12282380438) (lf 6241869901) (lf 3375385)) (node (lf 121506840682645) (lf 696393) (lf 62129454243913) (lf 3211591)) (node (lf 7046766631) (lf 15906480269) (lf 16175194287) (lf 3309941))) (node (node (node (lf 112160656171146) (lf 126456320278586) (lf 112160656171146) (lf 112160656171146)) (lf 1466419) (lf 972895731106496662) (lf 16712007896)) (node (lf 963853893275631750) (lf 94298575369917379513745432) (lf 139103053652125) (lf 3227941)) (node (lf 4362346521) (lf 117661167575174) (lf 132506789159081) (lf 3342675)) (node (lf 58827831894059) (lf 50033618231379) (lf 132507192107185) (lf 3473791)))) (node (node (node (node (lf 581639) (lf 105563317338136) (lf 581639) (lf 581639)) (lf 7315234829) (lf 1089988771796639890) (lf 133605898215603)) (node (node (lf 3422740499) (lf 1982578) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 136903762026649) (lf 1056893)) (node (lf 3959660571) (lf 35738222026805) (lf 194621209395299) (lf 3522871)) (node (lf 1482921) (lf 58829979623499) (lf 131407411765419) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 14832836821) (lf 13724936103172250435636)) (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 121510733373595) (lf 3350935)) (node (lf 120409073868939) (lf 35738222010417) (lf 131407277777063) (lf 3440961)) (node (lf 127005875314855) (lf 5436448781) (lf 13429734148749316948012) (lf 3342701))) (node (node (node (lf 10403029131) (lf 1490998) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 122610110882003) (lf 66528306077753)) (node (lf 5838659591) (lf 35737953558581) (lf 8389369941) (lf 3326235)) (node (lf 990879889489084556) (lf 1745097) (lf 66528037642313) (lf 3195211)) (node (lf 11879653543) (lf 7583965257) (lf 1080995317913796782) (lf 3424633))) (node (node (node (lf 385035) (lf 136351925076026) (lf 385035) (lf 385035)) (lf 63225475784723) (lf 5973401685) (lf 68726792364093)) (node (lf 84628054252200188107210760) (lf 33539064487979) (lf 1135028616763637916) (lf 3162407)) (node (lf 532513) (lf 5973286983) (lf 1117020816129196200) (lf 3342681)) (node (lf 10994736874783114616842) (lf 63228026216531) (lf 1085498367919587536) (lf 85771570872336)))) (node (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 5973385299) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 1794139) (lf 8658034753)) (node (lf 6107127827) (lf 33539064504349) (lf 16242262243) (lf 3309881)) (node (lf 56628003282983) (lf 129207314784459) (lf 1071986469458493610) (lf 3539303))) (node (node (node (lf 900803498022609030) (lf 136349911810076) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695688745) (lf 14832803989) (lf 139104664576213)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 30239992635415) (lf 999920078253867210) (lf 3547567)) (node (lf 981886983818403978) (lf 11806492703664571285536) (lf 131407143297191) (lf 3547567)) (node (lf 127005338427527) (lf 14832738507) (lf 132507057873101) (lf 3457393))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 122610110881943) (lf 13872528070710125199416)) (node (lf 100615582834835) (lf 66524816023607) (lf 8389369885) (lf 3359007)) (node (lf 270359) (lf 56630687899719) (lf 136905372803303) (lf 3342667)) (node (lf 15637815465) (lf 12396716465226405969936) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 5436219409) (lf 119859653066816) (lf 5436219409) (lf 5436219409)) (lf 63225878437907) (lf 66526426882073) (lf 14020102025498287898684)) (node (lf 119307280507017) (lf 11584825526706189451290) (lf 6241853521) (lf 3244331)) (node (lf 4362346513) (lf 5436416009) (lf 59930565173291) (lf 3244381)) (node (lf 129204361715851) (lf 12470404365078758055954) (lf 1085497268139327664) (lf 1179664))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 118211795902611) (lf 1666395641519816786)) (node (node (lf 936836693155217544) (lf 136352327729216) (lf 936836693155217544) (lf 936836693155217544)) (lf 100617462112403) (lf 8120901657) (lf 16980476124)) (node (lf 972865490711134356) (lf 102816351084699) (lf 1585337443753328672) (lf 3162419)) (node (lf 88521156264080) (lf 14564335817) (lf 131407546245347) (lf 3440993))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 131403519221927) (lf 7852499029) (lf 66528306159669)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 3825639445) (lf 1558296054712647706) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 1612345848116297798) (lf 3178813)) (node (lf 56628540137479) (lf 128656552321162) (lf 62129722712141) (lf 3359083))) (node (node (node (lf 2885787659) (lf 126455514972206) (lf 2885787659) (lf 2885787659)) (lf 62126769446957) (lf 48934106587159) (lf 136905641074869)) (node (node (lf 3691192343) (lf 133057014022256) (lf 3691192343) (lf 3691192343)) (lf 100617327796375) (lf 999919527894007962) (lf 3178773)) (node (lf 85837127663781805736280076) (lf 12953452704) (lf 1071983720075411622) (lf 3293509)) (node (lf 1384489) (lf 14027432077) (lf 138554573168844) (lf 3473779))) (node (node (node (lf 112709673787531) (lf 1523770) (lf 112709673787531) (lf 112709673787531)) (lf 1080961229026295952) (lf 122609976533143) (lf 16712106216)) (node (lf 118209782145171) (lf 35737953443865) (lf 121510733389981) (lf 3522847)) (node (lf 4362346525) (lf 127008023060679) (lf 128108608430249) (lf 3162451)) (node (lf 58827026571307) (lf 131955422757008) (lf 13577380161131920359472) (lf 3383707)))) (node (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 3288702989) (lf 133605092909203) (lf 134706483716307)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619585683) (lf 136903762043081) (lf 1949918)) (node (lf 1269787) (lf 12550750362) (lf 63229100089443) (lf 3359031)) (node (lf 368681) (lf 15638012041) (lf 130307900334251) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 1277980) (lf 92919001325703) (lf 92919001325703)) (lf 130853696299178) (lf 14832804051) (lf 68727597867061)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 122610379350219) (lf 3285391)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 131407277777123) (lf 3350935)) (node (lf 96218610196615) (lf 7315497035) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 2885902347) (lf 138550143057966) (lf 2885902347) (lf 2885902347)) (lf 106114751783081) (lf 1540279456911474710) (lf 1135043461982617780)) (node (node (lf 5838659603) (lf 138554706460786) (lf 5838659603) (lf 5838659603)) (lf 100617260679318) (lf 8389369947) (lf 3490073)) (node (lf 720662262378037388) (lf 696397) (lf 62129454243881) (lf 3293511)) (node (lf 3825606697) (lf 1712209) (lf 16040943847) (lf 3342709))) (node (node (node (lf 139275) (lf 128655343566906) (lf 139275) (lf 139275)) (lf 32439284441139) (lf 999917878962077846) (lf 2072701)) (node (lf 963870385950048390) (lf 94300641405253634983526424) (lf 1135028616763703500) (lf 3260709)) (node (lf 270361) (lf 126457260597382) (lf 136904835670185) (lf 3359063)) (node (lf 58827026554891) (lf 63227757764691) (lf 132507057856721) (lf 3506559)))) (node (node (node (node (lf 2617434119) (lf 1245208) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 1089990970819895442) (lf 134156727894226)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 837769598330101906) (lf 136903761928345) (lf 8658067521)) (node (lf 6107144219) (lf 35738222026797) (lf 133606435250403) (lf 3178809)) (node (lf 1474728) (lf 58829979607051) (lf 129207851638955) (lf 3424615))) (node (node (node (lf 110511187435657) (lf 128653330300956) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 16443449557) (lf 139104933028083)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 31339772796967) (lf 122610245066955) (lf 3449251)) (node (lf 837755303000948874) (lf 35738221944865) (lf 128108608413863) (lf 3473729)) (node (lf 127004935774343) (lf 7315628109) (lf 13429788191944845393964) (lf 3285391))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 119311441748167) (lf 66528305946681)) (node (lf 5838921751) (lf 66524279136309) (lf 6241820701) (lf 3391773)) (node (lf 990878240020267148) (lf 1745101) (lf 66528037642281) (lf 3244363)) (node (lf 11342766217) (lf 5436416017) (lf 1974385) (lf 3449251))) (node (node (node (lf 385031) (lf 138550948364346) (lf 385031) (lf 385031)) (lf 32439284424723) (lf 5973401673) (lf 14020102025498824900700)) (node (lf 84122774184073) (lf 33539064487963) (lf 1135028616360984732) (lf 3211559)) (node (lf 4362346525) (lf 7047028807) (lf 1117024664621220008) (lf 3359067)) (node (lf 10994736881380184383498) (lf 50033618214931) (lf 1085498367919587504) (lf 95667175669776)))) (node (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 3154468903) (lf 6241820755) (lf 133605831098546)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 51133398278171) (lf 1056881)) (node (lf 3959644171) (lf 68723570860085) (lf 1892455) (lf 3359035)) (node (lf 56628540153895) (lf 120410282221707) (lf 1062978719843958954) (lf 3178857))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 16443416725) (lf 139104664576181)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 8191345281055680184474) (lf 3383707)) (node (lf 981886983751221386) (lf 11806492703664302850080) (lf 1071984270166999238) (lf 3178821)) (node (lf 127005875298439) (lf 15906480331) (lf 139104127639757) (lf 3482023))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 119311441649815) (lf 13872528070710125068344)) (node (lf 118207768879251) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3408159)) (node (lf 221207) (lf 56629748359175) (lf 132506789404873) (lf 3178833)) (node (lf 15637749897) (lf 132505178579089) (lf 62129454063665) (lf 3391869))) (node (node (node (lf 97317584773261) (lf 126456722931776) (lf 97317584773261) (lf 97317584773261)) (lf 11289668611578937106450) (lf 8120901717) (lf 139104664527069)) (node (lf 119307817394325) (lf 1414163272303001642) (lf 6241853473) (lf 3309867)) (node (lf 88521223381137) (lf 7047159881) (lf 1630362445917470794) (lf 3342685)) (node (lf 129205167022219) (lf 12470512451469814947858) (lf 1990771) (lf 117657408552976))))) (node (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 133605361361107) (lf 1666395641519816754)) (node (node (lf 936845489248239752) (lf 138551351017536) (lf 936845489248239752) (lf 936845489248239752)) (lf 133602945179827) (lf 103972048106303450790821912) (lf 139104597410012)) (node (lf 972861642219094152) (lf 102816283967642) (lf 1585337443753263136) (lf 3277107)) (node (lf 105563922071704) (lf 15638077641) (lf 131407546245323) (lf 3473761))) (node (node (node (lf 891803995751907463) (lf 100066027552796) (lf 891803995751907463) (lf 891803995751907463)) (lf 131403384971431) (lf 6241820693) (lf 68727329415253)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 1558296054712582170) (lf 3195139)) (node (lf 102814874558611) (lf 68723839311917) (lf 1612345848116297766) (lf 3277117)) (node (lf 10847144907794660253702) (lf 1679437) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 221195) (lf 131953073193006) (lf 221195) (lf 221195)) (lf 35737416572945) (lf 48934106488855) (lf 139104664330421)) (node (node (lf 5838675991) (lf 136355548954736) (lf 5838675991) (lf 5838675991)) (lf 100617260679318) (lf 1810525) (lf 3162391)) (node (lf 88521223397525) (lf 12953452704) (lf 1908841) (lf 3342661)) (node (lf 3288670247) (lf 15906611405) (lf 16175194347) (lf 3178869))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 1080969475564880016) (lf 999917878962176198) (lf 16712106200)) (node (lf 118209782145159) (lf 66524816023593) (lf 139103053766813) (lf 3178789)) (node (lf 270365) (lf 118210990497927) (lf 136905372803273) (lf 3277139)) (node (lf 58827831877675) (lf 131955422724240) (lf 132507192107241) (lf 3408255)))) (node (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 7315267629) (lf 133605361344659) (lf 134706483716275)) (node (node (lf 1543675923) (lf 1917034) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 119311441666201) (lf 8658067577)) (node (lf 1946378259) (lf 102816283967642) (lf 194620672491619) (lf 3424567)) (node (lf 434217) (lf 8560262142083443769480) (lf 130307900137643) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (lf 130853696299174) (lf 16443416787) (lf 13724918087124272185396)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 122610379350171) (lf 3293443)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 128108608643271) (lf 3375425)) (node (lf 127005338443943) (lf 6241787981) (lf 68727060930605) (lf 3244397))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 1540279456911376406) (lf 2039929)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 6241869853) (lf 3244315)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 66527500755017) (lf 3342663)) (node (lf 7046832169) (lf 7583965261) (lf 16040943791) (lf 3252619))) (node (node (node (lf 139271) (lf 131953878499386) (lf 139271) (lf 139271)) (lf 63225610018867) (lf 999917328870719638) (lf 68727329366077)) (node (lf 1253401) (lf 94300641436780481642561560) (lf 995415378645057692) (lf 3309861)) (node (lf 4362346513) (lf 1646665) (lf 1117024664621465800) (lf 3424599)) (node (lf 58827831861259) (lf 63228026200147) (lf 132507057856689) (lf 3539327)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 1089990970954113170) (lf 134156727894194)) (node (node (lf 3422773267) (lf 2064508) (lf 3422773267) (lf 3422773267)) (lf 1089971177462849682) (lf 977398781112287384) (lf 8658034801)) (node (lf 50031738724379) (lf 35738222026781) (lf 15705358563) (lf 3211577)) (node (lf 1368103) (lf 1486237360156401674) (lf 1071986469458690250) (lf 3457383))) (node (node (node (lf 110512261177481) (lf 131951865233436) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688749) (lf 14564368533) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 122610245066907) (lf 3482023)) (node (lf 981870491076804746) (lf 11806492703664571351088) (lf 131407143526599) (lf 3506497)) (node (lf 100617059360903) (lf 7315496973) (lf 13429788193594314162220) (lf 3375473))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 119311441748119) (lf 66527500640313)) (node (lf 47832446984199) (lf 35737953558569) (lf 8389369933) (lf 3490077)) (node (lf 990879889489035404) (lf 14228750536) (lf 13282196222757367775272) (lf 3260747)) (node (lf 15637749927) (lf 62127843385361) (lf 62129722695761) (lf 3187075))) (node (node (node (lf 1215997189231296518) (lf 1572928) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 63225878470707) (lf 8120901719) (lf 14020102025498824900668)) (node (lf 119307280507029) (lf 33539064422427) (lf 14967070935) (lf 3309863)) (node (lf 2214797329) (lf 5973352521) (lf 1925227) (lf 3391835)) (node (lf 102816082649227) (lf 63227757748243) (lf 1085498367919390896) (lf 100065222246416)))) (node (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 7852433491) (lf 2007157)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 51133398212635) (lf 8657969217)) (node (lf 6107127819) (lf 68723570860077) (lf 57731273482311) (lf 3391803)) (node (lf 30239724199943) (lf 129206375243915) (lf 1071985919098699946) (lf 3211625))) (node (node (node (lf 900812294652502150) (lf 1425454) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446959) (lf 9003002018649834406036) (lf 134706483601589)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 999920078253867162) (lf 3244301)) (node (lf 1286173) (lf 12953452704) (lf 1071984270166999206) (lf 3195205)) (node (lf 819750800968704134) (lf 13758980237) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 909820593553113227) (lf 136351656640566) (lf 909820593553113227) (lf 909820593553113227)) (lf 132504104607889) (lf 122609976631495) (lf 13872528070709319761976)) (node (lf 100615582834823) (lf 66524279136281) (lf 139103053766869) (lf 3440927)) (node (lf 157232310468630) (lf 56630687883271) (lf 132506789404841) (lf 3211601)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 13577380161132188991568) (lf 3416479))) (node (node (node (lf 114910844559501) (lf 128655746220096) (lf 114910844559501) (lf 114910844559501)) (lf 11289920813158069854226) (lf 5973385241) (lf 139104597410012)) (node (lf 119307817394313) (lf 1414163272303001626) (lf 6241787937) (lf 3326251)) (node (lf 106113677893785) (lf 14027399367) (lf 1630362445917470762) (lf 3318163)) (node (lf 102266259726474) (lf 12470512453668838203410) (lf 64329148555347) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd5a468c40908cd 0x1c440048d3870a 0x1b6e3f286da91ab 0x206a46bc15f0e5e) (w 0x236e2a488d9890a 0x207a46ec7e50e5d 0x57a46fc8c7090a 0x21cc0b988e18242)) (q (w 0x1aec39c48e3915e 0x236646c88b88e73 0x1ccc472c7d50fa5 0x23a619e865b11cf) (w 0x1ee63e987d50f71 0xd5a475c5150a79 0x1f543c248ed891e 0x14243e9c7d30f0b))) (q (q (w 0x23c60b9850891df 0x21aa479c5490cb1 0x1e0247ac8a70242 0x1f8c34448f78db6) (w 0x1f943e846bd8d7a 0x23ee3f2878091f3 0x1e0447ec7e50fc5 0x1424480c68911ff)) (q (w 0x1c763f2871c9207 0x241645a83d91001 0x6443a2877f0ddd 0x1e5a484c34f120f) (w 0x242e29587978d6e 0x1a2447ec8fd0fa1 0x1c32487c8f3121b 0x75c2ba48f991f2)))) (q (q (q (w 0x1f8c3f287b69223 0x1b92489c6890bca 0x1f3c3d749158d76 0x6442da86eb122f) (w 0x16d448b87409233 0x7e41184917869e 0x24760d0821e9237 0x43448fc1e10619)) (q (w 0x248e0db82ce9243 0x8fc19e492581be 0x24a63f68688924f 0x24ae34486bb0fdd) (w 0xc5c41b46e58dca 0x24be05f82ca925b 0x5de1ec81770a11 0x1792498c0e108d9))) (q (q (w 0x1edc19e85090cae 0x22499c72f0f02 0x1f5c38249358526 0x64413f86e70e0b) (w 0x24e616d82bc926f 0x19da19bc319066d 0x24ee347862d063a 0x24f611d85550bc1)) (q (w 0xdb249fc01d007d 0x1c74397494186fe 0xc6419c82fd1287 0x17ca4a2c69302e6) (w 0x6e429f49478b72 0x252e248866a9293 0x165a4a6c6350c31 0x159c331494f8b72))))) (q (q (q (q (w 0x254e3c5878892a3 0x255e28389558e6e 0x141a35ac6b50e1d 0x1f7c398470f91ee) (w 0x4b400449598fba 0x1f943ba495b8252 0x1c824aec7810eeb 0x1f7c38f495f8d72)) (q (w 0x1de24b0c6dd0e3f 0x256c434495f92be 0x49c095800892c7 0x1a224b1c96312cb) (w 0x24ac38947e98fd2 0x23b624588ec9257 0x4e2380c6b70e01 0x1c3209cc13b000e))) (q (q (w 0x23e4160413b8fca 0x25a609d872e92cf 0x1c424b5c26b05fd 0x25b637182c10d72) (w 0x1b7c4b7c7d50edd 0x1db63f2876c92e3 0x1c0a4b9c6b50dbd 0x138c1ab47038d76)) (q (w 0x215423b885e92eb 0x25e63b6878092ef 0x1b8a4bdc7df0fb9 0x124433346b98d72) (w 0x25f60eb81948dc7 0x64438b87d90dd1 0x25fe12681948e2f 0x1bb414086ad0e0d)))) (q (q (q (w 0x260639e834e8d5b 0x1ace0c886b30de1 0xa961a782a5120d 0x199a378c1f70461) (w 0x18e44be49078c6a 0xc224c1c6670cd6 0xcea4c2c30b00b2 0x102c234498792aa)) (q (w 0x262e0fc822a9313 0xd024c6c1f90b35 0x18d430b498f84aa 0x264e0dc822e9323) (w 0x1f7c3bb499584aa 0x1a5434788848eef 0x22ec2ad88c8932f 0x213412a88c89333))) (q (q (w 0x1a5c34f8884909b 0x227c2ad889a9337 0x1a8434c8884933b 0x6e42e88542933f) (w 0x268e0dc82309343 0x269645b83f3114d 0x269e18c83171079 0x1a2419d88dd0fc5)) (q (w 0x14a246ec3290fc7 0x1c5c17649a98a92 0x1bc634586f085db 0x8b24d5c2ab0179) (w 0x101423449ad83ee 0xe1c2b944058916 0x8ba4d7c5f70bea 0x20ca4d8c1ab049a)))))) (q (q (q (q (q (w 0x1fb24d9c86b0226 0x1a6446347ed8f16 0xa0c18449b58d3a 0x36c14682ca936f) (w 0xe141c485f89373 0x26f635b87ba9377 0x26fe42084771095 0x1e924e0c3c30b89)) (q (w 0x7ac18047a58fca 0x8cc11747e58642 0x1f0e3ea87c29387 0x20a4e2c12f0309) (w 0x256419c49c780aa 0x68445349c98cf2 0x1cbc19c49cb90ae 0x273e3eb86a2939b))) (q (q (w 0x27460c880010dce 0x19724e9c1e503da 0x1f7c3e049d5890a 0x275e397833a8f83) (w 0x276646082db10fd 0x1a8e35286a30001 0x197a352c6210c11 0x208a47cc2c111f2)) (q (w 0xc024edc2d905b6 0x96c1a049dd9286 0x1aee35d872293bf 0x2752391c6210cf1) (w 0x68429549d585be 0x278e18c887693c3 0xbfc4f2c71d0fb5 0x16402d859e93cf)))) (q (q (q (w 0x27ae2dc859893d3 0x19fa35bc6b70e69 0x78411849ed8c3e 0x1eea4f8c19713df) (w 0x187c34146b78d6e 0x27d61ec85e493e7 0x16e433f49f78a92 0x25d626f897493f3)) (q (w 0x102c26249fb8976 0x25a415f49fd8262 0x2806156868293ff 0x27b630285a113d9) (w 0x1ea2501c4c713e5 0x74c11647a98f7a 0x281e13b82fe940b 0x104a3d3c7df0f4d))) (q (q (w 0x17c42e04a09885e 0x282e127822e8be3 0x1a12506c50d0b05 0x1aec17e4a0f8b42) (w 0x284e0d082bc9423 0x1cf43b2c7d70ec9 0x1d463eb8750942b 0x178a50bc621112d)) (q (w 0x168c33d4a198466 0x287616f88849437 0x178a50fc4090989 0x1f543ca4a218b46) (w 0x1f56190882a8f2b 0x11ba4b3c9670cb5 0xd5a511c021004a 0x76c2b94a258866))))) (q (q (q (q (w 0xd5a513c5f30bee 0xb42514c4350716 0x143443f4a2b84d6 0x27b42be4a2d90fa) (w 0x151c30f8662945f 0x28ce0ed866a9463 0x1cf251ac1fb0461 0x1cf61a78001139e)) (q (w 0x273e2e885cf0a2d 0x28de136827513a1 0xb4251cc50b0c2d 0x151c3324a3b851e) (w 0xa3c1884a3d8a4e 0x290621a867e947f 0x221a01bc03706ad 0xdaa521c6930d42))) (q (q (w 0x261c2824a458702 0x13c41aa84f2930f 0x13ce1ec850889e3 0x11a23dfc78b0f7d) (w 0x23b44984a478812 0x292e21c86149493 0x198a526c407097e 0x11a2527c56d091a)) (q (w 0x642528c46f0702 0xf2404346ad8d5a 0x39c0044a538782 0x23dc2824a5581ca) (w 0xeec25f4a5782be 0xa3c30e4a59898a 0x297614282ca94b7 0x23f634488fd0cb9)))) (q (q (q (w 0x24042824a5f8c42 0x298e3bb87e694c3 0x1a4c26686890946 0x299e28a861494cb) (w 0xe924b0c9610601 0x29a625f84bb00b6 0x29ae34a83290671 0x29b615686110c91)) (q (w 0x182a537c3c70b85 0x1962538c58305f2 0x17d2539c5470c3e 0x168c2be4a7584b6) (w 0x29e62ad85f894ef 0x1cf253dc17f0685 0x1a221f5c3f507d6 0x1ef63de83f58fd6))) (q (q (w 0x197c11985470bf1 0x17ca3f5c2e9067a 0xab41844a6f94de 0x29fe47b850894fb) (w 0x197a540c11302bd 0x23be2a4848511de 0x8c2541c4cd094d 0x25742824a05940a)) (q (w 0x1cb43ad495d894a 0x2a1600083990d62 0x1e22543c5bd0b2d 0xa3c30b47898f7e) (w 0x152c1e985de8f7f 0x2a2649582be8a97 0x1412545c6e502bd 0x57a3b7c76f0f0a))))))) (q (q (q (q (q (q (w 0x133c530478594fe 0x17e031805e94ff 0x14fa546c1fd147d 0xd1a547c1b30abe) (w 0x131c5304a9184b2 0x2a560e981c09527 0x1f7c54bc7e70d11 0x2a6e33b8a998fba)) (q (w 0x113c34487ed0ee1 0x2a7637288e08fdb 0x11aa54fc4db14c1 0x2a6433a4aa186da) (w 0xb3a552c4cd1547 0x13345304aa78362 0x1f743ef87e69553 0x1d1e3a3834e8fbb))) (q (q (w 0x1c323f3c0d50fd9 0x1c3615f850511f6 0x1dc247dc9590cf5 0x1f7433d47718f16) (w 0x7f449a47dd8d12 0xa5400381fe9557 0x2abe35d87ee955b 0x29aa558c6890606)) (q (w 0x1c4a559c78d0e72 0x8c23447138e76 0x5e45304ab588ce 0x2ae638982c2956f) (w 0x2aee55a836d08cd 0x2af60128023059d 0x177c3ddc7bd0f75 0x2afe01081c08f7b)))) (q (q (q (w 0x2afa560c2c90596 0x2afe16482cb0326 0x57a561c5c70d19 0x243432f4ac581aa) (w 0x2b262a48524958f 0x19aa565c5cd0d19 0x18e40ca4acd8ac6 0x185a568c667159f)) (q (w 0xd3a569c639050e 0x941b547418e82 0x2b5e29e8ad58a7e 0x244629e89110a89) (w 0x19fa56cc55b0cc5 0x4841814adb8c6a 0x260e22d898295bb 0x15c256fc0290109))) (q (q (w 0x2b8e3358ae183ae 0x1862572c61f0cf1 0x129a573c639050e 0x38c24c4ae98242) (w 0xd3a575c46708de 0xe6c25d47458e8a 0x1874156864c95db 0x83c48b4aef8c2a)) (q (w 0x2bc63e98658922f 0x1562579c3dd0bed 0x72e292852b0396 0x199a50aca15069d) (w 0x1e2c3bc4af58926 0x2bde09984c48ef3 0x2982557caaf0d11 0x35415f4af982da))))) (q (q (q (q (w 0x2bf62e38a2695f7 0x19fa57fc0b9087d 0x2acc2824b0189be 0x165c02e83a29567) (w 0x2abc17f4b038b32 0x1a2447f8506960b 0x1292583c4cd11ff 0x17ca531c68914c6)) (q (w 0xb6419e4b098ab6 0xb2c01082c89617 0x24fe0ea893e961b 0x287a4d5c0a11355) (w 0x1a5c4794a1f89ee 0x23c635088f091e7 0x2752202c0dd0809 0x37c55349d58d32))) (q (q (w 0x5de34e8176954f 0x13ca49ec6971279 0x1a844c344f38d3a 0x237634a88dc930f) (w 0x24ca477c69911dd 0x5a447049338d36 0x1abe357800082d3 0x2358c6b10001)) (q (w 0x1aa400046a78d4e 0x635580008d53 0x642355c6e70321 0x1bac0c846e78dd2) (w 0x1bae37681908dd3 0xd3a0c8c6ef0321 0x1d0c1a746ed8e7e 0x1a263f78688869f)))) (q (q (q (w 0x1b3236ac7df0da9 0x1e2c36b46cd8f16 0x1b6639d86d88daf 0x1d22377c7d70f1d) (w 0x1f5c360473b8fae 0x1b1e3eb86c68d83 0x1be2379c7d70de5 0x1f643a946f98fae)) (q (w 0x1a9e3ec86a68e7f 0x1bb2373c7d90dcd 0x1f3c35446ed8fb2 0x1ba63e786e88d53) (w 0x1d5a3a0c7cf0e81 0x1ed43b047438f6a 0x63da80008e93 0xd3a375c7b50dd5))) (q (q (w 0x1dfc3a6434f8f6a 0x1d4e3bf87588e9b 0x1aba3abc77f0ed1 0x1dfc3a246af8efe) (w 0x1b4e39686d28e8b 0x1c2a37fc72d0dfd 0x1cb4395470b8e5a 0x1ac639686b08e57)) (q (w 0x17c2396c42f14d9 0x173c51a45f18786 0xcde34a83368eb3 0x2c1a3b0c6931551) (w 0xccc32d47698d26 0x25ec3e885e10cee 0xfd454b86bd137a 0x1e2e18b83388eff)))))) (q (q (q (q (q (w 0x17da3c7c777152d 0x2b430b47b5878e 0xddc48447cf8822 0x153c2a889088faf) (w 0x1f7e02c82008fb3 0x4da3f7c0a70595 0x8041884a3580b2 0x2aa600380ab14db)) (q (w 0x178a583c6bd0e5d 0x1adc2f14b0f8f76 0x2c4e35787089623 0x292a58ac5bf144d) (w 0x10bc30e4a4b885a 0x17243464b178c2e 0x119c29b868c9633 0x2c762e185f29637))) (q (q (w 0x2b6258fc3270d65 0x29c2084b218c6e 0x2c960de82ce9647 0xcf2588cb110675) (w 0x239c32f4b27960e 0xfa430c48e7867a 0xc2c3ef83089653 0x28e61358a389657)) (q (w 0xb2a537c55b14dd 0x168c5874b2d84d6 0x2cc61f484be965f 0x28fa599c44d021a) (w 0xda42374a3f8402 0x2cde54c8678966b 0x19d259ccb070671 0x25ec25186050af2)))) (q (q (q (w 0x2cf630086789677 0x2a2a50cc5a11431 0x9ac4974b3f817e 0x2d0630f8604925f) (w 0x1ec25a1c7450f41 0x8443d8c5b30e8a 0x16bc2d68908968b 0x1ac43a78362968f)) (q (w 0x2d2e2e0867e9693 0x4345624b4d8c82 0x2d461f48468969f 0x19e45a9c61f0ccd) (w 0x2d5e18c87e296ab 0xc2a3f7c0ad0fdd 0xeec2cb4b5984d6 0x2d760ba898696b7))) (q (q (w 0xd5a50aca1507f9 0x2bfa5afc4e909d6 0x1ac257fc63b0806 0x1acc3d94b618132) (w 0x2d960d982ce96c7 0xce2520c4331481 0x73432d4b6782f2 0x24425b4c5550bca)) (q (w 0x29c20a4b6b88be 0x16ca5b6c46d08ce 0x157429e45b38f5e 0xd125b7c3650b92) (w 0xd9429e4b7184be 0xe0c1bf85f296e7 0x17dc1c385f496eb 0x24c61b4893096ef))))) (q (q (q (q (w 0x2bba475c5cd11d5 0x14542cb4b798a2a 0x1f8a5bec5cd16f7 0xa9c3184b7f8466) (w 0x100c30a4b818cbe 0x2e0432c4b838c76 0x2e16071846c9703 0xffa5c3c63d0c2d)) (q (w 0x2e26225844f012a 0xd125c5c3bd0749 0x1dec26e4b8d8302 0x26c1fd477b8e82) (w 0x165a5c7c6070c0a 0x1a325c8c5bb0736 0x171c4a34b9389ee 0x2cd60738b34928f))) (q (q (w 0x177c2f283b5122d 0xd6423649178a92 0xeac2be4b958a4a 0x1acc3d143ab876a) (w 0x2e661b28466972f 0x287a5cdc9550a09 0xe842604b9d825a 0x26ac0834b9f8266)) (q (w 0x15141c1853e9743 0x2afe55f864c9747 0x2d725d2c12f0615 0xeec5814b5d862e) (w 0x11b25d3c51516f6 0x2dd42334ba986d2 0x1c3e387815e9757 0x2eb61c28389128d)))) (q (q (q (w 0x2eae2e385b91756 0xc325d7c60d0d01 0x2ece0fe8bb18256 0x104a5d7cbaf1605) (w 0x19e25dac4c10156 0x2b45544bb78caa 0x1f7e3ef830a9553 0x2db25dcc5ad0bbd)) (q (w 0x2c725b6c35306ca 0x2c761a885c90aba 0x18225ddc0bf16a1 0x2efe1358bbd87d2) (w 0x2ac5e0c3a50981 0x2f0e5348413000e 0x2f25e2c28f0591 0x276084810b013a))) (q (q (w 0xd5a5e3c9f311f9 0x17125e4c4e509c2 0x1bec0f94bcb878e 0xd9c2364bcd8dd2) (w 0x2f4613d8608979f 0x19fa5e9c025037d 0xe445174bd58b7e 0x28be25f84c107d2)) (q (w 0x2f4e29f8bd30a79 0x11b2537c5c914dd 0x199a5ebc365091a 0x2f6e5308bd988e2) (w 0x2f761fb80cd08a1 0x2f7e246848906ad 0x2b5a5b9c56116e5 0xd5a5f0c53d0702)))))))) (q (q (q (q (q (q (q (w 0x192a5f1c4950926 0x11c45304be5855a 0x10cc1e088d297cf 0x2fa62b3866a91a7) (w 0xd5a5dacbb50975 0xc6419c4beb8b7a 0x11b429a82ce97db 0x12fa5f7c0e30cd6)) (q (w 0xc6419d4bf18252 0x2fd6321819497e7 0x2a1a5fbc6430cc9 0x190c3414a878736) (w 0x2fee035808697f3 0xa5a5fec5bd0d09 0x2ffe184830d0152 0x14625fdca2917f5))) (q (q (w 0x1be40f84c018b9a 0x1f0c3024c038d56 0x301e2868c058fd2 0xb3c217853508d5) (w 0x3026071866b0cce 0x26f433a8a310bbd 0x302e3c1897b0f0e 0xc2a606c3e908d5)) (q (w 0x4345454c0f8506 0x304e2b4866a9823 0x14f260ac0330211 0x18e43334c1788b2) (w 0x306e4ba8ada9833 0x57a60ec5d30d19 0xef425d4c1f818a 0x138c56d4c21878e)))) (q (q (q (w 0x2c9606f8b249847 0x102427b8c2117bd 0x309e1e08356984b 0x1862614c28f0615) (w 0x308a615c6390516 0x2b6a611cbdf184a 0x101c4ba83570b7e 0x1f3e3e78614984b)) (q (w 0xd5a616c00301d1 0xd241b14c2f8b76 0x30c632086668693 0x30ce4c087510731) (w 0x181430582a10c65 0x2d365a683568543 0x178a61ac2ad0615 0x2f242604c378f12))) (q (q (w 0x112c00b83629873 0x1cb43434017889a 0x1f4e3e985049877 0x13ba61ec6ed0e95) (w 0x9243594c3f86a6 0x6742934c41848a 0xa7449b4c438aa2 0x311e1ac8524988b)) (q (w 0x18ba624c1810685 0x2892625c7450f96 0x10846254c4d8776 0x4cc5464c4f8552) (w 0x1034072846898a3 0x315631b861498a7 0x313c33a4c578806 0x29041ab4c4f8cf6))))) (q (q (q (q (w 0x2382520c5b9175a 0x157c53a4c5981aa 0x316e149831094eb 0x1f2a62ec26b0c15) (w 0x103c5f84c5f8e8a 0x3186215841497e3 0x318e29e83891221 0x1422632c7d10cb1)) (q (w 0x16fc3424af195e2 0x31a62b1866498cf 0xcf2635c3550b81 0x1cbc284865f0bba) (w 0x1fa435e895311ca 0x1e242f245dd9252 0x1132636c3d909e6 0xfcc2254c6f87e6))) (q (q (w 0x31ce49a830a98e3 0xb224afc95f0601 0x1c2c3a34c7584d6 0x190c333470b84fa) (w 0x31e638982c098ef 0x192a63dc2330681 0x31fe3328c7d886a 0x30de1ec8c3709e5)) (q (w 0x1292640c3bf00d1 0x151c2f24c83822e 0x29c0044c85937a 0x1be40fa4c878042) (w 0x7dc1864c898d56 0xecc21182a49917 0x5140a181cd041a 0xa9626d8ab2841b)))) (q (q (q (w 0xc42211c2e910bd 0x255c5f94ab383f2 0xc8433d4957899a 0x323e0f0822c991b) (w 0x121442f4c918602 0x1a8c36280b09927 0x154c2aa8b468163 0x23ee47d8bf28d8b)) (q (w 0x1ac264ac097126d 0xce264bc119023a 0x19e264cc2e30646 0x326e1918339054e) (w 0x327611a82390d55 0x1aba2cac5950461 0x2d7264fc11b023e 0xb8419c4b5d899e))) (q (q (w 0x8e40c84ca18626 0xc5c4eb4ca3846a 0x4bc18649d78d7a 0x329e2c6822c994b) (w 0x32a621a842b0c29 0x8b2655cca70be9 0x7e41864cad84ae 0x32c62158410995f)) (q (w 0x2a12659c97911e1 0x80c1184cb58096 0x32e612b822e996f 0x2c8a65dc1af0a7d) (w 0xa2c1844b238856 0x16641de83a2997b 0x317c5c04cbf8b3e 0x3306149830a98bf)))))) (q (q (q (q (q (w 0x239a661c6a11251 0x2dea473c23f0a92 0xe241ab4b7b8b8a 0xa2c31c8616998b) (w 0x33260d7822a998f 0x332e18680a90611 0x1412666c3c7144d 0x25d425f4ccf8f02)) (q (w 0x334e2d0857e99a3 0x11b266ac2ad052d 0xcea643c467190e 0x29400449dd93ba) (w 0x13042168c2699af 0xab414a4c27898a 0x19da66cc61d0c2a 0xe041b64cdb8b56))) (q (q (w 0x102c66ec46f08d2 0x3386204861c99bf 0x102430a82ad0c39 0x339610389d099c7) (w 0x102467182950c39 0x33a62e5822c99cf 0x6fa675c1b9059d 0x33b629e854503ae)) (q (w 0x15c43324cef86ca 0x33ce1b2835699e3 0x7040c982990595 0x66c4e84cf5859e) (w 0xf1c2774cf78346 0x33ee341868119f3 0x1aaa67ec50d0c09 0x30f41b046f98df2)))) (q (q (q (w 0x33fe3e08608987b 0xaf2680c703043d 0xab43404d0384ee 0x2c2e11f8b0a9a0b) (w 0x341e1c4838308d9 0x18210bc21705f9 0x196a030c6a90d7e 0x10b426046bf8c42)) (q (w 0x1602684caf70826 0x65c63a4a0f941e 0x1c0c35d821f05fa 0x342e2ad853e98eb) (w 0x3436136831d05f9 0x30ba687c2d313a1 0x65c5154c2f9376 0x344629a81c09457))) (q (q (w 0x1992689c50d0c0d 0x16f43404cc5998a 0x199c6548635198a 0xef42cf4d158c6a) (w 0x114c3e74d178b32 0x18542c9839b0d1a 0x1c43fd4d199952 0x20fc68ec0871a37)) (q (w 0x32a41ab85970796 0xe242b881db03ba 0x1f3c24881869a3f 0x21c04584c100ce) (w 0x348668d8ca914a6 0x348e44b87611115 0x32a41ab8d21107d 0xe242b881db03ba))))) (q (q (q (q (w 0xd0468c8d1f0d16 0x32a41ab81f9060a 0x15c40c9829503b6 0x185c30a80ad0712) (w 0x64c18682949a33 0xe2430b80ad0ae2 0x2ecc0c34d1f8c2a 0x115c22a80270012)) (q (w 0xa5465487cf0922 0x185c30a80ad0326 0x349604381889a43 0x3492693c0d50899) (w 0xe6c097859d0796 0x2b40c982951a42 0x346a690c6170c2a 0xf2c41f8d25811a))) (q (q (w 0x173c3e7839b0b3a 0x347c1a08d211a2e 0x2b840ee81db1a32 0xe2465483570ae2) (w 0x347c2048d229a3f 0x347e30a84711a2a 0x346a690c4cd0949 0x348e0b0883f0116)) (q (w 0x347a694c1710ff1 0x15c40ed81dd1a46 0xd5c68c8d170b9e 0x20fa68ccca90712) (w 0x34643324d1f9426 0xc5228cec9a33 0x26f42f04d2383fe 0x44c4164d2b8f0e)))) (q (q (q (w 0x44c41b4d2d90ca 0x136c2824d2f90de 0x225c4168d2b1a63 0x25c45624d2b8d3a) (w 0x34b4695899d1a4e 0x4040b088530a8e 0x15141198023003e 0x7ec00481bb045e)) (q (w 0xa2c15581551a46 0xd442b18497032a 0x167c5f085a10796 0x12dc2558b7d16f6) (w 0x173422987cf096a 0xfa468a851d1596 0x11c430b8615015a 0xf0c1f049719952))) (q (q (w 0x114c3e784b50b2e 0xe1465486150d16 0x64c1828294933b 0xf0c2b88c270b3a) (w 0x2b41f086650736 0x267430b8615070a 0x9a4cec9711a32 0x654015866515c2)) (q (w 0x115c30b8cc71556 0x16741f3861508aa 0x1f3c1f083c30772 0x34641c28ca9133a) (w 0x64c678445592e2 0x34641c28455052a 0x185c30a80ad12e2 0x1f3c5c88cc488ab))))))) (q (q (q (q (q (q (w 0x115456185c708a6 0x232222ac6151952 0x115433349718d3e 0x267634885de88ab) (w 0x21da5bdcd1b107d 0x2f862f08b7d847e 0x309e68b85c50b31 0xc64508ca110d11)) (q (w 0x33c635786fc998b 0x10b420a41f183e2 0x6dc1184d198962 0x1a0421c86489a47) (w 0x37c1684d2b8d0a 0x173c1164d33836e 0x34de2e5822a9a6b 0x17e469cc3c30b85))) (q (q (w 0x1f4c32e4d3b8bea 0x34f65d1836a8fa7 0x224269fc0ab0c31 0x133c41e4d4187b2) (w 0x273c30b4d43899a 0x20ec242880c9a8b 0x22bc24288189a8f 0x352e2dc85f49a93)) (q (w 0x1acc6a6c7930a21 0x35462068cdc9a9f 0xe962628a590749 0x32fa168c1b705a1) (w 0x17342a14d538b9e 0x20c426d88b09aab 0x285c4494d579a86 0x18943ec88ba9ab3)))) (q (q (q (w 0x188445f4d5b8c42 0x202c31088069abb 0x171c2e485169abf 0x358e31a86809ac3) (w 0x21623b7c76f18dd 0xf140354d658a1a 0x1702045c0830116 0x1a040fc8d67878e)) (q (w 0x6b41174d698d06 0x35b60dd82309ad7 0x246a6a9c1f91aa5 0x7e42cf491b8b9e) (w 0x2ca630f8b289adf 0x1a0a69fcd3f1981 0x3a26b3c6811ace 0x8ba6b8c469156a))) (q (q (w 0x17b41f04d738376 0x8ba2f6c3c3070e 0x13ba6bac68b0042 0x10e45af83c112ea) (w 0x199c1c48ae09aef 0xd4c5714d798cca 0x2b8e6bc864b086a 0x73415183af0fad)) (q (w 0x19dc33a85df0416 0xf9a3ebc6910bc2 0x2c9a1f2c3e506a2 0xd541f143e78d42) (w 0x35f611082c89af7 0xab453e80590615 0x36062a485e09aff 0x183c28c4d83847e))))) (q (q (q (q (w 0x361e2dc86849b0b 0x35de3408d770d09 0x36262ad85c90be9 0x1a026c5c05b0269) (w 0x1a8455b4d8d8c86 0x363e22d82ce956f 0xc2c02c8d3f026d 0xf7c1ab4d3f8612)) (q (w 0x1a442d187bc9b23 0x364e0f5857e8f7b 0x8ba6cac5630a7d 0x365e0d7853f03b6) (w 0x115630b828708a9 0x17826ccc4c70d09 0x1a6446747bb8f76 0xb645934d9b8d26))) (q (q (w 0xfd26cec1790d42 0x208a485c50d1216 0x205a6cfc47708f2 0x9341a34da1890a) (w 0x184405682989b47 0x36844514da5855a 0x11e44444da79b3e 0xb226d5c8151b53)) (q (w 0x17444d14dad855a 0x896112868c9347 0x2aea6d7c5d10d19 0x149a6d8c4670706) (w 0xa623e2c7c50f2e 0x36ce16782c9014a 0x1a326dac1e10451 0x3840844db78b9e)))) (q (q (q (w 0x7ec1164db9805a 0x199421a8c2e9b77 0x8ba617c66b1a76 0x36fe0ed8dbd83ae) (w 0x2c3a6e0c5691a75 0x307a6e1c69f0496 0xe0c3354c1f82c6 0x19ac6d34dc588ce)) (q (w 0x6bc0ca4dc788e2 0x6526e5c5171b93 0x15c0354dcd84b6 0x191632283569b9f) (w 0x42a6e8c2590329 0x187c1584dd3816e 0xbfc33c80af04d6 0x1b5438f897b0286))) (q (q (w 0x1cc35840af8642 0x191c1ab4dd58e8e 0x375e5f18dd28c8f 0x37661a88355092d) (w 0x346222bc4571645 0x15c6404b238156 0x234627b88d09903 0x26325c8c5c71721)) (q (w 0x1724584498d8b9e 0x34660b98d289613 0x3682694c1831521 0x172453a4da188ee) (w 0x2c0631d8b0094eb 0x28825f9c69517e5 0x1a3c3914a218d22 0x286e3488a1a8e47)))))) (q (q (q (q (q (w 0x352a664c5d11991 0x39c1684d4b8b8e 0x2bfe2458afe85a3 0x360a64cc68f1931) (w 0x173c6dd4d838d2e 0x37763508b669bb7 0xb3a6e2c48d1b89 0x1a5c4874ddf83ae)) (q (w 0x297e3478a5e921f 0x30225b4c69716d1 0x1a544e44c098912 0x30de34e8c369393) (w 0x2f8264dc6951935 0x1a645784be18d3a 0x356e3118d5a95e3 0x302a3bfc68f0efd))) (q (q (w 0x1a6c3f54c0b8d22 0x152e34e854a8fd7 0x2ff257fc4e915fd 0x1a7c5854bfd89c6) (w 0x2e9e2e68ba69617 0x2d5a4abc6a112ad 0x1a546624b578d2a 0x239e34f88e6998b)) (q (w 0x1da48bc697122d 0x185a6f0c6a90d86 0x4d26f1cb170c9a 0x12fa09ac003000a) (w 0x145456a4de5898e 0x84448448eb91d6 0x379e6df819495ab 0x170a6f4c50d0a4d)))) (q (q (q (w 0x172c34645c386a2 0x37b60d581949bd7 0x80c1164def845e 0x37ce1b6846c9be3) (w 0x172c0dc81ab135d 0x170c2b94df5845e 0x170e0dc8d788ae7 0xb3a6fbc0ab0c39)) (q (w 0x2e8c2ba4df98b86 0x15244674dfb8a7e 0x1740ff4dfd9176 0x155a6ffc5990b2e) (w 0x156c3324b97972e 0x380e1ad83ea9c03 0x381633282ad0595 0x381e45b85491195))) (q (q (w 0x382645985491181 0x229269ecd3d0a89 0x4da705c8a10c42 0xe3401f4e0d8146) (w 0x383e1e5806a807f 0xc2a708c1270615 0x1f7c4db4e138146 0x385607182ca8fbf)) (q (w 0x192a70bc2830329 0x18844624e19885e 0x13444574e1b9192 0x8841a044d19076) (w 0x1bac3934e1d936e 0x387e12683408e4f 0x332c186805b026d 0x388e2a4865a9c43))))) (q (q (q (q (w 0x34d2712c97f0459 0x102430a4d3583f2 0x38a62048ab49c4f 0x446088810f0d61) (w 0x1302715c0c30d61 0x187c7134e2d825e 0x38c61d08af69c5f 0xc42656c5cb1959)) (q (w 0xa0c1834e339c2e 0x166c600859c9c6b 0x38de12c8e169803 0xc4271cc28f0611) (w 0x841654e3b8146 0xb2a71ec28f178a 0x840d88e3f9c2e 0x390e3c48a209c83))) (q (q (w 0x8ba722cc410e8d 0xe045124e47836e 0x1922512c46908de 0x31ae6b38d2b18d6) (w 0x145c4e783690a85 0x38862598e209c93 0x392e32084330ccd 0xe1e1c383850cd5)) (q (w 0x393614782830c95 0x8ba71ac12b1c69 0x15cc69d4e4f8356 0x39461c884c48ae7) (w 0xb22729c0e50595 0xfa46f24e558372 0xb3c0d98e169bcb 0x2a643914e578596)))) (q (q (q (w 0x2ca433c47238d1e 0x1de43ed8a99894a 0x19aa594c9290d7a 0x39662b48c7f98fe) (w 0x298272dc0e7059d 0x32447c4e5d8d26 0xafa064c2df08f6 0x17450f447b84ee)) (q (w 0x1a2c6b948f980b2 0x39860d582ce9cbf 0x214a731c4f71115 0x1992732c88d0342) (w 0xa1416445ef8bde 0x39a608988309ccf 0x2fd41a085ef0d01 0x18d433245ef93be))) (q (q (w 0x2d0e5a1855897eb 0x39a2735c3dd06ad 0x17245e94e698242 0x27ae2e389ea9cdb) (w 0x346a736c55b1cd9 0x31440b4e6f8302 0x1a6447f481781aa 0x1a642428a609ce3)) (q (w 0x1a273ac8211ce7 0x39de0ab815100a6 0x37c273cc6991205 0x4544144df18006) (w 0x203c06388549cf7 0x31440d4817902e 0xe442c048558342 0x34043444e7d8b42))))))))) (q (q (q (q (q (q (q (q (w 0x217c0d088b89a03 0x3a062e4853e9cff 0x102452c8a25097d 0xe244684e8389ee) (w 0xe144684e858706 0x14bc6d8438586fe 0xd5c6268a4b11a2 0x12fc52c8a1f1d0a)) (q (w 0xfd2626c40909ee 0x3541604e878d22 0x87c0248ce49d13 0x3a2e0fc8a0499cb) (w 0x24e4293861f1471 0x239435a87950cb6 0x3a361458b869473 0x2d9a747c23f0675))) (q (q (w 0x39041674b6785b2 0x3a4e13a82c29d23 0xbf417f804d03e5 0x3a5e1e585c49d2b) (w 0x3a660e482a70321 0x3a6e06e80e10011 0x846bf8e130011 0x3a7615682c90596)) (q (w 0x141474fc61f17b1 0x1a6c4634ea18cf2 0x168c6c94ea38d3e 0x2140ec82629d4b) (w 0xb6c5934ea78112 0x3aae12983449d53 0x2c2a756c28f0c31 0x11a2757c2d913fe)))) (q (q (q (w 0x16441004eb1814a 0x243432d4eb3939e 0x3ad62698744921b 0x2c7a6eec2e91bb9) (w 0xf3c5dc4b1f8646 0x11f424087449773 0x3ae662087cc9d6f 0x1d1a75dc24f0329)) (q (w 0x18ba75ec4d709a6 0x167a75cc2a71d72 0x135c75a459f8742 0x3afe3c885109d6b) (w 0x6a610f80110351 0x37ea00ac015034d 0x1aca760c53f1b7e 0x22761c2dd05aa))) (q (q (w 0x1bcc0d44ec5824e 0x68429341a98d56 0x3b2605f815e9d8f 0x22765c2e7168d) (w 0x1ea42bf4ecd9ad6 0x3b4626685069d9f 0x3b4e23e8481168d 0x1af43ed8bb714c1)) (q (w 0xc024e6c6bd139a 0x4743514bb7955e 0x36560d78d949dab 0x3a1a2d9c6e90b65) (w 0x652374c5a31d9e 0x5cc59c4ed784a2 0x3b6e1dc85f69db3 0x8b276ec5690329))))) (q (q (q (q (w 0xe6c2cd4edf8466 0xd41ab4ee18b76 0x187458b84109dc7 0x25ec3bb8a989dcb) (w 0x27de4fb87fc9533 0x8ba773c17f068d 0x2abc6484ee9835e 0x30ce1bb8c32955f)) (q (w 0x23fa648c1970451 0x3bb61ec8eeb89b6 0x3b42777c021196d 0x3bb2768c69107b2) (w 0x3443514eed8d22 0x3c1bb873c9de3 0xecc0218429011e 0x57c28285070cf2))) (q (q (w 0x254c3ed81450286 0x1c8438e86d70d72 0xc8408984db05fe 0x94c5c6408f8d26) (w 0x484266870e8767 0x285425244298d26 0x141c2d08d989de7 0x1cdc4de89530bc6)) (q (w 0x15244864d998e6a 0x3bd61e78e44921b 0x8ba77bc69b1d51 0x133c6414dcb9b96) (w 0x3bee35087e29df3 0x1aaa319c41f0c65 0x2dc15846f38de6 0x15a45f1866a8563)))) (q (q (q (w 0x2ef277fc5bf1dfb 0x2cc0a84bbd8c3e 0x3c0e1ec85e29e03 0x2c12782c6350d05) (w 0x1a5c7114f0784ee 0x3c2e1ec88fe9e13 0x2d5a786c4cf11fd 0xdd42ac4f0f847e)) (q (w 0xd5a2acc5270a56 0x3c462fb89bb078e 0x3c4e16e81990579 0x3b5278ac15d0585) (w 0x3c5e3558ed58232 0x3c5418f819f0332 0x1c4c55882fd1a1a 0x3bc278cc6890d76))) (q (q (w 0x7ac5084ef18196 0x2ae655c86889423 0x18ce30386330c15 0x1bbc78dc7cd0a1e) (w 0x3452377c6ab0d66 0x18943034f1d8a2a 0x3c7e3c881910a1e 0x1aba790c9750d05)) (q (w 0x87a791c07500e6 0x2b414a4f2583c6 0x3c6e3c98f1a9e4f 0x178c2f083790aad) (w 0x17da2abc20b0422 0x3cae2dc8f298b8e 0x642788c4331e21 0x146c2a04f2d9e46)))))) (q (q (q (q (q (w 0x48454c4d559aaa 0x1a8476c4a99899a 0x3cc675a8ca29e5f 0x25ae090896b1531) (w 0x65254cc3dd1b21 0x25c6224d9184ba 0x2dfa622c30105fa 0x2b945ed4f338d42)) (q (w 0x9c474a4ae58d42 0x1ba237fc6ff1882 0x1f6c5724e958a1a 0xab45714ae58d7a) (w 0x24bc17f4ae39af2 0x3cd6286860a925f 0x2fd4782838916bd 0xe243334f37920e))) (q (q (w 0x2fde5fb86430ae2 0x249a79cc6431acd 0xa1c5c34b07960e 0x3cee0cb8528970f) (w 0x196c32f84210c61 0x2d8e5b185b68c63 0x17e279ec3ad0b6d 0x54a79fc55d07be)) (q (w 0x3ce40ca4f4182fa 0x3d1611f8efa9e87 0x160a7a3c5491225 0x14347a4ca970f4e) (w 0x1acc3d185589e97 0x2abe1198aae9e9b 0xcea7a7cf231945 0x2abe35e872f155e)))) (q (q (q (w 0x2ed27a8c1ab1b65 0x17d27a9c6410b0e 0x84c0304c2f985e 0x30406183b7008a) (w 0x2a040a283010cf6 0x245436c86bb12f6 0x44c190878d0f06 0x18616d8826808b)) (q (w 0xcf2061cb130501 0x254c397850900f6 0xb6c74487110276 0x349a109c87b10ae) (w 0x1ae43b88ac5093a 0x218416d8e890e22 0xa0610984cd110e 0xede46784cd115d))) (q (q (w 0x8bc0cb8b591271 0x21dc282878d0e26 0xce4338865c8db3 0x24e409d872f0fa2) (w 0x65c16d830b04d6 0x1b6444b8877045e 0x218236cc89510a6 0x1e3448a8761158a)) (q (w 0x65c10982810a0a 0x233c3b088ae8427 0x43409782130503 0x84e11781610db2) (w 0x2ae236cc24b0fc5 0xc2a55cc19704d6 0x25dc06a8ab91822 0x584220822f0426))))) (q (q (q (q (w 0x2dec109c1891486 0x2b145b08d269627 0xf543a3806d00de 0x1414284842509ae) (w 0x1db447289530cba 0x1cbc39987370db6 0x214c43b82db067a 0x6425b0c8970466)) (q (w 0x2d8444a4f55993e 0xb5c1938f5496c3 0xcf419d8ac51936 0x1e0c39c891512f6) (w 0x11dc44a4f558f1a 0x2c4c5b0cb611eaf 0x13e2589ca4302c2 0x7dc0044f598882))) (q (q (w 0x3d76038883e9eb7 0x245d8c1f71761 0x3d747afc9251372 0x2c4e0c48b131ebb) (w 0x197419c86710a09 0x239439787810ce3 0x19c236fc6df0db6 0x4ec4a9872f0fa2)) (q (w 0x4345ac46718e22 0x19c406a8ac5057e 0x5843fb82db0dbe 0x11dc3fc880b1486) (w 0x3d7c68d87f48ff3 0x20243fc87f58312 0x1fe44044b139626 0x3d7e7ab85048ff3)))) (q (q (q (w 0x209a7b0c4770ec1 0x50419c4f63953e 0x254c3978ac50a0a 0x506388813b0d72) (w 0x3d9623b82db1ec5 0x3d8c06a8b59057d 0x209c5a784770ce2 0x290c7b286df054a)) (q (w 0x233a5a7c89708ee 0x2ae41174f63953e 0x225255cc24f0616 0x584589817d169e) (w 0x20ac23b8a9e9ecb 0x4927b3c887110a 0x1d84367c6a90d9e 0x57c0cf8073012e))) (q (q (w 0x19c41528e89057e 0x214c16d80d50dbe 0x3d947b3419f88ee 0x2c4c0be8a4302c2) (w 0x3d9670b8308854b 0x240fb82310356 0x328a7b4c9251372 0x2a7c4164f6b8d5e)) (q (w 0x3db644b84771486 0x8e411a8c9b05d9 0x237476c872f0fb6 0xacc52180ef0d7a) (w 0xca426d8f69107e 0x5f47b688cf1076 0x5841528f6702c2 0x2c4c0be82a59486))))))) (q (q (q (q (q (q (w 0x18ac02180b085db 0x27240a281430c5a 0x29ac39886d50652 0x494369876a8087) (w 0x642058c09907fe 0x25ec75041439d6a 0x51636d87810dba 0x20fa369c0970d9d)) (q (w 0x65c10d86d5845e 0x25c06149c98466 0x20fc0fc888e8187 0xccc5444b139a36) (w 0x168c6e14ea181aa 0x1ffc2f988ab07b2 0x1a426183cb078a 0x3f430881551902))) (q (q (w 0x36fc332866b18fa 0x346c589883f03ee 0xf160ca830d02fa 0x20fa589c471199d) (w 0x15a46df89050342 0x11c4161866b159a 0x1a243b087690e26 0x290c0b08195078a)) (q (w 0x35413582ed02fa 0x104c26184f8878b 0x5543338c810926 0x2dc14582ad0512) (w 0x5f41768441078a 0xab40ca43c58616 0xf161e28852999f 0x1d1c28383b10ce9)))) (q (q (q (w 0x370e23a84731d7a 0x30427b4c2470679 0x214c06a8f6f82c2 0x370a1e2ca43078a) (w 0x1c9c1964dc3963e 0xf161e28896865b 0x26e4004892516f5 0x385a393c17d0256)) (q (w 0x199407c82cf03ae 0x2a9c0ca4f718cce 0xc3402a81549ee7 0x3dde26686789eeb) (w 0x2e47b98f750011 0x26e41418f711c9a 0xf1417687270616 0x1c9e1698ca2878b))) (q (q (w 0x2b927bac3291059 0x15a46174f798652 0x3dee0198106985f 0x1aaa7adcf5b107d) (w 0x3de44164f7d85a6 0x3de426d882c9ef3 0xbb41e28a4302c2 0xca426d8ae485db)) (q (w 0xd5c2b6866a878b 0x21dc17688969eff 0x35fe6bf819485db 0x202a7c0c00903ae) (w 0x387c0ca4f8380e2 0x199c7c3c2ad1f0b 0x11327c4ca6108e2 0x1c5423886a30132))))) (q (q (q (q (w 0xa6c15682ef0cce 0x724008822f12fe 0xb0c15f8047032e 0x9ac19880d5158a) (w 0x136c7c44f8b8c9e 0x1c4c7c5882710c2 0x24a434486b90ee2 0x5fc077816116f6)) (q (w 0x1a4c44b4f898306 0x225a7c4cf891f17 0x3d7c7c6c82d09b6 0x5847c7c9011ebf) (w 0x3e267c48d9b02fe 0x2b147c8c10d0615 0x3e24372885302c2 0x30be12d8c2e9f13))) (q (q (w 0x3e0c7c9c98f107d 0x3e24349869d1192 0xe3401e4f838306 0x3e266a087fa871b) (w 0x37c3358f810ccd 0x3e0616582c901f2 0xd0468d897f107d 0x26e47c082830306)) (q (w 0x3e3a7c0c2ed1f06 0x45452b4f8f9b36 0x5847c08f8e9f2b 0x231a176c2ed02fe) (w 0x141c28283d908ee 0x2647aa86ce9f03 0x214c5628d271d42 0x1e043b6878d122a)))) (q (q (q (w 0x25ec33c84710a0a 0x11c430f85050f06 0x1b46df866b0cca 0x158c2a1476d80de) (w 0x1c43b6883e9d43 0x9ac178828b032a 0x199c21c8be48edb 0x4fc263876d17ce)) (q (w 0x2f9603a8c9e8edb 0x21dc44b876d0ff5 0xbb40c48a4302c2 0x84c5218b608edb) (w 0x1c43b68161107e 0x11dc16d870c8427 0x221c43088cf01aa 0x1db410987f88e1b))) (q (q (w 0x5847bc88768427 0x84c52184c702fa 0x35d23b6c89705da 0x24014810716fe) (w 0x65415582891916 0x2ae41948f6308e2 0x13c42578b4f1076 0x1c34109817d1ece)) (q (w 0x131c521826b0eda 0x1fe606a816105da 0x1fe441f819f1129 0x84c0be8f6705e2) (w 0x290c135876d0e1a 0x67e0b082ed098e 0x1c365218b4f1ecd 0x1db4386819f10bd)))))) (q (q (q (q (q (w 0x67e0b0821302fa 0xc2a109c1490615 0x84c278870d895e 0x67e176819f0edb) (w 0x2f6a3fcc4391c99 0x1fe452184c702c2 0x202255cc2ed033e 0x3d743fa4b4f80e2)) (q (w 0x6220cfc17d033e 0x1db455c819f054a 0x3dc47c7419f85da 0xbb40bf81610ff2) (w 0x12bc185819f1f06 0xbb40cf817f09e2 0xa960138aaa833f 0x1414176c4cd1115))) (q (q (w 0x10cc1c484968edb 0x2cda3fac6670cca 0x108c4074ab9899a 0x2874409442393b6) (w 0x26436749db93b6 0x2cde1278e4e943b 0x8040aa85bd00d1 0x1a1414b80070166)) (q (w 0x2940834b619e0a 0x241c32082971356 0x2dfe63b80330cce 0x6525f3c6350f9d) (w 0x1d1a5bfcc7716fe 0x11142524d758222 0x319c1ab4f558ef2 0x74c5e94f5d96be)))) (q (q (q (w 0x1cc77889809ec7 0x1294253841b0752 0x23fc530877706ee 0x4542678a8b152e) (w 0xea403a8dd49ecf 0x129425383f90836 0x23fc530877706ee 0x375608a84cf152e)) (q (w 0x254c32e8a030a09 0x1976399873711ca 0xb9c17183250321 0x3dc611f89270676) (w 0x1bb47b8875f07b5 0x187c32c83790e8a 0x131c26a84d90d06 0x2984481873911ca))) (q (q (w 0x20d27b8c6890fd2 0x3aa27bcc8bf1baa 0xcf27c1c68b1392 0x3e5e34587391392) (w 0x29844948f551515 0x3e562678f949eab 0x2a2c3b8849d0899 0xc2a24ec92914c2)) (q (w 0x139c0978bf916c2 0x3c125b0c189194a 0x3e66483849512ea 0x76c2e083cb010d) (w 0x3fc33285ed0ad2 0x18d41458b7f032a 0x80466540ff82fa 0x190c14b8f9b800e))))) (q (q (q (q (w 0x2f8c5bf4f9d9ace 0x3fc7ce85bf1f3f 0x3fe345819f02fa 0x5f407f85bd1f3d) (w 0x3e7a07fc68b033e 0x3e6a7cecadb09c6 0x2f8c4ba84c30736 0x4c40568b7f092a)) (q (w 0x3fc6c68f9d052e 0x110427c8b6102fa 0x21a07fc68b033e 0xcc33585ed03b6) (w 0x383c5fc819517c6 0x13e41858985095e 0x5f459585bd0882 0x67c22084f916c2))) (q (q (w 0x1a125b0c0ff0d16 0x9742fa470d8e1a 0x6545bfc68b0ad2 0x3fc5b0870c9c1f) (w 0x1a2c0cf844109f2 0x2d867c4890281ff 0x2dfa7cdcf8911fd 0x12544ba4b7f9dfe)) (q (w 0x2dfc0ca8bf918ee 0x1a8434e88811dff 0x202416d87f69f3b 0x1742c782009f3f) (w 0xc2c342872d0986 0x3294273812f0d06 0x5047c182c09f43 0x20b406a82db08ee)))) (q (q (q (w 0x29820a0c853112a 0x3e0e47e8a039406 0x5027d1c56b0bf1 0x3d6443b8fa102c2) (w 0x1a2c0cf80ff133e 0x1742c78b8a81ff 0x1a1450484c30b1f 0x139c09786831e0a)) (q (w 0x151c3dd4b8b994a 0x130a7d2c5a10cd6 0x6540d880090266 0x25d420983bd0506) (w 0x124c5f182cb059e 0x3e647d280f9092a 0x124e4dc8441047e 0x16e47d2ce171655))) (q (q (w 0x20fc249889116fe 0x3e9e50484c28927 0xd5c335856d1c2d 0x1c34271843917c6) (w 0x166a7d4c6850d02 0x124c7d44fab8742 0x3a4606f8e908927 0x2e2c0c4849310ed)) (q (w 0x110427c80ff1372 0x6247ce868b033e 0x67c22084f91716 0x3fe07f89b90d16) (w 0x22249ce410011 0x11dc7b84f9d81be 0x3e8441f8895105a 0x2c340044f7180f2)))))))) (q (q (q (q (q (q (q (w 0x67c0b08f709f53 0x6244cf88770d16 0x1a2c0cf80ff1f42 0x3d9c41640ff9eb2) (w 0x2f20cfce6310a6 0x2ae204fc09f087a 0x225c43b882d0652 0x13dc44440bd9cc6)) (q (w 0x202c26687fe9eb3 0x3ebe21e89aa9f5b 0x1244333861f0179 0x5f47ac8a4309f2) (w 0x10a05ec0ff16f6 0x1b6c0af80750196 0xb6c08a8a6b0e5e 0x214c43b8895105a))) (q (q (w 0x13dc6ab8e63112e 0x2f468d817d1112 0x20fc07f816101de 0x5f40b0819e8087) (w 0x6520cfc889017b 0x2dfe5bf8a6b98ee 0x1a7443c88810922 0x1d1a0cfc19f0d42)) (q (w 0x2f226cc4d909aa 0x2dec0cf8889133e 0x10e07f883f0086 0x11aa05ec0ff1111) (w 0x7046048535082a 0x75c7d781070052 0x252c1478667059e 0x13dc70a849101c6)))) (q (q (q (w 0x26e45bd817d017a 0xb9c58f40ff8086 0x14d61948722833f 0x224c604c28f0595) (w 0x398c4168dd51eb3 0x5f4071883f02c2 0x10c05e80ff133e 0x4847aa404396f6)) (q (w 0x3fe6968a8a817b 0x24bc5404f5581aa 0xcec39786db0e3a 0x9ac582492f862e) (w 0x20b4696892e9f63 0x34b418b8bb6925f 0x24bc7d9c219105a 0x9860ed8260925f))) (q (q (w 0x2e227dac1b31b65 0x7ac5db4fb786e2 0x2d5c10c8bb69f73 0x20b27ddc1210632) (w 0x2d5c44b4fbd862e 0x3ef67de87e29f7f 0x3f064488f2b111d 0x2dec0be8fb31f79)) (q (w 0x10c41f816110ca 0xb9c18a81908087 0x17d27d9c74505c6 0x1a840214fbd83a6) (w 0x864180404390ee 0x3f0e39b87210676 0x19aa7e2cfb11c29 0xec45a24fc78ab6))))) (q (q (q (q (w 0x34025a2c6750cf2 0x5cc3508a8b1242 0x3f264b48e889243 0x3c5250eca1d1a4d) (w 0x2a2c38986cf012e 0xbc40b986a10d12 0x28727e5c07300ea 0x28763f48a8b12de)) (q (w 0x35449087271d11 0x3f3635086890e26 0x1f8c16983250d55 0x3f344e48f970332) (w 0x2a2c0878f230d46 0x5cc350868b0d12 0x66606a807300ea 0x5cc3508fc90679))) (q (q (w 0x18bc5ee86ae9f93 0x1d3c3e6819106c6 0xb025eecb1f064e 0x86c7e6cc9d1de2) (w 0x1a2475483230e26 0x5cc35084cd139a 0xea42534fcf80e6 0x2a5c47f87771fa3)) (q (w 0x2f746e14fd38996 0x11cc4e481a10676 0x25bc4bd878108ea 0x1af450e8fcb0e72) (w 0x1a2c34487e9152e 0x35417881730d42 0xb5c169807300ea 0x225c09f864f0936)))) (q (q (q (w 0x1a247cb8fca943b 0x287406a81730d42 0x2876444813f0936 0x28742738f011715) (w 0xf1444b4a1d825e 0xf1641681730d42 0x214c50e81991059 0x13e44448043107e)) (q (w 0x1d403986d28333 0x1b7c3388ac5057e 0xb6c09f8fa1112e 0x66444a814108ee) (w 0x2224429849b01aa 0x5cc350883f09f2 0x74c041414185e2 0x375441741998066))) (q (q (w 0x2b02338c8a11132 0x1409b46d39c2e 0x385c18546df8006 0x2f140cc8194943b) (w 0x2320ccc063181e 0x11c40ed8903079a 0x42a5eec6670cca 0x2f7463e864b087a)) (q (w 0x18c0cc8a1d0066 0x303c3508e910012 0x3dca0ccc9b9025e 0x131c0a9464b981e) (w 0x192c004806314c2 0x26e40cc889508ee 0x66609788890d42 0x3e84185828d1715)))))) (q (q (q (q (q (w 0x220ccc12f0332 0x20a325c1330262 0x2b0470080fb04c6 0x1540c986671c7e) (w 0x2e2e1418e9d0622 0xf84332839d1f4d 0x20c1c381db12ea 0x30c404e4bdd810a)) (q (w 0x3e645ee806517c6 0xf1477f81950066 0x26e4004864b1716 0x50427c81991d22) (w 0x196021817316f6 0x19444a8f711ed9 0x50444481990d42 0x13e4021817316f6))) (q (q (w 0x27658f8ebc80cb 0x2f8c01a86450ccd 0x48442741419bae 0x1cc08c8d0e8333) (w 0x3b6411a823900ea 0x3545ab83191516 0x20fc4328853112e 0x19444481730d42)) (q (w 0x5042758682878b 0x15b40ca4b8b8c86 0x190463ec35717bb 0x343e5f1866b0cce) (w 0x343a6e1c067029d 0x354608815300ce 0x214c2738d1b1716 0x20fc02183c509f2)))) (q (q (q (w 0xf1644481730d42 0x1a2c2fb82610be5 0x2e421c815084c3 0x19ac3338bdd06ae) (w 0x53a5c5c14117c6 0x2205cc4e10172 0x4b4094814f954e 0x5060a08b8b032a)) (q (w 0xa40ca80b70201 0x4a400480df154e 0x13940338153025a 0x10c27c8b7b0282) (w 0x2dc0a84141878a 0x2e2e0ea82ce878b 0x5cc3508f5510a5 0x343e0a080651112))) (q (q (w 0x504687892f10c9 0x1940b986a1107e 0x1a8432e833c8283 0x24be0668a8a8cbb) (w 0x1a8403a8f231daa 0xb9c355819102e6 0x5cc18a83130cba 0x1a847df87e308ee)) (q (w 0x225a32ec173107e 0x1a8418c83331f06 0xdc43108b889a1f 0x16843ab8eb50cee) (w 0x134c17185f71946 0x3b643b887db079a 0x330c35e8903139a 0x11dc0b986a10d16))))) (q (q (q (q (w 0x25c7914b898466 0x328c0f58a11176e 0x3b641e682e31f82 0x11dc0b986a11206) (w 0x2e2444b823f0466 0x126c0b988911a1e 0x225432e823f08ee 0x22240a084f910ca)) (q (w 0xe62032c83f00ca 0x299425285a3009e 0x121c1d8841b07b6 0x1d8c3b980791546) (w 0x2c7c68d861f0eb6 0xddc19e82d70cce 0x1d843b487790e72 0x1a840778cc30d12))) (q (q (w 0x214c248844102e6 0x20fc7318897099a 0x2f842b488908283 0xcb42a38211032a) (w 0xcf416b82d31296 0x1af47b387390f6e 0x398c0b986a10d12 0x20fc0a0866d18ee)) (q (w 0x194429849105e2 0x5060b986a10fc6 0xddc243834d07b5 0x1dcc3b187610ed2) (w 0x1a842668ae5163e 0x2dfc44b434d82e6 0x8e444887fb069a 0x3bc0a0823f047a)))) (q (q (q (w 0x12447318441107e 0x4ac50e414180ca 0x75c00e8faf0012 0x4144dc894b0cce) (w 0x38c16782cb0212 0x19424880430282 0xa7c49c4141912a 0x3f3c10d834d865a)) (q (w 0x8d47b382db1db2 0x1c4c0b98ea90472 0x121e17886a10d12 0x81c04a8d210659) (w 0x34046728dd502ba 0xa3c0cb88931242 0xb8c1738e15059e 0x1de439c8703067a))) (q (q (w 0x5cc3508cc30d12 0x1d40718e6305e2 0xcb60b986a10fc6 0x120464f8fd307b5) (w 0x1d843b48ca30ec6 0x5cc3508323163e 0x197611c823d047e 0x11c43b9cc151c7d)) (q (w 0x1a8432e88971f06 0x1fec243885302e6 0x225a11ec333047a 0x133430f865d8d06) (w 0x2542528609098e 0x327c35788931516 0x3854651826b051e 0x3b643bc87c305c6))))))) (q (q (q (q (q (q (w 0x5cc3508cc30fd2 0x1d411e49219cc6 0x1d40398920847b 0x214c071832d047a) (w 0x36211ece63090e 0x8f40a0432d8d92 0x506032883f0086 0x75c00e8d1108d5)) (q (w 0x199c16781091b4a 0xcf211ec94b1c2a 0x3bc464e86ab05ae 0x1a843448a8b0e72) (w 0xc54189807302e6 0x484429883f090f 0xcec39383388d93 0x1af4065872f1e46))) (q (q (w 0x1a847e186b911c2 0x214c364812102e6 0x504731883f10ca 0x124411e46c980ca) (w 0xa1c70a423d81c6 0x1b2411e88948e4f 0x10e0a080650086 0x21944298121090d)) (q (w 0xb6c76c423d9cc6 0x20fc11e86a110a6 0x7ac1cc84a8847b 0x1d4c7918303012a) (w 0xb9c70a819104d6 0x1ce435d8073067a 0x1a245458fd30ef2 0x4840b986a11986)))) (q (q (q (w 0x3e0a243c313062a 0xccc6518fd31d6e 0x5cc3508897090e 0xc4c41f8e630242) (w 0x10c11e88650632 0x3f12243c0650282 0x121c43281210d42 0x504021823d1cc6)) (q (w 0x8fc754404380ca 0xa3470840658d36 0x3c8c64f892e8283 0x26147d4423d80ea) (w 0x1b2634a8fba890f 0xc22490ce4d0ccd 0x1a2c65f492f8b1a 0x2dfe6828d2a95cb))) (q (q (w 0x2bce34585bb15e5 0x22425c4c28b0615 0x20ea65fc88f0b46 0xb6c44a406180c2) (w 0x5d44eb4d0590a6 0x13243a341758d42 0x133445449d78996 0x1a2c6ff4d0f9186)) (q (w 0x9dc10b8d029a23 0x18547938616842f 0x348631c8e008c2f 0x3dfa5c5cb8b0211) (w 0x10c43b4dd79862 0x1c5e38b82ee8087 0x130a708c6390cc9 0x2aac68b4e9187d2))))) (q (q (q (q (w 0x3aa61f6873c9d3b 0x5743588fd30e8d 0x3ade039807502b6 0x113a76cc60f0cc9) (w 0x2e02701c44d1c06 0x13243e587470a9e 0x1d84530823d0d62 0x1cc701815b019a)) (q (w 0x1af43e8847700ea 0x3f420adc7e912de 0x132c530850302b2 0x2a5c3c0877702b6) (w 0x20aa0adc4770d7a 0x7ac56e423d82ce 0x2e06267882a95bb 0x3bfe08f83950951))) (q (q (w 0x652780c1831a35 0x3c041a14f5583b6 0x3db612c8d1a9ecf 0x22427b8c1a11bd1) (w 0x59c4164f738d3a 0x3e5e23b88fc9f07 0x22527ccce631111 0x374468d4fa78d32)) (q (w 0x59c0b887f29ba3 0x3ebe7b3883e9f53 0x4127ddc25f16f5 0x1f927dfc46108a6) (w 0x21cc467883b0226 0x1a7434988c88fcb 0x21bc0f588bc9f83 0x3f2e238846a9f8b)))) (q (q (q (w 0x2e860718ba11c29 0xd0a7e7c19304c9 0x38c4444fd18306 0x224412087fa9fab) (w 0x3f661a180429faf 0x3f627edc1671501 0x10e021883f1e02 0x3fa1fec76507f9)) (q (w 0x23c4164f019f06 0x192c1854fd9912e 0xe840044fdd961a 0x3f8631e8d669fbf) (w 0x4da7f1c3d91205 0x1a0a7f2c30b130a 0x5b44094fe78fea 0x305c5664fe982e6))) (q (q (w 0x31c24e4c178d16 0x3834165449d88f2 0x61471b830b130a 0x20327f5c3410686) (w 0x6127f6c16d02ce 0x3fbe1a1834104be 0x3fc640a80c701fd 0x3f761a08e371fb9)) (q (w 0x6147ee8ff11111 0x13e410a80430686 0x205424288949fe3 0x20b453f8e629fe7) (w 0x8540218ff31fe2 0x1a042448cf894ff 0x65432186670d06 0xd0c1a0818504b2)))))) (q (q (q (q (q (w 0x10c7f88a7f09ee 0x8540218fed042a 0x33e6242887294ff 0xd0a7f8cff30a09) (w 0x21dc53f8e6f9cde 0x209424288ce94ff 0x3fde6ab8a609feb 0x3fca67cccf91021)) (q (w 0x35227fcc2150086 0x20ea7fdcda709ee 0x3e342824ffd89b6 0x141426688969fff) (w 0x232426d8836a003 0x10c6d58ffea007 0x24047cc8441042a 0xc840a288e09fff))) (q (q (w 0x350c432882d112e 0x65415682cb017e 0x14142388ff90cce 0x11444b41459a86) (w 0x350c40a8865105a 0x61403c8fff028a 0x10c1a181611cde 0x3db41a04045842a)) (q (w 0x3faa022c045028b 0x10c68d81811fba 0x1161a18045042a 0x3f767f884cd1fe9) (w 0x3fae41284791149 0x40027fccffd119d 0x9645c64fdd9fba 0x225a7fecd1b171b)))) (q (q (q (w 0x24047f84fff8cf2 0x1fc2802cd572003 0x2e34803c17102da 0x32fc44b50099fda) (w 0x225c65f867aa017 0x228c7058678a01b 0x1b74764500f914a 0x404608980af0596)) (q (w 0x5340a9843b0175 0x29fc0228876a027 0x2a2c4b78b32808b 0x5b453fc0c70fd2) (w 0x125a599c16d1526 0x2fd44838ca90ada 0x296c2c88a3ea02b 0x1c3f780a318b6))) (q (q (w 0x1fd47824a3f81d6 0x312407f4c5b8c6a 0x11e459950179a36 0x12744458331008a) (w 0x109462f4b3382da 0x243c1e983af11ca 0x39e453087e90a92 0x171c2dc8dfe98bf)) (q (w 0x406671b8ac09bff 0x361c1a181491fdd 0x385c18581950fbe 0x11bc0128cdc9fdf) (w 0x23dc7f8501b859e 0x12ec08684c702be 0xb2429c861c91ef 0x40762968ed88a73))))) (q (q (q (q (w 0x14c6335853111a1 0x14ee167853b08dd 0x1984162845d0a81 0x14e480e8e270a62) (w 0x23dc26245318812 0x4076696815e91ef 0x234280fcca915dd 0x57c1b686db1626)) (q (w 0x23dc08684c71b8a 0x3947ef8a1f0976 0x2b2c80d80bf01ce 0x9640c24b138812) (w 0x222a810c3430682 0x1db2811c86511c2 0x1db67ee88b11a92 0x19927eecffd2041))) (q (q (w 0x4844584ffd9b4a 0x3f6c6a3502190ea 0xf04276502599f2 0x40a61aa8498a04f) (w 0x2302132c2650681 0x11458c47e58fca 0x5b480b502b8662 0x97c1a05017817e)) (q (w 0x20ea817cd1b205b 0x23e43988cf011e 0x40c64648a5f1189 0xd0c0c08fd910c9) (w 0x85413282cb04d6 0x996817816d202e 0x3f6643a81eb1185 0xf3c1e9847f0e8d)))) (q (q (q (w 0xb3c0128cf4a05f 0x64c7da50338fde 0x9940778fdc9f6b 0x1b4e10a86d284cb) (w 0x1f7a7eecd5911f9 0x8547d247df8506 0xcc402282651596 0x40c681888c69f4b)) (q (w 0x9967d286d304c9 0x24144028d5f11e5 0x64c72c46d39012 0x40d67c68a609f4b) (w 0x99281bc2590681 0x2e1c0ca4265828a 0x1146b0c68d1ac2 0xa6281cc9df0662))) (q (q (w 0x40f6052903b9402 0x40f410a89df1581 0x277c0e0503d898e 0xb3c5008299000a) (w 0x2984263903d0596 0x99481c82152056 0x277c7f7502b82da 0x99407782152056)) (q (w 0x3fbc2f78ff29fdf 0x115a7f7c26501de 0x316c16786150a62 0x2fd448385330a5a) (w 0x16c66b452d8c6a 0x102429c88f7097e 0x20b2298c0e7017e 0x14c429cc88b1f2a)))))))))) (q (q (q (q (q (q (w 0x1b6c3c08505098e 0x222468d8c49203a 0x114346852d017e 0x6cc0ca452d8662) (w 0xb2c16782870a63 0x484445452d8a5a 0x3bc29648f790ca 0x14b61328b3302da)) (q (w 0x14e43468b130ba5 0x8544448d1b1892 0x3bc05f8331008a 0x14b47f78b3302da) (w 0x2c4e37290228a5b 0x65462dc1d30681 0x14b41658287059e 0x11bc1c084988a5b))) (q (q (w 0x1524563438188d2 0x11c44838ff2a057 0xb2462d8ac0a073 0x3bc81c852ca07b) (w 0x312429c452d84ca 0x14cc7fe45399a36 0x114444868d0a76 0xb3c1658b330662)) (q (w 0x10cc5a54533a02e 0x11a41c08355086a 0x36946b3453b9596 0x3bc16585330a76) (w 0x9945658889202e 0x2ccc7f78331008a 0x130402980868a67 0x7540e980091fbe)))) (q (q (q (w 0xf3481d82c91582 0x1e042828509098e 0x14e4624901d0db6 0x2fc07380e51a36) (w 0x14e61988045042a 0x406c3f78a932075 0xcc402285390596 0xcc40228215183a)) (q (w 0x1414c45399112 0x36cc0eb81c11582 0x3fcc33586670c86 0x3bc10a853908e2) (w 0x3fbc1328b3302da 0x3742132c5330a5a 0xcc40228acb0fbe 0x406214cc341042a))) (q (q (w 0x8541a08d1b04b2 0x74c70b42998532 0x14b61a082cb059e 0x34ea132c29904c9) (w 0x291214cc25b0abe 0x205222ec02308ba 0x29ec7d4426584ca 0x14e60b083428a67)) (q (w 0x202229dc0db14b9 0x10c44d54a459e16 0x38c70a8469020a 0x100c0ea8ba094bb) (w 0x2b060718469059e 0x1bac1a785af0a95 0x18ac31682eb0e32 0x2ee43e888f3158e))))) (q (q (q (q (w 0xbae35e87b70a92 0x200c40285a31b01 0x344a315c80b069f 0x1c6646288bd1c36) (w 0x2fba599c5a31ab9 0xc847dc4bef8922 0x9967b38264983b 0x357654088e11061)) (q (w 0x2a8a6d2c50d145d 0xfdc3674db38b46 0x3c2e29882ce9ba3 0x1af43c08f5f1111) (w 0x1b4c1ec90029ebf 0x1af43e88a611206 0x20bc77688a49ecf 0x3d9c23b87fd113e))) (q (q (w 0x7f400447fd8c9e 0x3d9e4828a209ddb 0x3c0e4048f03118d 0x3fbe40f8479113d) (w 0x1fce3f983d9106d 0x23227feca1b1155 0x20ba801c80b1fc6 0x243a80bc80d08f2)) (q (w 0x3fb453050198c42 0xfe0ee803ea03b 0x38a204fc2af013d 0x17245474e2989ee) (w 0x25262e88948951f 0x391a79fc5c91e7d 0x158c60b4e478d16 0x23ae2e688ea982f)))) (q (q (q (w 0x249a709c0a51c25 0x1a445dc49278d3e 0x264e2e889929773 0x8ba6c0c6971b01) (w 0x17bc7d250398d16 0x31b634e8c6c9f4b 0x2ae20c6c18d0aad 0x388418645578d26)) (q (w 0x30be2f78c2e9573 0x3dda6ccc69d1b31 0x1a445974e218d26 0x3dde0b38f94965f) (w 0x37524b5c69312d5 0xd4c6bd4dd582ce 0x22346ac88f29af7 0x1c6445a4f959122))) (q (q (w 0xf643694719918e 0x10b41aa8bc08da7 0x200a5e0c3a50826 0x17942f083d90b46) (w 0x3f3e7e78340a077 0x2cea591cb231449 0x160a59dc7770f82 0xa446c5503f8c06)) (q (w 0x410630e84bf0976 0x37f2821c9bd1b01 0x353a822cac714be 0x168c752893d1276) (w 0x24f610a85d29277 0x9941a0824d107d 0x36043dc88f29a9f 0x6ac2e7898a8f73)))))) (q (q (q (q (q (w 0x35f66be83089317 0x20247c083d91c85 0x228c46788c71182 0x5846ab87fd1c87) (w 0x22aa823c2530466 0x1e047d6881902ee 0x1af453090030ec2 0x94c823817f1b4e)) (q (w 0x99441f834102c2 0x227c53f881e82ef 0x240c3e884c70da6 0x5846d386bd14c2) (w 0x29ec3fe46d384a6 0x94c0bb81610da6 0x5de132883f0682 0x3fe461b817f1b3d))) (q (q (w 0x23044048e430b46 0x5dc45188cf118e 0x5841a0823304a6 0x37ea0bbc265107e) (w 0x5dc369c1b90ba2 0x99441f8d4f0a36 0x1ff60fc8f6482ef 0x3682433c47710cd)) (q (w 0x3e247af890302fe 0x36dc0bb4a7f82c2 0x381a0bbc265107e 0x196a6a7cac7208a) (w 0x7e46134d9f8fae 0x3e4c0bb4da18b9e 0x265441f417784ca 0x15cc4d749958b92)))) (q (q (q (w 0x5de0bb83428ae7 0x40c24d7c265107d 0x38745e24d4f9a9e 0xa3c41f89cf1bc6) (w 0x94c53f4dfb8d1a 0x202253fc265107e 0x369c53f88c71fc6 0x99441f825302c2)) (q (w 0x20ec14390109c3b 0x233c43981951ff2 0x58470e817f14fe 0x5dc6fd883f049a) (w 0x604419417784ca 0x24164818a9f120a 0x20a20bbc1770681 0x22ea53fc875153e))) (q (q (w 0x2292482c161120a 0x152481d4dfb88ee 0x390e62f88ba9c3b 0x15ca0bbc1770685) (w 0x9542e58d3b1b7a 0x5dc5618265107e 0x30f20bbc1771632 0xd0a2b9c5270032)) (q (w 0x2fc11083071ede 0x25fc14182cb0592 0x26ba183c9af0682 0x23644824dbd9b6e) (w 0x241635e87b71c3a 0xf5c00886231879 0x181c56485270b4a 0x202c2868d810bca))))) (q (q (w 0x233446188bb1bfa 0x1af43db8441120a 0x1f0438c87e90f2a 0x37f46f443d7952e) (w 0x387646688c31176 0x8cc0bb826b07ad 0x1d3c1b043d784a6 0x1bc64b852706ea)) (w 0x2014437850d1216 0x1e5446288bd116a 0x7afca8b0fd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,10847144907794660253719),(11,103375185313602399407587400),(27,954875282531164297),(31,128103306305670),(33,14966702233),(34,1004403330808021039),(47,7453250304037310570635),(48,9150404801458388541468),(50,4464621008333423632416),(69,6493974575657780330632),(71,76171477058537498595442720),(78,4612104892779514535976),(79,134700644655253),(87,8458212977707206202495681706565658),(88,282277532887434866873424109578),(92,66196547657538609962229900),(94,4722780864068981317664),(97,34456525915544701768908806),(100,38690090808156164995727385),(127,837755301188075542),(136,224852074258438),(154,102265051635847),(156,119859250954395),(157,3383607),(160,102816619405459),(161,4612104892778641981480),(162,12953395247),(167,824251650810200202),(173,38690090853200959778775087),(180,10551947470165225160721),(186,35738087718941),(187,76171477220698975918022784),(198,911232676960712175905661231149),(200,222104838832168),(204,837769592356388891),(207,15089999668772650590265),(212,6125540256393235927987932551790632),(229,891425031574052344718489616454),(248,17531121683048928624328710),(262,386576056749472643801173466243810168381466),(265,995398333932773533),(267,6369444173129812637842476311650351),(274,122057670385831),(286,105563585773601),(304,72846488499401277683646608),(306,106115154051119),(320,9298276025712023109664),(332,76171219038350535688724649),(336,921139219441970303187357958226),(338,4929207425354548001194448855941256),(344,1098977826827378841),(360,968374537145409671),(373,21270183533374755887155677310042308632),(374,14630756445),(387,106115422937216),(406,118477903405421912725274630),(411,11806479192865622130736),(420,1468229558783762438),(422,421970740470230873575832562115997887414300),(423,61149356163810470992470466766716665872),(448,74961592138866218084008086),(450,1094495120404390089),(451,16711819465),(454,1049431081818857606),(466,8634076146023963771018),(469,1630361895557636173),(473,106114617417873),(475,1135043460169924701),(482,8117382631936224346265),(491,12656157515223911387548886573962021558087501701711287242719353),(498,16107839632),(499,35737886392352),(501,27506272503542194532073478),(506,3473536),(510,14352080346988189212690),(514,999917329071677587),(529,1116992773347090489),(532,4612095889977903415318),(554,9187577560622870315189),(555,119861331779735),(558,14564253847),(573,11437499272096421175318),(579,102816619577490),(585,842273746840600714),(590,576510785921220633),(616,9150566931049000927325),(620,224306613780509),(632,138553297944732),(633,1585329197147226129),(662,106115422937238),(664,127005875404967),(665,106113140916257),(666,4612231017210392879133),(668,1581089),(669,100617461899411),(677,1657386792527913033),(683,68727262109756),(684,891425031574052344718489354278),(697,7261360160768925175141195842125895),(711,15906463915),(714,8781708649806372921510),(719,8781708649257690808459),(729,33853944816841031007174696),(737,9187577558970112794791),(750,38690090848689112069111840),(758,15906709713),(759,139104932995265),(760,130307833077937),(779,9003105606937009897652),(789,61149599567608196705190767746540240912),(792,7627107077052457967525339045756980),(793,921139219441970303187357696050),(802,1121531011081502901),(803,1139545409590984885),(805,120409073868934),(814,16376365180),(824,599228873367202145805271425056),(836,3539072),(849,213856219643910),(850,13651153631026661179442),(851,216055242899462),(852,218254266155014),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,3023169),(860,3514655),(861,3547451),(862,3383424),(863,113643749973274493660758072),(864,3186959),(866,37783396483989687744757812),(867,3186967),(868,4612095881731566329888),(870,3514649),(871,27202970889757340920266758),(873,74962256293718160435437736),(874,130853696225326),(875,3514653),(876,4722875425365692776465),(877,3383583),(879,119857237680263),(881,136905573982361),(882,2351232),(883,216057524879400),(884,563012083009732650),(885,220455571390504),(886,216059672625224),(887,61479310120983581885907971940762877992),(888,1004405532986228875),(889,162181455118376),(892,164380478373928),(895,556754126814246795081845493647221792817196),(896,3481903),(897,3547439),(898,3186995),(901,207996898847108949220239237138),(902,9335115473419337425074),(903,4722780858017976107030),(905,3547447),(907,36270136028414079079350296),(908,7505115550093248009750285254524978),(910,3383611),(911,3416379),(913,563016481593065532),(915,1094492919233421465),(917,3350845),(918,136355885244595),(924,3547457),(925,3187015),(926,3099395317538511470598),(927,3219787),(928,218258695880776),(929,3285323),(930,222656742391880),(931,224306009833544),(932,3285329),(934,3318087),(936,3187019),(937,3318091),(939,3318099),(940,129204361674891),(944,68725584363552),(946,3187027),(948,68725584298016),(950,106394770402113081545064480),(951,316947410068982056475947171862),(952,3514711),(953,65288894165720245814345873),(954,3383643),(955,3416411),(956,3514715),(957,37480131907821365445066780),(959,37783396497502685851615297),(962,4722762843619466625046),(964,3023201),(965,96718788228419618752167965),(967,2842752),(970,3449191),(971,3481959),(978,3383659),(979,3416427),(980,3481963),(984,33853944816845430664527916),(986,8892402621749313249456),(988,36574286196933771584536624),(989,576522881959002160),(990,563012083009781840),(991,1099011914909311159),(992,3416435),(993,3449203),(994,1670892643272114214),(999,9003105606939157643476),(1001,38690090862202111517982752),(1002,7084252354570109820987),(1003,63145794036037720617211347521329856569),(1004,36573880323514957748928556),(1006,576529479028670524),(1007,1053945129424298158),(1009,576496490458251296),(1010,777502516148493539412450148399),(1011,576509136654090295),(1012,3440768),(1013,62480206769723252257225476491819876377),(1014,576509136654090262),(1015,14161469587),(1017,1080949682140225564),(1018,1121530462466654360),(1020,9298262516566905512115),(1022,1058448729051619496),(1035,117659959230487),(1062,9298028305192797995054),(1066,8486186851289478258711),(1075,963872582959571002),(1128,1094495120471548102),(1129,14832836817),(1130,126453501706287),(1131,176473763954710),(1132,1117019161626460249),(1133,8486186887577791701081),(1134,562985690770702365),(1135,1117024659184681049),(1136,1288079525166710806),(1137,86447346669393527330840598),(1138,3449209),(1139,299615645461891771489036132384),(1140,316949224343213728106459562016),(1141,8966176093294126874824),(1142,119311441690777),(1143,36574175471417936736157721),(1144,193519952724033),(1145,13872496542763753201752),(1146,1035947773545725979),(1147,14631256091),(1148,1094495120404078731),(1149,2596457946921626782605488307961888),(1150,576527280542253112),(1151,70374918848544),(1152,2891904),(1153,70374650413088),(1154,188591443206769013451876946889853976718153160109989936),(1155,139104933011672),(1156,3099395317540793450536),(1157,4722884455657577693222),(1158,4722911482203815600184),(1159,544999334170386520),(1160,74962256325246109491986630),(1161,576522881690370096),(1162,3547423),(1163,61147003124512628533347499552801423432),(1164,37480722275684918531293224),(1165,129205167055014),(1166,11142297321521979711530),(1167,12550619179),(1168,76171514087164425658622131),(1169,100617059221639),(1170,100617059246215),(1171,11806425149669892284448),(1172,3506304),(1173,2547840),(1174,8855139778499468304443),(1175,1067482319538315442),(1176,8523395679932774555783),(1177,124523824041323385426673696),(1178,1094477525801844870),(1179,34456378341592113233592338),(1180,11437526296992653131814),(1181,4237642543515028428393852329292736487647207468),(1182,1080995317913796655),(1183,109962371203209),(1184,126457864577158),(1185,2629947),(1186,4611978784842518511658),(1187,1139543212648366288),(1188,1044962122311065775),(1189,136904768675993),(1190,1139547611231568050),(1191,9335137999664885547210),(1192,1121530463808848073),(1193,3514721),(1194,2892097),(1195,37782289530702285125320736),(1196,3121473),(1197,120407060603014),(1198,38689020838453646253621274),(1199,1562782060006162458),(1200,1292566082363932698),(1201,707150362641645626),(1202,102814874558598),(1203,316949224343213723158590046230),(1204,2629943),(1205,126042102344546816096698427),(1206,1292563883072208918),(1207,3449175),(1208,1135039056150757441),(1209,2547999),(1210,139103053766856),(1211,1117010367546597430),(1212,2892119),(1213,3416445),(1214,15637840039),(1215,106114953126063),(1216,213310893555784),(1217,9187573046026784006295),(1218,12550815883),(1219,3394597262067920928800),(1220,8191340775807120490643),(1221,8670811988390934077609),(1222,1062978718233223343),(1223,16174817455),(1224,1139547611231699122),(1225,127005875372207),(1226,1085494516742807598),(1227,136352327803005),(1228,9298280537558256320614),(1229,136352327802993),(1230,13577366650333306880080),(1231,16644571265),(1232,1044962120432017583),(1233,127005875364010),(1234,8929260079443331440723),(1235,1134992872366907451),(1236,13208413754460270542886),(1237,116560246309013),(1238,1071959527463968907),(1239,106115154428032),(1240,1071962826468614313),(1241,1035930179346415643),(1242,16644964481),(1243,102816619602090),(1244,102816619372691),(1245,1085498366644265136),(1246,3481969),(1247,1117010367009726510),(1248,138554573168849),(1249,130853629116465),(1250,8080516165936191045776),(1251,6494024117452704669832),(1252,15972311079),(1253,8486484158686758821927),(1254,38690238458672697787777056),(1255,16040878255),(1256,1918659564040838266886),(1257,32340684347767820887670790),(1258,1693419988129865753),(1259,224306613936200),(1260,9150639008432972570679),(1261,1116998270905163831),(1262,316932297315501115712523730970),(1263,16174817449),(1264,13208332681418425950255),(1265,105561505374267),(1266,3121467),(1267,1715904447336824858),(1268,1071985919098314891),(1269,1139543212648317098),(1270,111834973357709642949214290),(1271,130853629116459),(1272,130853628108839),(1273,16980344949),(1274,13577380161131920097297),(1275,7464456616006681276377449464774704),(1276,1139544862318485724),(1277,9335052420824927125704),(1278,8191340775256492564627),(1279,1445686270402904086),(1280,139102986346675),(1281,1139481082321371168),(1282,130853629149353),(1283,11585073225236054728730),(1284,1103514963975757970),(1285,1071952929924366481),(1286,13355960682153647882282),(1287,13356582241024900415530),(1288,4722848401019082522671),(1289,11437445227251558137903),(1290,34457559077345613054541842),(1291,138546586230899),(1292,13577871088677286715472),(1293,14020088508102268911676),(1294,102816619495578),(1295,1094495120404332698),(1296,13577366650333239574576),(1297,999917328870465671),(1298,8191349782456284315798),(1299,74962293218737005958660296),(1300,134704738697353),(1301,100615380688935),(1302,8634112159971199967296),(1303,61484137663793644405439341881795108962),(1304,136903694131305),(1305,136903694622889),(1306,981878737481195666),(1307,17833685210871661313736710),(1308,69955552220664109067963232467118645286),(1309,1094477526070509718),(1310,13208990287230585815078),(1311,4929217333710565580711211585167494),(1312,1139543212648243404),(1313,16913006721),(1314,74958714054926967767793696),(1315,8966117539351138853014),(1316,8191322754810400415879),(1317,133605831188693),(1318,8966135555399117086874),(1319,1121530462063894697),(1320,999917328870744214),(1321,995408229403074696),(1322,118209782145162),(1323,4722780862416022618134),(1324,999919527894032538),(1325,1094498968359362743),(1326,67103352950426297659785369),(1327,563016481593032760),(1328,70374918914080),(1329,576511335945879578),(1330,68725584314442),(1331,1099011915513651410),(1332,8634076146574324023500),(1333,139104932790440),(1334,8633918497494601515146),(1335,76171514199766513923891408),(1336,7505387856700126030729720984199195),(1337,13873055053439984148568),(1338,1085497268072095913),(1339,13356005721448725102666),(1340,9187564047074940551344),(1341,12953297049),(1342,134702725243050),(1343,76169189527148974479720480),(1344,1288061931168702486),(1345,1558314196654440474),(1346,3911052058430999183366),(1347,9335124487216131956941),(1348,576491542320398358),(1349,70370891874326),(1350,8966176068551893532811),(1351,1085494518957400233),(1352,106114214789265),(1353,121504625524768),(1354,1035925232752582790),(1355,3408000),(1356,132505379938449),(1357,576529479565672508),(1358,576510784042172438),(1359,576529477686001693),(1360,69521204589670402100478086),(1361,576529479565672540),(1362,576529479565672539),(1363,100616656593031),(1364,1053958323832209555),(1365,8966176068551625236614),(1366,6863008549520195043499),(1367,589312353927108400713109340186),(1368,576493191252230170),(1369,1058448728716075162),(1370,999917878962176135),(1371,50583440990233),(1372,995407130629849244),(1373,8486502191785355919560),(1374,13356163207),(1375,623996742240588306150480822446),(1376,601705962445645239899238138009),(1377,16175161566),(1378,1288077325875019802),(1379,576527279736946744),(1380,13208413754460270772294),(1381,15772475614),(1382,136904701575337),(1383,136905641320616),(1384,136905506881704),(1385,1121529913046130869),(1386,32946327979816186408239144),(1387,8781695141208057888968),(1388,1121530463808970968),(1389,1139547611231781084),(1390,11585037213481465954351),(1391,7674566194725924208775),(1392,1080992019110232231),(1393,76171514204273412018692263),(1394,8670987650769452613770),(1395,1121529911972389045),(1396,1558296054712582203),(1397,614085362801592058547415859383),(1398,8670969634721743126733),(1399,9298276039463033012434),(1400,4464634540574997348384),(1401,8892389112049741201553),(1402,136905573965977),(1403,8191340772507713495179),(1404,70374918914073),(1405,1396163716999209010),(1406,74962293209729256948105416),(1407,9335146994218279608473),(1408,1139544312226996437),(1409,8781713157805590659276),(1410,576493741612089370),(1411,4722875425365424463904),(1412,1121528814205984976),(1413,96718234826095207838384153),(1414,12282380423),(1415,576522881958805552),(1416,316946806196318507277968867360),(1417,981886981938348054),(1418,626472622171621152804904214728),(1419,133605831123122),(1420,16175128798),(1421,8523418201229513908434),(1422,9298244509318174605513),(1423,1842040971433844776),(1424,9187573055923462799573),(1425,73148203436467520950984854),(1426,127005875183751),(1427,576496490189815840),(1428,601692661014597148005957599258),(1429,128655411265710),(1430,12282150963),(1431,563012083009585200),(1432,999920078253408339),(1433,73148645725928042867335277),(1434,8523395679382683443335),(1435,1071957328373555345),(1436,576496490458316832),(1437,8458081755156015649691427482067026),(1438,940873120095320660024565923891),(1439,83021718093850),(1440,1666466560019808338),(1441,36271907132035531643879464),(1442,63140926257732844179407098236942032968),(1443,37783101318056363772248104),(1444,3763460089243790032902),(1445,9335151511563212128460),(1446,76473745650166570851860680),(1447,136349106503727),(1448,999917878961684563),(1449,16711876725),(1450,114857140314786375599358012),(1451,562985691509030944),(1452,12550619187),(1453,8781713157805590683853),(1454,3357703773920434716701),(1455,139103053611165),(1456,1080943083996774432),(1457,37480832969660159670714408),(1458,127005875314838),(1459,11806492703664571342873),(1460,113652604392412726822567977),(1461,5030631864864080928439485368787144),(1462,73148535482366097423524041),(1463,1085494518957662409),(1464,132504104468625),(1465,9187550532427432255689),(1466,1085498367919333575),(1467,1085498367919333552),(1468,76171477315286115515269330),(1469,1425552),(1470,105560699969583),(1471,1139547061408858291),(1472,864776896603971648),(1473,1139544311555875029),(1474,8191327264457341984921),(1475,1139544311555612853),(1476,133603213615258),(1477,7969817691493806317718),(1478,106114214764689),(1479,916177787583101432530488442964),(1480,1085496717980950733),(1481,15973703895),(1482,886432171481282684979732340834),(1483,36271648864101102147436584),(1484,8523395679932775022793),(1485,1445725855304843296),(1486,8966104026352293486731),(1487,8670969634721742938251),(1488,65289927314005407328051336),(1489,1071983720075436198),(1490,120409074057373),(1491,8966180598543021744346),(1492,8523395679932774531207),(1493,76473450479736795956920521),(1494,1139543212648243401),(1495,626471110903657165626373988556),(1496,102816082534539),(1497,129205166907531),(1498,73148203431966121018425546),(1499,576493741612023834),(1500,1657393389933232205),(1501,999917878961135639),(1502,1666466566462398514),(1503,1666447872617250931),(1504,599233709365912283561411625098),(1505,599233709365916789913845137612),(1506,133603213631654),(1507,9335043363591919697976),(1508,121510733349021),(1509,138554573168861),(1510,32038452888361113923944458),(1511,8191327264457543041159),(1512,13651113095329265180691),(1513,71939646596776408078729384),(1514,1139544862318362829),(1515,9187519002281500024982),(1516,16712106073),(1517,1121530456224530464),(1518,136904835670196),(1519,136903762043084),(1520,13577668391508340703279),(1521,136903761952921),(1522,222657211916315),(1523,76473745663672971553325268),(1524,136905372664009),(1525,1139541013624946888),(1526,96718788498638895130804256),(1527,9187519002281499877529),(1528,8966117539901095518355),(1529,11806479192865622065184),(1530,139104933011688),(1531,9335174029561080225960),(1532,139104932823221),(1533,606656211150314794087949148298),(1534,139103993290957),(1535,1089973926376145066),(1536,1090000867967975594),(1537,17531343052985563827470346),(1538,576524531696156754),(1539,4722888963655520280658),(1540,133603213631638),(1541,874060931337305936670510252112),(1542,972895730300797011),(1543,102816619602074),(1544,85220741349398),(1545,136905372663977),(1546,7969754636150751019153),(1547,9187519004481060266153),(1548,136905506881717),(1549,9335174031210750632136),(1550,38690238395604159854518298),(1551,1288059731944095769),(1552,1067475172176052429),(1553,9335174031209609765079),(1554,76473745663681217957617864),(1555,9298240007917839073450),(1556,133603213631642),(1557,1121529911972421813),(1558,819738705199775883),(1559,1121528814339891369),(1560,139104932790485),(1561,32039818118579697450835978),(1562,134702725243034),(1563,4169450597799847788561),(1564,8191340768109532520602),(1565,9335169523761758757043),(1566,3173218324833016274950),(1567,995415378108162204),(1568,1842034374364004401),(1569,13208413748962376736809),(1570,6368958884011645846577117779017768),(1571,1612398074985767010),(1572,12953297041),(1573,36272091640008665385730100),(1574,1094502817254269082),(1575,63140926257734053179022696360545189960),(1576,8966176086144348250251),(1577,8966117537701804040339),(1578,1121529913046376658),(1579,1121529913046393045),(1580,10551947485560669921312),(1581,12953395367),(1582,1666430276136091730),(1583,316950131222090942203143323680),(1584,1089990971155439762),(1585,74962256325246109492125894),(1586,15200693644017212915800),(1587,139104395952333),(1588,136905574113449),(1589,9335169527061636006068),(1590,4169432583401338306577),(1591,12618090910408166268950),(1592,12618090910408166268998),(1593,1094477524124123270),(1594,130872971751863002314694698),(1595,139104932790453),(1596,1950089428668301334),(1597,1581105),(1598,1121524414548639924),(1599,1135044011537268916),(1600,13624279181),(1601,12765561280206010277917),(1602,15680781871742624333872),(1603,8191327264457341853834),(1604,32038674276311596202786826),(1605,102816082509963),(1606,114852675792881974466011165),(1607,130853696299051),(1608,96768768688167),(1609,1116992769119141913),(1610,34456378341592113233592347),(1611,224854087524358),(1612,11806479223652350337056),(1613,114859759342597481028821024),(1614,1747432393037717551),(1615,222657211752454),(1616,96718788228419618550841369),(1617,1819489987075645487),(1618,120409073991837),(1619,8781717661405284794543),(1620,133605831155925),(1621,72846562340433964538658991),(1622,132502896590993),(1623,129205167055002),(1624,981904030141407378),(1625,188572150399041),(1626,477423346976440326),(1627,8781704123664878059658),(1628,1085498363825406097),(1629,8781695141208057569449),(1630,133603213615274),(1631,131957099831405),(1632,133603213394067),(1633,3506241),(1634,562985691509047338),(1635,1121529913046163637),(1636,1040428282691272873),(1637,12550750355),(1638,614091106047866526267778638024),(1639,16443138216),(1640,9335052420824927109274),(1641,1630433364417462314),(1642,1103514961828012178),(1643,98416425255046),(1644,8966135548799832473746),(1645,114852675792886373519163437),(1646,8486502191235264069766),(1647,69521425968616430548181126),(1648,1094498968963571890),(1649,1094498968963571893),(1650,6125438744705404038538038238920710),(1651,73450582456316567458594962),(1652,132502963740842),(1653,127005875363990),(1654,71939609680754869359984774),(1655,589329282504820461436558229638),(1656,164378196393990),(1657,1040449725651321031),(1658,599232499111764944048062873734),(1659,31131758528153741401669642),(1660,1116994972370542650),(1661,1139544860774793372),(1662,13651113095330943262802),(1663,1878064824006098994),(1664,576487143736950822),(1665,11437499272096421175334),(1666,136351656190009),(1667,1049460773398061206),(1668,4908892835657731691631724427624587),(1669,9187564047074940698790),(1670,11585118260682304167978),(1671,1135035763588415581),(1672,8707921672963121168558),(1673,13651113095330943262770),(1674,1139547611231772898),(1675,1071985919098724522),(1676,12886081569),(1677,1179695),(1678,936845488912662575),(1679,11437765008663691845682),(1680,1121529914053157045),(1681,1071957328373563527),(1682,7674638256167917256751),(1683,1540279456911474743),(1684,106114214731921),(1685,1139547061408858292),(1686,12483526683),(1687,1080966175620202523),(1688,12987084357369210339357),(1689,824256600088977543),(1690,129205167063215),(1691,1085464278964977830),(1692,138554371817681),(1693,9298244511517399384240),(1694,8781690634858845749382),(1695,9003105602539030462620),(1696,16106790929),(1697,138548934844507),(1698,1099011915781652655),(1699,1116978479696125980),(1700,1117012564556595289),(1701,1139543212648366256),(1702,224308023312483),(1703,5111781311528574055189794104475704),(1704,73450730043779953600913542),(1705,8670987648018593210506),(1706,1089998668676251814),(1707,138553096110173),(1708,138554706436213),(1709,623991297499098549949783703596),(1710,10552519480646496944150),(1711,9298248963432396005392),(1712,9335147008512534962344),(1713,139104933011692),(1714,8486321992267675230262),(1715,139104597442794),(1716,9335151511560057643179),(1717,1071953480082858119),(1718,1071983716652630151),(1719,8781708649256550097071),(1720,67103352950441142543122578),(1721,1071983716719779975),(1722,3099395317539249807366),(1723,139104060317896),(1724,1121530463741853863),(1725,14295900304),(1726,842273747579052207),(1727,134702725136523),(1728,13577348635934797389872),(1729,111225640025577860217970735),(1730,134705611301043),(1731,139104396075228),(1732,1121528814205984944),(1733,914332989407846546),(1734,139104932954293),(1735,1004422028345139366),(1736,132503232192657),(1737,13355929156955920621615),(1738,9187550532427431927977),(1739,1071983720075223209),(1740,11843949168155032944672),(1741,16913465473),(1742,35737819283481),(1743,4237653433547751752397817062144158583019479124),(1744,9298240006267967332527),(1745,106114617516192),(1746,61484137663793644405439341881795108967),(1747,136353804386393),(1748,14362026009),(1749,14362542169),(1750,134702456807590),(1751,15503966383),(1752,8597218688323234226386),(1753,4722929496602325114972),(1754,96768768655403),(1755,15772401839),(1756,7969961806681882173575),(1757,1071985915743035531),(1758,1058467971176259712),(1759,130857521504425),(1760,76171514199768713148104873),(1761,66498483964537087903039633),(1762,1121518367436062921),(1763,127557711364185),(1764,127005674037415),(1765,8781704146205202055343),(1766,132504104632497),(1767,112163810410637),(1768,2332699959924212464562009437978630),(1769,7969808679346547925128),(1770,576523980329312285),(1771,1139547609419579561),(1772,119311374590104),(1773,129204428857483),(1774,1441218405574606873),(1775,128105386942614),(1776,207175479537516550),(1777,9298276039463032750258),(1778,999919524135018579),(1779,130857521545391),(1780,13208386729564038815782),(1781,16175055023),(1782,100617394970791),(1783,1071957328709157039),(1784,8781704123664945242247),(1785,69521425955105635021537414),(1786,74962293218737002804281519),(1787,1094498966211616915),(1788,9187577558970112794774),(1789,1135024762164027481),(1790,9298276032309361516649),(1791,9335137998015013798062),(1792,136905574195431),(1793,6936839127603273488371326264623110),(1794,1121523862846480534),(1795,9150675058121249792105),(1796,9150639029324163661929),(1797,9298249001915302977622),(1798,981870491076845706),(1799,9187564045974891823249),(1800,136905507012789),(1801,12550594707),(1802,118209782366361),(1803,102816619585704),(1804,1135041812513841332),(1805,9298249016208954138736),(1806,7261726634849427937639114338082854),(1807,12953444521),(1808,1711436585662898236),(1809,113643749955257346237980728),(1810,1071962826267287722),(1811,1099011914909573335),(1812,1094495120471548039),(1813,1841985993033531402),(1814,8191345281055143190685),(1815,1094498968963571829),(1816,8670969634171383144587),(1817,842273747042107546),(1818,6899906541816393212043),(1819,7121285486199533084817),(1820,133603213631658),(1821,842270998262898835),(1822,133603213631623),(1823,102816619495574),(1824,102816619487367),(1825,5111736711228493786957809139253280),(1826,34155253799430815851380785),(1827,1004403334030155911),(1828,70730720759141332610760839),(1829,139104932831445),(1830,9298262511619103187123),(1831,1071957328440713385),(1832,999919527893614667),(1833,118209782366355),(1834,127005875388591),(1835,127006143864982),(1836,9298280542513910939817),(1837,118209782268039),(1838,68725651472416),(1839,1040454121281675399),(1840,100617059377302),(1841,14967038042),(1842,126456051392551),(1843,100617462005907),(1844,119857236893723),(1845,1085484072456224913),(1846,75264524642109965081100456),(1847,12953296943),(1848,66526628151328),(1849,66526627758105),(1850,8928908745346887942176),(1851,8117486214727653818512),(1852,66526359715872),(1853,837755298705260571),(1854,1630433370859986986),(1855,9150620988537844391975),(1856,1085495069049110694),(1857,1094495120403939478),(1858,1094502817254269129),(1859,28455182449),(1860,1396163716999208998),(1861,1071985916481233065),(1862,1139544311555645621),(1863,96718788444595699669393440),(1864,990912328102002771),(1865,11437247068317056942099),(1866,4612203994514123972650),(1867,138554573168781),(1868,1819518574713471015),(1869,118207768879242),(1870,601710798849949524908637053062),(1871,16711065689),(1872,9187550532425552830630),(1873,136355549028417),(1874,109412398870107956040917039),(1875,72543223887199210361200780),(1876,284752506234715910802440798214),(1877,106114617442449),(1878,1099011913835569335),(1879,279794095952431733781381193750),(1880,8191327264458147258515),(1881,131406874632330),(1882,222659493994568),(1883,38688983913431503001018386),(1884,297140974715081595626671513649),(1885,98967926202513),(1886,224308761436232),(1887,222109000056931),(1888,74962256325246109491781798),(1889,1842038771873669164),(1890,842259452384067718),(1891,13208337187768711438383),(1892,157240296472602),(1893,2535600816102142037683230346780724),(1894,8781442908838773801098),(1895,1914089222441812010),(1896,12987070839973459787793),(1897,37783396483989686670753832),(1898,213858971246598),(1899,132503232192687),(1900,1121529913449144499),(1901,8892402629995449114800),(1902,136905372803252),(1903,130853629149233),(1904,8892402629446632841386),(1905,954875281457422473),(1906,8966135553199758000274),(1907,106114684526745),(1908,1071983716719780009),(1909,576529477149130781),(1910,1058448728246075526),(1911,71939720181062680058085511),(1912,213858702778378),(1913,57491423240200901257642513571950837778),(1914,34155253821948813988233265),(1915,544971292731113504),(1916,1558295504352665629),(1917,35738154827808),(1918,1121528812057993369),(1919,1558304301049856011),(1920,102265051414550),(1921,911198831169941733438311465008),(1922,139104933011676),(1923,4722884429816101527578),(1924,13872496542763753201720),(1925,127005875404950),(1926,576510785451458589),(1927,4612194960923368480800),(1928,8892402621749917253808),(1929,11437526291494759424041),(1930,1396146124410372123),(1931,2176950012070290743302),(1932,38690238179429178918953002),(1933,8276139231400080858977336694308914),(1934,1139547611231772903),(1935,8195009592078595304595239553302568),(1936,139104597270728),(1937,27179474962),(1938,11142099159290017587238),(1939,950361788171845811),(1940,1085497268340654256),(1941,1139543212648169648),(1942,234213022099636242),(1943,4362567736),(1944,37782363281649782474809391),(1945,97311141625888),(1946,13651108587333000773682),(1947,139104933011613),(1948,1139547611030438069),(1949,1612380482799722566),(1950,13429788193594314154028),(1951,1085494517279621265),(1952,8117274542246364061836),(1953,1139547611030438056),(1954,508942496047685664),(1955,4722911480553876881456),(1956,576519582752784426),(1957,4722884455657577725994),(1958,7261399777570449922909246547361830),(1959,292762566370123794),(1960,8929061901823508865193),(1961,344407132515148118647215148768832901570774),(1962,15637840049),(1963,16643727447),(1964,102816619348082),(1965,842267148361449518),(1966,1139543211104600221),(1967,2698716878979033792525596583785972842927226902),(1968,563016479982411808),(1969,589329584920792334981152489639),(1971,7464521014881219551691028959117360),(1972,96718788228417968478093329),(1973,19646963250823611354791942),(1974,106114751733807),(1976,108203104088588605979025455),(1977,1966209),(1978,85770296107069),(1979,576510785988304918),(1980,599233706930532178887803527200),(1981,7969754632302258978961),(1982,14314966166514163875880),(1983,1121515068699803817),(1984,871584749912737487254077046801),(1985,1277985),(1986,12953485487),(1987,134703127879855),(1988,16107307089),(1989,2064513),(1990,16912711773),(1991,1135043456008904736),(1992,12550815771),(1994,113648325292791358691418200),(1995,576527280542244920),(1996,14966014038),(1997,1080943083996807200),(1998,824242854582960266),(1999,9150404794861318774800),(2000,9335169514413695025309),(2001,8892402614602017669289),(2002,1121529364297031849),(2003,2031745),(2004,10470162465),(2005,8781713157805120503947),(2007,12953436313),(2008,806214706070511642),(2009,299606879753503327853501440057),(2010,1089998115900416169),(2011,6937420966373134871370592548429897),(2012,4722848401019082498074),(2013,132504104607918),(2014,8892402629997260775591),(2015,8228216246803560079508),(2016,16913399937),(2017,1059715361652860161445872271386),(2018,8855491099955487432747),(2019,136905372786904),(2020,3210026233591258021926),(2021,968389381894357081),(2022,6287707926264115781526423093952522),(2023,1080970025589129360),(2024,12953264273),(2025,576510785250131994),(2026,100615582834774),(2027,131951059410991),(2028,9298212957725321977899),(2029,157234122432534),(2030,9298248954636302745656),(2031,1058466322579603590),(2032,1139544312495554741),(2034,981887535050621074),(2035,1139547611298709656),(2036,12886147105),(2037,1135024764043100249),(2038,10470228001),(2039,1080981568514555993),(2040,12987624804170586619936),(2041,16644243545),(2042,1135043455740772441),(2043,9298140883638878404640),(2045,1117015313335664729),(2046,940906973449409311594649436220),(2047,14020660473501886152764),(2048,1116976279062282272),(2050,76171477202652688819421216),(2051,10201727009),(2052,106114214723617),(2053,138554573144173),(2054,114857251103395483231158332),(2055,7707939646129764596837884078243900),(2057,54407565547911714012545164),(2058,76473745663672971284521112),(2059,963856092365529116),(2060,4612231017211802476632),(2061,8486502191235264340118),(2062,702645113344196696),(2063,9298276039463033053394),(2064,1135026965348057115),(2065,1288149352677900310),(2066,86447346525261848728248342),(2067,1135028616763703505),(2068,1117012018358452376),(2069,4722911480553876947000),(2070,16174817425),(2071,1837530776347484185),(2073,599232500034174211926862971030),(2074,1134992876594987040),(2075,12953395345),(2076,122607359090854),(2078,1035934029449674926),(2079,109412029908191688335450154),(2080,4929185149688613447311567464358044),(2081,15680277460337686274096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569485,get4 s2569485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c7af89051c39 0xf5c16582c9017e 0x26bc129844102c2 0x5dc11987e90f2a) (w 0xf5e44a8343060e 0xf5c0718225059d 0xf5e0bb8341135e 0x36020cdc19b1211)) (q (w 0x5a2482c5a318f6 0x22c44128169817e 0x338c393880b0596 0x145c4bf8253050e) (w 0x1a2448a834110ea 0x22a40b4881c9c3b 0x338c393834f0596 0x8cc4bf8253050e))) (q (q (w 0x24141a0886d0a2e 0x1edc132883f1c3a 0x5dc34486bd122a 0x31d21a7c3d7060e) (w 0x24160f5893b063e 0xb2c45381691035 0xa1c67187271002 0x241441f897f04a6)) (q (w 0xd0448a85fd0466 0x1af44de87a90fb6 0x21ac4598e870d12 0x145c0bb834f1176) (w 0x207a1a7c3d7060e 0x201416588ab02d2 0x94c1438ce30e4e 0x26bc437851712fe)))) (q (q (q (w 0x3e220b4c689122a 0x136c46f88ff0306 0x20dc0b088c9153e 0x20146a08e78920b) (w 0x24140bf818111be 0xd3c0b4834702c2 0x5a61eb830702ee 0xd3e24283d90fe1)) (q (w 0x323433b8e2f09a1 0x3c0a268c83b0642 0x168c1a1818118f6 0x24164638e87137a) (w 0x134249dc5211a01 0x5dc35e87db120a 0x231c46085a310e6 0x145c1eb8169119e))) (q (q (w 0x3d420b4cdbd060e 0x2d1c3eb41778326 0xf5e20484ba860f 0x26ba268c11305fd) (w 0x5a60b489059b5e 0x2d425cccb9906ad 0x292c5774c7588e2 0x26ba63dc4092082)) (q (w 0x26da0b4c1691bd6 0x262a646cc6b0446 0xd023fec7fd049a 0x26bc3fe868d191a) (w 0x89c16447fd82d2 0x1ff4346828f1c72 0x2d823fec9af131e 0xd024c5c1611b4e))))) (q (q (q (q (w 0x262e4d7898b04a6 0x27de23b89f71135 0x33426c806d0d61 0x11d47ed8f8101a6) (w 0x228c439883b1012 0x11dc4fb889e9147 0x2d841a082331146 0x5844c5818302fe)) (q (w 0x26f449489530d72 0x227a451c7fd07ea 0x21ca44fc8c708ee 0x368c0ca486790ce) (w 0x228e45183429317 0x26bc1a0825316c1 0x182a4fbc34302c2 0x9ac1f481970f8a))) (q (q (w 0x38c70a8469059e 0x21b4408850d0a92 0x2e523e2c87110d6 0x2074540850d017e) (w 0x2e562388d471042 0xb3c1ac81971351 0x36f60718c8d88da 0x6473883ab1879)) (q (w 0x6042928527069e 0x208440e8b950a1a 0x11c422085491b7a 0x120423e848502c2) (w 0x2a5c3d389290d72 0x359a00cc7e90f2a 0x38c70a84690e5a 0x12143e2801911b2)))) (q (q (q (w 0x228c6db89f708e2 0x663fe8169135e 0xd3e08684e7145d 0xd643058a2b0a55) (w 0x1f16234846d07d2 0x2a2c812834f1a91 0x1f1405f80e311c2 0x1ae43d387c10f2a)) (q (w 0x14344948a970fd2 0x22e446588c110e6 0x228c6db87fd0032 0x27dc2388169135e) (w 0x2b040ca401982c2 0x36f47f9434f82fe 0x1ff623887e90f2a 0xd3e238834f11b1))) (q (q (w 0x2e1c1a787fd1129 0x228c6db85170032 0x664fb8169135e 0x242c0ca8b871189) (w 0xb3c1ac81970356 0x22f446f80e308da 0xd3e2388517116a 0x27dc1a780190685)) (q (w 0x5a44d788a31b6e 0x644c789ae8033 0xa347294019920a 0xd3e70b8d7c82d3) (w 0x18ae2a489f50c55 0x18ac45d8f671165 0x1ff628687c48c57 0x1afa451c2911ca5)))))) (q (q (q (q (q (w 0x237c3e888210a92 0x1af424288d91fea 0x10d41c046bf9a9e 0x314c14880e50c32) (w 0x3944c448cb881a 0x239e17488e6920b 0x220a0e0c1d50381 0x87a4c4c8872032)) (q (w 0x262444049f596fa 0x4064410498990fa 0xba440f88251036 0x644c4cd4f1312) (w 0x89c53e49f79b4e 0x273c6a28de3178a 0x303c6f14227851e 0x28ae1478a8d0a2e))) (q (q (w 0x1a341138a3f1811 0xc646ee422793ee 0x21dc4328897102a 0x89c4fbc6bd0e5e) (w 0xa8c76542278032 0x18847a286bf0efe 0x237c46d88211026 0x121423e84811fea)) (q (w 0x28be00c883f1312 0x237c40e85a30fad 0x1954242847d1fea 0x26243db87db0cae) (w 0x28ba35fc6bd0d7e 0x6435f8db71fd2 0x246088a2a8d7f 0x3fa446582cb017e)))) (q (q (q (w 0x89c00c86bf051e 0x89c00c89f6844f 0x1afe0318f40844f 0x1f5e35e87d11f29) (w 0x3ad458f8ca30fc5 0xb2a465ca611d7a 0x26260718469177e 0x221c44188790c42)) (q (w 0xb9c56a85e093ef 0x249c15183cf0cae 0x8fc517cf451266 0x11f423b847113ee) (w 0x1edc397883f0902 0x28fe54b87c10d7a 0x1c8c546cb1f0e8d 0x381c6fe85550b5a))) (q (q (w 0x2b0611f85e50bc6 0x27de23b847113ed 0x28fc27e85011581 0x1edc41f848108fa) (w 0x2a5c3e089f70d7a 0x262444f45018032 0x1f042808e1b118a 0x1f5c2388227152e)) (q (w 0x18842d18d9e8a03 0x221c441887f0a92 0x39146c0498990fa 0x18845998bb9116e) (w 0x28fe240847d0ca2 0x15243bfc5a30efd 0x22fa560c89b113a 0x38523bfce070efe))))) (q (q (q (q (w 0xfa43bf860904d6 0x28fc56080e308d2 0x1cbc23b84711932 0x2a5c3e086bd0f6e) (w 0x1ff607187fc8eff 0x22ec4668dfb1186 0x646db89890efe 0x1f443db847d08e2)) (q (w 0x2a5c3e086bd0fb6 0x26223bfc7e90f2a 0x1f443db847d02e6 0x1dfc6db86bd0fb6) (w 0xfa4603477f8032 0x36dc0718469117a 0x22d470d88c5113e 0x1f5c23885010efe))) (q (q (w 0x4ac4154501844e 0x5cc00481671456 0x4ac0998ff68eff 0x3f5423b80091456) (w 0x140460489b90efe 0x28ba3bfc2270032 0x11f435e87b70e5e 0x21c23ebc23f0902)) (q (w 0x195431083390632 0x19cc6c1886a913f 0x29843db8e431e1e 0x21dc2fe86bd1e8a) (w 0x6443b81730032 0x19ce3bf8501107e 0x3a1c2d181cd2085 0x221c43f82eb2056)))) (q (q (q (w 0x32640a142eb90fa 0x1cbc1e98249048a 0x1af45308e7916ae 0xbac0b98e4310ca) (w 0x3bc15986731b6e 0x89c3bf85010bfa 0x18c04441438032 0x2fc40048f8902fa)) (q (w 0xf3441b88ab0466 0x2a7c3b08b57098e 0x21bc0b98a611cf2 0x640a188811192) (w 0x50e280877f044e 0x26040d181230d45 0x1de45dc89a9094a 0x133449489bd0f2e))) (q (q (w 0x21ec2a48e870082 0x21f444388630012 0x48c0b987d68247 0x314c240847d107e) (w 0x1024236835907d2 0x11dc44480e308d2 0x1dfc280814308e2 0xb3a091c019044e)) (q (w 0x286a0d1c9a9032e 0x229c4598319099a 0x1f6c3ca81a310d6 0x11b41ac86bd0fd2) (w 0x11dc44480e308e2 0x48c6db8877112e 0x222407184690812 0x14040a1847108ee))))))) (q (q (q (q (q (q (w 0x48e00c82270efe 0xcdc10783ad0335 0x1954316867b0a52 0x1cbc3ed87950ca2) (w 0x299435e87e90aae 0x22d4240847d107e 0x66e266886f0632 0x194433d85790a49)) (q (w 0x1fa42ab87db0f2a 0x36dc45e8a650d7a 0x22ac18c84cd0336 0x220446488b510de) (w 0xfa420483590246 0x2224071846908da 0x14040a1847108ee 0x48e00c82270efe))) (q (q (w 0x5065d881410011 0x38e20a1c1ab1789 0x3754410419b83ee 0x22da113c80d1032) (w 0xbae41988a71baa 0xc2c280c28d0011 0x25d401c8ba08aaf 0x3dec0c44039943a)) (q (w 0x2a74453462d9716 0xb8c56a467390d6 0x249c6c183cf05ce 0x3d1439787b71266) (w 0x24ca33dc23f0d7a 0x21da3bfc23f0d7a 0x188c48747d782e6 0xf4c33d847d18be)))) (q (q (q (w 0x40233dc23f1e8e 0x222245fc0b302fa 0x2316238847708d2 0x20fc336867b1119) (w 0x19ee00c812310ee 0x70654a81c1010d 0x6443b81730cf5 0x262622688888cf7)) (q (w 0xb3a33dc67b1121 0x1b044c049b99bda 0x13cc03b83d30992 0x1af43c08e7914c2) (w 0x1f8c1088d8089e7 0x10943a38c410d66 0x40ac48782e705c6 0x19ca360c6bd0f6e))) (q (q (w 0x1b0445384f3001e 0x39e453083cf07a6 0x2fc071902489e7 0x33e44708d48945f) (w 0xbfa51fc0bf01c6 0x24cc0498c410626 0x26043a384fb0d46 0x4840078fd3094a)) (q (w 0x68c43588a70ce6 0x231423683e906b2 0x11f42408889147e 0x104279847108ee) (w 0x24a43bc86b90d7a 0x1fa43ca86890d76 0xf4c360888c89e7 0x2a5673c8a61079e))))) (q (q (q (q (w 0x2074410850d14e1 0xe441d083e90812 0x139c54584c1097e 0x2fc0718a2f19f2) (w 0x1f043d389290d72 0x1e546468ac1952e 0x222424284710fd2 0x13cc54a888d08ee)) (q (w 0x322c10a801910ee 0x173c0fd859e89e7 0x19ec27981228b3f 0x1fa43ca81a28247) (w 0xf3c1e986c08347 0x68a279ce7914c2 0x222459f846d06b2 0x2234279847108ee))) (q (q (w 0x48c086801910ee 0x68e0b480088247 0x222400480e51919 0x21dc279847108ee) (w 0x6444687e90f2a 0x2e0443d41238246 0x36233dca6109e7 0x2a2c4c0800f0d8e)) (q (w 0x8f206cc8991fa6 0x139c25f423d82e6 0x1b1e0b9887c8d83 0x48c54ac0190fad) (w 0x1b0c1ea80768247 0x33435886a90e8e 0xc543ec4ad5801e 0xba46ee8ca1158e)))) (q (q (q (w 0xcf2599c6bd0e5e 0x1ec1ea87e31f66 0x224203dc6bd0e5e 0x3912091c8950246) (w 0x2c141e9841b053a 0x3be419c8a611fa6 0x133c0ba81171e1a 0x1de435e872f062e)) (q (w 0x25450a41179252 0x298463a84a49703 0x2fc5c3c9290ef2 0x2a41654b8b9516) (w 0x10f40aa4ba18146 0xd4c2158df29773 0x2ee43244bbf882a 0x303e267882c980f))) (q (q (w 0x30f6338847714c2 0x20fa63ac1fd0619 0x30f66148c8b187a 0x1414358835b13ad) (w 0x31bc06980cd18e2 0x21f4441887908ee 0x1cf24ebc9530ee2 0x31c406980cd06b6)) (q (w 0x1dc40ad8c8d98de 0x254c28284cb0992 0xdc439e4d499252 0x31bc63880d3019a) (w 0x39e43b88d49116e 0x254c28284cb0992 0x7846694d499252 0x1434186868519a7)))))) (q (q (q (q (q (w 0x226c450889d114a 0x14143b084c71a92 0x2a5c3d3892912a6 0xfe41d8870a9a93) (w 0xc8c59d8aa30c0e 0x2a5c8078dfb1c16 0x1af43ed87e90f86 0x334c695470b9142)) (q (w 0x334e50e830d0326 0x37ec266870b0ed1 0x228444e850d19a6 0x11dc23e84811136) (w 0x2a5c3d389d71a92 0xbc4159883f1252 0x30a400c81410082 0x275e0be80888283))) (q (q (w 0x222c61e8bb30281 0x89c3fe88388283 0x2e2c2388485022a 0x1e543e18c0f14c2) (w 0x20fc3f482eb1ef2 0x50463a8c8b044f 0x1ff62868cd285d7 0x1e9c2868cd3112d)) (q (w 0x301c3414c0f952e 0x301e50e80630326 0x30f62638d0f1006 0x31d64668c07100d) (w 0x303c45d8c071001 0x131c0388c3d18ea 0x301e41f8a610ec2 0x14343e280e31fe5)))) (q (q (q (w 0x11c43f487c30f2a 0x23fc3108b448f8b 0x17543e28d0f1186 0x120423e86bd0fb6) (w 0x200c4eb881c8f8b 0x34ac2f485eb0ffa 0xc3418580550506 0x2a5c3d387c50d1a)) (q (w 0x1dca2f4c071090a 0x20843b9c0e302fa 0x1dcc40047c5900e 0x1c43e285e911b2) (w 0x20fc6038471090a 0x50617581410246 0x48c2e58ded0461 0xbac0a081f71c6a))) (q (q (w 0x12144fb88128283 0x17a6019808685d7 0x30a40918ac30281 0x355c29a41419116) (w 0x1c2a29ac8b11062 0x120444d889d0a1a 0x298447f847708fa 0xa34536470b9aae)) (q (w 0xfcc79a47738012 0x2b0c0a087728f8b 0x5060918deb0246 0x1dce4418a5f110d) (w 0x356c19e820b0671 0x23f439784cb119a 0x1af45308761158e 0x153c46547738ee6))))) (q (q (q (q (w 0x297c64c865905ce 0x1cbc3f488e50c42 0x127c5db47fd8d7a 0x364c2c18b630422) (w 0x22ec17182e70a1a 0x23343b98d0f110e 0x2a5c3d388751fb2 0x1dce53084cb0ec2)) (q (w 0x218a44ec6b92045 0x2fc58949d7953a 0x19ca603ccf513ef 0x1c6034673817e) (w 0xdc41f54c078282 0x22dc227844d06be 0x2efc66e4c0f98de 0x30f65618122977f))) (q (q (w 0x13242658ad5181d 0x24a45308e790ee2 0x222423b82150082 0x2a743f58810981f) (w 0x239405f80e313ae 0xf3435e872f0fd2 0x172c0038bbf1cf2 0xb9c7b447eb981e)) (q (w 0x1fac51f8bbe93af 0x303c00389290d72 0x301c00c81230282 0x1324265807a8fd7) (w 0x39e444388751016 0xfaa03dc76114c2 0x113c22683710026 0x17f40ad43eb9112)))) (q (q (q (w 0x56e446883f1112 0x283a56ecadd1185 0x131c0f58ab1093e 0xb2c1358adc893f) (w 0x221c599882501c6 0x223a507c4cb0992 0xb2c1358b33893e 0x29844328a0f13ee)) (q (w 0x1e9c34486bb0ec2 0x640a0883f152e 0x1f8c0cf833c93ef 0xe4c3a387451946) (w 0x1af43978c9914ca 0xe4e0908b86833f 0x1aec1c984cd15b9 0x2ccc1c94a0f8d12))) (q (q (w 0xb2c1358865141e 0x1ae43f5815b147e 0x20fc54b87a71252 0x9ac24f43938282) (w 0x22cc33988bb0596 0x1d8453089f710d6 0x1e9c3f5815b0726 0x56e0a0883f152e)) (q (w 0x3ada1c9cb1506ad 0x1aec56e8a9d0126 0x364468d449f8d12 0x48c6f5815a8ce7) (w 0x27e4539894682b7 0x39e447284c7079a 0x56a3f5c7e914c2 0x944727415b987a)))))))) (q (q (q (q (q (q (q (w 0x3943f78cdc93ef 0x223c77f8c8c941f 0x13243bc889307e6 0x1af43c085050996) (w 0x29ce49487711112 0xdc44c0873b002d 0x29cc45b89a518e2 0x142449487711112)) (q (w 0x1e0428284cb0992 0x283c00448b78d7a 0x231245bc15b116e 0x222451f846d2066) (w 0x1ae445b847108ee 0x18720a0c1411252 0x22de00482910fde 0x30f40ad81410a2e))) (q (q (w 0x5046f581228283 0x56e2e589f68283 0x326439184811e61 0x1cbc18c87fd16ae) (w 0x1d5c7db49a58d7a 0x326411c8ca31196 0x240c5308b5709a6 0x1dc435e872f08ee)) (q (w 0xccc49d48cb9252 0x16847cb86591b26 0x11dc34186850c3e 0x2a5c3d386bd0fa2) (w 0x8d464a493b83d6 0x284418082e305ce 0x7ac49d8b390fc6 0x232c45887eb1152)))) (q (q (q (w 0x1a2453086bb098e 0x1f8e23b85fd10d2 0x1f8c49dcdeb107d 0x229c43d82b31112) (w 0x195475a86788fc7 0x2d5c64c83391946 0x1af43ed872f0632 0x50444546558902)) (q (w 0x1740038d088283 0x283e645855693ef 0x226c45087fd1149 0x17418648a5889a) (w 0x1304554800914e7 0x2b7653084c7097e 0x155e2ab89f70619 0x29cc26049f78282))) (q (q (w 0x5040d18a61098e 0x9742f449f793ee 0x6544038e750bd3 0x357c2f48ff4962b) (w 0x2c5430486a5032a 0x131c47f83cd00e2 0xa0c26284c107d2 0xc2c02e805504d6)) (q (w 0x1fa43e18123061a 0x155c0d1814113ee 0x17a65078141107e 0x1f0c3d38da510fd) (w 0x1fa454b87eb098e 0x27de43e888314c2 0x48c3f58add0281 0x38c31647eb8bd2))))) (q (q (q (q (w 0x385c305850d103a 0x11c4185826b1356 0x2362316c7e90f86 0x139c449862d0072) (w 0x131426083e9085a 0x2b0c24284710032 0x1fac2ab81a314e6 0x37ac09185e90282)) (q (w 0x102c00440398246 0x112c1d088890bd3 0x3014286851f10fe 0x131c25f84c107d2) (w 0x1f443108a610cb2 0xbac49487710d7a 0x1fa43e18883110e 0x2fc67a42eb90fa))) (q (q (w 0x20fc4948771114a 0xba47ee462d87d2 0x206c4d288208fd7 0x38c3f58811104a) (w 0xbac003862d19ea 0x6401c883f0282 0x3f647a588c28c5b 0x326479847eb8ffa)) (q (w 0x229643588bb17e6 0x1fac43888cb1199 0x22242258371114a 0x1dc4397890314c2) (w 0x18b42f486bd1252 0x12fc26083e90722 0x20fc24d8a61098e 0x50400c803905d6)))) (q (q (q (w 0x22943fe88928bd3 0xfa4225889706e2 0x1cbc3b884c7097e 0x1af44948a611206) (w 0x3f7a316c83f1112 0x2a4c25f84c10816 0xe417585e90c5a 0x21b22f4c0190282)) (q (w 0xc64435887119fa 0x311a316c89f0cf2 0x38c602846d0ca2 0x233446188250a1a) (w 0xfa4263862d1176 0x1cbc23884c50982 0x1f0c3ca86bd0fb6 0x269443647eb8fd2))) (q (q (w 0x21c24d2c6050a1a 0x269445246558caa 0x120444f862d0caa 0x1f0c35e87db0e5e) (w 0x2834461462d8fd2 0x21c645d88cd1fb2 0x38c391831919f1 0xfa425f88c5098e)) (q (w 0xe4443886550c5a 0x121454b87a70fd6 0x131232ac4771112 0x11dc44489051fbe) (w 0x227c33a47eb88e2 0x131c44b87db0e5e 0x171c2cb84c10b42 0x195400483a10d7a)))))) (q (q (q (q (q (w 0x11c423b8889120a 0xbac41f85190bd2 0x6409181410072 0x2192175c1231bd6) (w 0x174116823316ae 0x369440e45e98b96 0x262232ac81b1042 0x33d2438c0bf01c6)) (q (w 0x195443887ef8fde 0x12fc5e383e905d2 0x5044fb8a61098e 0x1fa43e189290ee2) (w 0x14646ff8a970f4e 0x6401c812305d6 0x38c56088d88cab 0x11c4482800919ea))) (q (q (w 0x23142738a2e90e3 0x227e23b8889097e 0x2e5428686511809 0x33e446c8821103a) (w 0x1fa43ca89290d72 0x21c44444651890a 0xe432a8477090a 0x48c6f5814105d6)) (q (w 0xbae51580088073 0x225c43b88cb10c9 0x195641f88890936 0x2444b85e910ed) (w 0x195400c812305d6 0x1304207840905d6 0xe42fe8019097e 0x138457742eb8282)))) (q (q (q (w 0x11a43f58a2f0a2e 0x11dc35c88890812 0x30a4530892908e2 0xbac26381410072) (w 0xb3c0e08d1a85d7 0x130402b85e9907e 0x1dc4444844d017e 0x12fc1f484091252)) (q (w 0x11dc48183cd0012 0x12fc20784091112 0x227a32ac1410072 0x1ae423b88890812) (w 0x1954263892914c2 0x50401c82eb1852 0xe3a01cc1231bd6 0x11a201bc56b006e))) (q (q (w 0x11c423b8671167e 0x4ac6ab883f14c2 0x49c7fb4141821a 0x1c2c45042eb8012) (w 0x11dc4b288791132 0x6415981a305d6 0x22b20d1c2f10072 0x105c113887b0a6a)) (q (w 0x68c003812b0282 0x22220a0c0390032 0x68e23b88c5147e 0x229c45687fd1161) (w 0x1fba113c77310f6 0x11dc0d18889147e 0x20fc49486b9044e 0x48c2ea80190282))))) (q (q (q (q (w 0x20aa0a0c1231bd6 0x20d2113c88709b6 0x2edc0f58fd9153e 0x29fc5308227134e) (w 0x105e096903485d7 0x298411389a7155d 0xbac41f85cb14fe 0x43420b80090252)) (q (w 0x307441542278c96 0xbae431888710fe 0x21d47ec89a7176d 0x2972175c2eb0c5a) (w 0xbac41f8cad0312 0x2cfc46283e90ca2 0x11dc4448471021a 0x24096801900b2))) (q (q (w 0x11c423b8889120a 0x640a0864b044e 0x50661e80390246 0x20ca113c205126d) (w 0x133c41c882f191a 0xe5c2c142eb8992 0x2b5435489d30eaa 0x2a2c26a80d3019a)) (q (w 0x22a441888990a1a 0x1dc417588a7115a 0xebc54b87a71252 0x2efa175ca611206) (w 0xb8c17584d5967e 0x29842638bc705ce 0x434020812b0cf6 0x50401c80190012)))) (q (q (q (w 0x171c4f480088283 0x146401c81230282 0x12920a0c0391742 0x133c5458779012a) (w 0x2264417892901b2 0x2409584d501b3 0x11dc01c810d0566 0x504240847d090a)) (q (w 0x49c23480d885d7 0xacc17580a30156 0x11dc2388039021a 0x504240847d090a) (w 0x39da06cc0390c96 0x2cfc67a41278316 0xe45d08deb021a 0x240a06cc12301b2))) (q (q (w 0x16471c41419fe6 0x296c055800905d7 0x135628b80d90072 0x14c1f580bf0bd1) (w 0x4347e980090082 0x1f8c48183cd12de 0x2e8444484770fd2 0xe409180191bd6)) (q (w 0xb321f5c4d501b2 0x1ec59f826b0382 0x14c43a8fd91562 0x240c0048761079a) (w 0x1a0a03dc83f021a 0xb2c66e81c18e5a 0x43453084c7167e 0xe426a888b00f6))))))) (q (q (q (q (q (q (w 0x21d203dc3eb0032 0x70416542cd893e 0xb3426381a30383 0x245451f8b87099a) (w 0xe408683eb0d12 0x20fc445847d0902 0x22da03dc07b09aa 0x145c06c807b000e)) (q (w 0x37da03dc1231bd6 0x105c00441a38152 0x2fc0e042cd88ee 0x16c25d83e9089a) (w 0x29844b784c70012 0x1ec16684770fd2 0x204a0e0c8890072 0x121467c8d4702ea))) (q (q (w 0x17ec071823314c2 0x19f45128e85070a 0x31ec26384e312ea 0x2402d812d0976) (w 0x7042048e2714b6 0x1ec0d181230032 0x30f401c80d90a2e 0xe7461c4039952a)) (q (w 0x36660a819480f7 0x39aa0baca4b09d9 0x271c05c8089006a 0x2e612b8cad00c6) (w 0x22520e0c3f71d51 0xc644b542cd8072 0x39474143858e3e 0x1c8459682fe87d7)))) (q (q (q (w 0x105e097815487ef 0xc4224fc3291051 0x103430e44d583ee 0x337a148c2910a6b) (w 0xe7425d45e981ca 0xd541de8bb4873b 0xe761ce8a688c5b 0x2342325cdaf107d)) (q (w 0x74c6e0465199e6 0x1956736855b1d02 0x2c0a338cb310d49 0x276c428467b8b72) (w 0x1a5c34788c88e17 0x1dce7fe88a88e5b 0x1f8e3478691118d 0x1e3c3f5c1210949))) (q (q (w 0x1fbe6bd90268f1f 0x21ea3fec17310fd 0x24c49b482182e6 0x20ac0b18812905f) (w 0x21c60b5880c82c7 0x11c42638fc114c1 0x5b453d88149133 0x2ca244cc4f11132)) (q (w 0x31446b489f9f62 0xd4c27648a196ce 0x2fcc43b48a586a2 0x231668d893a916f) (w 0x290c2638121113d 0x232e43b888b0632 0x2e9c28a83c702e9 0x2a5c4bd8b5482eb))))) (q (q (q (q (w 0x1ed61e087b4919b 0x2346090895f0fd5 0x409a46bc2651329 0x1faa46cca6f1642) (w 0x32c1bb847d142a 0x1da43b08fd30eee 0x24160908a97153a 0x225448288d710a5)) (q (w 0x235e26385fd0882 0x5840b88b710ff5 0x1e3a46bc8d7120b 0x292c577893787d2) (w 0x235e26388d70a2e 0x257e12f825516f5 0x257c3da868b1715 0x401a4cac121098e))) (q (q (w 0x13b43da825f0a66 0x2aea4d2c5171496 0x26544d2868b126e 0x236428b8a4b09da) (w 0x232c45284c711ae 0xf1c57e48d78d26 0x3f4c61949958782 0x14448287690ec2)) (q (w 0x2ba430c826b1562 0x1ddc20c842d0872 0x131c4ca8a9709da 0x5d40908577114a) (w 0x1ec2028c8cb11ae 0xddc3f58c4f0836 0x3f4c3bb897b063e 0x2a5c44f87690ec2)))) (q (q (q (w 0x175448281210bfa 0x232c26380510c9e 0x2b42028c8d70aee 0x10662e387b504b6) (w 0x2a82028c69300a1 0x222a3d8c005014a 0x227a028c89700a2 0x227e263812113c6)) (q (w 0x1db246bc0510fc6 0x24a44a9816102fe 0x24163f184f10686 0x269640a816d1fe1) (w 0x222c028890511ad 0x1a4434a888091af 0x227e028889f120b 0x18524b5c71f12d5))) (q (q (w 0x3b424edc6630a5e 0x32fc3fd8f891816 0x28cc1a349e39122 0x5840c08f9a93ef) (w 0x27de4fb8194941b 0x13c43338639141a 0x235c44f8051098e 0x233a028c88b0d26)) (q (w 0x14444b472d8e5a 0x21c60b2887080a3 0x298244fc1ff0b35 0x257c44c48d79fd2) (w 0x14646580510682 0x225a44ccaf91029 0x3a8c440405180a2 0xd9c52448cb9336)))))) (q (q (q (q (q (w 0x266e55b881492bf 0x28364458ef91059 0x4844cf87d71715 0x22a418b8fb89457) (w 0x39a4515887b1062 0xf041c985cb107e 0x145c5c184ef06a2 0x267c02884c71632)) (q (w 0x1f5c08b88909063 0x222c4cf8877105a 0x29430e41179062 0x21da418c46919b2) (w 0x145c41848e391c6 0xfa42348b9901c6 0x1ddc4a98ff10fd6 0x131c1788a971252))) (q (q (w 0x1f5c02884e909d6 0x45e4458117133e 0x20b450a80951501 0x14147e983770836) (w 0x1ae44a987eb0a0e 0x48454b89290eee 0x267c2fe84c71457 0x38c4dc4a2f8882)) (q (w 0x25b64b6815e9467 0x1ddc23e8b810fd5 0x2a5c5898a611fa6 0x22545af812106de) (w 0x1442fe84c70882 0x28be517899f05e2 0x65251fc2571e7d 0x20c1278a499fc2)))) (q (q (q (w 0x374070800900c6 0x1ddc3f583e908d6 0x5841b28a3f152e 0x3fa401a8043047a) (w 0x40a041cd19133e 0x362081c0b301ba 0x18f40818cd901c6 0x1ddc3f583e90c2a)) (q (w 0xd40418517152e 0x1442638fe916be 0x34640b0899f05e2 0x222c08b8a2f047a) (w 0x16e42e38b76806b 0x3665a887ea8107 0x14541e38b8309dd 0xd4461f4117974e))) (q (q (w 0x297617186aa945f 0x2a12539c0e7179d 0x3f4c025800f012a 0x48454e87eb15d2) (w 0x267c2bb89290ef2 0x2a4e31e819494ff 0x222c01a84c714fd 0x24a43bc8a0c806b)) (q (w 0xd253fc3e9141b 0xd602889070fae 0x2f8254ac9db08d5 0x6235bc9270d6e) (w 0x2e0c67d4aa19f4e 0x359c0288b190a2e 0x1e3c4454aaf80a2 0x2b461f489b51583))))) (q (q (q (q (w 0x185456acb990a2d 0x2b0256ec35306a2 0xfa42638ac19f4e 0x2abc0288b5f15ba) (w 0x14bc29b85f2955f 0x14de2338abb1062 0x14dc560c3e91581 0x2abc33e84c71aee)) (q (w 0x14de51782f100a2 0x14401a89df1ac1 0xbc478045378a6e 0x29fc23480bf136a) (w 0x20c229bc537136a 0xbc42638ac115aa 0x14429b84eb0c76 0x14de01a8aa1155e))) (q (q (w 0x2e8c236802119d9 0x29fe2e6851506ca 0x2aec1f489b51419 0x14dc5618a2f022e) (w 0x2eac1ab4a0d80a2 0x2a862dc85c7175e 0x22544488ac91119 0xd6428587e90f2a)) (q (w 0x26d417884671062 0x13a41ab8a7f1542 0x1446db8a0d09d6 0x374c14a48318a6e) (w 0x2a84568883094ff 0x131c50684eb09d2 0x26d2418c0510a6e 0x14dc41880191586)))) (q (q (q (w 0x3fb45154537806a 0x263c0218fa71116 0xd42fe84c70882 0x34a40ca48318a6e) (w 0x26d429c8a2a941b 0x110426385fd1116 0xd2418c0351062 0x19f430c4a2b931e)) (q (w 0x3a40df80a514ea 0xd9423585430042 0x6fe021868b0aba 0x19f40528b7508d5) (w 0x145c30a8cd90c3a 0x24dc3458b5f037e 0xd402884c71456 0x3e9c17888310a6e))) (q (q (w 0x3aac80341bf9116 0x24de4da8ff102c2 0x26d435e878114f6 0x29d6737883e9457) (w 0x20c426381bf1456 0x96c54941bf806a 0x28ae2dc80830d02 0x26d42638901126d)) (q (w 0x2d7c515890194f6 0x1e044d2493780a2 0x2a864da8a938d7a 0x28ac26389370086) (w 0x20c40df805116be 0x9920dfc537006a 0x20fa49bc83f1f4e 0xcc40224aaf808a))))))))) (q (q (q (q (q (q (q (q (w 0xd40df898f107e 0x2d7a560cfa70a6e 0x24045574a2b9456 0xd40df88310662) (w 0x241c29b8ac1136a 0x8f4530403580a2 0xd44cf8471037f 0x266c43b4537898e)) (q (w 0x131c47688d69063 0x1444cf84eb08e2 0x220229bc537006a 0x2dc47d448d7925a) (w 0x11c42638a6102c2 0x24067d380350a6e 0x24044da8f8314c1 0x240601a8471098e))) (q (q (w 0x24b60b08b71200d 0x3e9c23884c714c2 0x13ac4768537006a 0x2a8401a890100a2) (w 0x131c48084eb11da 0x33ea29bc051006a 0x14dc02886350866 0x12340288b5f006a)) (q (w 0x221a01ac0350a6e 0x1464cb88cf0d36 0x14de3df828f157d 0x225a0b1c87102c5) (w 0x3a9c68d48719eea 0x1cb63f1872c9203 0x3a3a3f1c115183d 0x1a4433a495992b2)))) (q (q (q (w 0x126233accbf1122 0x265e452843314de 0x84c4cdc28b0329 0x2abe7588d709543) (w 0x20c2560cbb118e5 0xd443248319fe6 0x12041e8890895a3 0xc8c193824708fa)) (q (w 0x273477b876111fe 0x21dc44a88530ff6 0x266e4cd830a95ab 0x2b7652184c715a9) (w 0x225a57cc1b91789 0x29bc5688af915ba 0x35ac4cd4a6f8fde 0x25945604add9582))) (q (q (w 0x2c5612b8d7315f3 0x13c456885c914de 0x29bc58a8d1894df 0x222c27885c915a2) (w 0x290c56a889694df 0x29b649a8a6c95ab 0x67c64e811b07f9 0x11f424083231716)) (q (w 0x29847978ef70086 0x223c68288531062 0x20fc2fe8441112a 0xff623e8a14833f) (w 0x131c5378a43033d 0x28ea537c89710ee 0x3b1258ac1bd01ce 0x2c8671c8c2900b2))))) (q (q (q (q (w 0x13c45378b29962a 0xf044cb4a6f95a2 0x2364219849109da 0x218a46cc88b14de) (w 0x1f5c46c499782e6 0x13b41e08ccc91b3 0x145c52585cb114a 0x67c43b4a6f91b2)) (q (w 0x14dc028c051112e 0x29bc43287d70a2e 0x145c5258035098e 0x3b5c3da419f91b2) (w 0x172c5688cc709da 0x67c46c85171496 0x3c5400980c28f6b 0xfa453285790a56))) (q (q (w 0xddc6278c9b1576 0x1cbc35a879508e2 0x2e2c53088ff12f6 0x1cc54b86bd0fd2) (w 0x223c44688531cca 0x17f4521889710ee 0x20522bcc83f0c9e 0x21dc532c8531b3a)) (q (w 0x10c2fb823314df 0xd426385790d16 0xf1c1e083a7114a 0x145c525819f09da) (w 0x15e63eb87b511b2 0x65222bc4570595 0x296c22b87b59826 0x2b446638579051e)))) (q (q (q (w 0x222c46c8517033e 0x263c7dd8340833f 0x2a841a2419f833e 0x15e66df8574868b) (w 0x2be42e881bb1c92 0x2a8668c8ad491b3 0x2bba46cc8d910c9 0x36bc46c8a4b16d6)) (q (w 0x1f5c02848d98ba2 0x23642638b2900a3 0x13c40cf8865114a 0x158c0ca48d9806a) (w 0x2cb6566819495ab 0x32fc2bf4b319856 0x199a599c897111e 0x2cc65988b518c1a))) (q (q (w 0x2dae2e881af1d41 0x114c22c8c2b032a 0x2cc64328daf1662 0x17441b481bb0a89) (w 0x6542e88d9496e3 0xd44328b31198e 0x2e6c5854b3191b2 0x2244429881502f2)) (q (w 0x294c68d417990ee 0x2dd60bc883e94a7 0x11c452184c71642 0x21468d4b778922) (w 0x2dd25c5c149170f 0x12445bb8b95962a 0x21945218b1b08e2 0x67c27888d91662)))))) (q (q (q (q (q (w 0xc2a58dc4c7006a 0x25ec6274b7792ca 0x1f5c58584830e62 0x2244429881502f2) (w 0x290c44b8877197e 0x6c5c5830a9733 0x14125c5c83f1752 0x12943ba87811fd2)) (q (w 0x12441858a43021a 0xf245bb8b8b08e2 0x10b430984ed0782 0x2cc44328b1b07d2) (w 0x131c01a84f111b2 0x2e2e23881789637 0x3a4309860f152a 0x2c844b28cc10616))) (q (q (w 0xf245c34a959486 0x183c27682130782 0x11ac00d86670872 0x20fc01a886506d2) (w 0x2e1c3098b2a970f 0x2c545c5803510ca 0x2c6c021883f152a 0x236459888651486)) (q (w 0x131c01a819f09e2 0x11c42488178952b 0x1f6c30f867482f3 0x6543d285630cd2) (w 0x225c18681e11666 0x1e964ac8a1a8cd3 0x1e4c0ca81c5163d 0x17f44b286690a22)))) (q (q (q (w 0x1e9449888970a3a 0x193c2fe8b990fae 0x21dc44b8cc71486 0x2ca441f8891111e) (w 0x19a643283a7098e 0x19a44accc170329 0x2dd2334c865198e 0x290c2488b2108e2)) (q (w 0x11c452184c7172a 0x115c52d4b1b8922 0x2c6c3344b29851e 0x2a5452584ed10ca) (w 0x13c401a88d91662 0x150a334c88b033e 0x2be41b481bb0af2 0x229453a85d110ca))) (q (q (w 0x13c43348035033e 0x2366100830c8af3 0x387c4cd81490685 0x3f5c2388c369337) (w 0x32fc44887fb13c6 0x20540b68c49112e 0x278e41f84c714f6 0x15e444588651336)) (q (w 0x67c27880350cd2 0x2a840be8ade8af3 0x131c57c8e3d1062 0xf0401a84f110ca) (w 0x145c52584ed0792 0x14dc02843c98af2 0x292c43284c70792 0x14601a85790a2e))))) (q (q (q (q (w 0xa2c4bf8ee71349 0x1e04252810d0616 0x1cb454b86bd0eee 0x399478a88528793) (w 0x1294086830b04d6 0x2a5c3f487770d6a 0x1441e48537107e 0x13c401a84c710ca)) (q (w 0x2bbc1f4819f0e5a 0x222c2bc85171496 0x24144b8888680a3 0x313c3eb8a608793) (w 0x1af44bd87b70a96 0x32fc448888d152e 0x199a1e4c3c9112e 0xf2229bcabb0c22))) (q (q (w 0x14432785fd098e 0x145c52584ed074e 0xd121e4c19f0af2 0xf244f18e1f12fe) (w 0x13c401a8865198e 0x1442bc8517033e 0x3b7c77b40519116 0xf1c1dd898c833f)) (q (w 0x214c3eb819e868b 0xa2c712889510ee 0x10b421c8ead0c32 0x7e42e7834509da) (w 0x28e20cfcad100a2 0x10cc55d43c985b6 0x26542764579885a 0x1440ba88a50af2)))) (q (q (q (w 0x2a2442a82bc8cd3 0x2ada396c7e90d6a 0x108c396880f1926 0x21443858a128e5b) (w 0x1fa435a872d10fa 0x10e430c826b0e5b 0x10c4ca84ed085a 0x67c263883f0cd2)) (q (w 0x1440ba8d9b114a 0x1fbc2c68afc8cd3 0xd0c0a48181061a 0x19a44ca84ed1496) (w 0x5d44528ad109e2 0x1644577466980a2 0x434252830907d2 0x41a3f7c4c70616))) (q (q (w 0x3a6c0168db90296 0x16740fe8aab032a 0x52e1458abb0c26 0x39fc45a86c70bb9) (w 0x11c441f82bd1a3e 0x1fa435a814b1a0a 0x131c41f826b0e5a 0x2a5c3bb868d0fde)) (q (w 0x21dc2bc8d9b10a6 0x15e427683c70776 0x5d44528ad109e2 0x52e0cf866900a2) (w 0x52c309c0431061 0x3fc20a5c19f098e 0x24a44a9834302c2 0x52c6cd84c714f6))))))) (q (q (q (q (q (q (w 0x84c1a1414b89e2 0x10b421c8eac8427 0x3ab420684868cd3 0x52c1478669157e) (w 0x144568819f02ea 0x399411f8d008297 0x67e0f088771122 0x2aec333860d0b3a)) (q (w 0x68442e472d9486 0x5e439647ef916a 0x5e641f8a43098e 0x5e2396cb511575) (w 0xeec1e3814b1586 0x15e42768ad1068a 0x5e602888a502ea 0x15e6185814913ed))) (q (q (w 0x14de33385370c72 0x14dc2388fc11131 0x5e45688a7b1586 0x22940a584f1098e) (w 0x199a0bcc05102ea 0x13b45ef84398872 0x31e242ac3450a6f 0x1a244668333018a)) (q (w 0x214c7328a6f102a 0x131c521889710ee 0x30ac7078260919b 0x2f7c4698453078e) (w 0x2154021883f119a 0x52c0ba817910ca 0x20fa130c03500a2 0xeec1a2859b033e)))) (q (q (q (w 0x21941308537078e 0x5d40a580351486 0x67e0bc868b00a2 0x98620c843909d9) (w 0x114c7888c2b1b99 0x986345826111a6 0x199c31c8d850af1 0xeec2cb889908e2)) (q (w 0x9847e08537078e 0x1a2c0cf8ad114f6 0x52c27884c702f2 0x16720bcc05102ea) (w 0x1cb462980e71dda 0x164471c419f9812 0x2294346819f1652 0x19a427683bb078e))) (q (q (w 0x1440a5817502f2 0x38f40b48eec8297 0x52c34581758b36 0x19a427683c70776) (w 0x222c0bc805115a2 0x1ddc0658ef280a3 0x2a2c7e9837708fa 0x52e7388a61152e)) (q (w 0x222c44a882d022a 0x267c2fe844102f3 0x67e429823d098e 0x399449383c90e65) (w 0x2244446854910a6 0x2242130c8951a0a 0x20fc44a80651632 0xce21a2c8531b5e))))) (q (q (q (q (w 0x8d43978713069a 0x3bdc35e86890472 0x20fc44a8d051cca 0x4fc33680351bd6) (w 0x1441a2819f133e 0x20fc4af8af8806b 0xd44cf82611062 0x2b445af84eb098e)) (q (w 0x214c1a28051033e 0x292201ac87702e6 0x2dc4724855d0aca 0x1eaa130caf90376) (w 0x43456e4345922a 0x214c77b814b0466 0x17f4220888b112a 0x67c01a868b133e))) (q (q (w 0x131c30984c715a2 0x346a01ac173006a 0xd443b414b84ba 0x273c7468f84806b) (w 0x14456880350d1a 0xd364da9000833f 0x3a3420ccdcd0681 0x14434685170ba6)) (q (w 0xd0c0b0834c89db 0x5e60bc885289e3 0x14e44da85fd0882 0x131c0cf84ed1632) (w 0x1a020cfcad1006a 0x16442c283090c1e 0x14de0a2819489db 0x36dc41f84ed1d1a)))) (q (q (q (w 0xd4568868d033e 0x604462419f80a2 0xd3401a819f0686 0xd4263834302c2) (w 0x67e01a819f14f6 0x11040b08fa702f1 0xd41a185fd098e 0x3a346b5819482f3)) (q (w 0x2be413082550a2e 0x5e45af819f0d16 0x29d40288ad1006a 0x131c278803502f2) (w 0xd40bc8a7b006a 0x183c2c6868084c3 0xe3c0eb802689db 0x19f430a845308c2))) (q (q (w 0xc341f284ed1606 0xd9c01881490302 0xa2c49a81950686 0x28ac5af84eb0426) (w 0x1a2c13081791766 0x1445688035033e 0x33ec21984388063 0xd602880310c6a)) (q (w 0xd20bcc4531299 0xc602880311e6e 0xa446148a351c71 0x67e1758c28806b) (w 0x6e40cd8a551475 0x302407281368337 0x2c540cd819f14da 0x66c28b80348337)))))) (q (q (q (q (q (w 0x80201ac03115a2 0x2c8471c819f05a2 0xc4568828f006a 0x30240738122806b) (w 0x14456181171196 0x45e0188ad1006a 0x45c0cdce3d1641 0x5d208bc03115a2)) (q (w 0x19a427783c70776 0x45c0cd868b0062 0xd6018803515a2 0x84c14781691fc9) (w 0xc4568828f006a 0x3ab422b8906806b 0xd45688635051e 0x2252018c0510062))) (q (q (w 0x8b441f40359ab2 0x45e22b861a80a3 0x21aa0bac6370ccd 0x39ea0cdc8330642) (w 0x3aa109c15f11c2 0xb2c1648e411c26 0x1562130cfa51c2e 0x36bc2b842eb832e)) (q (w 0x11fc24187468643 0x8cc4c9883e87cb 0x199a219c33b1d1e 0xa1472944399b5a) (w 0x141c1da85e2850b 0xed61e787810f6e 0xcf222bcd070ae1 0x30435844ed9b32)))) (q (q (q (w 0x159627b85e889e3 0x3aa2bcc12f1c65 0x1cf22c8c003000e 0x87a20ec41d0132) (w 0x24439e459b8392 0x172453c4427884e 0x7ac5f985b48b3b 0x17a60e88b968b6b)) (q (w 0x57a309c59b0351 0x24606080f10122 0x19ac1c18ae1059d 0xe0e021849108da) (w 0x300203fc07f02ad 0x173c745461b8786 0xaac07e80ba8cd3 0x1540aa8153086e))) (q (q (w 0x4ac003830d0616 0x1eae0f58ab08e5b 0x1aca418c69b178d 0x1a2c72748558416) (w 0x22961468e3a9133 0x9a462cd2301d5 0xc145e048cb83b2 0x29c1d248cd851a)) (q (w 0x188444348d38262 0x257e0dc8544920b 0x12a24b8c77118e1 0x9745bd499587e6) (w 0x1434460499b84a2 0x278e128883e933f 0x21da1d1c3bb0745 0x108c38549f78d42))))) (q (q (q (q (w 0x284e13b82c28e17 0x2b64515cdb10cc5 0x28e61f984a4946b 0x84e6ae821310d1) (w 0x2c0a51dc5b91aed 0x29aa521c5970772 0x1f0c3f44a499826 0x151c3354a6b8c0e)) (q (w 0x22860b588a094db 0x29be56b837f0a79 0x21da53ac35b0a49 0x3bdc4294a799a0a) (w 0x1e3c4324a95912a 0x27c4181478f9116 0x2a8613b885293e3 0x8ba55bc16b1515))) (q (q (w 0x1142568c68b12fe 0x27dc4944ad78ee2 0x2b7667f8a9695b3 0xd3e70f834f0681) (w 0x6524d8c68b1361 0x141256fced71992 0x17242fc4ae1899a 0x14bc3314afd8abe)) (q (w 0x198e02184968a5f 0x2a6e2d186911535 0x1fd258ac21b0581 0x3b3258dc90717c6) (w 0x241a4d6c293135a 0x2b414b4b2197c6 0x2cc61ec85069653 0xaf2583c69f160d)))) (q (q (q (w 0x1ab2495c1a11256 0xb0414f8b518126 0x1ce43898339057a 0x2c9c3448249048a) (w 0x1ab614f86ac96eb 0x26362de839b1319 0x1a025c3cf871acd 0xad42ac4b8b94fa)) (q (w 0x8cc2a388e8972b 0x23f2474c5f70be6 0x2ac2084b9985be 0x2caa208c42d0962) (w 0x1cf2216c28b0b8e 0x2ba404a841b0096 0x3c3bc8fd31906 0xddc0898a8b1252))) (q (q (w 0xe5a258c8ff14c2 0x79c4e84b9b8752 0x2a2c1808049001e 0x1d1a5d0ca970e3e) (w 0x31ba5d3c47308ea 0x25e623c850912f2 0x70a5d4c6931dd5 0xc643ee4baf940a)) (q (w 0x2f1e3108aa28fbb 0xce4121824714b9 0xf544c042478676 0x362c25f4a5d87a2) (w 0x5943c544bb8976 0x1e2e4fb8a9682cb 0x2f3e43982db10c5 0x301e455812110dd)))))))) (q (q (q (q (q (q (w 0x87a605c2771561 0x2904524421f847e 0x11ec4b48bec981f 0x30561898c4092d3) (w 0x113c228841b07fd 0x19dc212862e87ff 0x1af43ed83190fba 0xbfc18986aa982f)) (q (w 0x3df260ec15d1de2 0x30745458a891daa 0x27dc34486bb146e 0x2aa41d24c1d8662) (w 0x2a72554c0070262 0xbc0834c33818a 0x3cac0ed8946805f 0xae015808c928f))) (q (q (w 0x2363418a7d17fd 0x3aba61bc5a1186d 0x20403f4c39818a 0xd4c1c4892080ff) (w 0xa0c1478c7f0ae2 0x24862e78d6e8103 0x198a535c50d14d5 0x27dc0df466388b6)) (q (w 0x404c34284c7037f 0xd4403485c10316 0x31fc2388435092e 0x76c128866b0cca) (w 0x348c0ca8305166e 0xa3c48d8e4715a2 0x37c1628283051a 0x30f6345850101ce)))) (q (q (q (w 0x1ac273812f02a1 0x139c20b4085810a 0x964042818700fa 0xd440ef8b7b09f2) (w 0x31fc0ca8389070e 0x39c162828f0712 0xd4c05d8c3d0036 0xa0c146850101be)) (q (w 0x1f45ee866a80fb 0x2704521407d8506 0x1f1444440858d16 0x222c449888f111a) (w 0xd0c71b89c4870f 0xd1a20bc34111b2 0x5848038fe91c6e 0x113c1ad841c8f8b))) (q (q (w 0x25bc1d580730c16 0x298454587a70f82 0x105c4fb878b0fd2 0x22344478dab0a1a) (w 0x9ac24d8f991126 0x1f1461e800b017e 0xa3c28080e701be 0x105e28080e709f2)) (q (w 0x25bc0398dd10899 0x1a4c54f87e91516 0xd5c3208f2091b3 0x36ac46c8897150e) (w 0xbc424d8f991126 0x1f4345800b017e 0x39c28c80df0f8a 0x13e420b8501051e))))) (q (q (q (q (w 0x206a03ec50101ce 0x105e453889b093a 0x1f661e807d107d 0x355244dc7f90fe9) (w 0xa0c147807d15aa 0x1f62808023058a 0x3864209842b0ccd 0x2fc7e08a8a8857)) (q (w 0x10ac25f810d0f8a 0x226c147828d0506 0x1f428080df01ce 0x9844fb8a8a91b3) (w 0x10ac25f810d11b2 0xa0c146828f1136 0x37c3e280e7017e 0x3042215c07d0a02))) (q (q (w 0x2b0c1308bc113ee 0x28242c3867e9137 0x13122c3c4bf0982 0x392c209830d0b26) (w 0x12cc60044138b0e 0x1a0a2c3c7f50cfa 0xc142c386851ea6 0x18b434244138826)) (q (w 0x15042b08975169a 0x226c209893d0a36 0xa3c34687c50856 0x37c16280bf051a) (w 0x140403e802301ce 0x29846f2844c8827 0x8a2215c7e912de 0xa3c48d897f119a)))) (q (q (q (w 0x39c162883f0506 0x161e209807d0a02 0xa3c3e28c111781 0x39c06f80bf051a) (w 0x20fc48d89f700fa 0x140416284130b0e 0x204c4bc88788827 0x179411f888310f6)) (q (w 0x14246e38fef0a8e 0x1f0c1c3458793ee 0x21e64fb862d8fd2 0x222403983cf1c05) (w 0x161c4488dab1116 0x25bc4a988791586 0xfd43f48929137a 0x385a20bc9f7082e))) (q (q (w 0x2c20b8d550ac6 0x1f420980df0f8a 0xb1428080e70046 0x105e135828f017e) (w 0x246c34685d10c59 0x9ac4fb8417107e 0x1f428080e7058a 0x99203ec28f0826)) (q (w 0x3dcc13244139f82 0xa3c130883f082f 0x1f47c280df01ce 0x373a03ec2830a02) (w 0xee430d4261877e 0x161e76e8c7e8a03 0x200c4038a6b1001 0x17bc4fb825d00e2)))))) (q (q (q (q (w 0x16fc1ee85fa8c37 0xe2c07d8a290076 0x186c41f403b83be 0x199430f803b04a2) (w 0x9ac0ca85691826 0xc1628283051e 0x1724685403b80fa 0xa3c28d803b01f7)) (q (w 0x29047e3403b858a 0x16e46008519073e 0xa3c01d81fd13d6 0x2f8c075403b80fa) (w 0xec2c343dd97be 0x22a201dc28f0506 0x20d22c3c8ad1a26 0x161c08a88391a26))) (q (q (w 0x20cc08a88a68b0f 0x1e2c54587c10b0e 0x2ee4726458793ee 0x187c2c3461b8ff2) (w 0x18b67c2883e8b0f 0x161c6b348078506 0x283c34681330ba2 0xc05f828f04d6)) (q (w 0x1f416286f11b6e 0x20e601d8807107e 0x268c11481db0101 0xb14141828f18fe) (w 0x21e603e81f70076 0x1f45d8823d1071 0x201e403883f10f2 0x187c30483f31041)))) (q (q (q (w 0x3dc3c586670f82 0x18c4498557029a 0x38c021812b1112 0xd0c3e2823d1a32) (w 0xc147826b02c2 0x3de403821500fa 0x1a340aa80430175 0x2b342b685d316be)) (q (w 0x13ac39645578cd6 0x359c320855707ba 0x4ac50e830d00aa 0x300202ac0031766) (w 0x19846aa85d303fa 0x138c1dd83c719f6 0x35542e943c786aa 0x1a0c34286610b7a))) (q (q (w 0xd54331868d078e 0xc1ee845d06a2 0x10c0c38d24878f 0x7742e983410d1a) (w 0xf2c0ca8acd03b6 0xec40382150506 0xf1c2e0866b0bda 0x201c10a828300aa)) (w 0xa34162807d0076 0x4eb851e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(10,10847144907794660253719),(11,103375185313602399407587400),(12,1117014766332076160),(21,62870636635070970534658183),(23,7969898747490334834823),(24,133605495619799),(26,138555110080629),(27,4888595568657767060404891605606545),(28,74961887318280646809354361),(29,9187564019034172579991),(31,128103306305670),(33,14966702233),(34,1004403330808021039),(40,130853696258094),(42,344407132413599880297570726634330378092683),(47,7453250304037310570635),(48,9150404801458388541468),(50,4464621008333423632416),(61,67103463585864089290883211),(62,9187320822455002652810),(63,8117508742071639507089),(64,623997044287575755326783643816),(65,1139543212648112304),(66,76171182131347190804332753),(69,6493974575657780330632),(70,9335142493365686681770),(71,76171477058537498595442720),(72,86448526675474819022266387),(78,4612104892779514535976),(79,134700644655253),(87,8458212977707206202495681706565658),(88,282277532887434866873424109578),(92,4888602985113667842125120987603083),(94,4722780864068981317664),(97,34456525915544701768908806),(100,38690090808156164995727385),(108,856721610538433558381347954747),(123,9187320822455002652705),(125,1121528813870399654),(127,837755301188075542),(129,65289927079803932852248712),(136,224852074258438),(139,73753441132045579616444594),(145,74962256289212361784475776),(147,66498447215164128425574544),(154,102265051635847),(156,119859250954395),(157,3383607),(160,1116976279062183968),(161,1094477526070583465),(162,12953395247),(165,132503030800431),(167,824251650810200202),(173,132503433502889),(177,105563586494497),(178,11806492703664504242205),(180,118210050842771),(186,136905506881749),(187,1089973376687399081),(188,76473745663671322218782898),(198,911232676960712175905661231149),(200,222104838832168),(204,837769592356388891),(205,8486340029207381065789),(207,133603213631627),(209,133605830647955),(212,6125540256393235927987932551790632),(223,105563586003032),(224,34759827421229969580310534),(229,891425031574052344718489616454),(248,17531121683048928624328710),(262,386576056749472643801173466243810168381466),(265,10552519497145680920598),(267,6369444173129812637842476311650351),(271,11142342363015744405542),(274,122057670385831),(275,282266651374322594358569009170),(286,12886179873),(291,960738189273935717818408632337),(304,13624377485),(306,106115154051119),(320,9298276025712023109664),(322,118209782390931),(328,1094498968694874259),(332,76171219038350535688724649),(336,921139219441970303187357958226),(338,4929207425354548001194448855941256),(344,1098977826827378841),(358,9150621010532305518720),(360,968374537145409671),(373,891425033308082321392344514600),(374,14630756445),(387,4237642504136466491769222900821201007961079848),(400,8855486616152975990952),(406,118477903405421912725274630),(411,11806479192865622130736),(418,2973983),(420,1468229558783762438),(422,1117024659184517152),(423,106115422937263),(448,74961592138866218084008086),(449,616566683599766903093516771478),(450,15385679000908801253435),(451,111834567592453645356679218),(454,1049431081818857606),(457,626472622171621152805172674760),(462,8634076146574324023435),(465,121510666264714),(466,8634076146023963771018),(469,1630361895557636173),(473,106114617417873),(474,15200693639616548700192),(475,1135043460169924701),(482,8117382631936224346265),(483,2821383229065592270234960190977574866680692875),(484,8539496120686536751460355525763110),(491,8966117539901095993546),(494,9187455941986816770182),(498,224306345377817),(499,35737886392352),(501,8966104026351018393747),(506,3473536),(507,15791237168294584082458),(510,299615947176828843780154654738),(511,846853145309220564801958363154),(514,999917329071677587),(520,121510397894811),(521,1135039060446208047),(523,131954348843055),(524,16174817460),(526,28110587807869520008265734),(529,1116992773347090489),(531,28110329535413350150782982),(532,4612095889977903415318),(533,549711571813506426841721995286),(534,8966203118737228734638),(537,792351447360810974627047637024),(540,1121515066753458342),(554,9187577560622870315189),(555,72544146395566073649102998),(558,14564253847),(573,11437499272096421175318),(579,102816619577490),(585,842273746840600714),(590,576510785921220633),(591,6862891425685662310458),(600,4722780864067102048285),(605,67103500542408130997485714),(616,1414163272303001629),(618,842270998598467723),(620,224306613780509),(629,626472924255484065832834064535),(630,626436349673954571598982152224),(632,1841985993033465862),(633,981890282352779328),(640,1090000316467355818),(662,106115422937238),(663,9187577554025263595719),(664,127005875404967),(665,106113140916257),(666,1094498968694833299),(667,12953485359),(668,1581089),(669,100617461899411),(677,1657386792527913033),(684,891425031574052344718489354278),(690,8486488680434569994374),(697,7261360160768925175141195842125895),(700,8080516178031825715357),(707,40712516293462591975752689317314822166),(711,15906463915),(712,117657945956491),(714,8781708649806372921510),(717,11142090152090762821673),(718,1121528813870252208),(719,1058470171944280203),(729,33853944816841031007174696),(730,495504297567688632768814535452146192965664),(737,9187577558970112794791),(750,38690090848689112069111840),(756,36271648864101102483046444),(758,15906709713),(759,139104932995265),(760,130307833077937),(777,6125540257300004097690147737665578),(779,9003105606937009897652),(781,623995833406189595302118506636),(789,61149599567608199878102809868120236080),(790,12953485358),(792,7627107077052457967525339045756980),(793,921139219441970303187357696050),(802,1121531011081502901),(803,1139545409590984885),(805,15503966254),(808,73450766923757856256327884),(810,5111783787106347402141422176354478),(814,16376365180),(820,129205167055017),(824,7505041265227561212034497792335922),(825,132503232192559),(826,14020606488581078155356),(829,76473450493254742402875596),(836,3539072),(849,213856219643910),(850,13651153631026661179442),(851,216055242899462),(852,218254266155014),(853,213308745809960),(854,34456636623030742931537938),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,475403131224955268855845216288),(860,3514655),(861,3547451),(862,3383424),(863,8117274542246364061835),(864,9335052420824926757018),(866,37783396483989687744757812),(867,126456722931745),(868,4612095881731566329888),(870,3514649),(871,27202970889757340920266758),(873,74962256293718160435437736),(874,130853696225326),(875,3514653),(876,4722875425365692776465),(877,3383583),(879,119857237680263),(881,136905573982361),(882,2351232),(883,216057524879400),(884,563012083009732650),(885,220455571390504),(886,216059672625224),(887,61479310120983581885907971940762877992),(888,1004405532986228875),(889,162181455118376),(892,164380478373928),(895,556754126814246795081845493647221792817196),(896,3481903),(897,3547439),(898,3186995),(901,1116998272919207993),(902,9335115473419337425074),(903,4722780858017976107030),(905,3547447),(907,36270136028414079079350296),(908,7505115550093248009750285254524978),(910,3383611),(911,3416379),(913,563016481593065532),(915,1094492919233421465),(917,3350845),(924,3547457),(925,3187015),(926,3099395317538511470598),(927,3219787),(928,218258695880776),(929,3285323),(930,222656742391880),(931,224306009833544),(932,3285329),(934,3318087),(936,3187019),(937,3318091),(939,3318099),(940,129204361674891),(944,68725584363552),(946,3187027),(948,68725584298016),(950,106394770402113081545064480),(951,316947410068982056475947171862),(952,3514711),(953,940906974040123966614305194044),(954,3383643),(955,3416411),(956,3514715),(957,37480131907821365445066780),(959,38690090848684714022527008),(962,4722762843619466625046),(964,3023201),(965,3408064),(967,981886981938839634),(970,3449191),(971,3481959),(978,2596457948433337581045924848066592),(979,3416427),(980,3481963),(981,4722848400468722704410),(984,69521204589670402100715667),(986,136905372663988),(988,36574286196933771584536624),(989,576522881959002160),(990,563012083009781840),(991,1099011914909311159),(992,3416435),(993,3449203),(994,842273747645956129),(999,9003105606939157643476),(1001,38690090862202111517982752),(1002,7084252354570109820987),(1003,1572897),(1004,36573880323514957748928556),(1006,4722929492202868973627),(1007,1053945129424298158),(1009,1288079524898250777),(1010,777502516148493539412450148399),(1011,576509136654090295),(1012,3440768),(1013,1558296054712647739),(1014,576509136654090262),(1015,8855473083357954695207),(1017,1080949682140225564),(1018,1121530462466654360),(1020,9298262516566905512115),(1022,128655746220065),(1027,9187320822455002652718),(1035,117659959230487),(1047,34456378341592113233592343),(1048,9335043359741414219832),(1062,9298028305192797995054),(1066,1842005786189242408),(1075,1117010367815032890),(1080,138548934615101),(1100,1004403334030155945),(1102,1932164099391881238),(1103,71939794188730202393526410),(1104,4722659249834464329753),(1105,133605092679827),(1106,842273747041968275),(1115,11806780967026004721696),(1119,5792966772361025167496),(1122,589324142983486947894005784722),(1125,7305707883242900865159),(1128,3394610782212651966506),(1129,70730351788215666627207306),(1130,126453501706287),(1131,8855301932278463569979),(1133,8486186887577791701081),(1134,562985690770702365),(1135,1117024659184681049),(1136,1288079525166710806),(1137,86447346669396830295359510),(1138,3449209),(1139,299615645461891771488432029721),(1140,40047821170876827177019019806816796704),(1141,8966176093294126874824),(1142,119311441690777),(1143,36574175471417936736157721),(1144,193519952724033),(1145,13872496542763753201752),(1146,1035947773545725979),(1147,14631256091),(1148,1094495120404078731),(1149,2596457946921626782605488307961888),(1150,576527280542253112),(1151,70374918848544),(1152,72543223887199210361159727),(1153,70374650413088),(1154,9298023770806375309376),(1155,139104933011672),(1156,3099395317540793450536),(1157,4722884455657577693222),(1158,4722911482203815600184),(1159,544999334170386520),(1160,74962256325246109491986630),(1161,576522881690370096),(1162,3547423),(1163,61147003124512628533347499552801423432),(1164,37480722275684918531293224),(1165,129205167055014),(1166,11142297321521979711530),(1167,12550619179),(1168,1058470170803527855),(1169,100617059221639),(1170,100617059246215),(1171,11806425149669892284448),(1172,3506304),(1173,4722830384421281349679),(1174,132504104402977),(1175,1067482319538315442),(1176,8523395679932774555783),(1177,124523824041323385426673696),(1178,1094477525801844870),(1179,136352395354286),(1180,11437526296992653131814),(1181,16175054894),(1182,1080995317913796655),(1183,109962371203209),(1184,126457864577158),(1185,2629947),(1186,4611978784842518511658),(1187,1139543212648169641),(1188,1044962122311065775),(1189,136904768675993),(1190,1139547611231568050),(1191,9335137999664885547210),(1192,1121530463808848073),(1193,3514721),(1194,2892097),(1195,37782289530702285125320736),(1196,9187519004481060266164),(1197,120407060603014),(1198,38689020838453646253621274),(1199,8781690634857772146863),(1200,1292566082363932698),(1201,707150362641645626),(1202,102814874558598),(1203,316949224343213723158590046230),(1204,2596457949036250815727311991865366),(1205,15385679000908801212475),(1206,2066283055127843782678),(1207,3449175),(1208,15827824379233628250182),(1209,2547999),(1210,139103053766856),(1211,1117010367546597430),(1213,3416445),(1214,15637840039),(1215,106114953126063),(1216,213310893555784),(1217,9187573046026784006295),(1218,12550815883),(1219,3394597262067920928800),(1220,1540348726211133462),(1221,106114953109664),(1222,9335110967619747274927),(1223,16174817455),(1224,1139547611231699122),(1225,127005875372207),(1226,12765664862997775466522),(1227,105565598990369),(1228,9298280537558256320614),(1229,16174686377),(1230,13577366650333306880080),(1231,9150638968851158327395),(1232,1044962120432017583),(1233,127005875364010),(1234,1585403418477854812),(1235,1134992872366907451),(1236,13208413754460270542886),(1237,116560246309013),(1238,73451025034039356531531945),(1239,106115154428032),(1240,1004408832058056873),(1241,1035930179346415643),(1242,16644964481),(1243,102816619602090),(1244,100617394970774),(1245,1085498366644265136),(1246,3481969),(1247,1117010367009726510),(1249,130853629116465),(1251,6494024117452704669832),(1252,15972311079),(1253,8486484158686758821927),(1254,38690238458672697787777056),(1255,16040878255),(1256,1918659564040838266886),(1257,32340684347767820887670790),(1258,1693419988129865753),(1259,96718788480624495413166097),(1260,9150639008432972570679),(1261,75264635376620353927921863),(1262,316932297315501115712523730970),(1263,16174817449),(1264,13208332681418425950255),(1265,132503030800430),(1266,3121467),(1267,1715904447336824858),(1268,1071985919098314891),(1269,1139543212648317098),(1270,111834973357709642949214290),(1271,130853629116459),(1272,94909458278089849699622938),(1273,16980344949),(1274,11142698173774585741350),(1275,1572993),(1276,1139544862318485724),(1277,9335052420824927125704),(1278,8191340775256492564627),(1279,1445686270402904086),(1280,139102986346675),(1281,1139481082321371168),(1282,130853629149353),(1283,11585073225236054728730),(1285,1071952929924366481),(1286,106114952929425),(1287,842273747377537158),(1288,4722848401019082522671),(1289,11437499272096353927190),(1290,34457559077345613054541842),(1291,138546586230899),(1292,13577871088677286715472),(1293,14020088508102268911676),(1294,102816619495578),(1295,1094495120404332698),(1296,13577366650333239574576),(1297,999917328870465671),(1298,8191349782456284315798),(1299,74962293218737005958660296),(1301,75264635318068610969821394),(1302,8634112159971199967296),(1303,121510666248348),(1304,136903694131305),(1305,968374537279627417),(1306,75264635367608206870896850),(1307,17833685210871661313736710),(1308,12765664863547799822362),(1309,1139543212648177864),(1310,13208990287230585815078),(1311,1085494517279613073),(1313,8781713157805590659281),(1314,74958714054926967767793696),(1315,8966117539351138853014),(1316,139104932995288),(1317,133605831188693),(1318,8966135555399117086874),(1319,1121530462063894697),(1320,999917328870744214),(1321,995408229403000879),(1322,118209782145162),(1323,4722780862416022618134),(1324,999919527894032538),(1325,1094498968359362743),(1326,213310893596689),(1327,563016481593032760),(1328,70374918914080),(1329,576511335945879578),(1330,100065759207472),(1331,1099011915513651410),(1332,8634076146574324023500),(1333,4722888963655520280626),(1334,16711876713),(1335,8781695141208057888977),(1336,7505387856700126030729720984199195),(1337,8191327264457543311495),(1338,13208337187768711700553),(1339,13356005721448725102666),(1340,136352328237113),(1341,12953297049),(1342,134702725243050),(1343,4381461043096104420541146531512456),(1344,1288061931168702486),(1345,1558314196654440474),(1346,3911052058430999183366),(1347,9335124487216131956941),(1348,576491542320398358),(1349,70370891874326),(1350,37782031258274703375573032),(1351,1085494518957400233),(1352,106114214789265),(1353,136349643440220),(1354,1116992767508480032),(1355,3408000),(1356,132505379938449),(1357,563013732679901244),(1358,576510784042172438),(1359,576529477686001693),(1360,100063276130355),(1361,576529479565672540),(1362,576529479565672539),(1363,100616656593031),(1364,8634076146022420430995),(1365,8966176068551625236614),(1366,6863008549520195043499),(1367,67103352950441142543343768),(1368,576493191252230170),(1369,1058448728716075162),(1370,999917878962176135),(1371,576496488176361494),(1372,995407130629849244),(1373,8486502191785355919560),(1374,13356163207),(1375,623996742240588306150480822446),(1376,8965959889170965151878),(1377,16175161566),(1378,1288077325875019802),(1379,576527279736946744),(1380,13208413754460270772294),(1381,15772475614),(1382,136904701575337),(1383,136905641320616),(1384,1004408831856730278),(1385,1121529913046130869),(1386,136904835915956),(1387,1932092074401251350),(1388,3506368),(1389,1139547611231781084),(1390,576524531696025650),(1391,1085494515870326954),(1392,12987084357369412124704),(1393,76171514204273412018692263),(1394,8670987650769452613770),(1395,1121529911972389045),(1396,1558296054712582203),(1397,614085362801592058547415859383),(1398,8670969634721743126733),(1399,9298276039463033012434),(1400,4464634540574997348384),(1401,8892389112049741201553),(1402,136905573965977),(1403,8191340772507713495179),(1404,1094477525533565062),(1405,1396163716999209010),(1406,1085494517749383337),(1407,9335146994218279608473),(1408,1139544312226996437),(1409,8781713157805590659276),(1410,576493741612089370),(1411,508942495779250208),(1412,1121528814205984976),(1413,96718234826095207838384153),(1414,12282380423),(1415,576522881958805552),(1416,316946806196318507277968867360),(1417,981886981938348054),(1418,11437233557518913232918),(1419,133605831123122),(1420,16175128798),(1421,76473745668185917230858444),(1422,9298244509318174605513),(1423,1842040971433844776),(1424,1139547611231518873),(1425,73148203436467520950984854),(1426,127005875183751),(1427,576496490189815840),(1428,1089987120515678387),(1429,128655411265710),(1430,136904701575348),(1431,563012083009585200),(1432,12987084350772409008145),(1433,13356577748428912345130),(1434,8523395679382683443335),(1435,1071957328373555345),(1436,576496490458316832),(1437,8458081755156015649691427482067026),(1438,940873120095320660024565923891),(1439,83021718093850),(1440,1666466560019808338),(1441,36271907132035531643879464),(1442,63140926257732844179407098236942032968),(1443,37783101318056363772248104),(1444,3763460089243790032902),(1445,9335151511563212128460),(1446,76473745650166570851860680),(1447,136349106503727),(1448,34456525915544702910005271),(1449,16711876725),(1450,114857140314786375599358012),(1451,562985691509030944),(1452,12550619187),(1453,8781713157805590683853),(1454,3357703773920434716701),(1455,139103053611165),(1456,1080943083996774432),(1457,37480832969660159670714408),(1458,127005875314838),(1459,11806492703664571342873),(1460,113652604392412726822567977),(1461,1121523314097250473),(1462,73148535482366097423524041),(1463,1085494518957662409),(1464,1040455773166362759),(1465,9187550532427432255689),(1466,2596430713750923623050349996458016),(1467,102816283861126),(1468,76171477315286115515269330),(1469,1425552),(1470,105560699969583),(1471,1139547061408858291),(1472,34457559077345613054541847),(1473,1139544311555875029),(1474,8191327264457341984921),(1475,9335133493863415963823),(1476,133603213615258),(1477,1139540460647653546),(1478,106114214764689),(1479,916177787583101432530488442964),(1480,1085496717980950733),(1481,15973703895),(1482,59822521210098784730594229708680224808),(1483,36271648864101102147436584),(1484,4722911482202137485337),(1485,1486237360491945994),(1486,8966104026352293486731),(1487,8670969634721742938251),(1488,2596413366571885129873384928395282),(1489,1071983720075436198),(1490,120409074057373),(1491,224306345467980),(1492,68724845707293),(1493,76473450479736795956920521),(1494,1139543212648243401),(1495,71939572589095693147496582),(1496,102816082534539),(1497,129205166907531),(1498,73148203431966121018425546),(1499,576493741612023834),(1501,999917878961135639),(1502,1666466566462398514),(1503,599232500440088165882096926854),(1504,599233709365912283561411625098),(1505,599233709365916789913845137612),(1506,133603213631654),(1507,4722929499351238410332),(1508,121510733349021),(1509,138554573168861),(1510,32038452888361113923944458),(1511,9150449853946866901047),(1512,13651113095329265180691),(1513,71939646596776408078729384),(1514,1139544862318362829),(1515,9187519002281500024982),(1516,16712106073),(1517,1121530456224530464),(1519,136903762043084),(1520,13577668391508340703279),(1521,136903761952921),(1522,222657211916315),(1523,76473745663672971553325268),(1524,136905372664009),(1525,1139541013624946888),(1526,96718788498638895130804256),(1527,9187519002281499877529),(1528,8966117539901095518355),(1529,11806479192865622065184),(1530,139104933011688),(1531,9335174029561080225960),(1532,139104932823221),(1533,606656211150314794087949148298),(1534,139103993290957),(1535,1089973926376145066),(1536,1090000867967975594),(1537,17531343052985563827470346),(1538,576524531696156754),(1539,1080983769819512859),(1540,133603213631638),(1541,4722884429266077171738),(1542,972895730300797011),(1543,1139547611097555148),(1544,85220741349398),(1545,136905372663977),(1546,15089945594790528114737),(1547,7545373322991838050063339166851124),(1548,136905506881717),(1549,9335174031210750632136),(1550,160950038792278780001248165894),(1551,1288059731944095769),(1552,1067475172176052429),(1553,9335174031209609765079),(1554,76473745663681217957617864),(1555,9298240007917839073450),(1556,133603213631642),(1557,1121529911972421813),(1558,819738705199775883),(1559,1121528814339891369),(1560,139104932790485),(1561,4722776342875020197913),(1562,134702725243034),(1563,8744265646077953441809),(1564,34154552728568326877610009),(1565,9335169523761758757043),(1568,1842034374364004401),(1569,13208413748962376736809),(1570,6368958884011645846577117779017768),(1572,12953297041),(1573,36272091640008665385730100),(1574,1094502817254269082),(1575,63140926257734053179022696360545189960),(1576,8966176086144348250251),(1578,1121529913046376658),(1579,1121529913046393045),(1580,10551947485560669921312),(1581,12953395367),(1582,1666430276136091730),(1583,316950131222090942203143323680),(1584,1089990971155439762),(1585,74962256325246109492125894),(1586,15200693644017212915800),(1587,139104395952333),(1588,136905574113449),(1589,9335169527061636006068),(1590,4169432583401338306577),(1591,12618090910408166268950),(1592,12618090910408166268998),(1595,139104932790453),(1596,1950089428668301334),(1598,1121524414548639924),(1599,1135044011537268916),(1600,13624279181),(1602,15680781871742624333872),(1603,8191327264457341853834),(1604,32038674276311596202786826),(1605,102816082509963),(1607,130853696299051),(1608,96768768688167),(1611,224854087524358),(1612,11806479223652350337056),(1613,114859759342597481028821024),(1614,1747432393037717551),(1615,222657211752454),(1616,96718788228419618550841369),(1617,1819489987075645487),(1618,120409073991837),(1619,8781717661405284794543),(1620,133605831155925),(1621,72846562340433964538658991),(1623,129205167055002),(1624,981904030141407378),(1625,188572150399041),(1626,477423346976440326),(1627,8781704123664878059658),(1628,1085498363825406097),(1629,8781695141208057569449),(1630,133603213615274),(1631,131957099831405),(1633,3506241),(1634,562985691509047338),(1635,1121529913046163637),(1636,1040428282691272873),(1637,12550750355),(1639,16443138216),(1640,9335052420824927109274),(1642,1103514961828012178),(1643,98416425255046),(1644,8966135548799832473746),(1645,114852675792886373519163437),(1646,8486502191235264069766),(1648,1094498968963571890),(1649,1094498968963571893),(1650,6125438744705404038538038238920710),(1651,73450582456316567458594962),(1652,132502963740842),(1653,127005875363990),(1654,71939609680754869359984774),(1655,589329282504820461436558229638),(1656,164378196393990),(1659,31131758528153741401669642),(1660,1116994972370542650),(1661,1139544860774793372),(1664,576487143736950822),(1665,11437499272096421175334),(1666,136351656190009),(1667,1049460773398061206),(1670,11585118260682304167978),(1671,1135035763588415581),(1672,8707921672963121168558),(1673,13651113095330943262770),(1674,1139547611231772898),(1675,1071985919098724522),(1676,12886081569),(1677,1179695),(1678,936845488912662575),(1680,1121529914053157045),(1683,1540279456911474743),(1684,106114214731921),(1685,1139547061408858292),(1686,12483526683),(1687,1080966175620202523),(1688,12987084357369210339357),(1689,824256600088977543),(1690,129205167063215),(1691,1085464278964977830),(1692,138554371817681),(1693,9298244511517399384240),(1694,8781690634858845749382),(1695,9003105602539030462620),(1696,16106790929),(1697,138548934844507),(1698,1099011915781652655),(1699,1116978479696125980),(1701,1139543212648366256),(1702,224308023312483),(1704,73450730043779953600913542),(1705,8670987648018593210506),(1706,1089998668676251814),(1707,138553096110173),(1711,9298248963432396005392),(1713,139104933011692),(1714,8486321992267675230262),(1715,139104597442794),(1716,9335151511560057643179),(1717,1071953480082858119),(1718,1071983716652630151),(1720,67103352950441142543122578),(1722,3099395317539249807366),(1723,139104060317896),(1724,1121530463741853863),(1726,842273747579052207),(1727,134702725136523),(1728,13577348635934797389872),(1729,111225640025577860217970735),(1731,139104396075228),(1732,1121528814205984944),(1734,139104932954293),(1735,1004422028345139366),(1736,132503232192657),(1737,13355929156955920621615),(1739,1071983720075223209),(1741,16913465473),(1742,35737819283481),(1744,9298240006267967332527),(1745,106114617516192),(1747,136353804386393),(1748,14362026009),(1749,14362542169),(1751,15503966383),(1752,8597218688323234226386),(1753,4722929496602325114972),(1754,96768768655403),(1755,15772401839),(1756,7969961806681882173575),(1757,1071985915743035531),(1759,130857521504425),(1760,76171514199768713148104873),(1761,66498483964537087903039633),(1762,1121518367436062921),(1763,127557711364185),(1764,127005674037415),(1765,8781704146205202055343),(1766,132504104632497),(1771,1139547609419579561),(1772,119311374590104),(1773,129204428857483),(1775,128105386942614),(1776,207175479537516550),(1777,9298276039463032750258),(1779,130857521545391),(1780,13208386729564038815782),(1781,16175055023),(1783,1071957328709157039),(1784,8781704123664945242247),(1786,74962293218737002804281519),(1788,9187577558970112794774),(1789,1135024762164027481),(1790,9298276032309361516649),(1791,9335137998015013798062),(1792,136905574195431),(1794,1121523862846480534),(1796,9150639029324163661929),(1798,981870491076845706),(1800,136905507012789),(1801,12550594707),(1803,102816619585704),(1804,1135041812513841332),(1805,9298249016208954138736),(1807,12953444521),(1808,1711436585662898236),(1809,113643749955257346237980728),(1811,1099011914909573335),(1812,1094495120471548039),(1813,1841985993033531402),(1814,8191345281055143190685),(1816,8670969634171383144587),(1819,7121285486199533084817),(1823,102816619495574),(1824,102816619487367),(1826,34155253799430815851380785),(1828,70730720759141332610760839),(1829,139104932831445),(1831,1071957328440713385),(1832,999919527893614667),(1834,127005875388591),(1835,127006143864982),(1836,9298280542513910939817),(1837,118209782268039),(1838,68725651472416),(1839,1040454121281675399),(1840,100617059377302),(1841,14967038042),(1842,126456051392551),(1843,100617462005907),(1844,119857236893723),(1846,75264524642109965081100456),(1847,12953296943),(1848,66526628151328),(1849,66526627758105),(1852,66526359715872),(1854,1630433370859986986),(1855,9150620988537844391975),(1857,1094495120403939478),(1859,28455182449),(1860,1396163716999208998),(1863,96718788444595699669393440),(1864,990912328102002771),(1865,11437247068317056942099),(1866,4612203994514123972650),(1867,138554573168781),(1868,1819518574713471015),(1869,118207768879242),(1870,601710798849949524908637053062),(1871,16711065689),(1874,109412398870107956040917039),(1875,72543223887199210361200780),(1877,106114617442449),(1881,131406874632330),(1882,222659493994568),(1884,297140974715081595626671513649),(1885,98967926202513),(1886,224308761436232),(1887,222109000056931),(1888,74962256325246109491781798),(1889,1842038771873669164),(1891,13208337187768711438383),(1892,157240296472602),(1895,1914089222441812010),(1896,12987070839973459787793),(1897,37783396483989686670753832),(1898,213858971246598),(1900,1121529913449144499),(1901,8892402629995449114800),(1904,8892402629446632841386),(1905,954875281457422473),(1906,8966135553199758000274),(1908,1071983716719780009),(1911,71939720181062680058085511),(1912,213858702778378),(1914,34155253821948813988233265),(1915,544971292731113504),(1916,1558295504352665629),(1917,35738154827808),(1918,1121528812057993369),(1919,1558304301049856011),(1922,139104933011676),(1923,4722884429816101527578),(1924,13872496542763753201720),(1925,127005875404950),(1927,4612194960923368480800),(1929,11437526291494759424041),(1930,1396146124410372123),(1931,2176950012070290743302),(1932,38690238179429178918953002),(1933,8276139231400080858977336694308914),(1934,1139547611231772903),(1935,8195009592078595304595239553302568),(1937,27179474962),(1938,11142099159290017587238),(1939,950361788171845811),(1940,1085497268340654256),(1941,1139543212648169648),(1942,234213022099636242),(1943,4362567736),(1945,97311141625888),(1947,139104933011613),(1948,1139547611030438069),(1949,1612380482799722566),(1950,13429788193594314154028),(1953,1139547611030438056),(1954,508942496047685664),(1956,576519582752784426),(1957,4722884455657577725994),(1958,7261399777570449922909246547361830),(1959,292762566370123794),(1962,15637840049),(1963,16643727447),(1964,102816619348082),(1965,842267148361449518),(1966,1139543211104600221),(1968,563016479982411808),(1969,589329584920792334981152489639),(1973,19646963250823611354791942),(1974,106114751733807),(1976,108203104088588605979025455),(1977,1966209),(1979,576510785988304918),(1983,1121515068699803817),(1986,12953485487),(1988,16107307089),(1989,2064513),(1990,16912711773),(1991,1135043456008904736),(1992,12550815771),(1996,14966014038),(1998,824242854582960266),(1999,9150404794861318774800),(2000,9335169514413695025309),(2001,8892402614602017669289),(2003,2031745),(2004,10470162465),(2005,8781713157805120503947),(2007,12953436313),(2008,806214706070511642),(2010,1089998115900416169),(2011,6937420966373134871370592548429897),(2012,4722848401019082498074),(2014,8892402629997260775591),(2015,8228216246803560079508),(2016,16913399937),(2017,1059715361652860161445872271386),(2018,8855491099955487432747),(2019,136905372786904),(2020,3210026233591258021926),(2021,968389381894357081),(2022,6287707926264115781526423093952522),(2023,1080970025589129360),(2024,12953264273),(2025,576510785250131994),(2028,9298212957725321977899),(2029,157234122432534),(2031,1058466322579603590),(2032,1139544312495554741),(2034,981887535050621074),(2035,1139547611298709656),(2036,12886147105),(2037,1135024764043100249),(2038,10470228001),(2039,1080981568514555993),(2040,12987624804170586619936),(2041,16644243545),(2042,1135043455740772441),(2045,1117015313335664729),(2047,14020660473501886152764),(2048,1116976279062282272),(2050,76171477202652688819421216),(2051,10201727009),(2052,106114214723617),(2053,138554573144173),(2054,114857251103395483231158332),(2058,76473745663672971284521112),(2059,963856092365529116),(2061,8486502191235264340118),(2062,702645113344196696),(2063,9298276039463033053394),(2064,1135026965348057115),(2065,1288149352677900310),(2068,1117012018358452376),(2069,4722911480553876947000),(2070,16174817425),(2071,1837530776347484185),(2073,599232500034174211926862971030),(2074,1134992876594987040),(2075,12953395345),(2076,122607359090854),(2078,1035934029449674926),(2079,109412029908191688335450154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1427585bd18f9 0xf1c33386410cd6 0x201c10a828300aa 0xa34162807d0076) (w 0x77468e44eb851e 0x654335855783b6 0x4cc02984ef0782 0xf1c3338641061a)) (q (w 0x85402a84eb058a 0xa34141803b100e 0xd5a1e0c28f00fa 0x76c2b681dd14a6) (w 0x13ac1e08305143a 0xf1c333866b0c82 0xa0c146828f00aa 0x201c10a807d058a))) (q (q (w 0x1fe45ed40558076 0xec7e080f7098e 0x10dc05d42c580aa 0x5540a9866701fa) (w 0x3f6141828d0c36 0x4ac07e80631a35 0x15403e82c5100e 0x116c2c3866681fb)) (q (w 0x1a3402180eb09ee 0x76c2e9834101fa 0x2fc146826b0ac6 0x201c10a807d0006) (w 0xa0c63f803b01ee 0x151207bc28f00aa 0x1a2c69e80fd88ca 0x1b844de8be08257)))) (q (q (q (w 0x225c0af8cbf04ca 0x652146cfc11122 0x20207bc28301ee 0x30042f68ad50aae) (w 0x7f4186805b00a6 0xa3c02a8c7f01ee 0xec403807d0506 0x1565be88908077)) (q (w 0x16e41b8f771155 0x1f634581fd184d 0x112040ce5715c5 0x20416740f793ee) (w 0xa0c14781951cb2 0x366c13240818076 0x211c3dc8844858b 0x371c6aa82651096))) (q (q (w 0x187c66b80e70046 0x1dba1e0c9b50086 0x29544218841137e 0x1a0c26382651092) (w 0x3e842d08bb30782 0x6145bf8c6b136a 0x76c71b80bf0076 0xd04296823303a6)) (q (w 0x277c02187c50686 0xa0c14781951c3e 0x20fa162c2c50783 0xf0404082c5069e) (w 0xb1670980088103 0x6544db87df03fa 0x6cc81e43c1869e 0xd3c1658b0d0782))))) (q (q (q (q (w 0x39c2040c0810592 0x5844c782531f12 0x1a1426383430682 0x1a2c5c98030869f) (w 0xf1e34c87d28783 0x292c30a84ab0f9d 0x13ae4d88194886f 0x8cc34c8f89161d)) (q (w 0x16844c7834104a6 0xd3e4c78891069e 0x231a296c1611d91 0x263c12989b5148a) (w 0xd3c1a1834102c2 0xb2c372852c8aaf 0xd0c2ab84c71402 0x387c0ca898f136a))) (q (q (w 0x20443981210a5b 0x30dc3424557869e 0x15b653d84e71ff6 0x15b441d81130a59) (w 0x231c4048557115e 0x5844c7823304a6 0xd3c43983430682 0x94c7d4434f8102)) (q (w 0x155e0b083470a5b 0x40022b6c2870595 0x23bc40845879b36 0xa1c28d86d28ba7) (w 0x6e472a84390eb2 0x1f0c31587188bdb 0x309c1fa87e9137a 0x26d411982530442)))) (q (q (q (w 0xd0428c834f112a 0x263c15682871bf2 0xb3c1658ceb04d6 0x3e242f2434f8d16) (w 0xfd44de88910a92 0x8cc44a89b5111a 0x3a1a30dc25304aa 0x3fac7f78dc7190a)) (q (w 0x3e3447f462b9f82 0x240c3158a7b1f12 0x94c11984f71f12 0x18ae0b082551f82) (w 0x2043158fc11625 0x5841a780bf04aa 0x116c07c8fe68c57 0x186c3158c770c86))) (q (q (w 0x2230dc341069e 0x249407c85ed8bda 0x954733834f0326 0x3e630d81b91326) (w 0x2bc46af8c6d1c35 0x151c44a8da71f12 0x1aec18188648c57 0x3e2408685090f1a)) (q (w 0x125c1aa806902aa 0x199c3fa856108e2 0x16343408fc10c56 0x32dc0f089a10a8a) (w 0x3ac2c888c50046 0x9541198e670102 0xa1c15582ad04d6 0xd3c07c81851caa)))))) (q (q (q (q (q (w 0x1a2c4c9825302c2 0x17b2011c61b0372 0x954011845b01ce 0x186c0dc89931cce) (w 0x13ac1a18193069e 0x1a2c61784128047 0x2060118195107e 0x20fc04085ef082d)) (q (w 0x3ec416540818046 0x8c49b40eb817e 0x1a645a740818102 0x17bc12f883f04ca) (w 0x3e2c13240f98682 0x8c07c8023107e 0x3e9c2f78f8a81f3 0x392c27b84ee8607))) (q (q (w 0x1a0c62485bd0fea 0x190c79c8fcf0d02 0x8c02189b51f82 0x2f2040c0f90102) (w 0xde42f440f9899a 0x18e408b8c18869f 0x26ec24b4117850e 0x17247008fc7086a)) (q (w 0xdc41ba85de8827 0x28040a48ab8882f 0xd020a4c309061a 0xe241904225844a) (w 0x25fc21c82ad0cca 0xd0400c82c9049a 0x667b989af044a 0x6441f830304c9)))) (q (q (q (w 0x9963008e20844b 0x892075c0eb1515 0x26ba00cc0191bd6 0x6600c80230102) (w 0x8e164803b059d 0x22940538eb314b5 0x2052112cc09000e 0x644fb8877156e)) (q (w 0x37c614810d017e 0xb16604819f058a 0x21fc43e8a6b1105 0x944117432193ee) (w 0x125e54c8d1a8713 0x19aa275c47711e5 0x172c2fc44ef9b7e 0x17a623b85048b23))) (q (q (w 0x17b61a9840119a1 0x2c8a2c8c5690b21 0x2f7c539460189c6 0x6c4011461b86ae) (w 0x20604089f68c57 0x18521ebc4f707ad 0x172c21646618c6a 0x10de1e08436885b)) (q (w 0x34c2181c30313ed 0x172414c46638d26 0x1b862718c668533 0x2fb22b2c0050ac9) (w 0x1a7c747472d8d2a 0x1ee634e8b308edf 0x3b823e2c69315c1 0x174465d47cf8b8e))))) (q (q (q (q (w 0xe634c80388fa7 0x234a1dac69d0769 0x1a6c4eb47df800e 0x1e9634887a48ff3) (w 0x25a2056c0ad0f61 0x5b424e47b18d2a 0x201e7e0900c893b 0x2a7a348c6911b65)) (q (w 0xd4c01b48218d26 0x1ade19886b6806f 0x1802219c69f0865 0x1a842ee4601895e) (w 0x2e60be80b88bbb 0x27322dac2090b69 0x1a6c1e4469f8d42 0x1a6e34d88e88793))) (q (q (w 0x13b241cc1f9170d 0x27dc19d44ed8d42 0x1174335433b8662 0x158c0d982cf0a82) (w 0xe6327803888bb 0x40aa2a0c4f70bd9 0x171c33d45ed8d2e 0x1a3e3478bc68cf7)) (q (w 0xda34ac6950fb9 0x172432a403787be 0x2e609680b887bf 0x38a21c1c0e30705) (w 0x34e42ce46558922 0xd442b746a19b12 0x1f762b185168adf 0xc2c34184110c31)))) (q (q (q (w 0x135609984d48823 0x1a12016c02d004d 0xc7c66d4841877a 0x21160d5883e9087) (w 0x276a1d1c4b30745 0x28040ca44b38c6e 0x6542af87d2908f 0x1a2c1288ee88fa7)) (q (w 0x212e03e8d529093 0x17ca2e2c5c51605 0x16ec52185f71eaa 0x222c552889690f3) (w 0x2e0c62b8d9b09ee 0x168420186150c3e 0x1a2c1aa84f71606 0x5840a881629107))) (q (q (w 0x2064062885682c7 0x2b944f4830c9137 0x275443048a58d16 0x215a456c8cf104a) (w 0x133440c88af13aa 0x23360628a88918b 0x384235801f020d 0x1a2c5d786f091a7)) (q (w 0x234c00488d983ee 0x22b2469c0ad0086 0x366c35e87d1118a 0x5841a18fe8915b) (w 0x234c45689a4918b 0x366c66c86bd0f02 0x185421e861f18ae 0x2b45c184f70806))))))) (q (q (q (q (q (q (w 0x234e6548353162e 0x21ec474c2e911f9 0x221a49bc8191ff6 0x13344128ff511d2) (w 0x1e047f883b7126e 0x23a66cd8fe90d7a 0xdb40128003196d 0x23a402180e308d6)) (q (w 0x1a2c4698019051e 0x2c5c62b8ca906a6 0x220c20186150c3e 0x3c2a469cb8309ee) (w 0x20f2474c8d301c6 0x24de45888750962 0x24dc34f89a7093d 0x5f46ab808f10ee))) (q (q (w 0x41c082803d02c2 0x1c0528cb7035e 0x10c5b888e919b2 0x9ac65483530d16) (w 0x10f462b8d9b162e 0x13dc44184030c2a 0x400201ec8d31706 0x187c62b8d9b115a)) (q (w 0x2e0c27b84030c2a 0x55a047c03d1fd2 0x14e09e813900a6 0x41640882e910e5) (w 0x3fa45c18c570b0d 0x7ac4a24139807a 0x133440c886905d2 0x10f668780f7112e)))) (q (q (q (w 0x2dc40dc812b19d5 0xedc21e883f0257 0x13dc01e808f0272 0x2c5c1358c571706) (w 0x400201ec8d31106 0x22b40ca8d9b2012 0x13dc30a861f18ae 0x100c01e80191706)) (q (w 0x6541018cc8811f 0x1c047804312fe 0x100c01e801919b2 0x1bc201ec8d31106) (w 0x3cba047c9351b92 0x2dc4047413985b6 0x23e58b803d11a6 0x23c02188ad1525))) (q (q (w 0x366c30f803d051e 0x2e0c58b8c570c2a 0x33b201ec4f70806 0x2bbc22f85451b92) (w 0x23e147803d0d16 0x3a7221ecd970329 0x3ef429f449f8d16 0x1a2c2df81950abe)) (q (w 0xd5c3348cee8b0f 0xf4345849f032a 0x318c235449f851e 0x2d2c1ab861106ca) (w 0x214a441c3c10d16 0x205444a84851732 0x117c30a861f115b 0x26d444183511222))))) (q (q (q (q (w 0xa4c14780e90d16 0x2dbc2c383569107 0x23c01e849f1106 0x10f4021408f92b2) (w 0x652047c68b011e 0x23c1b48545036a 0x25f42a2408f8d16 0x6d630e845f0a7a)) (q (w 0x6d2047c68b011e 0x14c42a241b58d16 0x1a2c206845f052a 0xb3a14ac1b5011e) (w 0x1a2c0ca81b301fa 0x10f64da88ac81fb 0x6542af81dd020e 0x116429f86350c3e))) (q (q (w 0x294050868b0a8a 0x6d404780fd19b2 0x3ef2047c2950c2a 0xd5c2df81950abe) (w 0x10c21e41b596de 0x23c0da8195035e 0x187c01e868b0c6a 0x23e14a80fd0c2a)) (q (w 0xa54047895915dd 0xf2c2cb408f807a 0x2244e3826100d6 0x76c0ee81871a36) (w 0x21441f80430682 0x6540ed868b184e 0xd1c7f4408989ee 0x3a5c58140fd82c2)))) (q (q (q (w 0x346c04381b580ce 0x6540ee81db0112 0x13dc345883f010a 0x165a044c68b1bce) (w 0x98634583cb077e 0xa5607e808716c1 0xa54127900716c1 0x2f7c0ca808504c2)) (q (w 0x3f04335894b08e2 0x7640ca429589ee 0xa54246893f045e 0xa56345866b1296) (w 0xd040c3802b1a35 0xefe0e988ca8057 0xc1405d81550056 0x187455682931556))) (q (q (w 0x19ac229845b08b2 0x309c04285c504c2 0xf41e084f70d16 0x65414a883f0086) (w 0x554802402b8112 0x2ec2e288c504c2 0x212c5728043060a 0x2bbc30b840d00fa)) (q (w 0x1a2c0158de30c9a 0x3f0401e83c109ee 0x2afc31581948057 0x1f414787bf0012) (w 0x5540c3890080fb 0x17140ff826113d2 0x20fc1e0868b010a 0x1f402180bb0032)))))) (q (q (q (q (q (w 0xf4047802b0522 0x1f63458c2709ee 0x26e2042cfc10dc9 0x2141098089817e) (w 0x13dc03e884b0056 0x4f64f4813c810b 0x5440c581b502a9 0x6d40b18084836b)) (q (w 0x4f401e83c10176 0x13dc425868b0522 0x28cc015801900fa 0x346a015c02b00fa) (w 0xa4c30e407d806e 0x117c03e4085881a 0x2f7c335407d88a6 0x4f403e8aee827b))) (q (q (w 0xf41ab856b107e 0xac27b8879032a 0x26ec335407d8d16 0x185c1ab864d0ad6) (w 0x1f43348251007a 0x13dc0158879032a 0x1f41288e4f0d16 0xae345802b032a)) (q (w 0x370460981d31b1d 0x74c167407d8d16 0x4f46ef8d3a827b 0x1a2c03e8aef08c2) (w 0x151c47b828c80fb 0x20fc577866b01fa 0x2fc071845b08c2 0x1a2c5e282cf1bde)))) (q (q (q (w 0xf4015807d09ee 0x222c364889680fb 0x14c0b141b590ca 0x13dc0da81ff82c2) (w 0x20fc07b80430782 0x118460442618032 0x10c05d826114b6 0x98601e82910356)) (q (w 0x2bbc33581db00f9 0x98401e845b08c2 0x1f60ca8261059e 0x3e24130cd5711fd) (w 0xa566198814851b 0x28605d80a10a69 0x207c42e80c51515 0x51e0a38ac08177))) (q (q (w 0x41c46581091356 0x118422f819503b2 0xf46f18aef08a6 0x3d544a5443d8086) (w 0x5c43b4443d887a 0x8ba24fc88b0ff6 0x10f6021868b087a 0xe2634583890329)) (q (w 0x30a298c68b1415 0xb0c16080c3853a 0x5b40628a8b0a6b 0x1c4c0398075102a) (w 0x6842fe86930d12 0x3f046178d9a8a8b 0x1514446458793ee 0x20fc4298545912e))))) (q (q (q (q (w 0x10f40ca82f11416 0x18ae345808f00fa 0x127e7c4849f112d 0x214c2a2883f0712) (w 0x1f427b808f0c56 0x161a1c4c43d05e2 0xbb444b443d8d16 0xf4c2108a8c85db)) (q (w 0x19d44038877079e 0xbb42838a61112e 0x24a44a98a9712f6 0x34ec7e08c5b1122) (w 0x1a2c0e281d703a6 0xd1c3eb4545832a 0x15140ca816103a6 0xe2601584f70712))) (q (q (w 0xc74484854b114d 0x168c54d8869063e 0x343c26684d309ae 0x1af44bd87b70cea) (w 0x22440e28897152e 0x15167e084f7032a 0x654345899b1b81 0x185c30f864d0a8a)) (q (w 0xf4015807d0712 0x24e443b402b811e 0x78469b898f032e 0x3c60e407d9562) (w 0x21dc54e8ba1062a 0x3bfc4168a7b0fae 0x9d430e83e91df2 0x94403e826b04da)))) (q (q (q (w 0x23944ea88150086 0x1a243f487770e26 0x3e9c4328895152e 0x223c0e2885311ee) (w 0x18d40ca84f71116 0x20fa03ec02b0c2e 0xe2634585f7092e 0x1a2c1ab8a991f45)) (q (w 0x161e24288fc8a8b 0x16fc0ca85451a35 0x1a2c6f7883f0712 0x1f603e802b007a) (w 0x27cc03e899b0329 0x398203ec02b0782 0x21a1c4c04301c6 0x4f468d82cf03aa))) (q (q (w 0x1a2c09e8def107e 0x6444e8ad8827b 0xf0c1e5813d017e 0xf0434281ff0b82) (w 0xa4403e84f70056 0xf41c480a10032 0x236c32d413d832a 0x7fe3f488e511fa)) (q (w 0x231a315cbcf109d 0x1b2642e888105b6 0x1dde4468e231129 0x239430f8a791122) (w 0x18d44da808f0fd2 0x1f4015813d0c2e 0x1a1450c83408f7f 0x133c0b384b0903f)))))))) (q (q (q (q (q (q (q (w 0x275440a8a7b105a 0x222c4298865112a 0x26d43f488e50f7e 0x4f430b861f0c6a) (w 0x1f601584f700fa 0x58409ec4cf0961 0x65453d8da3105a 0x2394021877714f2)) (q (w 0x225448787e91fe6 0x222c44688651122 0x23c30b861f136a 0x21e433d44b189ee) (w 0x3dc6c188908eef 0x2fc3db8e61107e 0x1efe00c8a9d0d7a 0x218c0828cf92055))) (q (q (w 0x26d444587bf10de 0xba447747bf8032 0x3fa43df888c9097 0x6541c488950032) (w 0x13dc3bb8b030b42 0x39c73047bf8d16 0x34441cf81950012 0xa443df85bd0b2e)) (q (w 0x1f43bb808f0962 0x345434584f70056 0x199a03ec02b00fa 0x18d4330829188a6) (w 0x30e4411439f8056 0x12c642f88c7110a 0x165e01583c10d05 0x24016c1ad0059)))) (q (q (q (w 0x2143458a0503ee 0x10c22f846100fa 0x21427b8fe48f7f 0x7fc44a488380fa) (w 0x2ee38589f70176 0x16fc1ab8037024d 0xdc46280ba806f 0x2ee185810d0d0a)) (q (w 0x2405d83bf0681 0x1efc0508883130a 0xac047803d0782 0x11841cf807d010a) (w 0x165c308861f08be 0x11842cb86110596 0x2a641bf83e28177 0x49e2fa85f90b7e))) (q (q (w 0xd442e081fd1149 0x17e20ffc00306da 0x24d403e43bf892e 0x38446c83e38c3a) (w 0x2ec52d808f0086 0x15bc2e0445f80fa 0x8041868e0d006e 0x21dc35b8890806f)) (q (w 0x1ddc452830502c6 0x151c34285a1006e 0x8bc0ef870b107e 0xac1e0868b0682) (w 0x23c1cf861d09ee 0xc01e80a108ca 0x117c074801b0042 0x1f404280bb14b6))))) (q (q (q (q (w 0x13b446f805a806f 0xe3c43b83cd00fe 0x99c182835702c6 0x1a2c3bb88a50b7a) (w 0xf4050807d09ee 0xf0401586850466 0x16e1cf870b13ee 0x58403fcb2710ed)) (q (w 0xe4c1e582671d4e 0x16c2f8838f06ae 0xf434589f70e16 0x1a14119808f073e) (w 0x2fc7b683c10056 0x117c074801b08ca 0x76c03e808514b6 0x2ec30e883f006e))) (q (q (w 0x16e803807e8037 0x2b4412789f70e16 0x8401b82330036 0x296c042845f01d2) (w 0x6e1cf807d0176 0x35ac119824f00b5 0x1a1434581ff126a 0x49a010c70b13ee)) (q (w 0x16fc12883570ad6 0xdc7c28020806f 0xac1e0868b0d0a 0x1f452d861d09ee) (w 0x6c235808f073e 0x203a010c03d0176 0x217a02dc81b1256 0x1c2c02d88cd0b0e)))) (q (q (q (w 0x20fc0a2805b93ee 0x187c30e826b0042 0xe7c03e8a5b0c2a 0x231a010c0bb011e) (w 0x178c42e88811dee 0x93c35e87b71f12 0x36e411781610466 0xdc0ff8935004a)) (q (w 0x296c1e086850b42 0x3e144fb868b011e 0x6c23580210086 0x1f41cf80bb0c3a) (w 0x6e01e84f70056 0x8609b86df11b1 0xb6016845307c5 0xc340fb845908b6))) (q (q (w 0x6c2298a5b0042 0x1f427b808f010a 0x845d8802c8043 0x1f400d845908b6) (w 0x170412889ba8043 0x19a4010849906a2 0xe7c03e803d0d16 0xf0401586850036)) (q (w 0x26d447e84b08043 0x20fc02181630e16 0x170445283050682 0x11c427b868b1376) (w 0x296c30a861f04d6 0xf04015868500fa 0xd4405084530c3a 0xf401080430932)))))) (q (q (q (q (q (w 0x2292016c01b073e 0xde0e985c1054a 0xb401b825b00b5 0x20fc24c83510716) (w 0x187c34280210086 0x187430a8a5b04d6 0x6c229845b08b2 0xac047803d0782)) (q (w 0x6541cf807d09ee 0x240c3b48ffa8037 0xae14a88648043 0x21da016c139115d) (w 0x310201bc865070a 0xdc3c5403d85a6 0x16e16d872c806f 0x21dc40a83191141))) (q (q (w 0x27dc42988f710ca 0xac429407d912e 0x1a2c59b402b9116 0x1a2c6b5407f832a) (w 0x37445f408f849e 0x1a2c65386848143 0x654127801b0782 0x3fa44fb802a8177)) (q (w 0x6540ea84f70142 0x11ac23881be8143 0x13dc6ab835106da 0x11ac1bf83e081d3) (w 0x3a403588ed010e 0x284045818701ba 0x1a2c69a822f03aa 0x24206807f0a2a)))) (q (q (q (w 0x93c6ed801b011e 0x33a2035c0bb032a 0x11aa045cf290b1a 0x1da42389021167e) (w 0x23b408140a19206 0xce0b08fe90066 0x1cb406e86370e15 0x21a443d846b087e)) (q (w 0x240c05084711162 0x10340ca83c10066 0x13dc35e872f016a 0x15141a9836d13ee) (w 0xce0ca808f049e 0x982050c48902e9 0x28c7f48ab30066 0x13dc056846b01ba))) (q (q (w 0x2ec004840d13ee 0xf34047835306da 0x1ac57985450116 0x376c03f801b0a2a) (w 0x240a019c195049e 0xcc238848b1fd2 0x2bcc2a2808b079a 0x93c00d89f700d6)) (q (w 0x293c5f54033832a 0xf0431a8adb0142 0xf24399406b832a 0x3e7c0cb85490672) (w 0x8ac3fb88091002 0x224458882330496 0x92c276408b93ee 0x214a056c86f0c56))))) (q (q (q (q (w 0x2c4c007806d183a 0x21dc4fb80ad062a 0x20147cf890c815b 0x22c05688091002) (w 0x16842c6830910ee 0x183c30f851513ee 0x1a2c03586830d0a 0x6540e283c109ee)) (q (w 0x22e0198d190036 0xcc68c8769112d 0x22e27b808b1116 0x255c44b806b0281) (w 0x3b62056c24b13ee 0x6ac44c82c903b6 0x206442588ae816b 0x212c3f840bb914e))) (q (q (w 0x2ec05688091002 0x346400d851509ee 0x231c46f8e78815b 0x2b67c48d19015a) (w 0x41443585d310dd 0x2d443b80ad10e6 0x3e2404583890286 0x346400d8515032a)) (q (w 0x94444c40338066 0x40e40eb8caa8117 0x65401982510d16 0x847fa40338036) (w 0x10c7f489f71206 0x346c54c89468043 0xf0401089f90c76 0x86019883f032a)))) (q (q (q (w 0x20fc3458673077d 0x65405085690066 0x76c2f940218042 0x1d82056c68b0bee) (w 0x2d644588971fe6 0x10c2b484f71fd2 0x841e689470066 0x52c2fc40bb832a)) (q (w 0x1a2c01083cd0176 0x86019883f032a 0x399440a82d916e9 0x3fa44fb88531122) (w 0x17f403e82f110ee 0x3fcc473407d89ee 0x22344488815112a 0x1ac7f488770177))) (q (q (w 0x20fc00d851500fa 0x1f601080330086 0x2ee07b8fe90175 0x3a63338d791b1d) (w 0x183c16589830591 0x2ea074c01b01d2 0x3a4019883f0086 0x6c28a802100fa)) (q (w 0x845b285168043 0x2252019c1950036 0x224435b881505d2 0x3dc0da867f0b42) (w 0xb245e2883f0c1e 0x151c2af81db045e 0x116c2328acd0a86 0xe240d98fe90066))))))) (q (q (q (q (q (q (w 0x6541e084f70d16 0xce00d80210a2e 0x158c5b584590cd5 0x13dc7f4802a80fb) (w 0x2c9a05dc03313ee 0x27dc43b8a791386 0x3de5058d1881d3 0x10c0d7807d01d2)) (q (w 0x145c0ca868b0176 0x2ee019801b0042 0x3a60d7868b01ed 0x8428b81af2071) (w 0x62207bc01b032a 0x11640848107028e 0x93c2a18e4908ca 0x1a2c07b81db03b2))) (q (q (w 0x145c0ca81af0176 0x13ca07bc01b0042 0x1c2c4fb834d164e 0x8cc0ed8e4915f2) (w 0x6bc05d803309ee 0x654010851701d2 0x1a2c11780f70036 0x6540108517035e)) (q (w 0x6bc29840bb8036 0x65403e80ba81d3 0x1f600d80210a2e 0x224443b823f14c9) (w 0xcc03e8043107e 0x1f63078b2a8067 0xf3454c80a10281 0x1c43fd825d0bf2)))) (q (q (q (w 0x2124021883f1fd2 0x8428b80330abe 0x65400d868b13ee 0xce03e86828043) (w 0x8203ec0831475 0x387c01040838832 0x2ee02180a1832a 0x2ec27b8fed0055)) (q (w 0x8400c8083136a 0x8441f806b1cde 0x183c497406b8142 0xf0403586830d0a) (w 0x9346e5406b8036 0x6541e0868b0066 0x6e00d806b0042 0xd0c4da81610055))) (q (q (w 0x13dc00d80191e0a 0x2ec04180210782 0x8405d90088037 0x40dc7c4402b832a) (w 0x20c01584cd11fe 0x65400d843d0042 0x6c27b888b112e 0x28040bc8c768037)) (q (w 0x2132010c01b0782 0x18541a0850b1d8e 0x218422985471332 0x6c0108c191c22) (w 0x233a015c69d0d26 0x1e6c01540338d06 0x24b406288e1122a 0x3f04430882510ea))))) (q (q (q (q (w 0x1a4c1e080330042 0x18f4467402b8d32 0xac458406b8c72 0x306422984911856) (w 0x1a6403580330042 0x6c1e084f70d26 0xae1e0865c8043 0x6c015863d112d)) (q (w 0x18e433680b48067 0xa32035c34302c2 0x10c53d8183131e 0x19b401084f700d6) (w 0x6c1a181610066 0x20540b680b480d7 0x226c58940838cda 0x30ac1a181610ec2))) (q (q (w 0x20c60c847108a6 0xcc010801b09ee 0x2861458d3e8107 0x3f4c252841b1701) (w 0x1de435c821302ba 0x1d8447f83771252 0x17f42208e630177 0x29ec050866d1aae)) (q (w 0xcc01084f70036 0x29ec2ab806b0106 0x2ea010c0830086 0x27dc3368d57047a) (w 0x11042fe84f70042 0xae01584f71116 0xa2c30c840d1fc9 0xae015801b09ee)))) (q (q (q (w 0x25ec7ff887110ed 0x187c31e8d570f16 0x27dc00d84f70056 0x116c085402b8042) (w 0x118408440338202 0xabc155861908a6 0x1a0a019c01b0066 0xca443a406b8c7a)) (q (w 0x215a041c9a71052 0xdc44b402d805a 0x1ac01084f71116 0xde00d828b0782) (w 0xff2029c05302a1 0x22547e98a630196 0xddc545888b10a6 0x1104050ca6111fe))) (q (q (w 0x844fb85fd05da 0xf04035810d09ee 0x2ee01b801b0616 0x2ec31c82911855) (w 0x1ac17640bb8036 0x3de27b83c10036 0x2d9c31c86e31031 0x22c44348319005a)) (q (w 0x1ac4fb885710f6 0x13dc00d80210782 0xfa43c7402d8176 0x48405041018c32) (w 0x27dc2fe863910ca 0x1cbc01680f70202 0xdc4fb84410d7a 0x2ec27b801b0042)))))) (q (q (q (q (q (w 0x19c7718032805b 0xdc30c81570c7e 0x3fa405b8d1902c2 0x6c0158021005a) (w 0x3fa405b8fbf0782 0x84015802d02c2 0x118416540218036 0xae00d8021050e)) (q (w 0x14c3c689150425 0xb67f4818b0eda 0x33e47fa8115015d 0x1e042828d471ff6) (w 0x355c10986dd0db6 0x18c60881548067 0x2fc52a802d0066 0x18f445182cb090e))) (q (q (w 0xac30c8ae7055e 0x20414387271fd2 0xf0400d80210032 0x402c2f0401b89ee) (w 0xae18c88fa8043 0x22016c73b0f39 0x2162019c53b124a 0x173c41f403781aa)) (q (w 0x2061d08b9c80c7 0x1152050c2510b21 0x151c79d40af8c72 0x3de05781948177) (w 0x2a605580a91299 0x2f32080cd2710a5 0xbfc17e804d040a 0x4161bb820c8207)))) (q (q (q (w 0x11c423b8e291111 0x3f41298fe88217 0x4de2d1899c81fb 0x21a408a81211051) (w 0xc5c43b41399cd2 0x3544294141905a 0x215a0a2ca8b0287 0x8fc2f141478332)) (q (w 0x5e623887c482c7 0x20aa0c3c5730a49 0xb7c17488270032 0x1400d8d508313) (w 0x6667308e3e8317 0x1aaa0c4c1891019 0xb4c16b8c9d1e4a 0x33e0678e92835f))) (q (q (w 0x6d61d483b10af9 0x6fe0e881c90a4d 0x7566c483c30b39 0x6520eccb9110f1) (w 0x1a4c55141df8532 0x21b4286886a83ff 0x8ae6b2885a841b 0x2472129c4771205)) (q (w 0xdec213425b83d6 0x16e45ad867a84c3 0x74c73642678b8e 0x2c6a07dc0fb1b12) (w 0x7741c641d38c6a 0xa362e58df483bb 0xa461f981210951 0x296c77280a71811))))) (q (q (q (q (w 0x176c34a40a7851e 0x2ad214acb5711fe 0x6ec7604299a03e 0xb9c32b8306854b) (w 0x175c34742ab85c6 0xc1e35e87810a06 0x19dc58f8fd11055 0x7442ea87f30bae)) (q (w 0x178c151885486db 0xa7478f437b8cee 0xdec2d185af0d8a 0x154c75e8eb506da) (w 0x1884487865903a2 0x1f443db818909a6 0x1fa43e186bd0fb6 0x3b0c41341898d2e))) (q (q (w 0x20ac2d7836d8032 0x3af41558b6906f6 0x1f6c0c4848109f6 0x1a5c35e87b70fa2) (w 0x20aa0c4c4d30c42 0x20a4041831f06da 0x297c41d431f8cda 0xafc04a83fa86db)) (q (w 0x6414f88270d4a 0x2c7c105882b0d66 0x2e3c2878a9b165e 0x1a243f487130f86) (w 0x1f4432d8e230aaa 0x26043c887650d7a 0x120427d8ebd1d6a 0x135c0c4836d08ee)))) (q (q (q (w 0x19b434b8d4309a6 0x3c7a0c4c83b0c42 0x388c2aa86c5053e 0x16bc31086970cb6) (w 0xc7c178832a86db 0x1cac1b682ab0546 0x16bc2d687470e8a 0x1a3c3db87db0f86)) (q (w 0x1a5c35e87e90e46 0x1af43e886210d22 0x20ec34b847d0902 0xc1c632431f8312) (w 0x1a5c0c4831f0d7a 0x3afa0c4c83b0c42 0x7ac48e83079e46 0x8dc11d8f2c863f))) (q (q (w 0x2aea18fcea5063e 0x6c1a984890806 0xdb629784668657 0x2f7c1ab84b308cd) (w 0x17444af437b8036 0x31043e68c1686ff 0x57c0378ed4870b 0x176c7698af08713)) (q (w 0x328478b438b8bb2 0x7e42e78d6c871b 0xe4e2738e2c871f 0xe7e11c82e5164d) (w 0x46c54580950951 0x4121dfc9290ef2 0x2ea459c81058dae 0xf0626d89291042))))))))) (q (q (q (q (q (q (q (q (w 0x7441be86571685 0x2ffc0a483428787 0x52600c81f91242 0x1a121e4c3b11231) (w 0x172c65c43cb8b1e 0x2c24110850087c3 0x29f20eac5bb03aa 0x35dc2fb422183f2)) (q (w 0xff61d88c4a87c7 0x2ce220cc4f107c9 0x310458f8a9b054e 0x11f41548908854f) (w 0x2b1c32d820b06ee 0x1cbc3f488e50672 0x11f4530441b8d7a 0xf440c88eb50e8a))) (q (q (w 0x32643fc824307aa 0xe2121c6bd0e5e 0x8bc1e8c1b70372 0x1f603e8f2a87ab) (w 0x2a2c59c82f51511 0x21da213c33113ee 0xe44538443d8032 0x168c48f857e887f)) (q (w 0x9cc1f8860a88a7 0x1eb43d786a30e82 0x73c2ec85b716c6 0xdd40258013041e) (w 0xfd43cb8de91a02 0x3d241d68a970f82 0x188454d42738a1a 0x11562e5883e87e3)))) (q (q (q (w 0x117e125816f16ad 0x2062230c31916a9 0x132c4c04465822a 0x5d41ab44678992) (w 0x7ac78c417597be 0x9b413a831e88d7 0x11ac38187a904ee 0x194218fc68907ea)) (q (w 0x121e27284e117be 0x652245cce11125 0x25ac4494497971a 0x32f431e8d688933) (w 0xd0412a824d032a 0x4cc27c8db6894b 0xe3c00444a9995e 0x332c0a485190952))) (q (q (w 0x9542528d6703f2 0x22244da81448293 0x190c1a181610032 0x954156830b021a) (w 0xd0412681950292 0x11c47b98a608293 0x76c26385ef0cd6 0xd0c0b081950682)) (q (w 0x2dea0edc7f50c86 0x2fe40ca834104b2 0x10420edc14903b6 0x205a126c63d0516) (w 0x136428242598032 0x25b4388811112a6 0x1d4416854f0582 0x22540c080c905be))))) (q (q (q (q (w 0x39943fd8fa7111a 0x369c1a1883f02c2 0x52400c888903b6 0x52441f807104b2) (w 0x96600c8853102a 0x31ac1c7c2ad1acd 0x6442944119656 0x12a634c8508894b)) (q (w 0x65c40a80c91129 0x3262e6858d1746 0x32418684af0119 0x10444da8acb09f2) (w 0x15d42a38195049a 0x76c12c84a5206e 0x23600c88890292 0x28bc156870d1595))) (q (q (w 0x15d404686850d02 0x65412684110302 0x9640a481db206e 0xc2c0868a56811b) (w 0x1a1434084c7055a 0xc342c68bd28193 0x30442e681490032 0x10444da8da70192)) (q (w 0x5240ed8195049a 0x205c81b808d04b2 0x346c816801902c2 0x2361a18149107e) (w 0x23604681491f5d 0x3261a885bf07c5 0x156c1ef8e110a35 0x187444941498032)))) (q (q (q (w 0x93651b82fc83b7 0xfa4285860303b5 0xc0e1818f7284b3 0xbfa1efcf630a7d) (w 0x2b0a18dc31b04e2 0x2f7c6eb43e389ee 0x12be5ef8c768823 0x1b92258c6171125)) (q (w 0x1a22259cac50606 0x62c44944d98606 0x298c3ed8b3c8317 0x136e18186bd160a) (w 0x13964bf8ebb1a31 0x1a2c27289ad0329 0x125c3f844e58516 0x13940218fe91fda))) (q (q (w 0x5c6145816d02e2 0x2be207ec0fd200d 0x346411e8195011e 0x18e4158823c8517) (w 0x14b2145c1710516 0xa2c158c34714f6 0x5c459580fd02c2 0x5c602188c481fb)) (q (w 0x3462145c1730879 0x1eea24bc8c50a66 0x1ff444388810b46 0x19942a3830302e6) (w 0x8cc12b8ebb0c72 0x5840b884971d56 0xfa4238844c89cb 0x2b3c276c6150cce)))))) (q (q (q (q (q (w 0x370428b87e912de 0x13c6181868b0d42 0x2e5a279c68b191d 0x1f9c0e7851f082e) (w 0x13fc27e8b2f0f7a 0x13b430f88430d22 0x13cc68686e90a16 0x1dc438f897b0f6e)) (q (w 0x24a42d1878b0d7a 0x218c06a84f11102 0x5cc3fe8851110e 0x6c444864f09ca) (w 0x125c755828b01fa 0x3f6181816102e2 0x16ca0b8c3031225 0x62441b428b841e))) (q (q (w 0x105e70488bc8313 0x125e090831905fd 0x13965bc863f14cd 0x73413b82d30205) (w 0x2be28a80ae89db 0x363404685bd095d 0xed46ba44af9e72 0x1af4545847f0906)) (q (w 0x3fa278c3031042 0x3142788897095e 0x1d4448882d102a 0xd0c0b081810306) (w 0x8cc00c825f10a6 0x2e6207fcd1b0606 0x13c618184851406 0x13c401a8f8d078d)))) (q (q (q (w 0x22547f9881505be 0x6040c1801910a6 0xf1e68d80ff02c2 0x224a204c4091125) (w 0x18e44494287850e 0x13ce31e889289e3 0x224a27ec6151125 0x145444944ff8c32)) (q (w 0x140e2fe86488a03 0x146a28ac9351125 0x1834449451b8bfa 0xcf6181833c8a5b) (w 0x105214bc5fd052d 0xc0c28444158bfa 0x141618185048a13 0x224a297c6351125))) (q (q (w 0xc0c32f45318c76 0x150e18186588a7f 0x224a2a2c3030cb5 0x101c44944038806) (w 0x103e2078892880f 0x224a206c40d1125 0xc0c2f145538c22 0x157e18185de8aaf)) (q (w 0x19da2b5c3030bc1 0xc0c283456f8606 0x15ce18186788a0f 0x224a147c28f1125) (w 0xa4c44945758c6e 0xce618183388527 0x224a2c3c3030bc9 0x17f428c458d943e))))) (q (q (q (q (w 0x16461818a608a33 0x224a2cbca4d1125 0xc0c54445ad95de 0x16ce56d88928b5f) (w 0x224a2dbc3030f09 0xc0c4ae45d395ce 0x178618187e68bbf 0x1af22f1cb831125)) (q (w 0x2bfc44945e58606 0x17ce18187e88be3 0x24a22fac303152d 0xc0c1fa46038606) (w 0x1836525889287eb 0x2a2a307cb011125 0x17f45b646118606 0x185e1818c4e8c2b))) (q (q (w 0x224a30cc5fd1785 0x17f45da461d9846 0x18de61288928c6b 0x224a31ccc191125) (w 0xc0c650463b9952 0x18fe5f888928c7b 0x224a321cce71125 0xc0c481464999c6)) (q (w 0x196666388928caf 0x301232dc3031215 0x2644449465d8606 0x19a66a288928cbf) (w 0x224a339c8eb1125 0x389c44946779c52 0x19ee18188fe8cf3 0x224a344c3030e1d)))) (q (q (q (w 0x17f469546939ac6 0x1a662fe8c6a8d2f 0x224a34ecbf51125 0x23e444946b799b2) (w 0x1b1660d88928d7b 0x224a36bc3031609 0x3a0c44946df989a 0x1ba62fe8c008dcb)) (q (w 0x224a386c3031421 0x241c449470f9e0a 0x1c9e79b88928e23 0x224a395cad31125) (w 0xc0c31847339e3a 0x1db61818f188c63 0x3d2a0c6c3030319 0xc0c68047778606))) (q (q (w 0x2f618180bc8f0b 0x3dda3c7c3031f85 0xc0c5a2479b8606 0x1ebe1818fd28f5b) (w 0x3fc23ddc303176d 0xc0c24e47bf8606 0x1f9e2fe8bfe893b 0x3c1a022c3030089)) (q (w 0x3f8444947e98606 0x1fce1818c5e8fe3 0x40ca3faca671125 0x17f438c47f78bfa) (w 0x1fe680a88928e33 0x2cea400c3032039 0x17f40bb48058606 0x48e181812282ef))))))) (q (q (q (q (q (q (w 0x2efa404c3031539 0xc0c166480d8bfa 0xfae1f58892859b 0x224a407c5fd1f69) (w 0xc444941a38346 0xf5e1eb88928063 0x224a0cfc19f1125 0xc0c53146518ca2)) (q (w 0x20a61818b129033 0x355201ac5fd0069 0x17f45e0484b8bfa 0x21565f38892909b) (w 0x3352330c6611125 0x17f470c48698bfa 0x596181816490f3 0x302a441cb211125))) (q (q (w 0xc0c5d048998606 0x22861818c32913b 0x259a123c303048d 0xc0c7a448a38606) (w 0x10b62168892914b 0x17a209ec3030279 0xc0c21545e98606 0x1fb618187ec8857)) (q (w 0x224a07cc30301f1 0x348444942c5858a 0x10de21b8892915b 0xe1a075c30301d5) (w 0x17f419043878bfa 0x22fe2fe8c608643 0x40d232ac6551125 0x89444948cb8606)))) (q (q (q (w 0x23361818adc844b 0x224a421c3031085 0x17f43004117822e 0x234e62a88928c03) (w 0x512054c0a91125 0x1ac44941458606 0x1b6618186d880d7 0xaa46cc3031671)) (q (w 0xc0c3d5402b8606 0x6e00d88928f57 0x224a085c10b1125 0x21444940818102) (w 0x861818020810b 0x224a40fc303103d 0xc0c1cf40f781ee 0x74e0e98892873f))) (q (q (w 0x3ee246dcb891125 0xc0c14a48df8606 0xdee1bd8892852b 0x224a3bfc3030efd) (w 0x291c44948e598a2 0x58e181816291cf 0x2ca21c6c3030719 0xa6444948e98bfa)) (q (w 0xe1618183848533 0x224a1e0c3030781 0x17f40ea432b8656 0x29e053889283ab) (w 0x27721dfc303077d 0xc0c15348eb8606 0x106e181841a854f 0x94a121c3030485))))) (q (q (q (q (w 0xc0c13942538606 0x1186181846084e7 0x11aa0bac1751125 0xc0c18f446b8606) (w 0xc7e24388928607 0x224a243c56d1125 0x139444940fd81fa 0x2be057889289cb)) (q (w 0xcea1e3c5fd078d 0x1aac18a82fb040a 0x1ce416b82d3056e 0x235c43742fb8d76) (w 0x17f65f783828adb 0x1f6a449c1e11131 0x10241d248d78bca 0x23e6310854491df))) (q (q (w 0x191a211c42307cd 0x191e34286830b7e 0x23ee1fa850d1d9d 0x22ba47ec88d111e) (w 0x27942b748ff88ee 0x22b428b81169203 0x240e77c883a822f 0x15aa483c5491bd1)) (q (w 0x2fda1a7c557069e 0xf4c77a45578326 0x21fc7b888509217 0x59c41a490d90fa) (w 0x244613b87aa906b 0x40a2489c4710b21 0x25bc2f9491986a2 0x12c4ca492998de)))) (q (q (q (w 0x119c351811f1257 0x34c73c859106e2 0x180c3bc8929019a 0xd1e6e68346925b) (w 0xf5a497c501086d 0x1e5c1fa49358736 0x24fe0868e90926f 0x22ba4a2c1dd020d)) (q (w 0x2e5431949039206 0x1bac35987c90f46 0x3d32375c2d305ae 0x237c41f47c98472) (w 0xafc00a82bc928f 0x253629c87d6802b 0x122c0d180a50dc9 0x2eb44a841a38c86))) (q (q (w 0x190e2dc86c50a5e 0xfb61f684250cb9 0x5a1bcc37914e9 0x7ec28d401787e6) (w 0xce24a8c0091a7a 0x2b5c301495785b6 0x20c3ea888692b3 0x235e46b8a1a8fab)) (q (w 0xcf24aec20903e9 0x11dc2ee495592aa 0x39c491495f85b6 0x25a6485867a92cf) (w 0x233a4b5c5a10ad5 0x20c431496d9bf6 0x32cc22640838faa 0x25e616d84268fab)))))) (q (q (q (q (q (w 0x1e2651087891da1 0x1e22481c90310e5 0x29fc27f478987b2 0x10ec07a80b70c9a) (w 0x25b207ac153029a 0x5362a2853f0c42 0x3ae20a9c5c703b1 0x235c46c8efb084a)) (q (w 0x98407941d99536 0x542078c3af01e2 0x390401142618252 0x10ee15c83e6884b) (w 0x2fca0a4c14903bd 0x77e18c872d09da 0xb6c19e823300f9 0x25f61038c8891af))) (q (q (w 0x2f7a26fc4df1699 0x25fe297871117aa 0xcf2268c31709a1 0x38aa4c1c7391386) (w 0x1d0c36849858182 0xeb40278125072e 0x25fa092c8fb114a 0x2a642fb46d18062)) (q (w 0x10d427486868e87 0x13a600d84f8886b 0x5be125816f07cd 0x149430583591819) (w 0x124e0fe849292ff 0x14624c8c40106ad 0x246c00489210376 0x246e4b0815e8377)))) (q (q (q (w 0x30a4b0c41d0899 0x2b141618e89008e 0x246a061c9150e26 0x1f7434e491b8242) (w 0x18ec42a47dd8ff2 0x5ec4aa87b88c77 0xcd619a896882f7 0x2c1a00dc01b1595)) (q (w 0xcc43fcc89114f2 0x1d410d80c290ab 0x255606a84d907ce 0x2d224b4cbe502bd) (w 0x11d4023811b0026 0xfcc494861112b2 0x26660d28a3c9253 0x153c29283730a85))) (q (q (w 0x99e1338d868a87 0x32da2a7c1fd13d5 0x13cc3fa499b8386 0x27446444e589ca) (w 0x151c429858705ae 0x19ec1f38efb0cd6 0x1fd61fa89bd1f12 0x267634584ef0329)) (q (w 0x268623880430c72 0x103c27e8ccf03b5 0x1404152859f0012 0x11dc25449a58d16) (w 0x269e12988948953 0x6413584d110ed 0x2b1405f88530596 0x136448a86bb1fb6))))) (q (q (q (q (w 0x2224432882d1a5a 0x3aaa4d5cfa909ee 0x27a464549ad8306 0x57a4d7c68b1aa6) (w 0x23624b9c2bf12e6 0x62a4d8c8810ada 0xadc36b40a38146 0x15b443786111362)) (q (w 0xce40e68c449363 0x26d639c86bb0676 0xb0c74c81a50d5d 0x1e124dbc0d515f6) (w 0x5ac3d849bb9e9e 0x28920b5c2d9018a 0x254c1fb47b181ba 0x254c0bc846887ef))) (q (q (w 0x896112868c82f3 0x3aa4dfc0bf0c21 0x1b41ed49c18632 0x271606e84689387) (w 0x20fc3f78c7909b1 0x5cc44047ef90ba 0x239e27b88e6938f 0xa924e6c4f713f9)) (q (w 0x13dc47742a58ba2 0x4f60b3813c8ba3 0xf92477c2f11051 0x275e47885070996) (w 0x276e00780cd0d61 0xb0a4eec1130f75 0x102425f49df84f2 0x27de04281a293cb)))) (q (q (q (w 0x221a4fec5170b59 0x27241f34a0382e6 0x24de49b8de8940b 0x1072504c98309b1) (w 0x1aaa20ec371075e 0x3bec1f3832705ce 0x282e2f2872f1932 0x284617e804d05fd)) (q (w 0x286636b82b70c21 0x17e0fd805f04d1 0x1b3a134c3e50f89 0x11c0798091001a) (w 0x3408f80f08123 0x3cc0af85050a12 0x5b436686b912a6 0x1d7c4e1400d818a))) (q (q (w 0x132c23386ed0d46 0xb7c40a40f18992 0x9cc47d40f3912a 0x12862508c5c8997) (w 0xca619483c11df5 0x195a1e0c1fb1f55 0x1a2c6dd46cd88e2 0x1bb606289728d9f)) (q (w 0x212c29e81d50a35 0x1a2c7e3845917be 0x7562ad84f709d2 0x24e216fc2df0dd9) (w 0x2254429827713e2 0xcf209dc13b0e3a 0x4ee09d872f1a0a 0xb7a22cc75914a9)))))))) (q (q (q (q (q (q (q (w 0x250c4ab42df84ee 0x3bc4233453d940e 0xfbc240873c8ddb 0x141428383a90096) (w 0x1de44a98ae91df2 0x2ddc4164759899e 0x3a6c247802e8ebf 0x2fe43af8d7d0846)) (q (w 0x211c43b82af0c8e 0x8cc1288255032a 0xbb45d884c70d06 0x3e64267882d09ee) (w 0x191c3e944238882 0x8b40f088fd16de 0x1a142d084230fa7 0x146c34584c705da))) (q (q (w 0x1f4a211c4f709d2 0x13dc274851b0d16 0x2a523e9c6850b42 0x211c43b8bf91afa) (w 0x8cc1288255032a 0x41477d42558fa6 0x330c2c8867b1e5e 0x1d1c1ca86b0820b)) (q (w 0x1ebc253800f07f2 0x1de408a86111032 0xf9c43b47d38c06 0xf0c2fc823314f6) (w 0x14340da81870a8e 0x20b45af8b6f111a 0x1e543d483cd0fa6 0x19ec7f9848108fa)))) (q (q (q (w 0x22542c885f307ea 0x3e6427b84e90d16 0x29221e1c5d50882 0x146c12a83c31226) (w 0x108c44784f709d2 0x7fc313818684ab 0x17dc2fc85a10a8e 0x20122fbc5f30f2a)) (q (w 0x2c7c30f874707de 0x3bec1f381bf0cce 0x1ea40da85f70466 0xf3423883770f2a) (w 0x16442f983f50bea 0x754446850d0ed2 0x223c27b84e90d16 0x225c4c788770846))) (q (q (w 0x17de2208f9904aa 0x1a6c0ca80331a09 0x21c42d08bb1015a 0x2d4391868f079a) (w 0x17dc44a80350ed2 0x95444b898f10ee 0x13dc274868b0846 0x2062056c4411f32)) (q (w 0x1eb41f78caf021a 0x9562f287db0aee 0x95430f86670069 0x1da43b0847106ee) (w 0x9562ea889705da 0x16e428c8b8b15bd 0x2b412a81f913d6 0x11047cc84f709d2))))) (q (q (q (q (w 0x8cc0ea813a815b 0x78453d822d10ee 0x214c4508899102a 0x23dc274868b19d6) (w 0x202405f813d105a 0x21942208f9909ee 0xfe4542413b815a 0xbb454188190096)) (q (w 0x7563018779112e 0x754133813b0a31 0x15dc40487af001e 0x21942208f9909d2) (w 0x4ee27b80ad11ee 0x181a12acb5f0c8d 0x211c30f82cb1542 0x123452444238d06))) (q (q (w 0x143421184c70786 0x65412a8b6f111a 0x223c27b84e90a36 0x20b42f987c30276) (w 0x3e6440480bf027a 0xf0e05688650882 0x3984116889310a5 0x1cf2211c68b04a2)) (q (w 0xddc1ca83ef07f2 0x1da43b08a831032 0x1de43d7889705da 0x3c21183c30c06) (w 0x3e642748809017e 0x2b447b88650882 0x2b609d888f09ee 0x6e428d845919d5)))) (q (q (q (w 0x4ee27b84e90a32 0x4aa1cac29510c9 0x8cc4b5412b8276 0x223c0fd86cf0b32) (w 0xf0e3458549120e 0x225c1768d7f0729 0xf0c44a85570b86 0x6dc0ca82850012)) (q (w 0x13dc27481970356 0x1e542f287b71122 0x6443b80ad0be6 0x4ae095888d0276) (w 0x335c30886f111ed 0xb3c16480bf01ce 0x1842095c4f70256 0x19d209dc0c51f22))) (q (q (w 0x31dc110889705da 0x12440eb861f032a 0x4ec40a894b0dc6 0x179409588530fb6) (w 0x21da0d5c4f7015a 0x1243518a7b05f6 0x3c41680cb102a 0x4f440488a11132)) (q (w 0x1c4c43288f71a06 0x11f4722422189b2 0x3bdc49c829f0902 0x21dc53c89570bba) (w 0x136438985e50e5e 0x378217dc89510a6 0x1ee425383958096 0x29ec41684cf0787)))))) (q (q (q (q (q (w 0x224410a87af05f6 0x6ac30187790f02 0x1794110813b102a 0x2b40cb84f709d2) (w 0x32c06884411f32 0x3e44308812b10a6 0x4ac42981970442 0x13dc27484411f32)) (q (w 0x133c08a83c28277 0x75c66741ab905a 0x29ec53c894b0dc6 0x32c06288150356) (w 0x9ac16182bd01a2 0x11047cc81970276 0x17943c08891042a 0x136438986030ef2))) (q (q (w 0x4ee0958853015a 0x252c37182ad1bcd 0x75e53d868b14f2 0x9ac0eb8a050579) (w 0x21dc26c87130d16 0x34406581ab14f6 0x180c3bc812b10a6 0x2b444885e50f02)) (q (w 0x8862208f99042a 0x1d7a156c9c90875 0x223c49b888d16e2 0x187c303850b135e) (w 0x29e44a586e30a8e 0x8841568a09056e 0x6ac09f8a7b10ee 0x13a434580d10196)))) (q (q (q (w 0x8542208f9909ee 0x1de42f287811122 0x2b42f987c30c06 0x88609d812b10a6) (w 0x21dc4c181d70615 0x43408a882d14f6 0x3e6434582210c22 0x4ec09584d90882)) (q (w 0xc2c41c849e83af 0x8cc6ce88770766 0x20b4086822f0462 0x205406287e30c22) (w 0x3e6427b868b03ae 0x2b430186b90882 0x2b609d812b10a6 0x219447b89ef1131))) (q (q (w 0x4ac429813b015a 0x2b627b84e90d16 0x18f418a839f0321 0x214c357804501d6) (w 0x1cbc03a80730182 0x4ae2f288091142 0x8cc11f859d1121 0x219447b812a8277)) (q (w 0x11047cc8043102a 0x4ae056883f09ee 0x395c6bf845b0ccd 0x5a40de81b30012) (w 0x10620d9c12b0046 0x1cc2c886110f5e 0x20b4267811500ea 0x19047ae8890837b))))) (q (q (q (q (w 0x119c341836f07a6 0x164444b84c703af 0x1064351826913ae 0x18443d780c1130a) (w 0x131c0eb82ec8443 0x14343d6889683af 0x72c2518a490bfe 0xd841e783a91122)) (q (w 0x11c423f848307ca 0x1d3c4eb81d70b22 0x327c35186b10f42 0x1d403982210236) (w 0x17943ed87810c9e 0x17cc3ca86030ef2 0x13a40d9888d037a 0x20542208f9909ee))) (q (q (w 0x2b441f80450086 0x75e26388308367 0x2d47f982e91ce6 0x13dc02281b3112a) (w 0x2b40218815107e 0x2d65ac85ae808b 0x2d416c8c4910ed 0x6f43088d1b021a)) (q (w 0x4ac0228853018a 0x2b441f8043102a 0x2bf2022c4411f32 0x30435740ad84ba) (w 0x21ec0908862816b 0x6ce35184668257 0xac20dec6a70659 0x10c3eb822182c2)))) (q (q (q (w 0x884021425d808a 0x97446280448443 0x976353874a808b 0x31da0c4c1891079) (w 0x7c0ee42698922 0x426022810908da 0x23b20eecbc91269 0x11447384091842)) (q (w 0x1145288356855b 0xbee05584148563 0x11ba196c4910e21 0x1145c243a9808a) (w 0xf961f0883e8787 0x3782114c229107d 0x3740c543f9834a 0xd5c0558dc28847))) (q (q (w 0x374059840508d2 0x252c40a40ab808a 0x10ee2de85b2880b 0x207222cca7b0ff9) (w 0x5b641a845902da 0x206222cc6391659 0x116e02286111776 0x142223fc2dd0a89)) (q (w 0x3af45d3844f06e2 0x434215449f89ae 0x1b6c3c086628947 0x44009865a894f) (w 0x4fc48f8124899f 0x182c04c8865021a 0x4962fa87c10a1a 0x17a42c88bd91129))))))) (q (q (q (q (w 0x13142638f9902ce 0x130e44583910986 0x15f410484cf03e1 0x180c4a9810d0986) (w 0x182c04c83e90f4e 0x17d43e086070c3e 0x496092882d0a1a 0x34c1af8475089d)) (q (w 0x1d547cc86a90e82 0xeb41c88397098a 0x43409288fb114a 0xfa430187711116) (w 0x182c04c8607083e 0x4962fa87c10a1a 0x136026804f1149 0xe5c3aa84cf0d51))) (q (q (w 0x78447d88a5075a 0x49413580970622 0x2194086850d009a 0x13e64f8ca2809b) (w 0x3dfa092c1cd0b35 0x11427c4311931a 0x113e0228888875b 0x36a2261c1331439)) (q (w 0x199a274c815008a 0x142608684f7986a 0x9664ac826b04b1 0x184a0ebc1d70b21) (w 0x4641fc4599862a 0x1d8441243f9823a 0x330c49689708b37 0x11c1d789608b3b)))) (q (q (q (w 0x16443b883710026 0x195c30187ed0c22 0x164420e86568b67 0x113430880470026) (w 0x16ca20ec6030ee2 0x1136274844f018e 0x3782203c40711a5 0x1cec23344e98026)) (q (w 0x1dc46388371002e 0x5e30185910cae 0x11322e1c0bb1c09 0x205422685391fd2) (w 0x17de77f86a2889b 0x2c9467580db12a1 0x1134022868b1346 0x17fe22680430372))) (w 0x16ca320cf57089d 0x19042ff86478286 0x641889e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,15827716291191156170777),(10,767611684168065468537604784168),(11,4243210554148874018848),(12,1581239),(13,129208120172658),(16,111230473644551594700505136),(17,136901748514982),(21,37782916774043986778521632),(22,2957639),(23,7969898747490334834823),(24,121510666362994),(25,824258249356419210),(26,138555109056627),(27,1035927976699158551),(28,1035949972367917177),(29,1121499123834839191),(30,15089945594790259646513),(31,128103306305670),(33,14966702233),(34,1827031),(38,34760565381072606151950363),(39,27505460707176517778759686),(40,130853696258094),(41,66498963696978244131782802),(42,131954280636463),(45,96718677800160054364004384),(47,39881606739990145171234597069579829387),(48,9150404801458388541468),(49,16040943662),(50,4464621008333423632416),(53,139102986346610),(61,67103463585864089290883211),(62,139104396075184),(63,1004403334298591377),(64,8670956121169920614514),(65,1135012671697158205),(66,1017931725836279922),(68,100617394970647),(69,1085490118025142441),(70,139102583791803),(71,1004398935513636999),(72,389329552563040833564707313111649061380118),(78,4612104892779514535976),(79,134700644655253),(80,1121528812326477993),(81,1035946122198278258),(83,8338910223695779127410),(84,1139547605325471858),(85,4462664967887481000125215976611985),(86,1085494517749325969),(87,1121525515335147634),(88,282277532887434866873424109578),(90,1823971594523983878),(92,72845861093901949281116299),(93,1612416770911297606),(94,414381199336103968),(97,8782565635006407006921444038983686),(100,1139543212849471664),(103,11437373171306787553299),(108,856721610538433558381347954747),(116,1040454121214517393),(117,824191721117319194),(120,33853354453479428011999238),(121,136349642858551),(122,188591442939127396651307973301886851889700617858416754),(123,1121525514999496818),(124,562999987039330336),(125,75264524664630714949877934),(126,9298280538114655928353),(127,1121502422235488303),(128,1540331134025130066),(129,6368939076971017257972522568499240),(130,3394493676525833134106),(132,70427898954353883036696720),(133,986362543550120025),(136,224852074258438),(139,75264524655616365983866994),(145,9150666050929243381894),(146,1360118426701742121),(147,76473450493253092195754160),(149,981890284365807643),(154,102265051635847),(155,13577366650333239771216),(156,119859250954267),(157,9187518994574851055663),(158,6107389981),(160,105563585749051),(161,12214525975),(162,100061396860954),(163,981886985562406939),(164,76171514199766513923661998),(165,132503030800431),(166,931007081019790585770514645048),(167,824251650810200202),(169,1085496717980836020),(173,132503433502889),(177,13577312604387119996975),(178,1441187618846343197),(180,118210050842771),(181,4612203968122623287321),(182,15704342561),(183,62126769504273),(184,62129386946608),(186,1121514518407086194),(187,837770147750289523),(188,1062219657022890677871261212704),(189,4169378527561963143185),(195,886396504000112936418603008072),(196,9298276037809067155484),(197,1035946121862733938),(198,111234457600773039487164461),(200,222104838832168),(204,102816619552918),(205,8486340029207381065789),(207,102816619257970),(209,8338914727845095194738),(212,6125540256393235927987932551790632),(213,7140264882144849811363715824631814),(215,960732746783178471124440047654),(217,3431504264859693957126),(218,1630361895557537869),(221,71031845229234590057578611),(222,25993897478173524536410118),(223,1612345298024603689),(224,34759827421229969580310534),(229,891425031574052344718489616454),(233,9335174019114646208626),(234,623987670500229224385757790214),(235,9334597485234819104800),(236,309521281802300121991927529504),(237,124258908258418),(238,71032472544650382047158386),(239,53175488817531951890326901203159859232),(248,17531121683048928624328710),(255,68727262249052),(262,8634112156672665083962),(265,10552519497145680920598),(267,6369444173129812637842476311650351),(271,11142342363015744405542),(272,122608499761185),(274,999901933895573618),(275,282266651374322594358569009170),(276,96768433111086),(277,8634112154473641828406),(286,12886179873),(289,37783396339850306654568465),(291,117277610963797497126060049),(294,6368825186185023938097789209231366),(297,66526292607008),(298,1139543210299138205),(300,445904196563525654),(301,91277847448039477437923375),(302,179771359182854),(304,8117553768722064375955),(306,114852565067372189482188851),(307,1139543212648317146),(308,1139547609352282265),(313,2515303550009019421672902249234470),(320,9298276025712023109664),(322,118209782390931),(323,100617462112370),(325,33853944816841031007215656),(326,9150670557824788332719),(327,102816619585650),(328,12765664862997775466555),(329,102816350888050),(330,4612194975767178207264),(331,819754100241612915),(332,623996741539576004203577925746),(336,921139219441970303187357958226),(338,9150666051479267565703),(339,1012672735236750103585097056288),(341,517290344743233387603466977292448157933625),(342,8744743097464490475634),(344,968390482211733654),(354,12550856818),(358,1117019166324744326),(360,968374537145409671),(367,36574249060222102464053273),(373,891425033308082321392344514600),(374,16913219677),(381,981901281160552563),(385,4612194984013112729647),(387,513466439257415698),(392,5132066194895909285793383432183977),(397,11585073224685896048666),(399,75264155662188648540119154),(400,70730646814484620961644594),(404,562985689696935962),(405,1121522765482598514),(406,1139547609352052850),(410,34155548983360943664037937),(411,11806479192865622130736),(412,1441187618913452064),(413,1441187618913386528),(414,1441187618644951072),(418,2973983),(419,132504104632480),(420,1468229558783762438),(422,1117024659184517152),(423,7464223873909382567510261274902572),(438,616567892562534070508934848722),(444,13208332681419567013961),(445,75264155635162102235725938),(447,1040455772025577647),(448,74961592138866218084008086),(449,75264487744112170787782809),(450,2535598340524442603861469882122289),(451,111834272426527470155358258),(452,14352854951277199802385),(453,2535600817008984088925786398326816),(454,6490532023206920968054703158140934),(455,1139542662825025715),(457,9335052420824390131869),(458,337795262028316678),(462,8634076146574324023435),(463,292759817054060569),(465,121509659238538),(466,8634076146023963771018),(468,118211594469526),(469,1630361895557636173),(470,1827034),(473,106114617417873),(474,1855545174051389472),(475,1135043460169924701),(479,50032745381907),(480,8781713157805120544907),(481,972895730301067417),(482,8117382631936224346265),(483,7121258461302025510959),(484,37480722275687667310362664),(485,139102986526891),(488,999899734335611001),(490,8781650078820149354617),(491,990912328974811250),(494,9187455941986816770182),(495,71939646596776408078753966),(496,132502896558225),(497,132506923524311),(498,132502292406318),(499,35737886392352),(501,8080642278820318175346),(502,517967839459205205),(504,4612231017211802509372),(506,424),(507,13024225557238151340058),(508,31132016818600669866057744),(510,297140974715063581229235896372),(511,846853145309220564801958363154),(513,118211795902578),(514,136904768675864),(515,1121520566727778418),(516,120410953375858),(518,118211661160562),(519,120410684416114),(520,1139547609352470697),(521,9187564043225508741272),(522,981901281160478835),(523,9150666053128802877545),(524,3283862732437419278342),(525,2454429078053575525455006456414240),(526,396364600729403414),(529,1035946122064060530),(530,136901748514951),(531,2398342472750273396758),(532,4612095889977903415318),(533,67103463356118930945212438),(534,1085498914386649202),(537,96722588789153246367678496),(538,1139540462661181597),(539,1099002568859426930),(540,1121515066753458342),(541,9335174026811630264434),(542,1499200),(543,7505387883296789250697935456788507),(550,1826968),(551,1826902),(553,109414686451030577359183970),(554,16175194158),(555,72544146395566073649102998),(556,136904701575282),(557,7969961764346053001242),(558,1121523315976364201),(559,563012080190840849),(560,114857140314784724117102651),(562,981868283596857368),(563,213311497658440),(565,4612167936026800963631),(573,11437499272096421175318),(575,13872496542763148828713),(579,100617461874802),(581,1017933926738837618),(585,8670811988390598467730),(587,11585118278275161350194),(588,15385147570105457541179),(590,6107619353),(591,1010265470147132339188943552534),(592,111832242766699426004688923),(593,67103463058880802091917334),(594,1581110),(595,1292601818437910557),(596,1585333595127021600),(599,9335174029558597247157),(600,9003029023752843591794),(601,47832447057946),(605,67103500542408130997485714),(609,986391135013634187),(613,307043890308155370335036063782),(615,63229100089351),(616,1414166021082071069),(618,986391134678147211),(620,432),(621,37783175028475312430604314),(623,626472924366164547869290889416),(626,9150643533480057020530),(628,319780863518834698),(629,13872496542763753201751),(630,52174531574125303540517569615538561070),(631,1121527163595907241),(632,136905640812658),(633,139104664068210),(635,1121515067021893786),(638,134155586912370),(639,134154512908402),(640,129208120270962),(641,1117027411990839411),(642,193520221224992),(643,193520221159456),(644,1121515067021893659),(650,842271545871089778),(652,15436898419),(653,15705333875),(662,134705409843314),(663,139104933027954),(664,139104664330354),(665,106113140916257),(666,6287829244992428595538186706436102),(667,12953485359),(668,1581089),(669,100617461899411),(670,299616248522722925113529073690),(671,1693419987324829752),(672,1139531116678127770),(673,113652235457531251960594505),(674,1693419988130267192),(677,1657386792527913033),(679,9335137998015013806219),(681,134704335839346),(683,1139547611030405301),(684,891425031574052344718489354278),(687,1657386792527921232),(690,1035948325248360595),(693,1657386792527921200),(694,8855301948774091194429),(695,1711436585663037500),(697,1711436585662906428),(698,136905641074802),(700,8080516178031825715357),(707,1657386792259289136),(710,986406529451376754),(711,15906463915),(712,6174736416),(714,8781708649806372921510),(715,8338928240844812271730),(716,411078048215947592297046454630857218318378),(717,9297843610326659235864),(718,36574249204355436173074464),(719,1058470171944280203),(726,9298276030116244635762),(727,30790016974870),(729,48384350355478),(730,60486364449180741304786930597185806368),(731,396360749821411350),(737,886440330512926861823436447814),(738,76171182144862937690095820),(744,8634062633022300176498),(745,1121511768218574962),(750,4464621020978478514208),(751,3394610785512663023642),(752,48384350666807),(753,1139534964968824946),(754,413),(756,1585333595462623264),(758,544997684231733304),(759,139104932995265),(760,9335020892325443477618),(761,420),(762,416),(763,117580801586356887660675078),(766,75264487708083373768818841),(767,127008559784051),(768,76472712537912401219207283),(769,428),(774,124259646742642),(775,1139540462795399282),(776,2147696662),(777,6125540257300004097690147737665578),(778,69823657419017042332819571),(779,7707625170669437038695704552898632),(780,579423041886100378984556101747),(781,75263823593769874975285383),(782,9335174018015335997554),(789,9150449853955188408377),(790,12953485358),(792,931043344219167655751412285492),(793,921139219441970303187357696050),(794,67103500542410331765948531),(795,76473745654661923538010226),(796,136903694655602),(797,76473745587107379774406770),(798,11806208973589042167833),(799,8191345281052122964082),(800,1117019716147109920),(801,9335174030111171895410),(802,1121531011081502901),(803,100061464420384),(804,1017933926738862194),(805,15503966254),(808,69823546729544850863652978),(810,9187464955233519591538),(811,5906235424),(812,1121520564580032626),(813,517972787932479526),(814,63779392733266),(815,1139547610090455154),(816,1139547610090717298),(820,1099009712664731762),(824,7505041265227561212034497792335922),(825,8671014676764995158130),(827,986407080079450226),(828,1099002568590942322),(829,6174670880),(836,414375148330893334),(839,563016481593196636),(840,563013732679901276),(841,139104932954226),(842,563009333223759931),(843,1139547061005746291),(844,9335169525961721282675),(846,139104932921458),(847,4612231004564197179424),(848,9298280541963685781680),(849,213856219643910),(850,13651153631026661179442),(851,216055242899462),(852,218254266155014),(853,213308745809960),(854,34456636623030742931537938),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,8338874179505261527154),(860,3514655),(861,3547451),(862,986406527370879090),(863,8117274542246364061835),(864,9335052420824926757018),(866,9335174027361318928498),(867,126456722931745),(868,9150666030035837517881),(870,14563278880),(871,1058468519791157387),(872,9335174030110031011954),(873,74962256293718160435437736),(874,130853696225326),(875,32989308665882),(876,508942496047562769),(877,3383583),(879,1049459124130234482),(880,139104395944141),(881,136905573982361),(882,986406526230118514),(883,216057524879400),(884,1062978718233084019),(885,4126125166683064173642484422395012804478689324),(886,3431504264862177091594),(887,61479310120983581885907971940762877992),(889,162181455118376),(892,164380478373928),(895,556754126814246795081845493647221792817196),(896,3481903),(897,3547439),(898,3186995),(901,1116998272919207993),(902,481918149437308975),(903,139104932823154),(904,139104932790386),(905,3547447),(907,36270136028414079079350296),(908,7505115550093174195750185911320626),(910,3383611),(911,3416379),(913,563016481593065532),(915,139104932307058),(917,1121520564311597170),(918,11806479192865622130720),(921,1139547610694869106),(924,3547457),(926,3099395317538511470598),(927,3219787),(929,8892402629995918655633),(930,222656742391880),(931,224306009833544),(932,3285329),(934,3318087),(936,3187019),(937,3318091),(939,3318099),(940,8701453336216048560971872448167942),(944,68725584363552),(946,3187027),(948,68725584298016),(950,4611951761045328355370),(951,11806425149670160719904),(952,3514711),(953,940906974040123966614305194044),(954,3383643),(955,517972787932512298),(956,3514715),(957,37480131907821365445066780),(959,4464621016580431929376),(962,26391433527334),(964,37783101309053011197427729),(965,3408064),(967,129357461045743320324898842),(970,3449191),(971,3481959),(973,50033684881430),(978,309519165923766780676683456544),(979,3416427),(980,3481963),(981,481917599077490714),(983,50032946708506),(984,67103537417881881115041939),(986,136905372663988),(988,1585329197415661585),(989,32989308600346),(990,563012083009781840),(991,1585403418477559840),(992,3416435),(993,3449203),(994,1585335794418778144),(996,487304290122605574295806762269036482232358),(999,1085496717511073962),(1002,3247018815225808298006),(1003,1572897),(1004,36573880323514957748928556),(1006,76473745623133974548381810),(1007,8634076146022420242579),(1009,1288079524898250777),(1010,777502516148493539412450148399),(1011,842273197957398643),(1012,517946946456313882),(1013,1558296054712647739),(1015,72544035498902454085812246),(1016,1139542662825025650),(1017,37481165033591828967522336),(1018,41875732781492666828910607954814042144),(1019,569516196250901509626647462003),(1020,74962256118053577792282656),(1024,85772108267608),(1027,14020660535082456154172),(1028,50031738748950),(1030,569519521498012310903213572211),(1031,1040433780786274419),(1035,117659959230487),(1039,13577943169915186716752),(1040,68725382578205),(1044,119859249938454),(1047,34456378341592113233592343),(1048,9335043359741414219832),(1056,139102986543307),(1057,14020088509751536082989),(1058,100616656707630),(1060,1085494518756008105),(1062,579423041849184339849221587059),(1066,9150666024530427109408),(1075,1117010367815032890),(1076,1103481976277581939),(1080,138548934615101),(1084,1135041810433212531),(1089,1139547608613855346),(1100,517946396431958042),(1101,981884784526180375),(1102,264937304471315608136763785234),(1103,71939794188730202393526410),(1104,409860005374984217),(1105,36574286156372784414244886),(1106,58830449360938),(1110,1121528813870030962),(1115,11806780967026004721696),(1119,981904029939548275),(1125,138548934803488),(1126,63779392602162),(1128,3394610782212651966506),(1130,126453501706287),(1131,792358098593123057195991621664),(1132,35738154893344),(1133,102816485163122),(1134,562985690770702365),(1135,481918149437284378),(1136,1288079525166710806),(1137,86447346669396830295359510),(1138,8670956105778502656114),(1139,986407080079573106),(1140,950359589014364275),(1141,19647258443765338347929626),(1142,119311441690777),(1143,119850727112726),(1144,193519952724033),(1145,13872496542763753201752),(1146,1035947773545725979),(1147,14631256091),(1148,13872514559911175979064),(1149,517973337956999210),(1150,1053968764360294442),(1151,1117012560395837527),(1152,1418702609883955260),(1153,104581233963612967367802962),(1154,9298023770806375309376),(1155,108203325485551235583762470),(1156,3099395317540793450536),(1157,4169342507561641214001),(1158,7261682063566002567025611843829807),(1159,544999334170386520),(1160,4243233054552609906714),(1162,3547423),(1163,61147003124512628533347499552801423432),(1164,136354006147224),(1165,3357577669831192477718),(1166,11142297321521979711530),(1168,1058470170803527855),(1169,100617059221639),(1170,100617059246215),(1171,11806425149669892284448),(1172,4243210554148806459414),(1173,12765664862997775073291),(1175,9003069580891253350514),(1176,8523395679932774555783),(1177,124523824041323385426673696),(1179,517972787999858726),(1180,11437526296992653131814),(1181,16175054894),(1182,1080995317913796655),(1183,990912328101421083),(1184,126457864577158),(1186,70427898675125208245993606),(1187,783685163061567514),(1188,1044962122311065775),(1189,136904768675993),(1190,33),(1191,9335137999664885547210),(1193,3514721),(1194,282276625491981290012196331552),(1195,11806461178467179749408),(1196,47834259308566),(1197,120407060603014),(1198,10994750418568285085706),(1199,4464621020428722692128),(1201,707150362641645626),(1202,102814874558598),(1203,118209782341767),(1204,14943150779229098213398),(1206,1135043459901522009),(1207,3449175),(1209,2066283061724913549334),(1210,139103053766856),(1211,1117010367546597430),(1212,4464404832252774842390),(1213,3416445),(1214,32038784983802034270830602),(1215,61484056442545548688442607980019204146),(1216,213310893555784),(1218,224851805790218),(1219,3394597262067920928800),(1220,1540348726211133462),(1221,106114953109664),(1223,16174817455),(1224,986406530055766216),(1225,127005875372207),(1226,12765664862997775466522),(1227,105565598990369),(1228,108208048432992958997258247),(1229,4827792911127580755256046819295366),(1230,1121518917258739887),(1231,9150638968851158327395),(1232,1121518913030340697),(1233,127005875364010),(1234,5030631863957386550215512897683570),(1235,136345280970784),(1236,13208413754460270542886),(1237,1004423125910388880),(1238,106114617385105),(1240,594269254159215452690130927642),(1241,1035930179346415643),(1242,8782565628357388804040473824280608),(1243,6287836686234260446678971253407754),(1244,100617394970774),(1245,2398310942604207112210),(1246,3481969),(1247,10133700634),(1248,6752071316669204791322),(1250,8191327264458147045523),(1251,131954281152545),(1252,15972311079),(1253,8486484158686758821927),(1254,986406529451647123),(1255,16040878255),(1256,1918659564040838266886),(1257,32340684347767820887670790),(1258,1693419988129865753),(1260,9150639008432972570679),(1261,224855966539786),(1262,32989308600349),(1263,11437499269896189689875),(1264,13208332681418425950255),(1265,132503030800430),(1266,8191345281056015335538),(1267,1715904447336824858),(1268,1071985919098314891),(1269,1139543212648317098),(1270,111834973357709642949214290),(1273,16980344949),(1274,11142698173774585741350),(1275,8338914727844826472562),(1276,1139544862318485724),(1277,9335052420824927125704),(1278,76171477274750968814780530),(1279,1445686270402904086),(1280,139102986346675),(1281,138551351017505),(1283,11585073225236054728730),(1285,14315236417676849315872),(1286,106114952929425),(1287,842273747377537158),(1288,1414163272303001611),(1289,11437499272096353927190),(1290,34457559077345613054541842),(1291,138546586230899),(1292,2213875032562933694490),(1293,14020088508102268911676),(1297,999917328870465671),(1299,74962293218737005958660296),(1301,75264635318068610969821394),(1302,8634112159971199967296),(1304,136903694131305),(1306,75264635367608206870896850),(1307,17833685210871661313736710),(1308,12765664863547799822362),(1311,1085494517279613073),(1316,139104932995288),(1320,999917328870744214),(1324,999919527894032538),(1326,213310893596689),(1327,563016481593032760),(1332,8634076146574324023500),(1334,16711876713),(1335,8781695141208057888977),(1339,13356005721448725102666),(1340,136352328237113),(1341,12953297049),(1344,1288061931168702486),(1347,9335124487216131956941),(1351,1085494518957400233),(1352,106114214789265),(1356,132505379938449),(1357,563013732679901244),(1363,100616656593031),(1364,8634076146022420430995),(1367,67103352950441142543343768),(1373,8486502191785355919560),(1374,13356163207),(1377,16175161566),(1378,1288077325875019802),(1380,13208413754460270772294),(1381,15772475614),(1382,136904701575337),(1386,136904835915956),(1388,3506368),(1397,614085362801592058547415859383),(1398,8670969634721743126733),(1402,136905573965977),(1403,8191340772507713495179),(1405,1396163716999209010),(1411,508942495779250208),(1413,96718234826095207838384153),(1418,11437233557518913232918),(1420,16175128798),(1422,9298244509318174605513),(1423,1842040971433844776),(1429,128655411265710),(1430,136904701575348),(1431,563012083009585200),(1433,13356577748428912345130),(1434,8523395679382683443335),(1435,1071957328373555345),(1440,1666466560019808338),(1443,37783101318056363772248104),(1445,9335151511563212128460),(1448,34456525915544702910005271),(1449,16711876725),(1451,562985691509030944),(1452,12550619187),(1454,3357703773920434716701),(1455,139103053611165),(1463,1085494518957662409),(1465,9187550532427432255689),(1477,1139540460647653546),(1478,106114214764689),(1480,1085496717980950733),(1485,1486237360491945994),(1487,8670969634721742938251),(1490,120409074057373),(1491,224306345467980),(1492,68724845707293),(1493,76473450479736795956920521),(1502,1666466566462398514),(1508,121510733349021),(1509,138554573168861),(1510,32038452888361113923944458),(1512,13651113095329265180691),(1514,1139544862318362829),(1515,9187519002281500024982),(1519,136903762043084),(1520,13577668391508340703279),(1521,136903761952921),(1524,136905372664009),(1529,11806479192865622065184),(1532,139104932823221),(1533,606656211150314794087949148298),(1534,139103993290957),(1537,17531343052985563827470346),(1539,1080983769819512859),(1543,1139547611097555148),(1545,136905372663977),(1546,15089945594790528114737),(1550,160950038792278780001248165894),(1551,1288059731944095769),(1552,1067475172176052429),(1558,819738705199775883),(1560,139104932790485),(1565,9335169523761758757043),(1569,13208413748962376736809),(1573,36272091640008665385730100),(1580,10551947485560669921312),(1588,136905574113449),(1592,12618090910408166268998),(1595,139104932790453),(1600,13624279181),(1603,8191327264457341853834),(1605,102816082509963),(1607,130853696299051),(1608,96768768688167),(1611,224854087524358),(1612,11806479223652350337056),(1613,114859759342597481028821024),(1614,1747432393037717551),(1615,222657211752454),(1617,1819489987075645487),(1618,120409073991837),(1624,981904030141407378),(1626,477423346976440326),(1627,8781704123664878059658),(1631,131957099831405),(1633,3506241),(1634,562985691509047338),(1637,12550750355),(1640,9335052420824927109274),(1646,8486502191235264069766),(1650,6125438744705404038538038238920710),(1653,127005875363990),(1656,164378196393990),(1659,31131758528153741401669642),(1661,1139544860774793372),(1665,11437499272096421175334),(1667,1049460773398061206),(1670,11585118260682304167978),(1673,13651113095330943262770),(1675,1071985919098724522),(1676,12886081569),(1677,1179695),(1684,106114214731921),(1686,12483526683),(1687,1080966175620202523),(1689,824256600088977543),(1696,16106790929),(1701,1139543212648366256),(1702,224308023312483),(1705,8670987648018593210506),(1707,138553096110173),(1715,139104597442794),(1720,67103352950441142543122578),(1728,13577348635934797389872),(1731,139104396075228),(1734,139104932954293),(1736,132503232192657),(1737,13355929156955920621615),(1742,35737819283481),(1744,9298240006267967332527),(1745,106114617516192),(1749,14362542169),(1751,15503966383),(1752,8597218688323234226386),(1754,96768768655403),(1755,15772401839),(1762,1121518367436062921),(1766,132504104632497),(1772,119311374590104),(1773,129204428857483),(1776,207175479537516550),(1779,130857521545391),(1780,13208386729564038815782),(1781,16175055023),(1784,8781704123664945242247),(1790,9298276032309361516649),(1791,9335137998015013798062),(1803,102816619585704),(1807,12953444521),(1816,8670969634171383144587),(1832,999919527893614667),(1837,118209782268039),(1838,68725651472416),(1839,1040454121281675399),(1840,100617059377302),(1842,126456051392551),(1846,75264524642109965081100456),(1847,12953296943),(1848,66526628151328),(1854,1630433370859986986),(1855,9150620988537844391975),(1860,1396163716999208998),(1864,990912328102002771),(1866,4612203994514123972650),(1868,1819518574713471015),(1869,118207768879242),(1871,16711065689),(1877,106114617442449),(1882,222659493994568),(1886,224308761436232),(1898,213858971246598),(1901,8892402629995449114800),(1911,71939720181062680058085511),(1912,213858702778378),(1915,544971292731113504),(1917,35738154827808),(1918,1121528812057993369),(1919,1558304301049856011),(1924,13872496542763753201720),(1927,4612194960923368480800),(1929,11437526291494759424041),(1930,1396146124410372123),(1931,2176950012070290743302),(1933,8276139231400080858977336694308914),(1935,8195009592078595304595239553302568),(1937,27179474962),(1939,950361788171845811),(1940,1085497268340654256),(1942,234213022099636242),(1943,4362567736),(1945,97311141625888),(1948,1139547611030438069),(1950,13429788193594314154028),(1953,1139547611030438056),(1954,508942496047685664),(1958,7261399777570449922909246547361830),(1959,292762566370123794),(1963,16643727447),(1964,102816619348082),(1965,842267148361449518),(1968,563016479982411808),(1973,19646963250823611354791942),(1976,108203104088588605979025455),(1988,16107307089),(1990,16912711773),(1991,1135043456008904736),(1998,824242854582960266),(2011,6937420966373134871370592548429897),(2018,8855491099955487432747),(2020,3210026233591258021926),(2021,968389381894357081),(2022,6287707926264115781526423093952522),(2024,12953264273),(2028,9298212957725321977899),(2031,1058466322579603590),(2036,12886147105),(2038,10470228001),(2042,1135043455740772441),(2053,138554573144173),(2059,963856092365529116),(2061,8486502191235264340118),(2064,1135026965348057115),(2065,1288149352677900310),(2070,16174817425),(2071,1837530776347484185),(2079,109412029908191688335450154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569485 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198e0d386af0ded 0x11ec16182d70022 0x214c43282770232 0x1364389851d042a) (w 0x19d643b8611008e 0x19d427bc4f70329 0x50c5668611021a 0x10c23880451112)) (q (w 0x190622686410bfe 0x1de43d78cb51329 0x16cc44446758c06 0x22240a18641008a) (w 0x13b22ffc0450bfe 0x17fa276c47b0666 0x24fc3ea45ff8fae 0x203c36945b78b6e))) (q (q (w 0x65406d8e608c83 0x249422680330012 0x16ca34dc59f089a 0x574369c89508ee) (w 0x113c34d86f1828a 0x17fc28c804509f2 0x222234dc44d0086 0x22c0ca46f7934e)) (q (w 0x284a045c44d0066 0x19140ca473b81aa 0x3bf45f1866717d2 0x13e434d8b91089a) (w 0x19162ff8519008a 0x113401981770329 0x267463b87f48e83 0x224423884750496)))) (q (q (q (w 0x3e2432b88770ff6 0x1a6c32287411112 0x146402284f90b3e 0x1d7e22680430bfe) (w 0x214c56283f90e75 0x1d7c03c8865111a 0x180c35c8889042a 0x167c3a084d90e26)) (q (w 0x17fc28c804509f2 0x65203cc44d0086 0x2fe45f18c310622 0x24846d08d17095a) (w 0x1a6c322807903f2 0x10c022868b09f2 0x1e62ff8519089a 0x16cc06680d30d45))) (q (q (w 0xde41f689810082 0x6d401984770bd2 0x269c0ca88950a1a 0x5dc444888d111e) (w 0x17943c0844d0086 0x17cc3ca85f50f4e 0xc462ff8079008a 0x2ee33580bb0871)) (q (w 0x16cc05f85c3059d 0x17cc3ca80bb08e2 0x110c5a086668177 0xfb439e43f988e2) (w 0x16cc2c880cd0756 0x24286804107f2 0x2ec1ad835f111e 0xc440ca853b111a))))) (q (q (q (q (w 0x10c0bb89251112 0x17d43e087a7089a 0x2ee2ff8079008a 0x24a43d789db174d) (w 0x1de477f4311802e 0x221f6c6030622 0x11dc44a803b09aa 0x36c06f85b309f2)) (q (w 0x11340218199017e 0x2ee05d844f008a 0x19ac1f082af1289 0x304c0ca81c30cce) (w 0x10c2388477112a 0x3b444485ff089a 0x11400180bb000e 0x4042638e9081db))) (q (q (w 0x16402e80ed0b22 0x180c3b880bb1112 0x70a02cc3ad008a 0x164116823104a2) (w 0x1134021868b0006 0x266a02cc5ff0176 0x1a2c77740ed8d16 0x41c00e82308333)) (q (w 0x3b40ca80b70332 0x304c11682571356 0x1a2c2388477112a 0x22242ff844d0086) (w 0x80c1d680450176 0x222200ec07900b2 0x50c44440598de2 0x222400e85b3008a)))) (q (q (q (w 0x2b1200ec0450176 0x222442c81950a12 0x43427b40ed808a 0x41e30186b902be) (w 0x3541158a6d0a49 0x1e544448107088e 0x3b423880450be6 0x11c423b88951826)) (q (w 0x11430186b91112 0x114323888881db 0x1e42ff80ed0176 0x225a00ec01d0176) (w 0x34c2fb40ed9d7a 0xfcc05e8467019a 0x219c47f88e31182 0x666444847508ee))) (q (q (w 0x272402383b50381 0x2b1439d81a50c16 0x214c432850d04ee 0x191c23a8891111e) (w 0x1ae42f2868b111a 0x1c4c2fa87c10c06 0x1e42ff801d09b2 0x7602280bb1112)) (q (w 0x2b120e1c3d30cad 0x22344478853009a 0x10c10a83ad0936 0x17fc30186b9089a) (w 0x11405d888900f2 0x41a00ec01d05e2 0x13634580d509de 0x7203cc5e108e2)))))) (q (q (q (q (q (w 0x1cbc0ef401d8fae 0x2ee2fa871f0bca 0x22c44308c5910e9 0x77e78780ba820f) (w 0x22e12b86cf0115 0x1de40a3892b0621 0x35449442038c06 0x26aa101c8890406)) (q (w 0x74226822d935a 0xabe0bf898a8463 0x6ea1f0ca7b0899 0xc3466584b90266) (w 0xeb41f0823103f2 0x14cc22641bb803a 0x10e64c7801c87f3 0x3e245978ba9106d))) (q (q (w 0xd0c1a081830466 0x23444b801d089a 0xeb41f084390462 0x6ec00e888f008a) (w 0x58475583f88377 0x214a00ec01d0376 0x7402141bb958a 0x884226401d889a)) (q (w 0x6e414382c88443 0x744564231803a 0xfe623b87f28593 0x1ac279892f0fe1) (w 0xc640ec4439803a 0x13cc21b86828887 0x3e2432b4437803a 0x1a2c12b8742888f)))) (q (q (q (w 0xa9412b8e5e889f 0x13942cf840f0012 0x1134021801d0a02 0x29e446c42a5875a) (w 0x12ca256c877047a 0x10c11888531a5a 0x8f422680451112 0x113e307844e8967)) (q (w 0x12b42b6895f1129 0x222443b823d10a6 0x12cc0ca44ad808a 0x113407480428967) (w 0xeb44d584b301d3 0x5545c880688967 0x167c25b84ab134a 0x7428084e5054a))) (q (q (w 0x113405b83ad0086 0xa96273806a80d3 0x8c425bc04500b1 0x139668c844d0086) (w 0x2f246f882610011 0x5f405c8a3f04ae 0x2dc1d6868b09ca 0x2e622680430966)) (q (w 0x136439c88b710c9 0x65c53c8e8884af 0x1a2c12b8233045e 0x214c44b844d0086) (w 0x11444484d90e26 0x2e421c87d7045f 0x1134021823100d2 0x19c0ab40698966))))) (q (q (q (q (w 0x2f2407e844702fa 0x11c424a8be30872 0x1a405786390592 0x113425980b7075a) (w 0x269a034c195003a 0x114444815b1f12 0x164074844d0086 0x1a40748d19008a)) (q (w 0x21242388446815f 0x3a468c80af159a 0x1a6226804300d2 0x13cc27f84ab0d05) (w 0x6541d6801d050e 0x2de0358194815f 0x10c1278ddb0011 0x3d5c2db40b9889a))) (q (q (w 0x3a668c88771f12 0x3f7c05c89ab09ce 0x2a9c0ad80bf01b6 0x113402180af1cc2) (w 0x2be0228889075a 0x10c0198f331bb5 0x21dc0418195089a 0x22220abc0af047a)) (q (w 0x3464118c0450da6 0x65400e8487017e 0xe8402f8dda84af 0x10c019892512b6) (w 0x22c0ca83ad089a 0x1134021815704ae 0xf045e580e880bf 0x36c0048fdf0172)))) (q (q (q (w 0x3984553815b017e 0x10c34580af00be 0x11444483ad089a 0x9446f38d4a80bf) (w 0x65422680430d16 0x744d584e700d6 0x2cc0aa408b875a 0x3a425c8fdf1902)) (q (w 0x114444844d0286 0x2be1d689ab00be 0x6b425a85950d6d 0x50c05780e9000a) (w 0x222422680430d16 0x1ac0ca805f008a 0x22c00e89ab09ce 0x16e4227408b875a))) (q (q (w 0xeb42268043003a 0x2be02f808b095a 0xeb400e8195054a 0x3a62f488948173) (w 0x4a4059817d02a1 0x23c1278ddb0012 0x139c22680430116 0x22e1d680af0172)) (q (w 0x1f5c045805f045d 0x2f8c2de86c480bf 0x742268711092a 0x224431c87b48117) (w 0x742d9845f08e2 0x11444488650ff6 0x21dc1d6808b112e 0x1f3c2b8408b80be))))))) (q (q (q (q (q (q (w 0x12545f181fb0cca 0x64c31c803309e2 0x11341d68043003a 0x1134021807f0067) (w 0x2be4dc8042811f 0x2fc04540b3889a 0xcc0478d190166 0x16ca019c05f00d2)) (q (w 0x50c02f844d1342 0x7402288890066 0x121c05740338fae 0x742268231017e) (w 0x17e3eb84b70fae 0x19ea045cb370329 0x325c52e871101da 0x11c4239847500de))) (q (q (w 0x742d986110712 0x1fec04486030d72 0x114444886500fe 0x1a401985170e56) (w 0x1134021805f003a 0x11242f088528113 0x11344d081010b66 0x180c3b88889003a)) (q (w 0x22602f80450112 0x10c00e872b00fd 0x10dc258407f889a 0x1fc07e801d0a5e) (w 0x145c02f80891a32 0xce00e80690066 0x34cc00480db1eb1 0x10c00e828f09aa)))) (q (q (q (w 0x5200ec3ad089a 0x13402140698de6 0x1fe0228889089a 0x1134021841d00f1) (w 0x11c4022888901aa 0x17c00e885300fe 0x10a00ec7d70066 0x741d6844d045a)) (q (w 0xcc0468f8e8067 0x74022888907c2 0xcc1f0801c80bf 0x11c402688528067) (w 0x23402f8a7b1196 0x222422680430066 0x884022801d0032 0x1ac43c9401d803a))) (q (q (w 0x3272021c5130067 0x2fc67540459932 0x17e00e8b18809b 0x36da026c04d0c21) (w 0x746f54079803a 0x14f2044c83f00ff 0x6c444408f8632 0x74561401b81aa)) (q (w 0x2ce00e8aca815f 0xc540e381ef1839 0x3bdc44c8d0301a2 0x214c53c88090a7a) (w 0x219447b8895111e 0x2e626c871310ee 0x2254429805b112d 0x21d206dc87710ca))))) (q (q (q (q (w 0x3b6439862b14be 0x24c13f8f230e11 0x1eac46f8809053e 0x4a6090804c81fb) (w 0x5460f58399077d 0x1aac30981bd0ea2 0xb9c18a87030622 0x1cc03a82e905c6)) (q (w 0x3d1440484d90f5e 0x4a441f823f160e 0xacc28e8891112a 0xb8c2cc41298242) (w 0xbb414a889682ab 0x4a444541579122 0x14a094c05f10ca 0x185405584150862))) (q (q (w 0x14e00e817d08d2 0x92c0bd806d0dd9 0x18545af80530ff6 0x225c2388481017e) (w 0x25cc40a81411112 0x14f44af808f0bba 0x214c53c827705be 0x21940908891112a)) (q (w 0x222c00e805f0252 0x92c1ec893280db 0x21dc0b9806c811f 0x2ae02f889080db) (w 0x1d12094c01d1b5d 0x1d1a0adc1910992 0x544791417b982a 0xc540c881a90ea6)))) (q (q (q (w 0x8fc03982e305ce 0x20fc3818b071e8a 0x23dc02684d90f5e 0xacc28e889510ca) (w 0x3bfc6f041519116 0x32c50a8779111e 0x180c0b7800f0036 0x11f443288090f5e)) (q (w 0x29e44af85dd0902 0x23dc44a88530ff2 0x17c03680ab02a2 0x21dc0b988771116) (w 0x3b540228b5680db 0xf9a022c075112e 0x33c40f9415194f2 0x64e77b887282df))) (q (q (w 0x20520d4c079107d 0x188c5e841ad924a 0x1a8c3a38611012a 0x1f0435586b31daa) (w 0xf4c03a8073062a 0x1e2c17182e7079e 0x6f6583877f1e8a 0x1a20f9c01d0d19)) (q (w 0x7ee18a83130492 0x328c3b28fb71d69 0xb8c3b884d3193a 0x3cbc6618b570d3e) (w 0x88623b831904a6 0x3bea116c0d512f1 0x225a117c2330282 0x264c41f87e50e46)))))) (q (q (q (q (q (w 0x136477d86bb0466 0x34b40a081048463 0x4162638865105a 0x93e2f2872f01b5) (w 0xd943df848f0785 0x944074888884a3 0x2f2412785e50f02 0x131c036810509ce)) (q (w 0x10bc341410582e6 0x18645b7835684a3 0x1b43708a6904a2 0x95e00e80b30a36) (w 0x95c0418f8d0461 0x652041c1050166 0x2dbc30c423184aa 0x146c370823106a6))) (q (q (w 0x118c1674231803a 0x268c02e8cb684ab 0x1760868255097a 0x7ac18c80450f75) (w 0x1794397888f112e 0xdfc0dc805c808b 0x2254022883f009a 0x2a3c04182310b92)) (q (w 0x2cc03681050a36 0x2af41b5405d803a 0x2254022883f06fe 0x146c547823100ba) (w 0x2cc082808310ca 0x29bc58e404580da 0x8c40228b6f0aba 0x146c0368a8f0106)))) (q (q (q (w 0x1162e481050166 0x74370899114d1 0x1b406d851b16de 0x1142f2872f020a) (w 0x94430c405d8166 0x36c00e86e114d2 0x1142f2872f00ba 0x11608280b300da)) (q (w 0x219402ec1bd1121 0x146c320883f112a 0x7ea041c0450166 0x1fe4797833d04ee) (w 0x17943978a7910a6 0x147444885f30d6a 0x4160fd895681b7 0x11404180db10c9))) (q (q (w 0xbf2022c87702e6 0xc94796408383ce 0x40fc3d540db9df6 0x33444fd810d0722) (w 0x6e600e83e903d6 0x44c18b8a1902c9 0x27920b2c5e50e5e 0x164430884c7021a)) (q (w 0xff42b941fb803a 0x1f6c18c867b0d2a 0x210c35942318bca 0x8c426b849f1896) (w 0xb4c215847508e6 0x1f6c3b8810d05ae 0x180c30884270f02 0x8c600e80d50bca))))) (q (q (q (q (w 0x34b40a0804d128d 0x2194026c0b3111e 0x38c26387be84a3 0x179437289e50f02) (w 0x102459a825112b6 0x38e00e804500da 0x1c41e680ad0ff5 0x139c03589a7032a)) (q (w 0x222403f883f009a 0x1b4022886501c6 0x1341108896809b 0x1b424d807f107e) (w 0x38c4448865008a 0xe74004404d912a 0x1024273863f00d7 0x55458340ad803a))) (q (q (w 0x1c0c0f5823f1e8a 0x20fc26c888f1122 0xacc059851d0252 0x1360268865112a) (w 0x132071c129107d 0x556127804d82e6 0x26c2128c6e51111 0x4341b485dd015a)) (q (w 0x239c372846f08e2 0xb6c2048427017e 0x214a056c853003a 0x21940568889045a) (w 0x13444a804500da 0x5cc0aa80b300be 0x742518610808b 0x1160228876809b)))) (q (q (q (w 0x225a036ced51939 0x55644880ad9e1e 0xe2116c14111bd 0x74166425592ce) (w 0x95c49187f684af 0x98600e846d08d2 0x1445f8a23059d 0x2fc130801d04ae)) (q (w 0x98630186b92046 0x1ae42d988e111fd 0xdc40d9427f8c06 0x180c3b88c7100e6) (w 0x20fc44586570b22 0x66412b89230367 0x2fc30187790d72 0x222413f80cd01a6))) (q (q (w 0x11428c8267008a 0x2194429804504c2 0x16e4117828c8333 0x8be02285191bfe) (w 0x8bc12bc4e71b0d 0x98618b89dc845f 0x8bc1308257104d 0x14644f581e110ca)) (q (w 0x8b2117c199008a 0x219449d888f1a5a 0x23ea116c01d045e 0x22340f5850d13da) (w 0xfa42f987c3111e 0x1fc41f801d14d2 0x8bc432822d09ce 0x66602281990dc2)))))))) (q (q (q (q (q (q (q (w 0xacc03e823302a1 0x2e444541518332 0x27cc30440b98566 0x17cc3e18a6907d2) (w 0x139c416422d803a 0x219413b8165045a 0x6640a880b90dc2 0x5466da883e8173)) (q (w 0x20fa0ccc3e9087d 0x222a116c2331922 0x8be44484770b3a 0x214c12ac01d04a9) (w 0x225402e883f045e 0x226202ec0450172 0x8cc0cb88f71b6a 0x20fc44a8ef71272))) (q (q (w 0x174159827710aa 0x21942f986b50172 0x16cc06381ac80bb 0xe412a888908ee) (w 0x242c48b40c7803a 0xc4c23e8481066a 0x29e477b89570bba 0x20fc063888d10a6)) (q (w 0x15dc3368891037a 0x1edc39780b9112a 0x31e02288650bca 0x23cc09f86230ef5) (w 0x4d41d783d3111a 0x2134074825308ee 0x6f441f82551112 0x1443288951122)))) (q (q (q (w 0x1e0433681230006 0x11406385e50fa2 0x7402e849b0172 0x223c286897e80bb) (w 0x177444480bf08e2 0x9dc16d895f057e 0x2244446854910a6 0x1ad402e8865112a)) (q (w 0x31c2f987c30f2a 0x41202ec0450172 0x9dc77b82db00ca 0x179439788b510b2) (w 0x15ba05cc5f30d6a 0x135c14540c78516 0x32642b9856f05ce 0xd418c872d16ae))) (q (q (w 0x17542bb8895112e 0x21942f287db0e5e 0x9943f5410580ba 0x1c743ba897b092e) (w 0x6b618c872f0e62 0x11f424082ab0a89 0x243c3db87d10fb6 0x21ac2a486210bca)) (q (w 0x6f6439886f10ea 0x15bc12a85db0ded 0x2d5c78787db107e 0x188418c88910bca) (w 0x1140de8897112a 0xaaa117c05d020a 0x134c364890f0902 0x236405c87b70fb6))))) (q (q (q (q (w 0x188418c85e50d3e 0x6f444b8895045e 0x2e6082805d008a 0x19ec2d4824307b5) (w 0x1d2475a8a0b0d1e 0x41638387090e0a 0x11f43ec81b50cf5 0x3b42a28327013a)) (q (w 0xacc16d89571886 0x181c04d810504fa 0x1f0c3d38c990a86 0x175439c87d10f2a) (w 0x19742f285f30f16 0x8340de84d90c42 0x21cc436887510d6 0x3b602e88968137))) (q (q (w 0x4160f385ab0afd 0x31a0deccf71375 0x1f6c26b82e305ce 0x17945ab869f11b2) (w 0x172c1ea40c78632 0x3c5c46f422f803a 0x83c063822f107e 0x8cc17182e70ade)) (q (w 0x17945ab88d90fb6 0xc642ea80390016 0x150c484422f803a 0xb9c421822b10b2) (w 0x135c26982db05c6 0x31c3e887db0f2a 0x17942f9869f11b2 0x188411786210632)))) (q (q (q (w 0x26c2ea80ed112a 0x31e022805d0172 0x11c44b683c31fe9 0xa406f802681db) (w 0x3b429f82e9104a 0x746fe88cf0072 0x2fc1f48fca804f 0x16bc30585dd029a)) (q (w 0x9c430827705b6 0x2b24405819706b2 0x14346fe808f120e 0x22ec46788c31192) (w 0x1f0c3ca85e50fa2 0x152c75e40278be6 0x231c50d82a70b46 0x1f6c3db88b91182))) (q (q (w 0xe2c45e40298bca 0x2424286854281db 0x83c07683f1116a 0x1a7c2b784d709a6) (w 0x73401486211932 0x9c18c8b570e5a 0x1cbc3e887db0f2a 0x26c06385e50be6)) (q (w 0x9e05c805d008a 0xbcc2bf8f3d1149 0x1acc3d987cd0c66 0x17cc3e18313062a) (w 0x73c0e389368053 0x143446c83e70052 0x3c02586ae80bb 0xbd41798611114a)))))) (q (q (q (q (q (w 0x6443e6863304f6 0x1f0c18983150d66 0x8441e4409b8be6 0xccc6c085870173) (w 0x31e2a482e305ce 0x3b60da85a50abd 0x4aa013c02710ed 0x53600e810d0982)) (q (w 0x1b5c04982711139 0x6640a641b58c22 0x44c41584e70d82 0x1f0c431810d0256) (w 0x743c587a70be6 0x53611981508257 0x15bc26382f50ce1 0x7408686210d1e))) (q (q (w 0xb6c0ae842682a3 0x5741f489888333 0x141426384bf13ca 0x1e0408680390216) (w 0x7430187710bca 0x6660cc8858845f 0x214c0d188d70a2d 0xd6c12383da8487)) (q (w 0x1d74355844b062a 0xb9c25f8ed507d2 0x131c1d780d305c6 0x94c2f4842b03ae) (w 0x664121888908ee 0x1e04397810d045e 0x175430187710bca 0x6660138045003a)))) (q (q (q (w 0x1ec4117c0810011 0x16b47fa810b0a2e 0x296426384e10b22 0x91e00e840913ca) (w 0x25b412ac15d0855 0x7408682471112 0x22540898199107a 0x11401388f710ca)) (q (w 0x1024360882c8333 0xf441674247803a 0x11dc12a4257803a 0x225408982471112) (w 0x9c47b810d10ca 0x15c07a4247803a 0x374091800902fa 0x202c20486e50b1a))) (q (q (w 0x11c44b68ff50216 0x232445d87f3011e 0x664123883d003a 0x219408988950bca) (w 0x434013804511ee 0x74073803880af 0x37fa0bec6e501eb 0x20520ccc9f90a5a)) (q (w 0x37e174825701be 0x91e05f80d504a1 0x2bac44f80031281 0x14c451383570772) (w 0x16e40cc89f91756 0x740188deb0b8e 0xc5404981bc8333 0x237c3d580730626))))) (q (q (q (q (w 0x1844446888f03d6 0x12a41bc80f0837b 0x334446888b017a 0x18443c0879501a6) (w 0x142c44485e50be6 0x17540de82670332 0x3c600e8deb107e 0x11b41ab8d07024d)) (q (w 0x8cc41884710192 0x32600e8ef705b6 0x20fc03982391839 0x255c064820b0b96) (w 0x145c2f188531dee 0x17943978031015e 0x326308800f017e 0x1ae406481bb1111))) (q (q (w 0x11401380f10c06 0x249c063888c8193 0x1edc39788910ede 0x3c62bb81a90bca) (w 0x20fc30880bf04ad 0x32402280f1037a 0x3c602b8865112a 0xf9c23e848102f5)) (q (w 0x29e43f987af11b2 0x3c4448888d1116 0x22540648027008a 0x32644b805710ca) (w 0x3c600e84092035 0x328c06d834b09b9 0xebc17182e707b6 0x42c12985e903ae)))) (q (q (q (w 0x1ac43b1877d0072 0x3c444480cd1e46 0x2254038800f00e6 0x17943088781017e) (w 0x37ac41f85d50936 0x7403540db803a 0x3c600e812280d7 0x42c44687f31121)) (q (w 0x225c06d889501e2 0x32402b8027008a 0x21bc23885ec81b7 0x354444824311ce) (w 0x21cc435884f0c56 0x42e05f8027008a 0xf5c158839b0a2d 0x139c2f884090346))) (q (q (w 0x31441d88891046 0x2fc42f816501aa 0x25dc53c81d68247 0x1ae41218889158a) (w 0x1cbc08581230c06 0x36c02b86110bca 0x49e02280270192 0xe6c2c584350561)) (q (w 0x145c4ba89fb0976 0x1b944738a510146 0x28e00e84090346 0x2b1401b83f910b9) (w 0x48c09380a31112 0x1cbc01380c90216 0x180c35c80bf0bca 0x15c02280db0c22))))))) (q (q (q (q (q (q (w 0x145c0ee88ec806f 0x10240d188e714a2 0x31441e8889104a 0x21d4430816501aa) (w 0x36c30880bf006e 0x32402b8027008a 0xe6c4fd4037803a 0x217c50c88d880af)) (q (w 0x23dc4e088648147 0xdc336824f006e 0x1d84238845a8193 0x328c50540db899a) (w 0x32640398f230d46 0x27f2085c5e50e5e 0x20ec00484e10742 0x16344f280e702fa))) (q (q (w 0x43420483eb0dca 0x37c41f4123803a 0xc6446c80390442 0x2254444849b003a) (w 0x11433681130246 0xdc43280c9004e 0xb8c049822681bf 0x1b5c3dd81cd0247)) (q (w 0x22545ab88d90c22 0x219406f83190566 0x1b9206fc037004e 0x18408680811d36) (w 0x68c0b28a190a2e 0x18618c88d910a6 0x225402d897704a9 0x22242f2872f021a)))) (q (q (q (w 0xc6446c870b00c2 0xdc06480df10ca 0x11600e8045004e 0x1b5c3dd81230c21) (w 0x73402280a31432 0x219418c8b5711b2 0x9e013803701be 0x21da01bceff1de1)) (q (w 0xebc2af4027804e 0x5cc01340458b4a 0x13c4332402790ee 0x161c12587fa80b7) (w 0x22442a385e50f6e 0x9c02f8f890cd6 0x11c402f844680c3 0x131c029406180c2))) (q (q (w 0x20605f882d102a 0x28e0138c7715a9 0x219405e84fb002d 0x5e444851d1116) (w 0x22fc59a803f010d 0x19c1318195050a 0x4ec5ef8b5d105a 0x158c1e6888b10ca)) (q (w 0x4a441f849108e2 0x18402f801d004e 0x228440a403f8146 0xfc42988651116) (w 0xfe05180270922 0x3344298ceb0365 0x16cc05f80d501a6 0x28c238803f1112))))) (q (q (q (q (w 0x1a8c2338504807f 0x254c47080c10832 0x1cdc03980750db6 0x249c43288150e5e) (w 0xfc33540a387a6 0x78c0ad403f804e 0x177a064c8eb130e 0x1acc3a383ef0992)) (q (w 0xb9417080c9062a 0x219447b88150146 0x22441e783d3047e 0x4a441f84711116) (w 0x9c01f849100be 0x28e2388646807f 0x2cb200bc03f002d 0x1ecc2da403f98ee))) (q (q (w 0x1cc40a89850c26 0x58c151821110ca 0x224411f89270ede 0x26f48118bdf074e) (w 0x1e1c39c8703122a 0x124423888f10f1a 0x147401f8129107e 0xfb433a403f8566)) (q (w 0x195c222888b11ee 0x1ae481180cd01a6 0x147401f88890c06 0x19ec0408610807f) (w 0x23dc42981651142 0x5c01f888b10ca 0x1b34013805f00c2 0x80c4454061802e)))) (q (q (q (w 0x9c00b803f00c2 0x10ca00bc05f0a3a 0x225c1768319035a 0xfe445889110ca) (w 0x125a030c2490679 0x1aec432889704ee 0xfc429888b09b2 0x1c3a00bc05f002e)) (q (w 0x131c05b403f8062 0x219401f8889017a 0x2062978c691116 0x219205bcf0f107d) (w 0xb5c03040c982ae 0x5c04080c880c3 0x6d200bc02700be 0x1e9c02e81bf0052))) (q (q (w 0x17cc3c5850d0f2a 0x9c327888d111e 0x99c43281210103 0x32628c85d50cda) (w 0x225c18c84cd09b5 0x32606488650242 0x1c444fc85170c75 0x222443280bd098e)) (q (w 0x37e44b852f0da2 0x1de405f847101b1 0x1e0c3c788e10f8a 0x36dc24c883f0dba) (w 0x7426683190242 0x286050819481b3 0x1c841f480bf02f1 0x7ac18088d11236)))))) (q (q (q (q (q (w 0x48444780a1107e 0x36408b84cd0632 0xfda050c01d1112 0xf342148507017e) (w 0xc6407c84cd0142 0x324432812101be 0x2864458027002e 0x17e42dd856702e9)) (q (w 0x62a064c5c71e52 0xc5479640d981ca 0x1dbc31e80c1073e 0x1e42fe883f102a) (w 0x22442f288090e5e 0xf9a060c01d10ca 0x1e5404d8249037e 0x17cc06d80eb0a1a))) (q (q (w 0x193c4468891111e 0x37e01388650242 0x37a04dc50d0135 0x28401380170182) (w 0x22341ad8c708183 0x3343588747174e 0x1ebc264804b001e 0x48405e82911012)) (q (w 0x180c3b8877910ca 0x30600b80c11112 0xc643de8a311535 0x306060888a81bf) (w 0x39621d8bdf0e21 0xc645f984990e61 0x224411f80e5112e 0x45e0188079107e)))) (q (q (q (w 0x1c4424e8be31029 0x2f426388970876 0x219408b888901f2 0x2f606080a1004e) (w 0x238424b829d105d 0x1ce448a86bb0e5a 0xac3f08249048a 0xbb418c8cbf1436)) (q (w 0x1c3c4478891112e 0xae43282b30062 0x225c08bc63b0e21 0x2194015888901f2) (w 0x9c00b80bd0a2e 0xae44580c10142 0x48400787af03a9 0x99c432888b1012))) (q (q (w 0x2742050c5190aee 0x32c18983150092 0x214c0308a071132 0x2024090800f1122) (w 0x136435d85e50e5e 0x5c432888b0142 0x36c44b40a18056 0x2f2060c32d017b)) (q (w 0x48e090803101ca 0x48c44481431011 0x9c050888b10ca 0x36c04040a18056) (w 0x1ae409081bb1112 0x222c43285d50c06 0x18404d8a068247 0x22344488853111e))))) (q (q (q (q (w 0x4840dd888901b6 0x1ae42f2872f0c9e 0x222c26c86bb0c06 0x5c013812310ca) (w 0x2f204dc0a10056 0x219409080310e1e 0x1ae408b8106817b 0x2f444480f90c06)) (q (w 0x26c445851710ca 0xac00b80270142 0xae22e8f42802f 0x18a4485409b8a36) (w 0x15bc09b802109a6 0x25ec4de8547100e 0x20fc39887351292 0xc6478785a30866))) (q (q (w 0x146c447809b112e 0x9c02f88910166 0x1874388409b90ca 0xd4c24686508143) (w 0x1cac0ca40bd86a2 0x1ea07cc50108ba 0x261a03dc01d025a 0x1c3c26384e70282)) (q (w 0x4a4238883f047e 0x110c44b41078e22 0x223c02f8891020e 0x193c432809b01f2) (w 0x2aea04dc017004e 0x3e600e84010912 0x2d02083c48d17d1 0x25d45ea850d0372)))) (q (q (q (w 0x37fc2468bdf111e 0x45e41f88651492 0x33143dd827100d9 0x225c18c8b570432) (w 0x20fc03a811700db 0x2194446851900fe 0x1e2c3d385f30f86 0x5742d94123804e)) (q (w 0x29246ff84710102 0x219428c80270cda 0x20fc03a806d0baa 0x5c091888900fe) (w 0x155c0ca406d90ca 0x48e01381770103 0x117c07581191bc1 0x133c09188970632))) (q (q (w 0x24020859f111e 0x223428c821512ce 0x1062b2889110ca 0xe340c880b50c21) (w 0x1cc1728313062a 0x2c1c7a2881500ea 0x9c020883f0706 0x21942f2872f002e)) (q (w 0xa82020c06d1122 0x16cc3e383e908e6 0x34b40ae8ed50d82 0x17cc3e18865021a) (w 0x3d0a05ac01d0cda 0x26c036817700f2 0x133c37f4123804e 0x4640ae8de1093e))))))))) (q (q (q (q (q (q (q (q (w 0xa540758245023a 0x225c18c8b5708be 0x17943c082150246 0x180c3b88865111a) (w 0x1b444884d90d76 0x3ae04d80411112 0x1534466827b13a1 0x187c2a58be10382)) (q (w 0x139c34286830b42 0xed418983150282 0x3d140aa807500e6 0x2224075883f047e) (w 0x1edc03688910082 0x5c44688650bca 0x1e428b40418136 0x173c045406d8cc2))) (q (q (w 0x13d46e28bc88117 0x1b419584bf14b2 0xbfa075c01d0812 0x9ac30f810d1202) (w 0x740ed84fd097e 0x39c1ee866a8247 0x102437286df14b2 0x187451a4127803a)) (q (w 0x4b600e84090a5e 0x223a093c0d9024d 0xcec0f582330192 0x1b6c38f872f0602) (w 0x21a064c8650dba 0x4d400f80671b22 0x2fc66e846f0562 0x1fec54c80c902be)))) (q (q (q (w 0xc64093810d00e2 0x1fc096883f112e 0x10242e9832b10ca 0x1874515401f803a) (w 0x19e00e84090a5e 0x219408680eb016d 0x1a22043c067112e 0x8bc7c480bf1f1a)) (q (w 0x10244b3808b19ba 0x15ca045c01d01b2 0x187c13584c713ce 0x32fc33c81db0246) (w 0x19c44b84090a2e 0x57c05f901a816f 0x22c41f878f0d72 0x225c18c8087016e))) (q (q (w 0x174c00f889100ce 0x7443280270812 0x65424a87dc803f 0x145c39586610c6e) (w 0x21e01386431492 0x2d5c11a82191369 0x20fc04388970632 0x136443282b300fe)) (q (w 0x26c00b8041003e 0x376403d814e810f 0x1c445a5819506a2 0x9ac268882d09ce) (w 0x1e4346840f0cd2 0x742ab852f00da 0x3d14393814080db 0x2194013806d107e))))) (q (q (q (q (w 0x173c647406d9122 0x8cc122883f136a 0x110c5ab8f0f111e 0x224403688970632) (w 0x7c26c86bb010e 0x193c04d804110ca 0x7e01382b3002e 0x1f0c03f81171119)) (q (w 0x2922020c5190be6 0x1e9c02088890146 0x5c00f805f0f16 0x2ec4614041804e) (w 0x1ee66288ba80db 0x181c40a861f0dc5 0x225c286827702d6 0x2e44447888d10a6))) (q (q (w 0x41c07c886506ae 0x1fe28c85f30f86 0x33140cb8e650299 0x225c13b873b16ae) (w 0x1fc444886510a6 0x17c2f986b50082 0x10600f8017004e 0x2dcc03fcc3106ad)) (q (w 0xdb2043c5cd150e 0x15c5ef408b803a 0x187c1f4808b091a 0x142c28d86070c16) (w 0x2f7c0434057803a 0x3072043c5cd150e 0x3d1408e8075062a 0x179439780611222)))) (q (q (q (w 0x2244447864b0117 0x214c13b8057010e 0x7c43285f30f86 0x7401380170082) (w 0x224404581a680af 0x1a9c35886f51e36 0x4640e4801105a6 0x219413b873b084e)) (q (w 0x214c06a8ac5008e 0x17cc35c86b50f86 0x147402b88890c06 0x10400f80270c9e) (w 0x10440ca40578cda 0x21e5fe8bdf18ee 0xfa45a58c210cfd 0x1434303860b0c3e))) (q (q (w 0x20b42738087111e 0x21940b28277111a 0x17cc3e1804110a6 0x9c02b801f002e) (w 0x16c42b54087803a 0x14844e88ba709da 0x22344488e650a1a 0x4416986b1016a)) (q (w 0x109c02381190392 0x214c06a8ac50e76 0x21c444864710ca 0x1edc35c86b50d76) (w 0x179430185f309b2 0x5c013864f00ae 0x214a02bc041003e 0x242c06f4087803e)))))) (q (q (q (q (q (w 0x134c40a82d30922 0x77c14a8b570e5a 0x219444b889102d6 0x10404385e50e5e) (w 0x3782043c02700ae 0x46418c86d90022 0x225c448873b02aa 0x214c562804710ca)) (q (w 0x180c2f986b90d6a 0x10400f80871112 0x110c447405780ae 0x17c43288971122) (w 0x193c0d180a10a02 0x9c02b801f002e 0xa5401e849e810f 0x225c448842716ae))) (q (q (w 0x1e043b8871110ca 0x1342f2860308e2 0x222402f885301aa 0x15c00f8017010e) (w 0x724331403d804e 0x22e3e2888a810f 0x238410983b30ffd 0x12442cd889a8137)) (q (w 0x35441440a388e2 0xc1c6c940b59112 0x1a146d785a1107e 0x23dc44780db112e) (w 0x6c018851d1116 0x20a42fa87a70196 0x214c05a8865003a 0x2d4c304401b8032)))) (q (q (q (w 0x64051846907d2 0x7405f85f30f86 0x5fc0298108816b 0x12444a5882d16be) (w 0x2d44458815027a 0x354062888917ae 0x6c13b88ef017e 0x52029c865003a)) (q (w 0x63c16a8f1f1222 0x225409e80db065e 0x1a9c35787250dea 0x1fa410380491de2) (w 0x147419881211132 0x9dc2f987c30d6a 0x222444580d10196 0x14c00d882901aa))) (q (q (w 0x2bb200ac4a510ca 0x7a4019401b803a 0x11ac3b686070a1e 0x1f0c13b8897006a) (w 0x3c8c78f40338be6 0x1f0c44c891103c6 0x9dc2f986b51e26 0x1a0c1e2850280a7)) (q (w 0x34b42a0817f09ce 0x20fc0198053021a 0x31444488150252 0x147406a80cb01a2) (w 0x14e4328895002a 0x139c69483c50329 0x1bd40d380331a36 0x3cc00886a702fe))))) (q (q (q (q (w 0x43408c8d2d05ba 0x18442d782c3008e 0x9dc2f986b500a6 0x5428e889510ca) (w 0x131c3428f8c8067 0x20544ad8591055a 0x239c237847106d2 0x31444484090dca)) (q (w 0x5401980bf01aa 0x11dc0264053803a 0x11c42708650816b 0x10240fd89e514b2) (w 0x43469680b51112 0x14c44a801d0c22 0x11a2019c0150066 0x14e24886e3177a))) (q (q (w 0x11ec08c80870585 0x14c40a408784ee 0x2fc06a80c51112 0x14e00e886504ee) (w 0xcfc54880ff0329 0x440438d1b0302 0x184416180471a5a 0x1f0c432827700a6)) (q (w 0xcc28e85f30d6a 0x205424888e680a7 0x2fc06a80c51112 0x57c1a28b32816f) (w 0x223c086814903d6 0xdec285850114b2 0x10240d180a1017a 0x21946d7883f0032)))) (q (q (q (w 0x11c422c40bb803a 0x2dc05d8889009a 0x129400a803300a6 0xce2ba8af4802b) (w 0x7ac45286b11a99 0x564a6801480a7 0x1a1205bca0d1029 0x399478a40bb89ce)) (q (w 0x129413b8911017b 0x5444785f30d6a 0xc0c45d40c98032 0x8dc51b82c281bf) (w 0x37c12d81a10476 0x11e417740eb823a 0x494686871b01f3 0x2324791842b016a))) (q (q (w 0x6419880eb0fde 0x17cc35a888f03d6 0x35426c86bb0e06 0x1d45628119021a) (w 0x7441f86030d72 0x2ec73e84c081d7 0x28da083c01d09ce 0x34bc08bc23b046e)) (q (w 0x20cc12d81a10586 0x47403a80eb020e 0x3545628a81021a 0x222444781eb094a) (w 0x1ae441f80c90346 0x1c0c2f986b50c06 0x145c2fa87a709b2 0x22d2075c0150032))))))) (q (q (q (q (q (q (w 0x8cc19f40df81be 0x1c0c06f812384b6 0x64429816109b2 0xffc1a4839681bf) (w 0x1d9c3aa874b00a6 0x435486a70246 0x1eac03a807304ea 0x58442980d502b2)) (q (w 0x13643b8870301d6 0x126c0d188890c06 0x223c00a85170032 0x215a029c83f0192) (w 0x223c00c814701fa 0x3ae029883f0192 0x3f660383032041 0x4960f581170f09))) (q (q (w 0x49e46480db1155 0x34415d8073024a 0x2b1430887ab1112 0x3f630186b901fa) (w 0x68478a8075022d 0x23d408e8c0704b6 0x136438185f30d6a 0x18c40e78a36824b)) (q (w 0x82c197813f1206 0x1e1439487cb07d2 0x1cc791865f03b6 0x9ac13682bb056e) (w 0x1eac46f80cb01a2 0x3f433681250c22 0x179430187d10ef2 0x5428b833101d6)))) (q (q (q (w 0x20fc064888f03d6 0x169c197405380a6 0x22d428881671b26 0x3c8c09187910e52) (w 0x9d438187a70cda 0x13642fa80df04da 0x214c0ac87ab11be 0x20fc064805302c2)) (q (w 0x223c00a80190662 0xaa42a689d080a7 0x182c303897f012a 0x17cc3e1879505fe) (w 0x32605f84d90d76 0x124406fc1091295 0x5fc0a888b9135a 0x22ec4d9881b0b46))) (q (q (w 0x1f0c2f287db002a 0xfea075c8890be6 0x3f63058607083e 0x325c3b580eb0a1a) (w 0x2fc06a80d1018a 0x46409085f30f86 0x79c47d40eb84ee 0x14343038e990b4e)) (q (w 0xb0c00886af010e 0x1ad410a80eb08f6 0x46408e85f30f86 0x2664000408784ee) (w 0x187c20f83fb0ece 0x4143058607136e 0x22d446487190a1a 0x1e5435a8277010e))))) (q (q (q (q (w 0x17d43d385f30f86 0x46408e8121002a 0x5fc31c898a810f 0x544d9881b1172) (w 0x4261e7861681d7 0xe4426084c70cf6 0x1e9c2f287db0b02 0x48e00e85a30bea)) (q (w 0xbdc0f389b71535 0x17cc35a812305f2 0x11d405a8119023a 0x7408680d50856) (w 0x3ac448888f112e 0x2d4215847108f2 0x21c0d1888901aa 0x14c44785170032))) (q (q (w 0x740868015094a 0xbdc5cd8580810f 0x1d6c75e87730cf6 0x17d43d385e50fb6) (w 0x1bc04d40eb8b46 0x152c0758c9701a2 0x23d460390210b46 0x223c090811d010e)) (q (w 0x1ae42f287b700a6 0x1be00a84a50c06 0x7445c84571295 0x18842aa847e810f) (w 0x5fc3558da3010e 0x22ec0cd881b063a 0x3f428688b51112 0x7bc35180010ece)))) (q (q (q (w 0x1fa413b8899040e 0x1f4400c849b0346 0x22242f987c30bca 0x229c06d88ba8137) (w 0x28c621828081d7 0xaa406486ab08e2 0x81c0f786071de2 0x1fa413b88990a1a)) (q (w 0x3442f987c30f2a 0x1da064c611018a 0x1ac43618ebd0f72 0x1242c040778d52) (w 0x168c2a580770096 0x1e9c2f287b70f02 0x26b406f41238bea 0x28e05f80190146))) (q (q (w 0x11f450a80371301 0x28c46787f30902 0x1ebc09e883d02fe 0x32409188b1104a) (w 0x1de410a888f0032 0x32c30186b9158a 0x49c30880c501a2 0x344062809b01d6)) (q (w 0x184444480bf0196 0x223c28b806f158a 0x129430186b900a6 0xef42e04037802a) (w 0x1be27380bb0982 0x7408680151366 0x175c4db81868137 0x15f433d81e70762)))))) (q (q (q (q (q (w 0xdbc1c884c70b06 0x107c66884c5097e 0x1434305860707d2 0x1f0c3ca86b504ee) (w 0x742fa87a70be6 0xeac28f80448147 0x1df43dc83ff09ba 0x1e0464b8de10ed6)) (q (w 0x180c3b885e50f6e 0x47408985f50f4e 0x14aa022c1210232 0x6941af82c304b2) (w 0x2ee2f987950d6a 0x10ac05d84730089 0x28c0d1888901aa 0x46408e866d0032))) (q (q (w 0x34ba022c01d021a 0x145c04d804500de 0x740868015042a 0x1ee4263881e808b) (w 0x4e41d987ff07b2 0x1e040908045180e 0x21a022c5e50f6e 0x71c2b5406f9c3e)) (q (w 0x1aac16e85551a06 0x1bc53d88330636 0x14342bd88b51036 0x1a8c000876701fa) (w 0x9dc44c820703de 0x6424d81a30fd2 0x1f0c35a85e50f6e 0x222426c86bb0be6)))) (q (q (q (w 0x4f453d883280df 0x3f2043c8a71036 0x1d9c319832f0eb2 0x415487250f8e) (w 0x81c0f786071de2 0x1fa413b88990a1a 0x1ae456285f30f86 0x184406880cb0c06)) (q (w 0x6ac15788148003 0x17943c082151116 0x1fc444886030ef2 0x31403780870002) (w 0x184405f80cb01a2 0xdc3368045158a 0xcc425286030d72 0x14c44780150a2e))) (q (q (w 0x11603c80378a72 0x32c024820702dd 0x14e00787e91132 0x2f2037ce650585) (w 0x20fc2f986b504ee 0x1e600c8015008a 0x3c4c0ca80ff1129 0x34a4151833f0d56)) (q (w 0x78c7788d030306 0x399440a87fb00e6 0x1e403887e91132 0x20fc00c806f018a) (w 0x5402285f30d6a 0x45c48e407984ee 0x2234448808785f2 0x474123807500de))))) (q (q (q (q (w 0x1c0c2f986b5021a 0x23b440a409b89b2 0x11c42c884c70036 0x31444488e70812) (w 0x26c3088ac5017e 0x21a04dc6030d72 0x272c0ae82c300ea 0x48408e88f5180e)) (q (w 0x1c0c2f986b50032 0x2052043c01509b2 0x2252051c88b0182 0x399405185270a92) (w 0x17cc3ca888d1122 0x31403988890086 0x184456280cb01a2 0x6403c809b010e))) (q (q (w 0x1ae441f80370aee 0xde00a80450c06 0x1292021c4810385 0x37ac01bc539006e) (w 0x41c45d4045803a 0x272c0d089b308d6 0x9dc08681211e2a 0x1ad40f580191222)) (q (w 0x542fa87a70be6 0x2d438a80f880f3 0x3b540e68889009a 0x96c0d1826d0582) (w 0x223447b806f1cca 0x17cc35a80190662 0x57403a84d90e06 0xcba043c01500f2)))) (q (q (q (w 0x82c445813d01b6 0x3bc43c281a30e4a 0x9b415d888900e6 0x1eac46f8611158a) (w 0x180c35c8079010e 0x5428b80190662 0x114252883f03d6 0x7401b8ac3111e)) (q (w 0xd8200ac8650a72 0x35406880cb04ba 0x9e413789d2806f 0x17cc35a82c300ea) (w 0x68403a8534808b 0x2454389815f008e 0x21e13989e080f3 0x3a205dc2410f11))) (q (q (w 0x102c4e240bd85da 0x7449840c1803a 0x225450b8d128193 0x21c6c940df911a) (w 0x197c7938660810f 0x3e60d1888881d3 0x182c1f48e511149 0x3f600e85f30f86)) (q (w 0x1302083c01d08d9 0x742624113803a 0x48600e8468822f 0x165a092c01d1445) (w 0x745cf4127803a 0x4b600e8af68253 0x321a09ac01d13f5 0x746b84137803a)))))))) (q (q (q (q (w 0x4ee00e8cdc8273 0xe9209ec01d1b61 0x747184141803a 0x51e00e83808287) (w 0x203201cc01d0071 0x743604149803a 0x53e00e839c829b 0x21320a8c01d155d)) (q (w 0x743ef4155803a 0x56600e8aa882af 0x186a0adc01d0855 0x7431a4163803a) (w 0x59e00e829882cb 0xe4a0b5c01d07a1 0x74528416f803a 0x5d600e822482e7))) (q (q (w 0x20fa00ec01d13c9 0x6dc41f417783f2 0x5ee10a820082f3 0x20fa0bec1f7107d) (w 0x273c41f417f8446 0x63e645883e8317 0x20fa0cccd53107d 0x854736419b85a2)) (q (w 0x6ae507883e834f 0x2caa0d6cda3107d 0x8540ac41b3842a 0x6d626a883e82b3) (w 0x20fa07dc21501f5 0x8541ef41b79b42 0x5ae0b5883e8373 0x9a03fc56100fd)))) (q (q (q (w 0x19c0184027802a 0x35c67240e581ca 0x6f60d082c3019e 0x1244be41c185e6) (w 0x1bba0e1c86b123a 0x70c13b8315037a 0x3d140308b070546 0x1c0c2f2872f047e)) (q (w 0x17cc3e184d90e26 0x70e0e9870e837b 0x15aa0e4c01510ed 0x10142a381710172) (w 0x8fc2f287b70cda 0x6f444440b98546 0x3d140308b070172 0x1cbc336864f1616))) (q (w 0x2e644881c90bca 0x3940e185bd0d25 0x9c0d485770172 0x5c600a87d68173) (w 0xb98172 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2515303549404408762266015985041434),(6,15827716291191156170777),(10,1581242),(11,981890284365815840),(12,1581239),(13,1058466873409683661),(14,990912328974418034),(15,864793395317973024),(16,111230473644551594700505136),(17,136901748514982),(19,2031802),(20,492749472769627473792103522737424108576808),(21,76473745650166571590238391),(22,2957639),(23,7969898747490334834823),(24,121510666362994),(25,136903493099634),(26,138555109056627),(27,324298209524637706),(28,126456119214201),(29,1121499123834839191),(30,1040437079521632288),(31,1139547609553887346),(32,8892195436918758449184),(33,66528037380128),(34,284758549830665695489943715862),(38,986336702744494102),(39,27505460707176517778759686),(40,130853696258094),(41,34760528289406832869589015),(42,131954280636463),(43,864793390754570272),(44,136353804632096),(45,136904768397426),(46,492749472769627473792103545255422111186976),(47,1974503),(48,11806425149669825126432),(49,16040943662),(50,4464621008333423632416),(51,9335174024062784168050),(52,6287799533827022899667315317899304),(53,8634067138824708964486),(54,5111746610819134821233990375424032),(55,93700237342093039540494358),(59,7139717699650020276741221847744518),(60,1072090532207288853196399968278),(61,76170812597398444479758378),(62,139104396075184),(63,9335174025712856924364),(64,1139547611030405288),(65,11585037196439035723821),(66,1017931725836279922),(67,4036922185888840249218562394648995687376961574),(68,1974318),(69,1585386923991171104),(70,139102583791803),(71,15200662114418351669265),(72,389329552563040833564707313111649061380118),(77,39881606809322947804690952440456273952),(78,4612104892779514535976),(79,134700644655253),(80,1139547609620996210),(81,75263676019763397685100568),(83,8338910223695779127410),(84,1139547605325471858),(85,1892464),(86,9297667955645594591264),(87,1974507),(88,282277532887434866873424109578),(89,1925351),(90,986354844686352406),(91,106114952863768),(92,9335133494415654862903),(93,37783101309053011130318865),(94,12987642871351693991968),(96,986407080079597715),(97,8782565635006407006921444038983686),(99,7464233779847732975262144062267449),(100,1040450275608043655),(103,11437373171306787553299),(108,1035946124077326450),(109,968342645468561434),(111,111834936590385507417808946),(113,1892398),(114,9335174026812301434994),(116,76473745587089785239273586),(117,76170813119898467512352794),(118,111234531356220838533414989),(120,1117024664419754118),(121,136349642858551),(122,1035946124077359225),(123,1121525514999496818),(124,8338914711901907599446),(125,75264524664630714949877807),(126,66194370739048437453832234),(127,1121502422235488303),(128,1540331134025130066),(129,6368939076971017257972522568499240),(130,13356005718149585920045),(131,118761685827734),(132,63140865398124028405534711678618968136),(133,37783396267782815871025158),(136,224852074258438),(137,120960977551514),(139,120410617757850),(144,118761685926038),(145,309519165923816309825344782342),(146,118211594215559),(147,1017933926604423282),(148,1058466873409495179),(149,626455695180450689506892840987),(150,986403780672577675),(154,1139531116342493384),(155,972895730300936330),(156,7969961829223346929810),(157,1035946125889290374),(158,1049465171511795922),(160,1053962723422060682),(161,1058466323049701515),(162,100061396860954),(163,9150553451042148909206),(164,69521278376613707965841523),(165,132503030800431),(166,1139531116342124698),(167,1053963273782313099),(168,7969961829223347151000),(169,1085496717980836020),(170,70730241085215083955568755),(171,1053962721878532243),(172,1053962721878499375),(173,8080367507011749019670),(177,9187446939189165613191),(178,8117553798412569755763),(179,76171477238713925323776114),(180,118210050842771),(181,100616522113070),(182,15704342561),(183,1139531115805499549),(184,1523745),(185,118211594494102),(186,102816619323506),(187,129205167022126),(188,100616522227758),(189,128654337196079),(190,102815813951534),(191,131403519189038),(195,886396504000112936418603008072),(196,9298276037809067155484),(197,16040878126),(198,111234457600773039487164461),(199,102814673100846),(200,222104838832168),(201,74960263297668294092652576),(204,8670987648018592907310),(205,968374537145081902),(207,102816619257970),(209,8338914727845095194738),(211,75264524642109965081051183),(212,1925166),(213,842273745968087086),(214,106114214789166),(215,960732746783178471124440047654),(217,128655411265583),(218,986391134677852206),(219,9298240006267967332398),(220,71939646596776408078753839),(221,1288129554824822810),(223,1612345298024603689),(224,3457026583987062247014728125781443919525273640),(228,1523776),(229,891425031574052344718489616454),(236,309521281802300121991927529504),(248,17531121683048928624328710),(249,238),(255,68727262249052),(262,8634112156672665083962),(267,6369444173129812637842476311650351),(271,11142342363015744405542),(276,96768433111086),(277,8634112154473641828406),(278,93461777072167),(280,36390151982952596241890075268367179808),(286,12886179873),(291,986372988440338455),(294,6368825186185023938097789209231366),(301,91277847448039477437923375),(308,1139547609352282265),(327,102816619585650),(329,102816350888050),(330,4612194975767178207264),(331,819754100241612915),(344,968390482211733654),(354,12550856818),(373,891425033308082321392344514600),(374,16913219677),(381,981901281160552563),(399,75264155662188648540119154),(400,70730646814484620961644594),(404,562985689696935962),(411,11806479192865622130736),(412,1441187618913452064),(413,1441187618913386528),(414,1441187618644951072),(419,132504104632480),(422,1117024659184517152),(423,7464223873909382567510261274902572),(450,2535598340524442603861469882122289),(451,111834272426527470155358258),(455,1139542662825025715),(458,337795262028316678),(465,121509659238538),(468,118211594469526),(474,1855545174051389472),(475,1135043460169924701),(483,7121258461302025510959),(485,139102986526891),(497,132506923524311),(498,132502292406318),(499,35737886392352),(506,424),(513,118211795902578),(515,1121520566727778418),(516,120410953375858),(518,118211661160562),(520,1139547609352470697),(521,9187564043225508741272),(523,9150666053128802877545),(525,2454429078053575525455006456414240),(529,1035946122064060530),(530,136901748514951),(531,2398342472750273396758),(534,1085498914386649202),(542,1499200),(545,309521281802300121991927521312),(553,109414686451030577359183970),(554,16175194158),(559,563012080190840849),(560,114857140314784724117102651),(562,981868283596857368),(573,11437499272096421175318),(581,1017933926738837618),(585,8670811988390598467730),(591,1010265470147132339188943552534),(592,111832242766699426004688923),(595,1292601818437910557),(599,9335174029558597247157),(609,986391135013634187),(613,307043890308155370335036063782),(615,63229100089351),(620,432),(623,626472924366164547869290889416),(628,319780863518834698),(629,13872496542763753201751),(640,129208120270962),(642,193520221224992),(650,842271545871089778),(652,15436898419),(653,15705333875),(663,139104933027954),(664,139104664330354),(667,12953485359),(668,1581089),(674,1693419988130267192),(677,1657386792527913033),(679,9335137998015013806219),(681,134704335839346),(684,891425031574052344718489354278),(687,1657386792527921232),(700,8080516178031825715357),(711,15906463915),(712,6174736416),(718,36574249204355436173074464),(727,30790016974870),(729,48384350355478),(738,76171182144862937690095820),(744,8634062633022300176498),(750,4464621020978478514208),(753,1139534964968824946),(754,413),(759,139104932995265),(761,420),(762,416),(768,76472712537912401219207283),(769,428),(774,124259646742642),(776,2147696662),(779,7707625170669437038695704552898632),(790,12953485358),(795,76473745654661923538010226),(803,100061464420384),(804,1017933926738862194),(810,9187464955233519591538),(811,5906235424),(812,1121520564580032626),(813,517972787932479526),(814,63779392733266),(815,1139547610090455154),(816,1139547610090717298),(825,8671014676764995158130),(827,986407080079450226),(828,1099002568590942322),(829,6174670880),(836,414375148330893334),(840,563013732679901276),(841,139104932954226),(843,1139547061005746291),(844,9335169525961721282675),(846,139104932921458),(848,9298280541963685781680),(849,213856219643910),(850,13651153631026661179442),(852,218254266155014),(853,213308745809960),(854,34456636623030742931537938),(856,224851335921670),(858,3449143),(860,3514655),(861,3547451),(862,986406527370879090),(863,8117274542246364061835),(867,126456722931745),(874,130853696225326),(882,986406526230118514),(883,216057524879400),(884,1062978718233084019),(885,4126125166683064173642484422395012804478689324),(892,164380478373928),(896,3481903),(897,3547439),(902,481918149437308975),(903,139104932823154),(904,139104932790386),(905,3547447),(907,36270136028414079079350296),(915,139104932307058),(918,11806479192865622130720),(921,1139547610694869106),(924,3547457),(925,11437499287489785290790),(926,3099395317538511470598),(927,3219787),(930,222656742391880),(931,224306009833544),(934,3318087),(939,3318099),(944,68725584363552),(948,68725584298016),(951,11806425149670160719904),(952,3514711),(955,517972787932512298),(956,3514715),(962,26391433527334),(965,3408064),(970,3449191),(971,3481959),(973,50033684881430),(978,309519165923766780676683456544),(979,3416427),(980,3481963),(990,563012083009781840),(993,3449203),(994,1585335794418778144),(996,487304290122605574295806762269036482232358),(1003,1572897),(1009,1288079524898250777),(1011,842273197957398643),(1016,1139542662825025650),(1020,74962256118053577792282656),(1024,85772108267608),(1027,14020660535082456154172),(1035,117659959230487),(1040,68725382578205),(1056,139102986543307),(1058,100616656707630),(1066,9150666024530427109408),(1076,1103481976277581939),(1080,138548934615101),(1084,1135041810433212531),(1089,1139547608613855346),(1104,409860005374984217),(1105,36574286156372784414244886),(1106,58830449360938),(1119,981904029939548275),(1125,138548934803488),(1126,63779392602162),(1130,126453501706287),(1132,35738154893344),(1133,102816485163122),(1134,562985690770702365),(1138,8670956105778502656114),(1140,950359589014364275),(1142,119311441690777),(1145,13872496542763753201752),(1148,13872514559911175979064),(1149,517973337956999210),(1150,1053968764360294442),(1154,9298023770806375309376),(1155,108203325485551235583762470),(1158,7261682063566002567025611843829807),(1159,544999334170386520),(1162,3547423),(1164,136354006147224),(1166,11142297321521979711530),(1171,11806425149669892284448),(1180,11437526296992653131814),(1182,1080995317913796655),(1190,33),(1191,9335137999664885547210),(1193,3514721),(1194,282276625491981290012196331552),(1195,11806461178467179749408),(1196,47834259308566),(1198,10994750418568285085706),(1201,707150362641645626),(1202,102814874558598),(1204,14943150779229098213398),(1206,1135043459901522009),(1207,3449175),(1209,2066283061724913549334),(1210,139103053766856),(1211,1117010367546597430),(1213,3416445),(1227,105565598990369),(1231,9150638968851158327395),(1236,13208413754460270542886),(1245,2398310942604207112210),(1247,10133700634),(1251,131954281152545),(1254,986406529451647123),(1256,1918659564040838266886),(1257,32340684347767820887670790),(1258,1693419988129865753),(1260,9150639008432972570679),(1263,11437499269896189689875),(1264,13208332681418425950255),(1265,132503030800430),(1268,1071985919098314891),(1274,11142698173774585741350),(1275,8338914727844826472562),(1279,1445686270402904086),(1280,139102986346675),(1281,138551351017505),(1288,1414163272303001611),(1292,2213875032562933694490),(1302,8634112159971199967296),(1304,136903694131305),(1308,12765664863547799822362),(1316,139104932995288),(1339,13356005721448725102666),(1340,136352328237113),(1352,106114214789265),(1356,132505379938449),(1374,13356163207),(1378,1288077325875019802),(1380,13208413754460270772294),(1382,136904701575337),(1388,3506368),(1405,1396163716999209010),(1411,508942495779250208),(1418,11437233557518913232918),(1423,1842040971433844776),(1431,563012083009585200),(1433,13356577748428912345130),(1443,37783101318056363772248104),(1448,34456525915544702910005271),(1451,562985691509030944),(1452,12550619187),(1477,1139540460647653546),(1478,106114214764689),(1485,1486237360491945994),(1490,120409074057373),(1492,68724845707293),(1509,138554573168861),(1510,32038452888361113923944458),(1519,136903762043084),(1521,136903761952921),(1532,139104932823221),(1533,606656211150314794087949148298),(1534,139103993290957),(1537,17531343052985563827470346),(1539,1080983769819512859),(1543,1139547611097555148),(1550,160950038792278780001248165894),(1551,1288059731944095769),(1558,819738705199775883),(1560,139104932790485),(1565,9335169523761758757043),(1569,13208413748962376736809),(1588,136905574113449),(1612,11806479223652350337056),(1613,114859759342597481028821024),(1614,1747432393037717551),(1615,222657211752454),(1617,1819489987075645487),(1618,120409073991837),(1624,981904030141407378),(1634,562985691509047338),(1637,12550750355),(1650,6125438744705404038538038238920710),(1661,1139544860774793372),(1665,11437499272096421175334),(1675,1071985919098724522),(1676,12886081569),(1677,1179695),(1684,106114214731921),(1696,16106790929),(1707,138553096110173),(1715,139104597442794),(1728,13577348635934797389872),(1734,139104932954293),(1736,132503232192657),(1737,13355929156955920621615),(1742,35737819283481),(1749,14362542169),(1766,132504104632497),(1776,207175479537516550),(1780,13208386729564038815782),(1803,102816619585704),(1837,118209782268039),(1838,68725651472416),(1842,126456051392551),(1847,12953296943),(1848,66526628151328),(1855,9150620988537844391975),(1860,1396163716999208998),(1866,4612203994514123972650),(1869,118207768879242),(1871,16711065689),(1898,213858971246598),(1901,8892402629995449114800),(1912,213858702778378),(1915,544971292731113504),(1917,35738154827808),(1919,1558304301049856011),(1924,13872496542763753201720),(1931,2176950012070290743302),(1937,27179474962),(1942,234213022099636242),(1943,4362567736),(1948,1139547611030438069),(1954,508942496047685664),(1958,7261399777570449922909246547361830),(1959,292762566370123794),(1963,16643727447),(1965,842267148361449518),(1968,563016479982411808),(1973,19646963250823611354791942),(1976,108203104088588605979025455),(1990,16912711773),(1998,824242854582960266),(2018,8855491099955487432747),(2020,3210026233591258021926),(2022,6287707926264115781526423093952522),(2024,12953264273),(2028,9298212957725321977899),(2036,12886147105),(2038,10470228001),(2053,138554573144173),(2059,963856092365529116),(2070,16174817425),(2071,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569485 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cec56280111e2d 0x14a451888cc8023 0x41c090835907d2 0x136438982c3017e) (w 0x218a0dec5f30f2a 0x14a0e1c01500ae 0xc4c06886ab1daa 0x3cbc1f384270416)) (q (w 0x5402b81c880a7 0x1cc03a8c1c839f 0x75624881bc83a7 0x14a20e7c171039d) (w 0x37842ec888d0026 0x17cc3ca845f070a 0x286408e82d316ae 0xc642f2872f0e5a))) (q (q (w 0x40c13a82b51122 0x73426c86bb05a6 0x1794397872d16ae 0x193c2bb88970632) (w 0x7240e780270172 0x26c00b40b990ca 0x5405c88650392 0x26e0b881cf0566)) (q (w 0x247415182d70381 0x1c4c3818efb07ce 0x2bc04d40b989b2 0x5402088628137) (w 0x40e00a89968083 0x1a204dc0b30135 0x340c18a8313038e 0x136438988d907ce)))) (q (q (q (w 0x85c19b406984ee 0xc6439c87130d76 0x2f8c03f866a8383 0x544cb81c280ff) (w 0x71e1a984de8387 0x2060c4910181 0x21f443f8a2d0256 0x15c336809b002a)) (q (w 0x340a000c1c3002a 0x1c340d0825b0666 0x7ac03d805784ee 0x784028407b84ee) (w 0x1465ab8cc50466 0x4ae2d18327069d 0x26c1598f3901d1 0x62c0f940e9839e))) (q (q (w 0x18ba0c5c02701d2 0x70e34885910842 0xf4c32b837d0f79 0x2c7c3e681c3013a) (w 0x9c32781d90646 0x21b40e7801510c6 0x26c2f2872f00c2 0x21d4437801510c6)) (q (w 0x8fc0c941c38316 0x54431886f0386 0xcc2718cfa8327 0x204439388830e1e) (w 0x54431823f1b3a 0x21bc0e781930a5e 0x1edc1a740338386 0x3d142f282d3064e))))) (q (q (q (q (w 0x64e032823f160e 0x1f6c04e86171cb9 0x17941e983cf05ae 0x8fc5978b071e8a) (w 0xcc43a85a300ca 0x218c04d886d039e 0x40c0e1886f002a 0xf600a803c8067)) (q (w 0x26c28b801510ee 0x1a4a081c02701d2 0x17d43d38d930b42 0x142c0c5810302da) (w 0x73c04d802701d2 0x40e44b80e98066 0x22cc0d2835d0a51 0x2f341268b470bb2))) (q (q (w 0x9141c2844309a6 0x1e5426c86bb052a 0xb4c18c8b570be6 0x1794397872d05ae) (w 0x301c11880f88317 0x286408e818b117a 0xacc08183190e5a 0x9c3278033039e)) (q (w 0x179439785170392 0xf60e4803d0136 0x72407480ad0065 0xad44dd40ad807a) (w 0x236413680f984ea 0x23247e28319198a 0x7240748033015a 0xce0b8809b007a)))) (q (q (q (w 0x8d448e403d8112 0x2f7c20940ad83ca 0x6e42df8acd00fe 0x156c2e480fb034e) (w 0x1fc28d869c80ff 0x17402940e98ab6 0x1c4c6818069033a 0x14e2fa87a709b2)) (q (w 0x143401480830dd5 0x1e9c3ca84d90d76 0x17cc3e182770bea 0x684043402985ae) (w 0x21fc43e8a2d03d6 0x17cc2fa87a70f2a 0x1a8c1998a1080bb 0x222406b80cf0172))) (q (q (w 0xb0c40e81af03aa 0x1c4c38181a100ae 0xb6413b84d90d76 0x1a4c2f3869c80af) (w 0x9c019800103e6 0x26c159803d01d2 0x64a680270066 0xf644289050641)) (q (w 0x482020c0410065 0x31444488130922 0x9dc23d8afb017e 0x184408c83fa80d3) (w 0x64406288a10eae 0x1a40df87170022 0x18a4082860b07d2 0x21f451688870c4e)))))) (q (q (q (q (q (w 0x1c4c48a887f0642 0x17d43d3879509b2 0x17cc3e182770c9e 0x1cbc39680528023) (w 0xa445d40538bca 0x44036805300a2 0x9dc22a864f0baa 0xcc00080270082)) (q (w 0x1f22008c0150136 0x1cbc19c83e70646 0xa62f987950bca 0xa416982d71e99) (w 0x21ac43a81a1015a 0x544368863041a 0x136438180330baa 0x26c00085f30f2a))) (q (q (w 0x1c343378d928053 0x21fc1908a2d00ba 0x10613b85f50f4e 0x230c45980570381) (w 0x44014804100f6 0x1c0c38980270c9e 0x26c000801509b2 0x8e45a8401182e2)) (q (w 0xf9c15e82c10646 0x1c4c2f2872f0672 0x444b402989b2 0xd5c1de8eda8083) (w 0x19ac26385670226 0x22242d9847108c2 0x5c0d18127048e 0x1f6c28b82b3002a)))) (q (q (q (w 0x8cc008803308aa 0xc6450c810d16ae 0x26c2f2872f0e5a 0x724013804110ca) (w 0x2b411c81d28023 0x230c7ec88bb123a 0x26c00084d90e06 0x60e4801110ca)) (q (w 0x223c0f580f90e19 0x1cb416983190022 0x26c2f2872f0002 0x543eb81c910ca) (w 0x402f80328003 0x461aa81c68003 0x1c4200bc2a30255 0x442940279962))) (q (q (w 0x400f81c88003 0xf92000c171002a 0xbc4000401582d6 0xd040bf81f2803f) (w 0x1064348d668067 0x401983091996 0x139c500869880a3 0x3f2029c001174a)) (q (w 0x2234000850d16b2 0x3a6c476802e80af 0x4d426384e3069a 0x16841c883e90d0a) (w 0x143447d88a50c0a 0x22340f085f30f86 0x359c004861f013e 0x78402980570262))))) (q (q (q (q (w 0xbe44780590002 0x139c0a6858f1875 0x4097816f174a 0x5f40d4802e80a7) (w 0x14c11e402f8002 0xbe0d48051005e 0x42d08b8b0fcd 0x92453c841a80af)) (q (w 0x3b402b855f1b02 0x1ea42f287b70a92 0x2254446850d07ea 0x8f444788771122) (w 0x1440178001194a 0x276447c402f8352 0x216c46088c3082e 0x2cca02bc5e50fa2))) (q (q (w 0x22341fa87a90a1a 0x78402ec88f00b3 0x15e02c805680d3 0x82036cca50001) (w 0x1edc2a48907045a 0x22341fa87970bca 0x223c010c8951122 0x6a4017806900f7)) (q (w 0x4257862c805f 0x225c74a888c80d3 0x1a444881e10107 0x21e01781a9111e) (w 0x1da04dc30d0001 0x1de00788530196 0x152c1e98ba91065 0x20c02485a300ee)))) (q (q (q (w 0x22442f287b70f02 0x26c0868611112e 0x14e4043806d00d2 0x1a601781a9111e) (w 0x203bc2830001 0x7f400040878512 0x2e60bb8000813f 0x2067c5150001)) (q (w 0x4c400040d78266 0x3b6097800081d3 0x207cc3050001 0xc3c00040fb8612) (w 0x40e185800081fb 0x2082c01f03e9 0x5f40004113851e 0x47614980008233))) (q (q (w 0x2093c01f12c5 0x332c00041298252 0x4b609680008257 0x2097c6590001) (w 0x7c0f84131831e 0x5360cc80008267 0x20b5ce170001 0x7c60141438286)) (q (w 0x2c600f80b082e3 0x20b4c1690001 0x259400041778356 0x5fe0cf800082fb) (w 0x20c5c7e70001 0x15e4000415782ae 0x6660d98000831f 0x20acc1590001))))))) (q (q (q (q (q (q (w 0xb14000419d885a 0x68e0da8000833f 0x2011c0230001 0x214000403b8076) (w 0x69646d8000810b 0x20d3c8e50001 0x29c00041ab836e 0x2360468000814f)) (q (w 0x20d7c4530001 0x7c4ae41b39eb6 0x6de2128000836b 0x20dcc4930001) (w 0x5bc00041c1939a 0x30e00f80c282df 0x20e1c01f12a9 0x5d400041c78a9e))) (q (q (w 0x24600f809082eb 0x1ab2000c4c30001 0x7c03c41c9803e 0x7e00f802880f3) (w 0xf2a014c1a9111d 0x18020e6c16f09ce 0x4343088685017e 0x36340e082970206)) (q (w 0x64416983e68383 0x1d1443b88530bb6 0x131c23a84730cf6 0x70444481650c8e) (w 0xe446c68195038a 0x22942d085a50b4e 0x22340f0850d11f6 0x6a4008802900d2)))) (q (q (q (w 0x2242008c891005e 0x78401480110106 0xe440b78a028023 0x8f436387771d2a) (w 0x78400889c702da 0x62a008c0690352 0x223447d85a11b1a 0x81c77d88768053)) (q (w 0x8ac3054165840a 0x5be0658093012a 0x59602481650265 0x5bc007888f0052) (w 0x8f404d810d0c22 0xa62f987c300da 0x20a0e0c0490265 0x3c014888f02ca))) (q (q (w 0x26c086861102de 0x20da041c5f30f86 0x20c44088c90652 0xa404d810d01da) (w 0x6a401780690022 0x3b428681ae8107 0x5b411e86c71406 0x440148083138e)) (q (w 0xfd43d4802f00d2 0x3e42e840118352 0x2d444a40298916 0xbe444885301aa) (w 0x145c00881190052 0x14bc6b340698352 0x6bc291888c8107 0x225c00980c3111e))))) (q (q (q (q (w 0x5041f489591122 0x245406a8ac5021a 0x214c1fa87a909b2 0x20c08c80291112) (w 0x440d480690a2e 0x27dc0b380088027 0x18b453c40298812 0x1f4444688951e12)) (q (w 0x20e30f85e500d3 0x224433c864900ce 0x11c438840678a2e 0x19843b883e90202) (w 0x19c444802f0c06 0xbe00881a90a2e 0xac44ba88410269 0x18340a7406782e6))) (q (q (w 0x19e420480290c9a 0x11c446541018c92 0x35c0678677029f 0x145c245809b01da) (w 0xbc00980110352 0x4340a288888023 0x253400980110136 0x182c286888c8023)) (q (w 0x5040cd83e904d6 0x3c4002811902aa 0xb1a009c5f30f86 0x4c08680f9137e) (w 0x67c0788179111e 0xb3a009c0110352 0xbe44a815501ea 0xf407388dd12d9)))) (q (q (q (w 0xb3c11981891196 0xbc07682290d32 0x5e407d826b00ee 0x640788003000a) (w 0x6a40088013033e 0xbe42280228027 0x6dc0d980e902ed 0x2201ec0110026)) (q (w 0x68c07480e7836e 0x44009803d01fa 0x44009802f02d6 0x22400880190fae) (w 0x4e4cf88b88023 0x40c0d980870d31 0x440988519029a 0x4dc45f8124807b))) (q (q (w 0x9600286d5004a 0x40c01e80050081 0x440988519029a 0x6ac02c403d8136) (w 0x14640d5888f0a32 0x1ea02cc03d03c2 0xf402c85190356 0x359c0418890807b)) (q (w 0x26c01e80b9034a 0x1ee0d2862c80b3 0x223c77f83a70e79 0x41c1b3888b06ae) (w 0x11c423e80bf0196 0x1de416d85dd0b5e 0x2254021800b0c06 0x21dc081826b10a6)))))) (q (q (q (q (q (w 0x59c1f4840300f6 0x222444880850366 0x1e0428b803d017a 0x4402c80b90bca) (w 0x6940d681948017 0xf400581610fae 0x131c343400b8136 0x176c2a28e710c3e)) (q (w 0x16842f287d10bb2 0x225401ecef705b6 0x23f443b88531122 0x78405c803300ae) (w 0x18c4f4814c8067 0x223c028802080b3 0x2c28c80590066 0x10407d40218022))) (q (q (w 0x146402c80330256 0xcea019c0110016 0x5bc0998205040e 0x21dc30880d10092) (w 0x84019885300ae 0x17cc39c87c300b2 0x434008851909b2 0x1fc403440218016)) (q (w 0x187c44881a90bca 0x4404680310d06 0xe542c040218042 0xfd43d4803d0196) (w 0xce00785e5011e 0x32c01982450381 0x1844429800f1dee 0x2254448888f10ee)))) (q (q (q (w 0x2c08681a90042 0x32c09188968043 0x3ac447861101a2 0x8442980bd1112) (w 0x6a42f287811122 0x2534005810d0022 0x40c25088a48017 0x17cc3e1888f0a1a)) (q (w 0x222c04d888d03c2 0x40a019c1a90043 0x1244134812111d2 0x24540af80bf102a) (w 0x314429403d89b2 0xcc0af803d0083 0x6ea019c4d9122a 0x245401988890042))) (q (q (w 0x1a0a010c1a909b2 0x198408e80270062 0x145c010865f0a5e 0x86008800b0352) (w 0xce0908c3105f5 0x10401984911029 0x57c0dd80bf1112 0xce26c8915021a)) (q (w 0x1984054803f004d 0x6a428b80210066 0x72a010c00b0022 0x9e77880370f3a) (w 0x189c0b8854d030d 0x7fc28682070552 0x2234805888f100e 0x1f6c28c81ab079e))))) (q (q (q (q (w 0x1da41fa87970bca 0x2244019c11f099a 0x114201ec44101b6 0x35408d811f09d2) (w 0xf444481bb07e6 0x1da46a0837700ba 0x1dc444b808b1116 0x180c42989150f02)) (q (w 0x14640d584d90bca 0xf3c8058616807b 0x1f143b484cd06ee 0x193c448888b112e) (w 0x6a42f287db0f02 0x2c0088021007a 0xea2005c089129a 0x8607a8107117e))) (q (q (w 0x21dc4448f570b39 0x143456483590042 0x22441fa87970032 0x225444680f1000a) (w 0x643eb888f1116 0x222423b859c807b 0x5aa01fc88b10ee 0x11540cd802513c6)) (q (w 0x6401c803f0006 0xf444a80151a32 0x6a400580190022 0x3640bf8008802b) (w 0x5408980a70336 0x2c00881a90a2e 0x9608680fc802b 0x94308403983c2)))) (q (q (q (w 0x202012c0bf0076 0x152c019402f805e 0x225c805805d01b6 0x222c2f287b70882) (w 0xe451c4033911a 0xe1c176805d04d6 0x222c3bc87c31112 0xbc30185f30066)) (q (w 0x540d480111122 0x3a7c32e40118016 0x225c28683f30ec2 0x56446888f1112) (w 0x643eb80890021 0x2e005819f0016 0x1842008c1e10135 0x38c005400f801e))) (q (q (w 0x294002813a8017 0x40c046829711d2 0x3fb47c6834c800b 0x65468d8d291cde) (w 0x1192017c0050016 0x16cc308901708f2 0x34a4548881702c2 0x199a019c889171a)) (q (w 0xe608b8879029e 0x4f201dc4711001 0xec333866b10f2 0x164c01c80331aae) (w 0x34a4548816103e6 0x2c0ca8d1b171a 0x1402e802f000a 0x87a002c18b03c2)))))))) (q (q (q (q (q (q (q (w 0x1be40da402f9cca 0x1c0401740338412 0x21dc008802f87ea 0x9bc16982bc8073) (w 0x2c01c88908077 0x5ea002c0050073 0x373414b807d000e 0x12003c09b0206)) (q (w 0x1894190403d815e 0x5bc06889d304de 0x154432d84cb008a 0x214443f890d0342) (w 0xfd43cb887d110a 0x3bda01fc5f30f86 0x2c73f80418436 0x24e413c8f2280a3))) (q (q (w 0x196a02bc8c11946 0x247402b80598996 0x1ad401d83f50e02 0x4c37540578be6) (w 0xf9c77d8ef7040e 0x1e5c2ea80570432 0x4e2f987c307ea 0x24e477b82791e9d)) (q (w 0x14401d80131172 0x2c2f986b50cda 0x23ec2d0869680a3 0xfc028885280af) (w 0x14003866d007a 0x54c60740518016 0x1564778879c80bb 0x132c0e2804503da)))) (q (q (q (w 0x28b40d089e1032a 0x175443e885110fe 0x1161fa87970cda 0x18e0d08059111d) (w 0xf9c28680ad0dd5 0x17540318219111e 0xfd43cb87010c9e 0x19b444685f30f86)) (q (w 0x193c02e804510a6 0x1464005800700a2 0x3f3477b4007800a 0x1ad443b8a790076) (w 0xaf2022c0730be6 0x3cb2028c26f05aa 0x274c47d8785041e 0x37c28682791886))) (q (q (w 0x1e5c0288075111e 0x17cc3e186b507ea 0x223444a800b0342 0x16ac02589d080a3) (w 0x12e47d88a5099e 0x1c01e805110a5 0x22245ef81bc80bb 0x1ad40d082c301aa)) (q (w 0x3a22031c00b0be6 0x15641ba836103a2 0x1a60d089e10a4e 0xa740df89d30095) (w 0x184416082c3012e 0x3dc432d8375004e 0x1cc44788970a1a 0x193c2ea81a100ea))))) (q (q (q (q (w 0x17cc35a83f50f2e 0x1c01e888d0016 0x1e429800500ba 0x140b083470fad) (w 0xf1c1a14005800e 0xe400580050682 0x9e1c78198800f 0x1e1201cc375006d)) (q (w 0x97c46a803d8342 0x26c0f083410466 0x3f2025c0070016 0x78468b806304d6) (w 0x1760058519007a 0x3c8c778827900dd 0x17443b8ca3193a 0x1c2e380050536))) (q (q (w 0x1cc2f986b50096 0x277a02ec00b111a 0x11444a40638196 0x22340d0804b00ba) (w 0x4401e404b8016 0x12e02588528023 0x40b4103833b10fd 0x1a42868803020a)) (q (w 0x1ac437d874f0f46 0x18c03a80710d52 0x12432781a10baa 0x1e5c2f2872f007a) (w 0x22342f986b507ea 0x1c02580510016 0x1cc7b58876807b 0x1ad414d806300ea)))) (q (q (q (w 0x8cc1a081a10be6 0x2c4468005007a 0x4e009803e807b 0x36342d0821911f9) (w 0x8cc1a080130016 0x68401e866d0022 0x12c0038005111a 0x164a688530016)) (q (w 0xda003c0ff0681 0x225448789a906e6 0x6840038891006a 0x18441fa8797111a) (w 0x1408680af00e6 0x1fea003c8530016 0x184400380c5016e 0x2c002810d00e2))) (q (q (w 0xc8c019400790a6 0x3d140c9802f00c2 0x15dc45d887d116a 0x3392008c5e50e5e) (w 0xec3b7823f00c2 0x440d088771122 0x184400780cb00e6 0x1cbc0038005021a)) (q (w 0x1ad41fa87010bca 0x214c00580af0be6 0x253c1d18684800f 0x3e2e385b9038e) (w 0xae467240118a32 0x412009c06105a6 0x21dc4fa876f040e 0x205479186fd1fa2)))))) (q (q (q (q (q (w 0x1cc73288910ff6 0x1c0406280cb00e2 0x17941fa86110e5e 0x14086800b0022) (w 0x1e42980070aee 0x223c7b880390cb5 0xfd43cb888d0342 0x43400380730c22)) (q (w 0x16429800b000a 0x15449380131e89 0x184406588771122 0x1c0c2f2872f00ea) (w 0x6340c8400789b2 0x73441640118f42 0x25a4087888b0136 0x18416980111e46))) (q (q (w 0x224449380651e8a 0x17943db872f10ee 0x57408684d9122a 0x2c002851d000e) (w 0x22540208044800f 0x2c003807f10ee 0x14da003c51b000a 0x1c0f985c9004e)) (q (w 0x2cc42980050016 0x27c3744007800a 0x2cc00240138742 0x4448178ba8804f) (w 0x205441688cb183e 0x21dc1a181830302 0x224444b900b0326 0x1428e8d1b00ea)))) (q (q (q (w 0x2c30186b9000e 0x16002805f004e 0x1e0c880d1193d 0x1b2002c00510a5) (w 0x2f2c009402780a6 0x10f400240138252 0xce64c804e805f 0x58c00484110001)) (q (w 0x5a45fe8bdf1862 0xde0b480e68003 0xc04f80250291 0x5a40008003806e) (w 0x39a000c0050166 0x5a400181690026 0x600280b30002 0x1edc44680c71129))) (q (q (w 0xe2f28b071e8a 0x15dc005801910ee 0x19b40598001000a 0x6c40c740139122) (w 0x225443880210372 0x3d140788abd1cb6 0x2c00c887702d2 0x2cc00080131122)) (q (w 0x3343084001800a 0x26c37d810d0d52 0x1e140f08207020a 0x22240cb807300ea) (w 0x15dc7a2823f0046 0x2c00c88771122 0x2242009c001000a 0x6433688770006))))) (q (q (q (q (w 0x2cc2bb800b000a 0xd427540038026 0x1f4444688951112 0x4c00188910bca) (w 0x24f2000c0b30002 0x428d81f30056 0x1a62001c00b000a 0x14001819900ee)) (q (w 0x5a001c0010016 0x17945838f450f6e 0x225c43b8055111e 0x2c00280190a3a) (w 0x4e32780030002 0x2c7c34886270e8d 0x1e541e981bf013a 0x3d14597850d076a))) (q (q (w 0x223c2f285f3160e 0x21dc11f888d112e 0x2c00280190026 0x272009c0030002) (w 0x3d14021869105ce 0x225401a888f160e 0x4c00c8877112e 0xc000800b000a)) (q (w 0x24f40f940019122 0x4e02f80008007 0x187c303826b0331 0x2fe40ca85690cca) (w 0x14343e18591098e 0x223444785f308e2 0x2c00080af1492 0xb41b040178026)))) (q (q (q (w 0x196c6f4855906ea 0x8e428680750436 0xbaa010c5f30f2a 0x6fc37380230f3e) (w 0x3bec1f383270646 0x8e2f987950c9e 0x16a41cb873f0f3d 0x86c47d88a50ab2)) (q (w 0x110400a80730432 0x1e5401182390042 0x223c44b85f30a1a 0x193c2ea843d111a) (w 0x2c0098017015e 0x1a9200ac001000a 0x1d40858099012e 0x5e2f987c30c22))) (q (q (w 0x8604980951199 0x84011c0750215 0x5ac0814017802e 0x225c007807d0296) (w 0x4c28c8001000a 0x86c02c40018016 0x8746f4400f8432 0x1dc30380570ca6)) (q (w 0x3c1f3819904d6 0x225444b888f0a1a 0x17cc3ca87c3111a 0x4c00580050002) (w 0x5a000c02f002a 0x43368895006a 0x60058015005e 0x1606680d30215))))))) (q (q (q (q (q (q (w 0x2007c5390001 0x2a000c00f0fae 0x40cf40038006 0x205416c8852801f) (w 0x2c3fc88768027 0x5e03c84d8802b 0x2054429888d018a 0x7a010c00b0002)) (q (w 0x2aa00fc3e7046a 0x3fa40058013160e 0x4050401390ee 0x17440ab8c2c804b) (w 0x3fa4010402b8dca 0x19ca009c00f0026 0x17140ca83510ac6 0x86280812f0b9a))) (q (q (w 0x154c2d780bf0561 0x1a0c0cc85bf04d6 0x400585e30d0a 0x39fc00f88ce805b) (w 0x19e200fc0010016 0x2340f986810b0a 0x51c05f8078805f 0x214c017888d0a62)) (q (w 0x39426c800b0812 0x7cc00c85cd011a 0x2252017c0130002 0x544238888d11e6) (w 0x162430f80fb0aa6 0xbc01886850d06 0x224407285e50fa2 0x23400c80af0b9a)))) (q (q (q (w 0xbe009800103e6 0x438780250061 0x22544ea8814804b 0x187c42985e50fa2) (w 0x642e480251ace 0xbc009808d03e6 0x2a6448c8bfa804b 0x35c0c281391b22)) (q (w 0xac01384090cf2 0x2342f180850032 0x7cc0ce85ef0686 0xd02013c0010026) (w 0x9c01886850bd6 0x2c012893d0a2e 0x4c00081f3011a 0x1e44464025805e))) (q (q (w 0x9e005800109b2 0x2054062802f8166 0xd6009801910a6 0xde40a80c5004d) (w 0x57c4168471094d 0x102408680ed0272 0x4005802b02b2 0x225c01a80130032)) (q (w 0x25ec084402b804a 0x45436e84830d12 0x60441687e30f36 0xbb405d87fb0686) (w 0x193c000800b1116 0x13201cc897018a 0xe401588891b56 0x9444780c50026))))) (q (q (q (q (w 0x948058891006a 0x20540f985c9006a 0xdc009801910a6 0xae009801910a6) (w 0x208436586b90121 0x180c242800d0c22 0x3cc44b80c50bca 0xac0128815112a)) (q (w 0x36009801910a6 0x5e00080170015 0x3600985390019 0x102406081430011) (w 0x4e000800d0caa 0xba00cce651f91 0x214c009888901aa 0x69c0ba8f9c8027))) (q (q (w 0x9600681130596 0x22009c0130002 0x420481430cee 0x1e644a985048057) (w 0x3841d4835913c2 0x131c01480090a16 0x123c1cd801b026a 0x2234015847111da)) (q (w 0x420484230286 0x2cc0058013001a 0x8fc53c80188037 0x2244444800b10ee) (w 0x214c00980b30036 0x222406a80268027 0x2cc00983e30033 0x4e000802510a6)))) (q (q (q (w 0x342488acd01ed 0x1ccc01080010a02 0x28a00dc0130002 0x4077802702ba) (w 0x964298021801a 0x4c012801910a5 0x2bc00780150036 0x6840e489388027)) (q (w 0x36c08d80228037 0x229c7b088ba8047 0x9606a80171172 0x3420680dd0241) (w 0x1f5c00940278002 0x14bc63481948027 0xae0008f390053 0x3b4000831f0039))) (q (q (w 0x1c4424a8636805f 0xd6000800d0cc2 0x21c47c687a5112d 0xac0058891111e) (w 0xe64ff833c806f 0x232201dc05f006d 0x1d3477d8b1f0022 0x30c1b1821b0e9e)) (q (w 0x2c43db807512b2 0x11cc16b82d3008e 0x18442f284d908ea 0x193c000815b0386) (w 0x3b409f851d0936 0x3b4123802b0016 0xec01788890002 0xeec27a401180be)))))) (q (q (q (q (q (w 0x122c067806b025a 0x3432a84090182 0xa017c001080e 0x1af404d40038022) (w 0x122c0178127019e 0x145c24d800d0caa 0xc01a80190002 0x4c43b80110a2e)) (q (w 0x16c6c886a08007 0x214a008c0010ab6 0x4c01b40038006 0x1afc3fd402f90ee) (w 0x222c44780090176 0x324018889702fa 0x3424880271122 0x29da004c00b0002))) (q (q (w 0x19ec45488ab1736 0x1d6c24f89690a22 0xc9c58f81910f26 0x30c10d8efb112e) (w 0x25bc35c807500e6 0xb5c16987a70f02 0x17942f98ad909b2 0x222406a81c30f16)) (q (w 0x2c28e80010012 0x21dc01780130056 0x16c01440098006 0x346a013c0010ab6) (w 0x2c00480270022 0xc01080098026 0xe42980090032 0x2212004c05f002a)))) (q (q (q (w 0x1405a4011816a 0x5605f8066800b 0x2a6400e867d0bf5 0x346c08682330a8e) (w 0x22544b980391146 0x178c0058a791cca 0x122c13586790c3e 0x5400985170002)) (q (w 0x145c00085e30812 0xc43b88550026 0x22e200ac0090016 0x222406a80b5002e) (w 0x214c0018009002a 0x6616d88b8802b 0x35400880170386 0x2182008c00b0002))) (q (q (w 0x44428885f000a 0x400a81011112 0x24009800b0a2e 0xb6c01640058006) (w 0x21540008031112a 0x62008c5170016 0x222406a81c300f2 0x443b84d90022)) (q (w 0xc00480130016 0x1a008c853000a 0x2b406d8c9b05ae 0x22bc1db801f002e) (w 0x1cbc45c88c1119e 0x2c1fa87010bca 0x22ea003c0251112 0x1cbc45380eb0066))))) (q (q (w 0x6c00540158bca 0x34400a86b50002 0x8d411c8b150196 0x1c16d8ef712ae) (w 0x25ec43b80251112 0x1ad42f2872f0f16 0x2c00280110be6 0x600180090026)) (q (w 0x215c3b0802312ed 0x4428885f10c2 0xc00580050022 0x347e887d7001e) (w 0xb1a36 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h39 h48 h55 h59 h61 h79 h86 h92 h94 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2569485 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1072 u81 81) u86 86),Z2091,Z2922⟩,⟨⟨Z399,Z4075,Z399,Z399⟩,(R Z1260 u17 17),(R u48 Z2240 48),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z612 u92 92),(R (R Z1471 u31 31) u61 61),(R u48 Z2453 48),Z3540⟩,⟨Z817,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,(R u34 Z2131 34),Z2966⟩,⟨⟨(R u65 Z440 65),Z4121,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2294,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u15 Z634 15),Z1510,Z2598,Z3595⟩,⟨Z935,Z1898,Z2753,Z3799⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1192,Z2170,Z3003⟩,⟨⟨(R u15 Z513 15),Z4160,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1366 u31 31) u59 59),(R Z2326 u125 125),Z3382⟩,⟨Z681,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3635⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),(R (R Z2802 u86 86) u114 114),Z3835⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4049,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1229 u86 86),Z2209,Z3111⟩,⟨Z547,Z1406,Z2362,Z3464⟩,⟨Z777,(R (R Z1768 u33 33) u39 39),Z2681,Z3692⟩,⟨Z1023,(R (R Z2058 u103 103) u112 112),(R Z2881 u55 55),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3916,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),Z2102,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z403 u71 71),(R (R Z4103 u39 39) u103 103),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1267,Z2252,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z616 u92 92),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u48 (R Z2460 u47 47) 48),Z3560⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1839 98),Z2730,Z3762⟩⟩,⟨⟨⟨Z172,Z3945,Z172,Z172⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2137 34),Z2972⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3321⟩,⟨Z651,Z1516,(R (R Z2619 u55 55) u59 59),Z3603⟩,⟨(R Z941 u17 17),(R u34 Z1906 34),Z2761,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4031,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1200,Z2185,(R Z3015 u114 114)⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 Z2330 48),Z3424⟩,⟨Z701,(R u34 Z1719 34),Z2652,Z3642⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R u127 Z2837 127),Z3847⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4055,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1234 u86 86),(R Z2219 u123 123),(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z559 u79 79),Z1413,Z2374,Z3489⟩,⟨(R u15 Z782 15),Z1792,Z2691,Z3704⟩,⟨Z1037,Z2064,Z2888,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3924,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1094 18),(R Z2112 u97 97),Z2948⟩,⟨⟨(R u1 Z411 1),(R (R Z4110 u39 39) u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,Z2259,(R u63 Z3266 63)⟩,⟨(R u15 Z620 15),(R (R Z1499 u95 95) u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3578⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z2739,Z3773⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R (R Z1181 u71 71) u95 95),(R u98 Z2152 98),(R Z2990 u50 50)⟩,⟨⟨(R Z483 u2 2),Z4132,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1337 u92 92) u94 94),Z2309,Z3327⟩,⟨Z663,Z1606,Z2626,Z3615⟩,⟨Z951,(R u34 Z1917 34),Z2769,Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4035,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R (R Z2196 u47 47) u59 59),Z3085⟩,⟨(R u15 Z529 15),(R (R Z1393 u95 95) u123 123),Z2339,Z3446⟩,⟨(R Z720 u94 94),(R u98 Z1735 98),Z2656,Z3661⟩,⟨(R u18 Z985 18),(R u48 Z2026 48),(R u127 Z2850 127),Z3858⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4062,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1242,Z2223,Z3196⟩,⟨Z588,Z1447,(R Z2378 u112 112),Z3496⟩,⟨(R u48 (R u15 Z786 15) 48),(R u34 Z1800 34),(R Z2696 u114 114),Z3722⟩,⟨(R Z1044 u17 17),Z2074,Z2901,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u7 Z1132 7),Z2117,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u81 81),(R Z2275 u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u15 Z630 15),Z1504,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3585⟩,⟨Z922,(R (R Z1875 u33 33) u39 39),(R Z2748 u125 125),Z3791⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,Z1187,(R u98 Z2160 98),Z2995⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,Z1349,Z2317,Z3337⟩,⟨(R Z667 u79 79),(R Z1629 u31 31),Z2633,Z3619⟩,⟨Z961,(R u98 Z1932 98),Z2781,Z3828⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,Z2201,(R Z3092 u59 59)⟩,⟨Z536,Z1400,(R u48 Z2344 48),Z3458⟩,⟨(R u15 (R u7 Z726 7) 15),Z1746,(R Z2673 u50 50),Z3668⟩,⟨(R u82 Z1008 82),(R u48 Z2031 48),Z2872,Z3868⟩⟩,⟨⟨⟨Z353,Z4068,Z353,Z353⟩,Z1251,(R u48 Z2230 48),(R Z3200 u61 61)⟩,⟨Z598,Z1464,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3517⟩,⟨(R u48 Z796 48),(R u34 Z1811 34),Z2706,Z3739⟩,⟨Z1064,Z2083,(R Z2910 u128 128),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1074 u81 81) u86 86),Z2093,Z2932⟩,⟨⟨(R Z400 u71 71),Z4076,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1262,(R u48 Z2241 48),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),(R u48 (R Z2456 u47 47) 48),Z3543⟩,⟨Z820,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1159,(R u34 Z2132 34),Z2968⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3317⟩,⟨Z637,Z1513,Z2610,Z3596⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z2755,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1196,Z2172,Z3004⟩,⟨⟨(R u15 Z517 15),Z4161,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1367 u31 31) u59 59),(R Z2327 u125 125),Z3385⟩,⟨Z694,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2645 u123 123),Z3637⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R (R Z2804 u86 86) u114 114),Z3837⟩⟩,⟨⟨⟨Z275,Z4050,Z275,Z275⟩,(R Z1230 u86 86),Z2211,(R (R Z3118 u123 123) u128 128)⟩,⟨Z548,Z1407,Z2363,Z3465⟩,⟨(R u15 Z778 15),(R (R Z1769 u33 33) u39 39),Z2682,Z3696⟩,⟨Z1025,(R (R Z2059 u103 103) u112 112),(R Z2883 u55 55),Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u18 Z1087 18),Z2103,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z404 u71 71),(R (R Z4104 u39 39) u103 103),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1268,Z2253,(R u127 Z3260 127)⟩,⟨(R Z617 u92 92),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2488,Z3561⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1840 98),Z2732,Z3763⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R Z1177 u95 95),(R u98 Z2145 98),Z2977⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),Z2303,Z3323⟩,⟨Z652,Z1521,(R (R Z2620 u55 55) u59 59),Z3604⟩,⟨Z948,(R u34 Z1910 34),Z2762,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4032,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1202,(R (R Z2191 u47 47) u59 59),(R Z3016 u114 114)⟩,⟨⟨(R u15 Z524 15),Z4165,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2331 48),Z3432⟩,⟨Z710,(R u34 Z1720 34),Z2653,Z3644⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R u127 Z2841 127),Z3848⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4059,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1235,(R Z2220 u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z560 u79 79),Z1415,Z2375,Z3491⟩,⟨(R u15 Z783 15),(R (R Z1794 u97 97) u103 103),Z2692,Z3706⟩,⟨Z1038,Z2065,Z2889,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1095 18),(R Z2114 u97 97),Z2958⟩,⟨⟨(R u1 Z420 1),(R (R Z4111 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2265,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u15 Z621 15),Z1501,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3579⟩,⟨(R u82 Z907 82),Z1860,Z2742,Z3774⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1182,(R u98 Z2154 98),(R Z2991 u50 50)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,Z1341,Z2311,Z3328⟩,⟨Z664,Z1617,Z2627,Z3616⟩,⟨Z952,(R u34 Z1918 34),(R Z2776 u50 50),Z3817⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4038 u39 39) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,Z2197,Z3086⟩,⟨(R u15 Z530 15),Z1395,(R u48 Z2341 48),Z3449⟩,⟨(R Z721 u94 94),(R u98 Z1736 98),Z2664,Z3663⟩,⟨(R u82 Z997 82),(R u48 Z2028 48),(R Z2855 u103 103),Z3860⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4063,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1245,(R u48 Z2224 48),Z3197⟩,⟨Z590,Z1452,(R Z2379 u112 112),Z3498⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 Z1801 34),(R Z2697 u114 114),Z3732⟩,⟨(R Z1046 u17 17),Z2076,(R Z2906 u128 128),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u7 Z1135 7),(R u34 Z2119 34),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,Z2276,(R u63 Z3271 63)⟩,⟨(R u15 Z631 15),Z1506,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3586⟩,⟨Z924,Z1886,(R Z2750 u125 125),Z3792⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3959,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1189,(R u98 Z2161 98),Z2997⟩,⟨⟨(R Z509 u66 66),Z4157,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1355,(R Z2323 u125 125),Z3339⟩,⟨(R Z668 u79 79),(R Z1630 u31 31),Z2639,Z3620⟩,⟨Z962,(R u98 Z1936 98),Z2782,Z3829⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,Z2203,(R Z3093 u59 59)⟩,⟨Z541,Z1401,(R u48 Z2345 48),Z3460⟩,⟨(R u15 (R u7 Z729 7) 15),Z1754,Z2678,Z3670⟩,⟨(R u82 Z1009 82),(R Z2034 u39 39),Z2875,Z3873⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4069,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1254,Z2233,(R Z3201 u61 61)⟩,⟨Z600,(R Z1468 u31 31),(R u48 Z2446 48),Z3521⟩,⟨(R u48 Z797 48),(R u34 Z1812 34),Z2707,Z3745⟩,⟨Z1065,(R Z2086 u33 33),(R Z2911 u128 128),(R (R Z3906 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2094,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z401 u71 71),Z4077,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1264,(R u48 Z2242 48),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z614 u92 92),Z1490,(R u48 (R Z2458 u47 47) 48),Z3553⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1836 98),Z2727,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1162,(R u34 Z2134 34),Z2969⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3318⟩,⟨Z643,Z1514,(R (R Z2615 u55 55) u59 59),Z3598⟩,⟨Z937,(R (R Z1901 u97 97) u103 103),Z2756,Z3801⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1197,Z2174,Z3007⟩,⟨⟨(R u15 Z518 15),Z4162,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1381,(R Z2328 u125 125),Z3412⟩,⟨Z695,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2646 u123 123),Z3639⟩,⟨Z970,(R u98 Z1944 98),(R (R Z2805 u86 86) u114 114),Z3839⟩⟩,⟨⟨⟨Z277,(R (R Z4053 u39 39) u103 103),Z277,Z277⟩,(R Z1231 u86 86),Z2214,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z554,Z1411,Z2364,Z3467⟩,⟨(R u15 Z780 15),Z1780,Z2683,Z3697⟩,⟨Z1027,(R (R Z2061 u103 103) u112 112),(R Z2884 u55 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1088 18),Z2106,Z2946⟩,⟨⟨Z405,(R (R Z4108 u39 39) u103 103),Z405,Z405⟩,Z1273,Z2257,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z618,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2499,Z3572⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),Z2733,Z3764⟩⟩,⟨⟨⟨Z175,(R (R Z3949 u39 39) u103 103),Z175,Z175⟩,(R (R Z1179 u71 71) u95 95),(R u98 Z2148 98),Z2978⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2304,Z3324⟩,⟨Z653,Z1525,Z2621,Z3613⟩,⟨Z949,(R u34 Z1911 34),Z2767,Z3810⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4033,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1213,(R (R Z2193 u47 47) u59 59),(R Z3017 u114 114)⟩,⟨⟨(R u15 Z525 15),Z4166,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1391 u92 92) u123 123),(R u48 Z2332 48),Z3437⟩,⟨(R Z718 u94 94),(R u34 Z1723 34),Z2654,Z3649⟩,⟨(R u18 Z981 18),Z2011,(R u127 Z2843 127),Z3849⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4060,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1236,(R Z2221 u123 123),Z3177⟩,⟨(R Z564 u79 79),Z1418,(R Z2376 u112 112),Z3493⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z1795 u97 97) u103 103),Z2693,Z3716⟩,⟨Z1039,Z2067,Z2897,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3928 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z2115 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R (R Z4112 u39 39) u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1282 u81 81),Z2269,(R u63 Z3268 63)⟩,⟨(R u15 Z622 15),Z1502,Z2525,Z3581⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),Z1872,Z2745,Z3787⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,Z1184,(R u98 Z2157 98),Z2992⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,Z1343,Z2313,Z3333⟩,⟨(R Z665 u79 79),Z1620,Z2630,Z3617⟩,⟨Z953,(R u34 Z1922 34),(R Z2778 u50 50),Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,Z2198,Z3087⟩,⟨(R u15 Z531 15),Z1398,(R u48 Z2342 48),Z3452⟩,⟨(R Z722 u94 94),(R u98 Z1739 98),Z2665,Z3665⟩,⟨(R u82 Z999 82),(R u48 Z2029 48),Z2859,Z3861⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4064,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1247,(R u48 Z2228 48),(R Z3198 u61 61)⟩,⟨Z593,Z1453,(R Z2381 u112 112),Z3500⟩,⟨(R u48 Z793 48),(R u34 Z1802 34),(R Z2699 u114 114),Z3733⟩,⟨(R Z1048 u17 17),Z2077,(R Z2907 u128 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1141 7),(R u34 Z2122 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),Z2283,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u15 Z632 15),Z1507,Z2594,Z3589⟩,⟨Z926,Z1887,(R Z2751 u125 125),Z3793⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3960,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,(R u98 Z2163 98),Z2998⟩,⟨⟨(R Z510 u66 66),Z4158,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2324,Z3341⟩,⟨(R Z670 u79 79),(R Z1631 u31 31),(R Z2641 u123 123),Z3632⟩,⟨Z963,(R u98 Z1937 98),Z2787,Z3830⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2205,(R Z3094 u59 59)⟩,⟨Z542,Z1403,Z2354,Z3462⟩,⟨(R u15 (R u7 Z735 7) 15),Z1756,Z2679,Z3689⟩,⟨(R u82 Z1012 82),Z2053,Z2878,Z3874⟩⟩,⟨⟨⟨Z393,Z4073,Z393,Z393⟩,(R Z1256 u17 17),(R u48 Z2235 48),Z3220⟩,⟨Z604,(R (R Z1469 u31 31) u61 61),(R u48 Z2448 48),Z3524⟩,⟨Z814,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3749⟩,⟨Z1069,(R Z2088 u33 33),Z2912,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2096,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z402 u71 71),Z4078,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1265,Z2247,(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z615 u92 92),(R (R Z1494 u94 94) u95 95),(R u48 (R Z2459 u47 47) 48),Z3559⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1837 98),Z2729,Z3761⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3944,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1168,(R u34 Z2135 34),Z2971⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3319⟩,⟨Z650,Z1515,(R (R Z2616 u55 55) u59 59),Z3602⟩,⟨(R Z940 u17 17),Z1905,Z2757,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4030,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1199,Z2179,Z3010⟩,⟨⟨(R u15 Z519 15),Z4163,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1388 u92 92) u95 95),Z2329,Z3422⟩,⟨Z698,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2647,Z3641⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R u127 Z2834 127),Z3842⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,(R Z1232 u86 86),(R Z2217 u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z558,Z1412,Z2365,Z3488⟩,⟨(R u48 (R u15 Z781 15) 48),Z1781,Z2690,Z3703⟩,⟨Z1032,(R (R Z2062 u103 103) u112 112),Z2886,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1089 18),Z2109,Z2947⟩,⟨⟨(R u1 Z408 1),(R (R Z4109 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,Z2258,(R u63 Z3265 63)⟩,⟨(R u15 Z619 15),(R (R Z1498 u94 94) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3575⟩,⟨(R u18 Z891 18),Z1850,Z2736,Z3765⟩⟩,⟨⟨⟨Z176,Z3950,Z176,Z176⟩,(R (R Z1180 u71 71) u95 95),(R u98 Z2151 98),(R Z2989 u50 50)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R u82 Z1334 82),Z2306,Z3325⟩,⟨Z654,Z1526,Z2623,Z3614⟩,⟨Z950,(R u34 Z1916 34),Z2768,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R (R Z2195 u47 47) u59 59),Z3071⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2333 48),Z3445⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3651⟩,⟨(R u18 Z983 18),(R u48 Z2025 48),(R u127 Z2847 127),Z3854⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4061,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1239,(R Z2222 u123 123),Z3195⟩,⟨Z565,Z1420,(R Z2377 u112 112),Z3495⟩,⟨(R u15 Z785 15),Z1799,(R Z2694 u114 114),Z3719⟩,⟨Z1043,Z2070,Z2898,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R Z2116 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),(R (R Z4113 u39 39) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u81 81),(R Z2271 u112 112),(R u63 Z3269 63)⟩,⟨Z628,Z1503,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3582⟩,⟨Z917,(R (R Z1874 u33 33) u39 39),(R Z2747 u125 125),Z3789⟩⟩,⟨⟨⟨Z186,Z3957,Z186,Z186⟩,Z1186,(R u98 Z2158 98),Z2994⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,Z1344,Z2315,Z3335⟩,⟨(R Z666 u79 79),(R Z1628 u31 31),Z2632,Z3618⟩,⟨Z960,(R u34 Z1924 34),(R Z2779 u50 50),Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2200,Z3091⟩,⟨Z532,Z1399,(R u48 Z2343 48),Z3456⟩,⟨(R Z723 u94 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3666⟩,⟨(R u82 Z1000 82),Z2030,Z2871,Z3866⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z4067 u39 39) u103 103),(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1248,(R u48 Z2229 48),(R Z3199 u61 61)⟩,⟨Z595,Z1455,(R u127 Z2420 127),Z3505⟩,⟨(R u48 Z795 48),(R u34 Z1810 34),Z2700,Z3735⟩,⟨Z1063,Z2080,(R Z2909 u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z2965⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),Z2285,(R u63 Z3273 63)⟩,⟨(R u15 Z633 15),Z1509,Z2597,Z3591⟩,⟨Z934,Z1888,(R Z2752 u125 125),Z3794⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4022 u39 39) u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1191,Z2166,Z3001⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),(R Z2325 u125 125),Z3375⟩,⟨Z671,(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z2642 u123 123),Z3633⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),Z2793,Z3831⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4048,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1228,Z2207,(R Z3096 u59 59)⟩,⟨Z546,Z1404,Z2361,Z3463⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1766,Z2680,Z3690⟩,⟨(R Z1021 u92 92),Z2056,(R Z2880 u55 55),Z3875⟩⟩,⟨⟨⟨Z395,Z4074,Z395,Z395⟩,(R Z1259 u17 17),(R u48 Z2236 48),(R (R Z3224 u125 125) u128 128)⟩,⟨Z609,(R (R Z1470 u31 31) u61 61),(R u48 Z2450 48),Z3525⟩,⟨Z815,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3756⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2089 u33 33),Z2920,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
