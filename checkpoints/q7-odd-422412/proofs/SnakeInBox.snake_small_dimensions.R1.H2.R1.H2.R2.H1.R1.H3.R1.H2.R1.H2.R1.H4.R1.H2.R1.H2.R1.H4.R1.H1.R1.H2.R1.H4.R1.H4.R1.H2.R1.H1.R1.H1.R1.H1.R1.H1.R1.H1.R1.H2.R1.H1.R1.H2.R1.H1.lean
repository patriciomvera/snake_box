import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 2113554) (lf 136903761928345) (lf 2113554) (lf 2113554)) (node (lf 121508719730829) (lf 68727060930637) (lf 121508719730829) (lf 121508719730829)) (node (lf 16308953267) (lf 139104597409980) (lf 16308953267) (lf 16308953267)) (node (lf 16980091037) (lf 3342691) (lf 16980091037) (lf 16980091037))) (node (node (lf 112160656171146) (lf 14967054545) (lf 112160656171146) (lf 112160656171146)) (node (lf 1319065) (lf 13577380161132188991536) (lf 1319065) (lf 1319065)) (node (lf 1396146674501828630) (lf 3449251) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 6912811079) (lf 3375481) (lf 6912811079) (lf 6912811079))) (node (node (lf 14161436819) (lf 1612345848116297766) (lf 14161436819) (lf 14161436819)) (node (lf 1400875) (lf 2007157) (lf 1400875) (lf 1400875)) (node (lf 136901614297241) (lf 3309861) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315496973) (lf 85772107743256) (lf 7315496973) (lf 7315496973))) (node (node (lf 7969822190145161576584) (lf 136905372803273) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 130853696258214) (lf 13872528070710125068344) (lf 130853696258214) (lf 130853696258214)) (node (lf 102816283967642) (lf 3440955) (lf 102816283967642) (lf 102816283967642)) (node (lf 1744981) (lf 136352327729216) (lf 1744981) (lf 1744981)))) (node (node (node (lf 9799024774) (lf 1810525) (lf 9799024774) (lf 9799024774)) (node (lf 8117414157133615890572) (lf 139104396091597) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515699) (lf 1958111) (lf 1515699) (lf 1515699)) (node (lf 11806492703664571351072) (lf 3359083) (lf 11806492703664571351072) (lf 11806492703664571351072))) (node (node (lf 14027202697) (lf 122060287901856) (lf 14027202697) (lf 14027202697)) (node (lf 19596148776) (lf 132507057660081) (lf 19596148776) (lf 19596148776)) (node (lf 101167352135830) (lf 3383707) (lf 101167352135830) (lf 101167352135830)) (node (lf 7047028807) (lf 3187075) (lf 7047028807) (lf 7047028807))) (node (node (lf 10537345173) (lf 1071984270166999238) (lf 10537345173) (lf 10537345173)) (node (lf 12550758539) (lf 139104933028083) (lf 12550758539) (lf 12550758539)) (node (lf 136902151184537) (lf 3162411) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906513101) (lf 136349643374616) (lf 15906513101) (lf 15906513101))) (node (node (lf 237595) (lf 1925227) (lf 237595) (lf 237595)) (node (lf 1450033) (lf 136905573990584) (lf 1450033) (lf 1450033)) (node (lf 68723839311931) (lf 3375425) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832804051) (lf 1966192) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 10268778631) (lf 16980353237) (lf 10268778631) (lf 10268778631)) (node (lf 2214830105) (lf 16175194347) (lf 2214830105) (lf 2214830105)) (node (lf 1548473) (lf 8658067521) (lf 1548473) (lf 1548473)) (node (lf 106115490054304) (lf 3375473) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1204243) (lf 194621209362531) (lf 1204243) (lf 1204243)) (node (lf 161635054714919) (lf 1085498367650955440) (lf 161635054714919) (lf 161635054714919)) (node (lf 35737953558569) (lf 3359007) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638077641) (lf 3539325) (lf 15638077641) (lf 15638077641))) (node (node (lf 3691175955) (lf 1908841) (lf 3691175955) (lf 3691175955)) (node (lf 3288703019) (lf 16980549875) (lf 3288703019) (lf 3288703019)) (node (lf 1414163272303001626) (lf 3277107) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1712333) (lf 1490998) (lf 1712333) (lf 1712333))) (node (node (lf 102814874558611) (lf 1630361895557480490) (lf 102814874558611) (lf 102814874558611)) (node (lf 16174817457) (lf 68727329366077) (lf 16174817457) (lf 16174817457)) (node (lf 11658900734477227884572) (lf 3178821) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1777753) (lf 128658296356966) (lf 1777753) (lf 1777753)))) (node (node (node (lf 13624369291) (lf 16980353181) (lf 13624369291) (lf 13624369291)) (node (lf 106113677893785) (lf 1958119) (lf 106113677893785) (lf 106113677893785)) (node (lf 2007229) (lf 3162371) (lf 2007229) (lf 2007229)) (node (lf 1679561) (lf 3359091) (lf 1679561) (lf 1679561))) (node (node (lf 12013723795) (lf 16242262243) (lf 12013723795) (lf 12013723795)) (node (lf 127005875298439) (lf 134156727894226) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524816023593) (lf 3522847) (lf 66524816023593) (lf 66524816023593)) (node (lf 630859) (lf 3441023) (lf 630859) (lf 630859))) (node (node (lf 119307280507017) (lf 66528037642281) (lf 119307280507017) (lf 119307280507017)) (node (lf 3288702989) (lf 16980549845) (lf 3288702989) (lf 3288702989)) (node (lf 102816351084699) (lf 3506487) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728595) (lf 1572928) (lf 1728595) (lf 1728595))) (node (node (lf 85837127663781805736280076) (lf 1941613) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 63225878470707) (lf 14020102025498287898684) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107357) (lf 3391835) (lf 12685107357) (lf 12685107357)) (node (lf 136903762026649) (lf 138554169589866) (lf 136903762026649) (lf 136903762026649))))) (node (node (node (node (lf 1138823) (lf 190221686292506) (lf 1138823) (lf 1138823)) (node (lf 6936696433977169445004) (lf 68727060930605) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16308986035) (lf 139104597278908) (lf 16308986035) (lf 16308986035)) (node (lf 35738222010417) (lf 3424615) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 11879424137) (lf 122060556402896) (lf 11879424137) (lf 11879424137)) (node (lf 12953329817) (lf 13577380161131920359472) (lf 12953329817) (lf 12953329817)) (node (lf 1396146674501730326) (lf 3482023) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 13423403142) (lf 3408249) (lf 13423403142) (lf 13423403142))) (node (node (lf 86321931657363) (lf 1612345298024710182) (lf 86321931657363) (lf 86321931657363)) (node (lf 58827831877675) (lf 68727597867123) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953526425) (lf 3326245) (lf 12953526425) (lf 12953526425)) (node (lf 14027432139) (lf 100065759117336) (lf 14027432139) (lf 14027432139))) (node (node (lf 7969822190145161560200) (lf 131957033582792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15973351594) (lf 13872528070709319761976) (lf 15973351594) (lf 15973351594)) (node (lf 1548349) (lf 3506491) (lf 1548349) (lf 1548349)) (node (lf 5704933397) (lf 138551351017536) (lf 5704933397) (lf 5704933397)))) (node (node (node (lf 11208417415) (lf 8389369941) (lf 11208417415) (lf 11208417415)) (node (lf 2214813719) (lf 131957302051020) (lf 2214813719) (lf 2214813719)) (node (lf 1548467) (lf 1949918) (lf 1548467) (lf 1548467)) (node (lf 11806492703664571285536) (lf 3391851) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 96767761809544) (lf 120960776274080) (lf 96767761809544) (lf 96767761809544)) (node (lf 1368103) (lf 1085498367919587536) (lf 1368103) (lf 1368103)) (node (lf 101167352037526) (lf 3375389) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027399367) (lf 3375485) (lf 14027399367) (lf 14027399367))) (node (node (lf 117108525703317) (lf 1071984270166999206) (lf 117108525703317) (lf 117108525703317)) (node (lf 15772115115) (lf 136905641320661) (lf 15772115115) (lf 15772115115)) (node (lf 1531963) (lf 3244331) (lf 1531963) (lf 1531963)) (node (lf 15906611405) (lf 105563585773596) (lf 15906611405) (lf 15906611405))) (node (node (lf 3959660571) (lf 1630362445917470794) (lf 3959660571) (lf 3959660571)) (node (lf 62126769446957) (lf 136904768684216) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723570860061) (lf 3408193) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443416787) (lf 1982578) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 13490135177) (lf 14832803997) (lf 13490135177) (lf 13490135177)) (node (lf 4362346525) (lf 1974511) (lf 4362346525) (lf 4362346525)) (node (lf 1515669) (lf 8658034801) (lf 1515669) (lf 1515669)) (node (lf 106115489988768) (lf 3408241) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 5570224147) (lf 133606435250403) (lf 5570224147) (lf 5570224147)) (node (lf 12282290311) (lf 1990771) (lf 12282290311) (lf 12282290311)) (node (lf 35737953558553) (lf 3408159) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027399305) (lf 3359103) (lf 14027399305) (lf 14027399305))) (node (node (lf 100615582834835) (lf 66528037642343) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009387) (lf 139104933028053) (lf 4094009387) (lf 4094009387)) (node (lf 1414163272302936090) (lf 3359031) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16174948553) (lf 128655075131446) (lf 16174948553) (lf 16174948553))) (node (node (lf 102814874558603) (lf 1071986469458690250) (lf 102814874558603) (lf 102814874558603)) (node (lf 1974449) (lf 14020102025498824900700) (lf 1974449) (lf 1974449)) (node (lf 12953559227) (lf 3293509) (lf 12953559227) (lf 12953559227)) (node (lf 66526426767385) (lf 136354877866086) (lf 66526426767385) (lf 66526426767385)))) (node (node (node (lf 13624500363) (lf 14967087321) (lf 13624500363) (lf 13624500363)) (node (lf 10805813401) (lf 1974385) (lf 10805813401) (lf 10805813401)) (node (lf 1499191) (lf 3187075) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 3391859) (lf 1745097) (lf 1745097))) (node (node (lf 14161207443) (lf 1892455) (lf 14161207443) (lf 14161207443)) (node (lf 126456052375686) (lf 134156727894194) (lf 126456052375686) (lf 126456052375686)) (node (lf 66524816023577) (lf 3178789) (lf 66524816023577) (lf 66524816023577)) (node (lf 876619) (lf 3473791) (lf 876619) (lf 876619))) (node (node (lf 6789122479188201341064) (lf 13282196226605859799080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7315234829) (lf 2039929) (lf 7315234829) (lf 7315234829)) (node (lf 103366643826858) (lf 3522871) (lf 103366643826858) (lf 103366643826858)) (node (lf 7718215763) (lf 126456722931776) (lf 7718215763) (lf 7718215763))) (node (node (lf 86322065875085) (lf 68727060930667) (lf 86322065875085) (lf 86322065875085)) (node (lf 1378133375436873746) (lf 139104664527037) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16980091067) (lf 3490139) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 138555109113976) (lf 16711885001) (lf 16711885001))))) (node (node (node (node (lf 1204359) (lf 190221686226970) (lf 1204359) (lf 1204359)) (node (lf 8117288054694580748428) (lf 139104396091627) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133603213631667) (lf 139104060407996) (lf 133603213631667) (lf 133603213631667)) (node (lf 11806208974138999439392) (lf 3457383) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 14026907785) (lf 122060556402848) (lf 14026907785) (lf 14026907785)) (node (lf 1581217) (lf 132507057856721) (lf 1581217) (lf 1581217)) (node (lf 1396146124410372118) (lf 3514795) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1646665) (lf 3424633) (lf 1646665) (lf 1646665))) (node (node (lf 10268876947) (lf 131407277777123) (lf 10268876947) (lf 10268876947)) (node (lf 163831125213227) (lf 68727329415253) (lf 163831125213227) (lf 163831125213227)) (node (lf 16711688377) (lf 3162407) (lf 16711688377) (lf 16711688377)) (node (lf 15906480331) (lf 105563317338136) (lf 15906480331) (lf 15906480331))) (node (node (lf 1269787) (lf 136355080093896) (lf 1269787) (lf 1269787)) (node (lf 15973351590) (lf 136905574121688) (lf 15973351590) (lf 15973351590)) (node (lf 35738222026797) (lf 3522875) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852433429) (lf 1884262) (lf 7852433429) (lf 7852433429)))) (node (node (node (lf 13355901063) (lf 8389369933) (lf 13355901063) (lf 13355901063)) (node (lf 157232310468630) (lf 138554371817676) (lf 157232310468630) (lf 157232310468630)) (node (lf 1466517) (lf 8658067577) (lf 1466517) (lf 1466517)) (node (lf 11806492703664302850080) (lf 3457387) (lf 11806492703664302850080) (lf 11806492703664302850080))) (node (node (lf 114359947853960) (lf 1859683) (lf 114359947853960) (lf 114359947853960)) (node (lf 56628540153895) (lf 1085498367919587504) (lf 56628540153895) (lf 56628540153895)) (node (lf 100617260679318) (lf 3391773) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638012103) (lf 3391869) (lf 15638012103) (lf 15638012103))) (node (node (lf 1237015) (lf 1071984270166769830) (lf 1237015) (lf 1237015)) (node (lf 15771984011) (lf 16712114419) (lf 15771984011) (lf 15771984011)) (node (lf 33539064487963) (lf 3309867) (lf 33539064487963) (lf 33539064487963)) (node (lf 1712209) (lf 1277980) (lf 1712209) (lf 1712209))) (node (node (lf 221203) (lf 1630362445917470762) (lf 221203) (lf 221203)) (node (lf 62126769446953) (lf 1121530463204868280) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311917) (lf 3522881) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443449557) (lf 2031736) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 109961364447366) (lf 16980353229) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362346521) (lf 16040943847) (lf 4362346521) (lf 4362346521)) (node (lf 2007225) (lf 8658034753) (lf 2007225) (lf 2007225)) (node (lf 106115221553312) (lf 3457393) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 5570453523) (lf 15705358563) (lf 5570453523) (lf 5570453523)) (node (lf 15503646887) (lf 1666395641519816786) (lf 15503646887) (lf 15503646887)) (node (lf 66524816023607) (lf 3440927) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638143177) (lf 3383707) (lf 15638143177) (lf 15638143177))) (node (node (lf 100615582834823) (lf 66527500755017) (lf 100615582834823) (lf 100615582834823)) (node (lf 7315234859) (lf 16980582645) (lf 7315234859) (lf 7315234859)) (node (lf 1414162721943142426) (lf 3408183) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1712329) (lf 136351656640566) (lf 1712329) (lf 1712329))) (node (node (lf 85772310036618) (lf 1071986469458690218) (lf 85772310036618) (lf 85772310036618)) (node (lf 16174817457) (lf 14020102025498824900668) (lf 16174817457) (lf 16174817457)) (node (lf 106115557187741) (lf 3342661) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711885013) (lf 138553901154406) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 10537246859) (lf 14967087313) (lf 10537246859) (lf 10537246859)) (node (lf 1319069) (lf 62129722695729) (lf 1319069) (lf 1319069)) (node (lf 31339772796967) (lf 3293443) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745101) (lf 3424627) (lf 1745101) (lf 1745101))) (node (node (lf 12013756563) (lf 57731273482279) (lf 12013756563) (lf 12013756563)) (node (lf 3288670247) (lf 134156727763122) (lf 3288670247) (lf 3288670247)) (node (lf 12416639129) (lf 3227941) (lf 12416639129) (lf 12416639129)) (node (lf 13691871370) (lf 3506559) (lf 13691871370) (lf 13691871370))) (node (node (lf 7969714099905612644488) (lf 136905372803303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879669927) (lf 13872528070710125199448) (lf 11879669927) (lf 11879669927)) (node (lf 103366643826842) (lf 3359035) (lf 103366643826842) (lf 103366643826842)) (node (lf 7718199315) (lf 128655746220096) (lf 7718199315) (lf 7718199315))) (node (node (lf 121506572230797) (lf 68726792478797) (lf 121506572230797) (lf 121506572230797)) (node (lf 1378164161762451474) (lf 139104127525053) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 12953559197) (lf 3318163) (lf 12953559197) (lf 12953559197)) (lf 14564270233)))) (node (node (node (node (lf 1204363) (lf 190221015138330) (lf 1204363) (lf 1204363)) (node (lf 8117414157133615939732) (lf 132507057873101) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 133603213598867) (lf 3129472) (lf 133603213598867) (lf 133603213598867)) (node (lf 11806492703664571351088) (lf 3342697) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 14027202701) (lf 122060556337312) (lf 14027202701) (lf 14027202701)) (node (lf 368681) (lf 132507057856689) (lf 368681) (lf 368681)) (node (lf 101167352135846) (lf 3547567) (lf 101167352135846) (lf 101167352135846)) (node (lf 5973286983) (lf 3449251) (lf 5973286983) (lf 5973286983))) (node (node (lf 10537312403) (lf 128108608643239) (lf 10537312403) (lf 10537312403)) (node (lf 163834346438699) (lf 68727597867093) (lf 163834346438699) (lf 163834346438699)) (node (lf 16711622809) (lf 3309863) (lf 16711622809) (lf 16711622809)) (node (lf 14832771277) (lf 1245208) (lf 14832771277) (lf 14832771277))) (node (node (lf 3959660571) (lf 136355549880520) (lf 3959660571) (lf 3959660571)) (node (lf 15973302438) (lf 136905574121656) (lf 15973302438) (lf 15973302438)) (node (lf 35738222026781) (lf 3277117) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564368595) (lf 1917034) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 13356032135) (lf 8389369885) (lf 13356032135) (lf 13356032135)) (node (lf 1318945) (lf 138554573168844) (lf 1318945) (lf 1318945)) (node (lf 2007219) (lf 8658067569) (lf 2007219) (lf 2007219)) (node (lf 106115490054320) (lf 3285391) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 114361021759628) (lf 63229100089443) (lf 114361021759628) (lf 114361021759628)) (node (lf 161631833489447) (lf 1085498367919390896) (lf 161631833489447) (lf 161631833489447)) (node (lf 1515577) (lf 3490077) (lf 1515577) (lf 1515577)) (node (lf 14564335817) (lf 3416479) (lf 14564335817) (lf 14564335817))) (node (node (lf 3691192343) (lf 1071983720075411622) (lf 3691192343) (lf 3691192343)) (node (lf 128655344099466) (lf 139104664576213) (lf 128655344099466) (lf 128655344099466)) (node (lf 1414163272303001642) (lf 3162419) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16174948557) (lf 105565330604086) (lf 16174948557) (lf 16174948557))) (node (node (lf 483355) (lf 1630362445917274154) (lf 483355) (lf 483355)) (node (lf 1581233) (lf 2072701) (lf 1581233) (lf 1581233)) (node (lf 68723839311901) (lf 3547567) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443482325) (lf 2064508) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 11476885643) (lf 14832738461) (lf 11476885643) (lf 11476885643)) (node (lf 10805813401) (lf 1958123) (lf 10805813401) (lf 10805813401)) (node (lf 1548437) (lf 8657969217) (lf 1548437) (lf 1548437)) (node (lf 178126521466952) (lf 3482023) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 10403111059) (lf 16242229475) (lf 10403111059) (lf 10403111059)) (node (lf 15503515783) (lf 1666395641519816754) (lf 15503515783) (lf 15503515783)) (node (lf 66524279136281) (lf 3490079) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638012041) (lf 3408255) (lf 15638012041) (lf 15638012041))) (node (node (lf 100065692762246) (lf 66527500754985) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094042157) (lf 16712114389) (lf 4094042157) (lf 4094042157)) (node (lf 103916399583387) (lf 3424567) (lf 103916399583387) (lf 103916399583387)) (node (lf 1974481) (lf 1523770) (lf 1974481) (lf 1974481))) (node (node (lf 85837127663781805736280084) (lf 1071985919098699946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466419) (lf 14020102025498824769596) (lf 1466419) (lf 1466419)) (node (lf 139101174472891) (lf 3359067) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368537) (lf 136355146301546) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 13758603405) (lf 14967087265) (lf 13758603405) (lf 13758603405)) (node (lf 12953329821) (lf 13577380161132188991568) (lf 12953329821) (lf 12953329821)) (node (lf 1396146674501828646) (lf 3350935) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14228750536) (lf 3252619) (lf 14228750536) (lf 14228750536))) (node (node (lf 14161240211) (lf 1612345848116297798) (lf 14161240211) (lf 14161240211)) (node (lf 3825606697) (lf 133605831098546) (lf 3825606697) (lf 3825606697)) (node (lf 16711622839) (lf 3260709) (lf 16711622839) (lf 16711622839)) (node (lf 6241787981) (lf 3539327) (lf 6241787981) (lf 6241787981))) (node (node (lf 7969822190145161576596) (lf 132506789404873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11812552870) (lf 13872528070710125199416) (lf 11812552870) (lf 11812552870)) (node (lf 103366643761306) (lf 3391803) (lf 103366643761306) (lf 103366643761306)) (node (lf 14228807826) (lf 131954281152576) (lf 14228807826) (lf 14228807826))) (node (node (lf 121506572181645) (lf 68726792478765) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550856883) (lf 139104597410012) (lf 12550856883) (lf 12550856883)) (node (lf 16980123837) (lf 3514795) (lf 16980123837) (lf 16980123837)) (lf 16711884953)))))
set_option maxRecDepth 65536 in
private def p2441957 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2198c3b50661 0x1bc04643fd876a 0xdb6193836c87ff 0x9221d2c3a70749) (w 0x94c16e44018466 0xca41d9830685bb 0x10161da83b28807 0xd021aec3b506b9)) (q (w 0x65c054837306fa 0xe16191838486e7 0xc1c202c4050741 0x4a216ec2dd080f) (w 0x32c0734409825e 0xef61de83068817 0x10361838327077d 0x41c00443398672))) (q (q (w 0xcec1d4834e881f 0x61a07ec0a901fa 0xd741b4434f82d2 0x104e13082e48823) (w 0xd5a194c3290755 0xed41bb43218642 0xd7e1d7835e86af 0xd6a1bbc3b9060d)) (q (w 0x8440cf43b9881a 0xed41a9440d842a 0x48c20ac36906a7 0x10661908334882f) (w 0xf641e8813507d9 0x10761d783ac8837 0xf5a192c325066d 0xc7c1a1433782e6)))) (q (q (q (w 0xb34174431f8152 0x57400b815a8687 0x1086078818e883f 0xaea1aac35f06a9) (w 0x8cc13a44238592 0x109e05a80e4884b 0xf921bcc3af06f1 0x932214c3e904ba)) (q (w 0x39a126c0b50532 0xff41d940e7816a 0x9921d9c3070316 0xff615782ad0362) (w 0x6d60d781b50561 0xa3a191c3230729 0xed41c4442b8392 0xed607480e48713))) (q (q (w 0xd841cec3a70739 0x10be13c82ac885b 0x572194c3290731 0xe8a1ccc1090222) (w 0x10440a843a3883a 0x10c61d483188823 0x10ce05480010676 0x62a1cdc3af0735)) (q (w 0xc64000443586d2 0x10741c943198636 0x53c1aa81248637 0x4cc09a83c886ab) (w 0xc9e19383648727 0x9da1b2c2c305ed 0x9d21e4c0170032 0x32c0714437850a))))) (q (q (q (q (w 0x10ee14282fe8873 0xc0a20ac4150241 0xe5c1c6443d8582 0xc1408c82fe871b) (w 0xe2e1d7838a887f 0xf82220c27b05f1 0xe9c1c14137826e 0x7ee0fd819e8707)) (q (w 0xe9e172811505d5 0x64a1f0c25105d5 0xdc2221c1950222 0xdc60cb80010862) (w 0x10c614c82970469 0x4b2222c1d3033d 0x4bc0934447820a 0x112e03583cc8893))) (q (q (w 0x10920f7c1ef0571 0x36c1b94425852a 0xbe409c81e50382 0x62403b807905ee) (w 0x36e1b4832b0756 0xb820e0c105057d 0x7961618307080a 0xdc2170c379076d)) (q (w 0x1a406d41b98372 0x36e18a809302de 0xcae188816f0311 0xc1a1b8c27b04d5) (w 0xe5e1cb83bb8776 0x10160fe81f7033d 0x11120fdc1f503f5 0x1a410241cf839e)))) (q (q (q (w 0x4640ad44458376 0x19c046444d821e 0xee61dc8120889f 0x482228c3390119) (w 0xc1a20cc08d0832 0xeb41d783b7876e 0x65e1ba8196875b 0x8a2152c2a505c9)) (q (w 0xc9c1df43758142 0x556183815508a7 0x6421adc36f06b5 0xe5c1ca436f8146) (w 0x72c0e48222872b 0xe5e129823e8447 0x924125800f0345 0x115e037815288ab))) (q (q (w 0xb222cc25d05c9 0x1bc102445b8022 0xdee1bf837a88bb 0x6f2229c453060d) (w 0x6e13a82730036 0x80a22fc45302a1 0x632170c30705c2 0xc7400044618266)) (q (w 0xc7619d80a88003 0x2a219dc33d0151 0xd04054433d867e 0xc1e1df83068153) (w 0xcba196c3af0659 0xea41a2432f86fe 0xd061d48348867f 0xcf219dc39f0675)))))) (q (q (q (q (q (w 0xdf4000433d871e 0xd16188834e8003 0x542020c04103bd 0x60c16f434986be) (w 0x10602082ba869f 0x95612a825706e5 0xcca12bc40306d1 0x7a40f743498692)) (q (w 0xaec0f582be83df 0xdf6036800083d7 0x11121bfc16d063d 0xec0ef438f841e) (w 0xea605c812a873f 0x85c0e8809d044d 0xc6e18d82f4813b 0xaf21d7c2570319))) (q (q (w 0x7740dc43bf83b2 0x118e12b8188888b 0x1062232c279055d 0xde4103441981f2) (w 0xa041b94467876e 0xa2c17f42818506 0x5a41d9437385a6 0x19407b815c88d3)) (q (w 0x11b6037820688d7 0x96415180bf05bd 0xbce13d82f284b3 0xab207ac0f50325) (w 0x1002237c2af0362 0xb0c1794295852a 0x93c0d6824a85e7 0x584085815e835b)))) (q (q (q (w 0x11c6039815e8803 0x36a236c1bb08d9 0x3b40c340db841e 0xbdc16382810272) (w 0x414093413985f2 0x11ce0978188830f 0x11d609681090255 0x67a23bc261033d)) (q (w 0x6520fcc20103f2 0xa1c15542018292 0xb540bd830288f3 0xe9e0d883a688f7) (w 0xd0618e83410189 0x11f60bc80ff02b9 0xb20edc1db0889 0x73c23c4445811e))) (q (q (w 0x11ce239812888f3 0xea223fc04f0119 0x4140ae43a980aa 0xb3408182bc8903) (w 0x71e0e382ae8907 0x67a020c0410571 0xdcc0cf4485850e 0x3ac076831e86e7)) (q (w 0x94407482a0890f 0xd4407d4489831e 0xd46207815c81f7 0xbb2207c2d505d1) (w 0x464173448b85aa 0x123e060826c891b 0x80a248c2c70501 0x4ec1ea406b80d6))))) (q (q (q (q (w 0x124e12b834487ab 0x54c24ac0c101c5 0x85c109819e892f 0x100c0b384348933) (w 0x126e1088304886b 0xae60f681e70571 0x38a24ec24701c9 0x32c0af449f81e6)) (q (w 0x128e0f381de8943 0x3f2252c10b0605 0x11e40fd4035806a 0x3cc07240fd83ea) (w 0x79e0f3839e83eb 0x9dc13a81c50379 0x5f40a18190837b 0xe7e083815c82fb))) (q (q (w 0x11e0238071010d 0x11e608182cd0575 0x129e0af803d02b5 0x2220bc4170319) (w 0xa4c07144a98072 0x4ae05a812a8957 0x12b61f480f101c5 0xa8220bc133082d)) (q (w 0xba412882c10636 0x3e408f431b85d6 0x12c60878300895f 0x12121d1c3a305e9) (w 0x98415541b5836a 0x12ce08482e8890b 0x71613a81c504ed 0xaec25982b90081)))) (q (q (q (w 0x71414782748573 0x314000834c851f 0xe8e1d182de818b 0x382259c1150575) (w 0x72414644b58526 0x68a0e4c2ad0562 0x4440ad41ad835a 0x12e601f82bc896f)) (q (w 0x12da0f4c1e903bd 0x10c415d44b78212 0x12f60e782b08977 0xc020dec2970379) (w 0x72c14544bf8592 0xc0c18080cb0397 0x6f2260c115096e 0xa5c20541bd8196))) (q (q (w 0xefa261c00b0817 0x12e41cf43bf8582 0xc040e58302873f 0x5cc26081908397) (w 0x2de05b80e48973 0x7460e881d5033d 0xc24260c00b01c9 0x126e24d81ce898b)) (q (w 0x464226801702b9 0x94c15044c7821e 0x132e20683048993 0x133616a817b0601) (w 0x67a267c2610819 0x99a268c28704be 0x6ec1fc42678362 0x1356087812689a7))))))) (q (q (q (q (q (q (w 0xbd2073c29901cd 0xa6418543298652 0x136614b830a89af 0x72417381ed0369) (w 0x24423f41b585d6 0x5260a4836e83db 0x5740af80c90951 0x12a6024806288ff)) (q (w 0x5f20dbc1b700c5 0x5e402340998132 0x5f61868364808f 0x3f21b2c30f0881) (w 0xc4c16e40fd8522 0x79618681e485bb 0xc6a12cc31304b1 0x41c1cf431b861e))) (q (q (w 0xbce18982f2820f 0xa321cfc31108d1 0xa4c18541998332 0x33e06780e2851b) (w 0xafa0ccc19904c9 0x9741734441807e 0x136e10c830288d3 0xfba0d6c1ad049d)) (q (w 0x9c226ec3eb0586 0xa4c21c44df8376 0x138e01b815c89c3 0xd02272c1050965) (w 0xcf41b340d381a6 0x57c00c80748683 0xa4c24f4019894e 0x127e07f816086cf)))) (q (q (q (w 0x4a2253c10502b5 0x139e08281870016 0x13a600580ff0251 0xbd407b816302b5) (w 0x6c40d782ea89d7 0x6c614b8276835f 0x5f20ccc1990391 0xbda0bec30d075a)) (q (w 0xdec1d58203077e 0xbd2101c3bd0806 0x3e4090427788ca 0x3e419482b6877f) (w 0x572194c31102d2 0xda409c446582f6 0xc341db8403083a 0x13be0bf842089db))) (q (q (w 0x13ba278c2c905cd 0xa4421b44ef828a 0x10de02783c68523 0x2ee05d8003019d) (w 0xeea067c43707a1 0x19c0f64437861e 0x4cc04a818889e7 0x31e063814e89eb)) (q (w 0x46426384e30011 0x45409381290016 0x19c22f414f821e 0x124e1888492898f) (w 0x64a09ac135075d 0x13e605284f781de 0x59c1f784db0799 0x33c20c44db82d2))))) (q (q (q (q (w 0x101c16f441987a2 0x13ee20d8188880f 0x12bc06380a70161 0x29e1ae835301f2) (w 0x902058c0710011 0xa7a057c253015e 0x124409c8197037e 0xb8c16381a7090e)) (q (w 0x10741d2839705be 0xddc191838506da 0x3b421b8307076e 0x9b209cc25302d2) (w 0xd7c22b41a7871a 0x7fc17441bf876e 0x5a418881be858f 0xbd2171c0c107b2))) (q (q (w 0xb8c1eb4323875a 0xac4074834485c7 0xa541d881ab06da 0xb040cf84d105ea) (w 0x9e414382bb03d6 0x5a418884250466 0x82c12a8240850f 0x12d410180ab041a)) (q (w 0xe1407480d100de 0x8b41dd8493037e 0xa1c1f283ed0576 0x3461888169052e) (w 0xb7c17a8251085d 0x124c1d083ab01d2 0xc4406882c10806 0x3461f6829702d2)))) (q (q (q (w 0xf9418881390925 0xfa4147822d0466 0xbbc1f6841b01a2 0xba2068c29707b2) (w 0xf1c0ff8139828e 0x5a4201836909ea 0x3a413b41bf8622 0x73c20184930756)) (q (w 0xc440df82c10596 0xd0a105c29702d2 0x4bc09983c703fe 0x7fc115420b8416) (w 0xf1c047820903a2 0xeac27a818905ee 0xb04165840306d2 0x6fe0b48311037e))) (q (q (w 0xd2c120811d018d 0xa0c13a833b045a 0xc9c1c282f504f2 0x100c18383bb0756) (w 0x94409881690622 0x7fc17482eb0582 0x6fc0978133078e 0xa5c1f2820b07d2)) (q (w 0xb0419141bf87ce 0x8cc13c82b90417 0xf4406881bf084a 0xf9c1ec81690622) (w 0x6fe07480e281a3 0xd6c257420d8926 0xd1c1a680a684ab 0xd4c1df80510002)))))) (q (q (q (q (q (w 0x8f412a83b08003 0x13741d182f50652 0xc4417783ed0836 0xf441f583d902d2) (w 0x8f61888402814f 0xb941d382a504c5 0x23c16082090456 0xeac0c482f505f2)) (q (w 0xc440fd823d06d2 0xba211ec27902d2 0x4cc1e381f90416 0x9e4053823d025e) (w 0xf9411b81c504ea 0xf640b4831107a2 0x117c04583b8814f 0x4045c3690312))) (q (q (w 0x3e41ec81690622 0x31a000c3d107d6 0x8b41a582b7085a 0x9e414182750676) (w 0xb0420183ab05ea 0x7fc17582e90852 0x106c0988133078e 0x29c11d8001025e)) (q (w 0xf9c1ec81690622 0x3441e883eb01f2 0x742000c3e7052e 0x101411482250426) (w 0x764236409d813a 0xc441db8379057e 0x29e1ec8269046a 0xf32063c2990419)))) (q (q (q (w 0x6ec1b840d1813a 0xe041c48231038b 0xc6c17a84870756 0xbac160842904f6) (w 0x4cc1e381ff05d2 0x8ec063812f0836 0xc441e882b3014e 0x600083d902d2)) (q (w 0xc44053c06f08bd 0xf641f580f902d2 0x100c04540c787a2 0xb8c00080c68117) (w 0x24c068400187ae 0x31e04a83c7011e 0x77a068c0170011 0x3420efc2bf03d6))) (q (q (w 0xde01b80e30982 0x34604f80f507d1 0xc3c0ec81bb08cd 0xa5c1f482bf07ce) (w 0x1bc18582930862 0x76604c80ce81eb 0x28c0f5c0ef0885 0xce4105c3ff019e)) (q (w 0x83418784ac841b 0xccc1af81530182 0x3d4184806f0416 0xce40ec83fe81eb) (w 0x82c18780d08417 0x3d40b1816b079a 0x3d6229849681a3 0x3461eb80d10001))))) (q (q (q (q (w 0x125a105c0ab01c1 0x28c100420d864e 0xc9407883ff019e 0xc3c1b183ed07d2) (w 0x1bc0538151061a 0xc3c21083e88453 0x33c20c8451025e 0x58c0b583cd0132)) (q (w 0xf4407c806f0452 0x37e05580de8453 0x8a61eb822907d5 0x39406080ab06a9) (w 0x344114423181c6 0x23c22140d18002 0x6068800101de 0xfb4033830d08bd))) (q (q (w 0xf5c04c8201079a 0x29a068c19302c6 0x5a4188800101ee 0x232100c3d707b2) (w 0x642114c06f0692 0x58c11441098212 0x26404f80cf0212 0x80400080f707ae)) (q (w 0x28c08581088477 0x5ac1008229019e 0x3dc1eb823b079a 0x33c090416b8002) (w 0xf1a04cc3d10132 0x2641e6809101a2 0x1bc0a883610642 0x4240ca8163025e)))) (q (q (q (w 0xf5c0b5808f01de 0x6100800101ee 0x86404cc2d10605 0x34600083ef0302) (w 0x5ae000809907dd 0x4d20cac253080d 0x8061f68135862a 0x3a417f82a709e2)) (q (w 0x6dc155422985a2 0xbf420681d303fa 0x6de08b81110452 0x6dc1f483170869) (w 0x28407482d10976 0xfbc1ec80d1079a 0x6de1eb83d10002 0x117402881e30371))) (q (q (w 0x1dc0d2844f00d6 0xcc41ab832d081a 0x62c104836906d6 0x3cc1f483170132) (w 0xfbc1e880e9036e 0x19c1ec81670002 0x1ae1eb80d1079a 0xc1a03bc16701e9)) (q (w 0x8341a183ed062a 0xbfc14484050222 0xf640b3800107de 0xa4c1eb83cd00ce) (w 0xbec0e782ae836f 0xfbc14981b7059e 0x19c07a41b78002 0xa140e3843a8373)))))))) (q (q (q (q (q (q (q (w 0x974174823503f2 0x106c27882c90846 0x11bc20641c7825e 0x1ac14981b705fa) (w 0x6de00083ef01a2 0xf34033807707b1 0x46425d407787ae 0x6dc1f4831700ee)) (q (w 0x1de03580d107b2 0xa1407284590175 0xfb416484bf03fe 0xa4c0e38463062a) (w 0x2ee00083ef07b2 0xb041f6841b0329 0xa6425d842307ca 0xfa418b81b90862))) (q (q (w 0x59c03580770176 0xfbc1eb80d1079a 0xffa035c3d90002 0xc540c683690662) (w 0x60418182c907da 0xf4409983ef0432 0xcc40f6407781d2 0x59c033818506d2)) (q (w 0x4cc0748077079a 0x4cc231407787a2 0xfba05dc3d1078e 0xee2068c0010302) (w 0x2ec0a6c451029a 0xc0c16483ed062a 0x4cc1f7821901a2 0x1ac1e380cf07a2)))) (q (q (q (w 0x2ee1eb800107b2 0xfa406080ab0969 0x13d418b81530246 0xcc41af832106d2) (w 0x7b40998333066a 0x2ec1e6816700ce 0x1ac1e380cf00ee 0xf6400083d107ae)) (q (w 0x1de0c0809880d7 0x33c0a6825709e9 0x2661e883c70266 0x126a05dc3b307b1) (w 0x7fc11581810552 0xc5418b83ed07d2 0x3a41ec809b0176 0x14602883188177))) (q (q (w 0x634098831d07fe 0xef4183832506da 0x136c16c81ce81a3 0xfb41f481ff0456) (w 0x26c0688315062e 0xfbc1e8816302ca 0xfbc05d80e907b2 0x2ee0c083028137)) (q (w 0xf441f580f9014d 0xc5416a83ec81a3 0xf6405d80d1029b 0x3461eb800107de) (w 0x596037849502a9 0x8bc185829907c9 0xf9c14b8164832b 0xc240b241b7832a))))) (q (q (q (q (w 0xedc1cd82b7036e 0xfac07c83030582 0xc0c0a6816307a2 0xf5c1ec800107de) (w 0xf5c04d80d102c6 0x131a04dc06b0002 0x59c1e883eb01f2 0x75c115414d87b2)) (q (w 0xfa40ff80a102cb 0x6de18a831707da 0xf6404d83cd029a 0x22a04dc3d700d6) (w 0xf641e883d70836 0xb2405d414d81ee 0x26c1f780d1029a 0x131c1e640bb8002))) (q (q (w 0xf5c04d80f70176 0xc0a05dc3d9036e 0x2ec0b180d1821e 0x26e00083ef0136) (w 0x3dc07c806b07d5 0x61205dc3d107ae 0x4cc06780e9082a 0x8c20a6c3d1078e)) (q (w 0x26418b83e90526 0x2661e880cf029a 0x58c1f780d100d5 0x2ec04d83d90132) (w 0xffa035c3d70002 0xfac1df8359064a 0xf1c067813300d6 0xf641e883d70136)))) (q (q (q (w 0x266033841080d7 0x10340ff82610915 0xc5c097841b07d2 0xf64074818b030a) (w 0xc74028844e8137 0xcbc192807901b2 0x624098815106c6 0x8241ec83d10316)) (q (w 0x98425e407980ce 0xfa420682110526 0x1e418a831707da 0x8641e680990136) (w 0x8641e6407987b2 0x1e61ec807902ce 0x59c033834909e5 0x1e41e38219079a))) (q (q (w 0xf441eb80bb00d6 0x19e1ec800107de 0xf4407c807707d5 0xf5c04983cd0432) (w 0xf64033800107de 0x1ac04583d080d7 0x8aa035c3d707b2 0xb1c0ff82d303a2)) (q (w 0x59203bc12f0836 0xc5c1f683e903fe 0x58c0b54079862a 0x86403b807900d6) (w 0x2541e38093079a 0xfbc033808f07b2 0x8c044408b8002 0x134024811500b6)))))) (q (q (q (q (q (w 0x1e404983cd0772 0x8e0478095078e 0xd6c060820b095d 0x3e4011830702aa) (w 0x58c26d808b07d6 0x1bc03b807900d6 0xf1c1e683090432 0x23c04a8093018e)) (q (w 0xfbc1e883d700ce 0x742011c3d90002 0x16e112822703ee 0xf5a033c14306dd) (w 0x5fc27c406b81ea 0x6011800107de 0x90412181a904b5 0x6740f783728047))) (q (q (w 0x86418240778336 0x454088830080f3 0x26623784ca8117 0x9c204dc0530011) (w 0x2ee11783b70716 0x49a068c06f092d 0x34206cc10b0222 0xe7c1db80e906be)) (q (w 0xf5c1f781690622 0x30c01a40d187b2 0x3d201ac15302a2 0x1aa061c18b01d2) (w 0x100c1b4818b01d2 0x1bc1ec83ed062a 0x3041b3406b87ae 0x6ec1db838b04de)))) (q (q (q (w 0x3d613c828507ce 0xc54129834f0991 0x1144026847481f3 0xfa407c83e5016a) (w 0xe841c8800101ea 0x1bc1f683150806 0xc1413c84db0582 0xf5c0b383cd0432)) (q (w 0x1ac0b180d107b2 0x100c1b480c280d7 0x30e1eb806f07b2 0xba417582d308ed) (w 0x3d614481fb027e 0x10616480770081 0x30c0b182d509b5 0x1ac06883d907ae))) (q (q (w 0x103410d841280ef 0xfa407a82d505fe 0xf640008077062e 0x1ae035830b01a2) (w 0xda407b804d08e5 0x420180a708a2 0xf5c03781690622 0x1e2037c3ef07b2)) (q (w 0x58c1e6807784f2 0xecc1c884350542 0xa641f2840304a6 0xa4c1f483ed062a) (w 0xf5c037806b07b2 0xf3403b826a80f3 0xecc21a838b02c6 0xfac0dd8195076e))))) (q (q (q (q (w 0xfa402083e7062e 0xc241498431052e 0x1ac1ec83d700f2 0xd4103407780de) (w 0x274057844b045e 0xf1c18e80a1067e 0x408d81890276 0x1dc07580ed0612)) (q (w 0xef41bd8307064e 0xf5c03583770706 0x10f201ac3d9062a 0x60c1e682df0432) (w 0xe8401a816302ce 0xf9c12981bb06d2 0xa5c1f483e50806 0x1bc03582930532))) (q (q (w 0xfb418a807707ae 0x37c120403587b2 0xe0c060826b053a 0xedc1bb80bb0716) (w 0xc5c1f581bb032a 0xfa402083e507ce 0xa4c2188299052e 0x1dc01a80e90612)) (q (w 0xd6037806b07b2 0xf62020c0a100b5 0x99202dc035018e 0x7f407982b1084e) (w 0x2541e3800103fe 0x1ae01a83d903ae 0x4c037c13d0951 0x8ac1098217033e)))) (q (q (q (w 0xf341e381d700d6 0x23c0008093012a 0xb2035c3d9006a 0x224085812900b2) (w 0x101400f813d0092 0xa403740598456 0xf5c09784928053 0x9401b808480df)) (q (w 0x1bc01bc05f00c6 0x8840e8804b0052 0xfbc047800100b2 0x2541e38093079a) (w 0xa61ec803500b6 0x744025813d006d 0xa407480590442 0x24c1e6808f0002))) (q (q (w 0xd402d8095078e 0x13b41f6402987b2 0xb201bc3ef02d2 0xdc0a0806300fe) (w 0x82403583e907ae 0x67c00981a5043a 0xa410d82170426 0x24c1e68095078e)) (q (w 0xd404783d900b6 0x16400040298002 0xf1c04983cd011e 0xde1ec8035012a) (w 0x18c01281810111 0x8840e8804b027a 0x2541e683c7006e 0xf64000805b0126))))))) (q (q (q (q (q (q (w 0x960148035011e 0x9410c80930799 0x9601a83d90052 0xf640128309018d) (w 0x6d41564025806a 0xd606484708053 0x39201bc46b0241 0x5c202cc0e90156)) (q (w 0x5cc210405b8682 0xe4c1ea83c280bf 0xe4c09b83c480d7 0x1de16a813880df) (w 0x1e607f813d0251 0x2c2053c01f0059 0x1403a407380e6 0x7c04240058006))) (q (q (w 0x2be081815c810b 0x2ee08581190575 0x1d2061c2d10395 0x5203ac15d083e) (w 0x56015802f0366 0x109a015c03909c5 0x25c04e402f8532 0x2760cc83fc8073)) (q (w 0x56a068c0a503d5 0x9e413740df81ba 0x3d608784a481e7 0x137a01ec03d0881) (w 0x139427340f9845e 0xfbc0b783648217 0x4de1e683e707d2 0x18602e811300c1)))) (q (q (q (w 0xf12037c06f079d 0xf02048c3cb0122 0xb3422c4113812a 0x44e04981128273) (w 0x2420a0c1d506e9 0xd41a840918226 0x120400b80b08227 0x2c40894017894e)) (q (w 0x32400440b1806a 0x50e0df818c8227 0x17a0a6c4cf05c9 0x3f4176405f828a) (w 0x32c00c81b081fb 0x62c074802e8033 0x5461f082a0805f 0xeca0a9c07d0059))) (q (q (w 0x1014115415582c6 0xd400c40a18142 0x22c1744019837a 0xc541f6403585aa) (w 0x59e23d802482cb 0x5a61ec816505fa 0x59421f821b0069 0x103201ac16907b2)) (q (w 0xc24182821d090a 0x59c16a814c82d3 0xd40b4828903f6 0xc5c1f483d902ca) (w 0xf6418883ef07b2 0xf6418b83e8806b 0x59608a84d4829b 0xa32035c06b00dd))))) (q (q (q (q (w 0x114201ac14d006a 0x70c00d406f80ca 0x58c231401b84e6 0x13c04a8416829b) (w 0x5a61ca82a2809f 0x5ae22a81ab0491 0x620b8c0590481 0x77a00cc2330176)) (q (w 0x32c0ad417f807a 0x61604983d88303 0x284254807d0731 0x61203ec01f080a) (w 0x214202418581a2 0x5e404140858436 0x4c23f805c8317 0x62c02384990102))) (q (q (w 0x10c0638085004a 0xf6404a83c70012 0x23c0c283cd01a2 0x74047818a8087) (w 0x3440128185079a 0x6141e680430092 0x3441ec8095078e 0x740088444803b)) (q (w 0x2541e3804b03a2 0x6141e680d107b2 0x7c03f80a08087 0xf3402581d10086) (w 0xf6404a83c7030a 0xe64031404381a2 0x740088043010a 0x23c0638095078e)))) (q (q (q (w 0xf3406883d9004a 0x5e4044401d830a 0x88402e84c1004e 0x440638309011e) (w 0x1cc1ec8095078e 0x940c283cd003a 0x29c050404381a2 0xf1c008808f0086)) (q (w 0x7403983d9012a 0x3440128185079a 0x11e10e81528087 0x44063808f0086) (w 0x1cc1ec8095078e 0x940c283cd003a 0x744016404381a2 0x44021804b00f6))) (q (q (w 0x740398095078e 0x3441ec8025011e 0xfb200ec185079a 0x212021c313028a) (w 0x12601c80970092 0x7c024845b00e5 0x404b8221080a 0x9c072401f8072)) (q (w 0x12c02e80890016 0xc2404b822b03a2 0x4402380110072 0xe404b817900e6) (w 0x57408680828017 0x126410e801300fa 0x460bc8039012e 0x21c115804b03a1)))))) (q (q (q (q (q (w 0x7c00581790022 0x1232005c001012e 0x13341f740118222 0xf1a00fc27904f6) (w 0xe341dd402783fe 0x3041f7830f04da 0xb3414d815b0396 0xf9c00f822d0206)) (q (w 0xe600084790466 0xe34074848f01c1 0x91412383bb0766 0x5cc008803507b2) (w 0xf9c00f803902c6 0x423c822d0466 0xc3c1914011803a 0x83c1e6401f84f6))) (q (q (w 0x58c0ba83650073 0x4d41ec80a509ee 0xc4c20183ab003a 0x5d401c404787ce) (w 0x12427d83d88093 0xdb400e816306ca 0xc4c20183ab060e 0x400883ed07ce)) (q (w 0xa6405b80b08093 0xf6420d832b079a 0x3a40088001003a 0x17605281928097) (w 0xc1c1b680490096 0xfb402380e90626 0xfbc00083d10022 0x40bb80c2808f)))) (q (q (q (w 0x30a024c29b008e 0x740a6804b8536 0xf6402383ed0626 0x4600880490836) (w 0x40c05d817f02b9 0x400c8010808f 0x10340fe81408023 0xd420140198082)) (q (w 0x32c22682e88083 0x12620d812f0002 0xb0417a818302a1 0x1241f3827b05d2) (w 0xf6420d812f006a 0xfbc02083ab0722 0x4cc1e3841b03fe 0x1da020c3d907a2))) (q (q (w 0x4cc1e3804103fe 0x10620d83d907a2 0xddc19080510245 0x63406b80ed063a) (w 0x10400e83690312 0x100c1e8803507b2 0x58c0a44041806a 0x126179836507da)) (q (w 0x122028c0a30971 0xa6c02883ef041e 0x7641e680cf07ce 0xf4400081230093) (w 0xeac1bb83210082 0x11ac09240518806 0xf1c06783cd03da 0xcdc0c88067013e))))) (q (q (q (q (w 0x4bc000814b07a2 0xef4190832500a2 0x642028c04106ee 0xfbc0bb80a50086) (w 0x144021c001061e 0x83c1b240518082 0xf3418784030756 0x58c0bb817507de)) (q (w 0x10400083e700f7 0x1fe052804080fb 0x1fc08484b30321 0xfac008823500fa) (w 0x38a008c04100a2 0x4414b80cb01de 0x2008c0410002 0x10600880ab0816))) (q (q (w 0x19c067404b8096 0x12c1f7830f08a2 0x122025c065003a 0x10c20184510756) (w 0x400e804b07d6 0x2bc024c0650082 0x43c0e5404b8002 0x92c1cc848880a3)) (q (w 0x9b411783e50532 0xe3402883ef04f6 0x10c20183bb0722 0x30402583eb0472) (w 0xa6c024815d02be 0xf9c00880ab0002 0x1041f3807b0082 0x83c09b40418002)))) (q (q (q (w 0x7fc03b83ef0087 0x4cc1e3800b079a 0x58c0c480498836 0xf6414d83d1003a) (w 0xd41d5836904d2 0xdf4228404b8082 0xd400e80a9019e 0x1041ec80eb01da)) (q (w 0x2c02183cc80a3 0xfbc02083d90536 0xf1c02884608017 0xd41e8801d0016) (w 0xda4134804107b2 0x1241e8400b8756 0x10e02083d90536 0x4400c830900b1))) (q (q (w 0x33c01b81ec8033 0x641e3800107a2 0x62407680eb00b6 0x2c1778043075e) (w 0xc1c192835b0096 0x40a5801d077a 0x9a402083d9006a 0xd420183ab06d2)) (q (w 0x102c1f3400b8082 0x400880ab0016 0x4600e81348017 0x32c148401987a2) (w 0xe340dd826e806f 0x10e1f380418776 0xa4c07180c1006e 0x3c40c7808b04f2))))))))) (q (q (q (q (q (q (q (w 0x641ec804982ee 0x66000800b07d2 0xd4078817700b9 0x12e000800b07d2) (w 0x4005804907d1 0x97c25e40498096 0x3ca028c40d0422 0x30402883050376)) (q (w 0xe340c4814302c6 0x7420183bb06d2 0xfa401b83e70526 0x6407480010016) (w 0x12420d83d90096 0x9e404c405185b6 0x50c0b180c104da 0xeec1b4838d0312))) (q (q (w 0x1441f2822f0806 0x3a402483d90836 0x7416d804b0032 0xdc1f3829307d6) (w 0x66000800b07d2 0x30413682790999 0xf1c0fc82ec8093 0xa4c02480e28097)) (q (w 0xd41dd838d0002 0x12600583e909de 0x4cc14482a70095 0x63416a84cd025e) (w 0x100c1b4804901d2 0x7400083e5045e 0xf6401a83e707a2 0x12600583e909de)))) (q (q (q (w 0x59c16a821b08b1 0xfb427780490616 0x41f580370032 0x6600583e90526) (w 0xd41ec80e9009d 0x2ac14981450392 0x92c1738147078e 0xde1f6825d0526)) (q (w 0x46408780df0051 0xf440008037022a 0x974149824b0032 0xa600583e907da) (w 0x32c25b844d08d1 0x2c1f483ed0052 0x13ac08f40298002 0xda41b58353083a))) (q (q (w 0x3c41ec841b031a 0x92c15880ab01d2 0x9d413c83d1003a 0xfa414980010196) (w 0xa9c07140378016 0x12600583e90526 0xfa4149816b006d 0x32c13a80490016)) (q (w 0x2c1f482930002 0xf6201bc30d05b6 0x7407480f1026a 0x12600583e907a2) (w 0x12e00584ab07d1 0x13e16d841b080d 0x5cc210812f080d 0x1240e48251009e))))) (q (q (q (q (w 0xa418684dd006e 0x2c1f482930002 0x272014c01907de 0x3c416d82930196) (w 0xdc07884aa806f 0xde00583e90002 0x32c0e48251009d 0x2c1f482930002)) (q (w 0xa4c07183ef061a 0x42027c00b07d2 0xdc1ec804f01d2 0x46014801907a2) (w 0x12dc22682a701f9 0x8a01bc29304ea 0xdfc15b8387023a 0xecc1c2839d0262))) (q (q (w 0x8bc1dd8377075e 0x8e1f2801d07ce 0x3a401180cb006d 0x5c2027c3ed07d2) (w 0x8bc1dd8251070a 0x32c1f381c90046 0xd41ec804f0096 0xa4c00083eb07a2)) (q (w 0x641f7800b07d2 0x17c008802907ca 0xfa4000801107da 0x17c00040118016) (w 0x65a011c00b07d2 0x9fc13e831f0342 0x8fc120826d015a 0xeec1288385071a)))) (q (q (q (w 0x32c1f381c9045e 0xf44000804b0182 0xf9400583e90526 0xfb40118035058a) (w 0x9b2025c3ef0586 0xeec1d9838d05e2 0x30406583e7045e 0x9b2027c3e5003a)) (q (w 0xe3409882f101a6 0x8bc1dd83af0766 0x3a4027803707ce 0x8c01a83d90096) (w 0xf9400882c307da 0x7400c83ef0052 0xfa4000814b07a2 0xfb2008c3eb0016))) (q (q (w 0x113423480e30092 0xfa41498237096e 0x4411c80cb0016 0x17c1f640118002) (w 0xaf200cc035061a 0x8e083810303d2 0x400882d10606 0xcaa014c00102f6)) (q (w 0xfbc00c801d04ae 0xde0bc83cd07b2 0x106c099802705d1 0xf441ec8037025e) (w 0x400583e90052 0x9e08c800102e6 0x32c04e849d008d 0xa4008829301c6)))))) (q (q (q (q (q (w 0xde000800b07d2 0xa4c21c823508f1 0x2c1f4803704ba 0x8d201bc0010022) (w 0x40c23c815b0196 0x4008825d0093 0x9e00583e9004e 0x3c41ec841b075d)) (q (w 0x7401b80e9004e 0xfa401483ef0032 0x802013c0010016 0xde1ec83d1003a) (w 0xb3424181070945 0x3c407480370272 0x4008800b07d2 0xfbc00c801d02aa))) (q (q (w 0xf6400080e90052 0xde00583e901e2 0x641ec80e902a9 0x400e802907de) (w 0x6600583e901e2 0xdc00c80490401 0xf4400e80f107b2 0x4008800b07d2)) (q (w 0xa4c0e4401181d2 0xfa4014802709c2 0x600080110016 0x49a005c0ff0259) (w 0xd41db401181fe 0x9e0b980668033 0x6a014c0550135 0x111a00dc3090856)))) (q (q (q (w 0x702007c00f001a 0x120201bc03b0862 0x12608281290222 0xdc02484310079) (w 0xbe18b802e806f 0x1d2012c0d10049 0x116031810d008a 0x15a015c02b00e9)) (q (w 0xc0038061027a 0x85410c802d0042 0xe10d821f043a 0x18c08b80450049) (w 0x86c10f82190006 0xc009840c8007 0xd403784a08007 0x5ec10c80d10122))) (q (q (w 0x602003c003019e 0x1e0bd800701fe 0x48413c804107a5 0x3dc01a806b0962) (w 0x4c1cc840e8027 0x194232815f0182 0xd4183835b08a2 0x4e04880cf02f6)) (q (w 0x4b401080dd0029 0xac0ad841f000a 0x85400980ff08ca 0xc068821b043e) (w 0x94003817b0432 0x3d40bd81808007 0x10a002c0250006 0x9e422680c1006a))))) (q (q (q (q (w 0x940bd83050606 0x13e2001c003000a 0xe012800302ee 0x92002c00f0345) (w 0xec024400782f6 0x4140e081df007e 0x11440198206801f 0x4e1de837b00da)) (q (w 0xf6200ac29303e9 0xb0c00f402181a2 0xae11781c4803f 0xc1c016c0d10069) (w 0x408282028067 0x5bc034820f004a 0xfbc1e683d9005a 0xb40b440358006))) (q (q (w 0xfe09f80008077 0xfc17482d7039d 0x2d413140438442 0xfc17581af0022) (w 0x9400080430442 0x10e0238024807f 0x6e0eb80030035 0x7c13d80d304dd)) (q (w 0x96400d83e70376 0x100c1c583910742 0x3441f584dd0032 0xfb41f480430296) (w 0x734001802507de 0x6601681d7007e 0xa7c0d080bd0501 0x94c1cb82410076)))) (q (q (q (w 0xddc1c184030722 0x77407d401b805a 0x96415a82b7067a 0xbc1f584dd02da) (w 0xf6400d83e50466 0xfa40a5811b01a2 0x7400083ef07da 0xe441d0839d004a)) (q (w 0x8b4201837706d2 0x75c00c81d103c2 0xb400181cd007e 0x14133824c8037) (w 0x75c0ea80250002 0x6c11a8239007e 0x4041f540058032 0x6e15d83ea8033))) (q (q (w 0x8e200fc2bd07d5 0xb40c6402f8566 0xfe08283ea8077 0x8da021c02d0311) (w 0x111c1f540458566 0x1260168402808f 0xef2025c02d076d 0xb41dd404f805a)) (q (w 0x156016845080a3 0xeca02bc18707d5 0x42c1f54059805a 0xf601e83ea80b7) (w 0xb8200bc01707d5 0x8c1f5405d805a 0x10601680408047 0x118a01bc03707d5))))))) (q (q (q (q (q (q (w 0x3c1f5405f805a 0x4e0168012801f 0xf6a016c03507d5 0x8bc0d3403581f2) (w 0x334017406180a2 0x182031c009035a 0x13a4008406184f6 0xed401d4011827e)) (q (w 0x5e400b406786da 0xde01b830a80d7 0x1b6094804d00a9 0x92037c0730049) (w 0x354062407382f2 0x1d60dd84df04d6 0x93a03bc16300bd 0x2e400684c3005e))) (q (q (w 0x2e401283090016 0xda4198808c8017 0x79c115808f0076 0x594032801f0046) (w 0x131407480d908fa 0x13401f8021000a 0x2e402b812f008e 0x344005802d004a)) (q (w 0xfbc01583e6800b 0x1441c683e507d2 0xc0028235001e 0x2cc00a4005804a) (w 0x94059840b000a 0x2e01c817c800b 0x409f814f05d1 0x1bc23e400d804a)))) (q (q (q (w 0xf640f980db079a 0xc06883ed07de 0xf1c00280250092 0x7c400640158002) (w 0x7941f7400d802a 0x1dc00b40158006 0xf6409d8015005a 0xfb401280d1000a)) (q (w 0xf1c00e800d0002 0x57403983cc801b 0x9402a806500d2 0x13409f8128802b) (w 0x400680ff002a 0x18a006c01d004a 0x39c1d4812b00a6 0x341848067025e))) (q (q (w 0xa403c4015816a 0x5e000800d004a 0x5601980150041 0x5c06583c90801) (w 0x540228309004a 0xf34037849e802f 0xfbc07c838f0182 0x14001802507ce)) (q (w 0x13c1bd801707ca 0x400a804b0716 0x140354003803a 0xb401280010006) (w 0x9400680270006 0xa32002c4d90007 0xc26b400d8006 0x5e0d281da802b))))) (q (q (q (q (w 0xda00fc0030445 0xac1ee40038006 0x861ed83e307be 0xfea011c14b0049) (w 0x92013c3f300c2 0x564012402981fe 0xb603880248057 0x92017c15b0049)) (q (w 0x584012403782ba 0xee06480248073 0x9201fc1570049 0x16c0124045893e) (w 0x3e0078024808f 0x92024c1130049 0xc01240118022 0x8e01180748007))) (q (q (w 0x8a012c163005d 0xfe4269822f0026 0x4e028838d07ea 0xe2008c0110091) (w 0x134014805500ca 0x8e11780228073 0xf7200dc1190035 0x6c0174035806a)) (q (w 0x12e224805e8037 0x16405f80eb0865 0x34401a83e900be 0x58c0608051071a) (w 0x14e11a800f003a 0x12400e80b30095 0xdc0b180530062 0x304028838d006a)))) (q (q (q (w 0x8d4000800f01a2 0x1140008029000a 0x8c1f240378002 0xc028838d07ce) (w 0x400280110062 0x4600680368007 0x1034102801700b9 0x5e027837b0412)) (q (w 0xfdc1f881f105b9 0x9e41458041003e 0x7c00b8304803f 0xb041f480c100ca) (w 0x4401f80050396 0x1411a8001001e 0x7e01383f6802f 0x2e1e6816f0015))) (q (q (w 0xb402480b30259 0x15402680130016 0xe3400f8035003a 0x30403280d100a2) (w 0x41f480110056 0x22005c017000a 0x40058047007a 0x4401d8005046a)) (q (w 0x1c0174009801a 0x40048029000f 0x10c097806c8017 0x194012803306da) (w 0x2c01080090022 0x3440028051071a 0x1cc01740118002 0x840088093079a)))))) (q (q (w 0xe34005800901a2 0x4014800500a2 0x2c00c801a8017 0x2400282350002) (w 0x1022001c003001a 0x58c010805f0072 0xe34001800701a2 0xbc002800100a2)) (w 0x8d4007801d0006 0x40148001000a 0x15001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441957 : (runProg 5 (evenMask 217) (s2441957,get4 s2441957 0) p2441957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h43 h55 h59 h61 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u39 := (R (R (R Z4103 u43 43) u103 103) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u72 := (R (R (R Z3907 u8 8) u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z2269,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z717,Z2767,Z717,Z717⟩,⟨(R u90 Z1265 90),(R (R Z3225 u125 125) u128 128),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u90 Z1545 90),Z3774,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u112 Z2466 112),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u112 (R u72 Z821 72) 112),(R Z2881 u55 55),(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3333,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u39 Z1752 39),Z3858,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2616 u55 55) u59 59),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1023,Z2965,Z1023,Z1023⟩,⟨Z1430,Z3495,Z1430,Z1430⟩,⟨(R u34 Z1924 34),Z3918,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨Z616,Z2690,Z616,Z616⟩,⟨(R (R u87 Z1177 87) u95 95),(R Z3094 u59 59),(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3593,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2117,Z4077,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2329,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z723,Z2793,Z723,Z723⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z3260 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z1629 u31 31),Z3801,(R Z1629 u31 31),(R Z1629 u31 31)⟩⟩,⟨⟨(R u72 Z398 72),(R (R u112 Z2486 112) u128 128),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2901,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3341,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z1802 34),Z3866,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u90 Z497 90),(R Z2641 u123 123),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u87 Z1063 87),Z2992,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1439,Z3517,Z1439,Z1439⟩,⟨(R u98 Z1943 98),Z3938,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z2700,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1182,(R (R Z3120 u123 123) u128 128),Z1182,Z1182⟩,⟨Z1504,Z3614,Z1504,Z1504⟩,⟨(R u98 Z2148 98),(R (R Z4120 u43 43) u107 107),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u112 Z2367 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u15 Z778 15),(R u127 Z2834 127),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z3268 63),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3826,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z406,(R (R (R Z2512 u17 17) u33 33) u50 50),Z406,Z406⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R Z2910 u128 128),(R (R (R Z940 u3 3) u17 17) u23 23),(R (R (R Z940 u3 3) u17 17) u23 23)⟩,⟨Z1399,Z3460,Z1399,Z1399⟩,⟨(R u98 Z1837 98),Z3879,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u15 Z524 15),Z2647,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u18 Z1077 18),(R u90 Z2998 90),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3559,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2052 72) 112),(R (R Z4039 u43 43) u107 107),(R u112 (R u72 Z2052 72) 112),(R u112 (R u72 Z2052 72) 112)⟩⟩,⟨⟨Z650,(R (R Z2726 u55 55) u61 61),Z650,Z650⟩,⟨(R u87 Z1217 87),Z3195,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R Z1525 u26 26),Z3632,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2223,Z4153,Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u112 Z2371 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z815,(R u127 (R u87 Z2850 87) 127),Z815,Z815⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3317,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 Z1735 98),Z3833,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z963,(R (R Z2959 u123 123) u125 125),Z963,Z963⟩,⟨Z1412,Z3467,Z1412,Z1412⟩,⟨(R u45 (R u39 Z1854 39) 45),Z3883,(R u45 (R u39 Z1854 39) 45),(R u45 (R u39 Z1854 39) 45)⟩⟩,⟨⟨Z600,Z2665,Z600,Z600⟩,⟨(R u18 Z1088 18),(R u90 Z3010 90),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1490,Z3578,Z1490,Z1490⟩,⟨Z2064,(R (R Z4068 u43 43) u107 107),Z2064,Z2064⟩⟩,⟨⟨Z695,Z2753,Z695,Z695⟩,⟨Z1248,(R Z3201 u61 61),Z1248,Z1248⟩,⟨(R u90 Z1532 90),Z3735,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2265,Z4161,Z2265,Z2265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z718,Z2768,Z718,Z718⟩,⟨(R u90 Z1268 90),(R (R Z3226 u125 125) u128 128),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1617,Z3787,Z1617,Z1617⟩⟩,⟨⟨(R u72 Z391 72),(R (R u112 Z2482 112) u128 128),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u112 Z822 112),(R Z2884 u55 55),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3335,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3859,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩,⟨⟨Z486,(R (R Z2620 u55 55) u59 59),Z486,Z486⟩,⟨Z1032,Z2966,Z1032,Z1032⟩,⟨(R u90 Z1432 90),Z3496,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u98 Z1932 98),Z3923,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z617,(R (R Z2696 u84 84) u114 114),Z617,Z617⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u95 95),(R Z3096 u59 59),(R (R u87 (R Z1179 u71 71) 87) u95 95),(R (R u87 (R Z1179 u71 71) 87) u95 95)⟩,⟨Z1500,Z3595,Z1500,Z1500⟩,⟨(R u34 Z2126 34),Z4078,(R u34 Z2126 34),(R u34 Z2126 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 Z2335 45),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z725 15),(R (R Z2802 u86 86) u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z1630 u31 31),Z3803,(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩,⟨⟨(R u72 (R Z400 u71 71) 72),(R (R u112 Z2487 112) u128 128),(R u72 (R Z400 u71 71) 72),(R u72 (R Z400 u71 71) 72)⟩,⟨Z917,(R Z2906 u128 128),Z917,Z917⟩,⟨(R (R Z1392 u95 95) u123 123),Z3451,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3873,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z498,(R Z2642 u123 123),Z498,Z498⟩,⟨(R u87 Z1064 87),Z2994,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1447,Z3521,Z1447,Z1447⟩,⟨(R u98 Z1948 98),Z3946,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z2721 u55 55) u61 61),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1197,(R (R Z3122 u123 123) u128 128),Z1197,Z1197⟩,⟨Z1510,Z3615,Z1510,Z1510⟩,⟨(R u98 Z2151 98),(R (R Z4121 u43 43) u107 107),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R u112 Z2368 112),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u15 Z780 15),(R u127 (R u87 Z2841 87) 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u63 Z3269 63),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3827,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),Z2525,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u87 Z960 87),Z2912,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1400,Z3462,Z1400,Z1400⟩,⟨(R u98 Z1838 98),Z3880,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z541,Z2652,Z541,Z541⟩,⟨(R u18 Z1081 18),Z3003,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3572,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u112 Z2054 112),Z4045,(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩,⟨⟨Z652,(R Z2747 u125 125),Z652,Z652⟩,⟨(R u87 (R u72 Z1218 72) 87),(R Z3198 u61 61),(R u87 (R u72 Z1218 72) 87),(R u87 (R u72 Z1218 72) 87)⟩,⟨(R u90 Z1527 90),Z3639,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2243,Z4156,Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u112 Z2462 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u112 Z816 112),Z2859,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1341,Z3318,Z1341,Z1341⟩,⟨(R u98 Z1736 98),Z3835,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2594,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2960 u123 123) u125 125),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1413,Z3488,Z1413,Z1413⟩,⟨(R u45 (R u39 Z1866 39) 45),Z3884,(R u45 (R u39 Z1866 39) 45),(R u45 (R u39 Z1866 39) 45)⟩⟩,⟨⟨Z612,(R Z2673 u50 50),Z612,Z612⟩,⟨(R u18 Z1095 18),Z3071,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3579,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u45 Z2070 45),Z4073,(R u45 Z2070 45),(R u45 Z2070 45)⟩⟩,⟨⟨Z702,Z2755,Z702,Z702⟩,⟨(R (R Z1256 u17 17) u26 26),Z3221,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u90 Z1533 90),Z3739,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u112 Z2266 112),Z4167,(R u112 Z2266 112),(R u112 Z2266 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z719,Z2781,Z719,Z719⟩,⟨Z1274,(R (R Z3227 u125 125) u128 128),Z1274,Z1274⟩,⟨(R Z1627 u31 31),Z3789,(R Z1627 u31 31),(R Z1627 u31 31)⟩⟩,⟨⟨(R u72 Z392 72),(R (R u112 Z2484 112) u128 128),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u112 (R u72 Z823 72) 112),Z2897,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3337,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1799,Z3860,Z1799,Z1799⟩⟩,⟨⟨(R u90 Z488 90),Z2621,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2971,(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R u90 Z1433 90),Z3498,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u98 Z1937 98),Z3925,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z618,(R (R Z2697 u84 84) u114 114),Z618,Z618⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u95 95),(R (R Z3118 u123 123) u128 128),(R (R u87 (R Z1180 u71 71) 87) u95 95),(R (R u87 (R Z1180 u71 71) 87) u95 95)⟩,⟨Z1502,Z3596,Z1502,Z1502⟩,⟨(R u34 Z2137 34),(R (R Z4118 u43 43) u107 107),(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u45 Z2337 45),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2804 u86 86) u114 114),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u63 Z3265 63),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z1631 u31 31),Z3806,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),Z2488,(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨Z926,(R Z2907 u128 128),Z926,Z926⟩,⟨(R (R Z1393 u95 95) u123 123),Z3452,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3874,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z512,(R Z2645 u123 123),Z512,Z512⟩,⟨(R u87 Z1065 87),(R u90 Z2995 90),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1453,Z3524,Z1453,Z1453⟩,⟨Z2011,(R (R Z3950 u43 43) u107 107),Z2011,Z2011⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z2722 u55 55) u61 61),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1200,(R Z3123 u128 128),Z1200,Z1200⟩,⟨Z1515,Z3619,Z1515,Z1515⟩,⟨(R u98 Z2157 98),(R (R Z4122 u43 43) u107 107),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u112 Z2369 112),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z783 15),(R u127 Z2843 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z3271 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3829,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u87 Z961 87),(R (R Z2933 u59 59) u61 61),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1401,Z3463,Z1401,Z1401⟩,⟨(R u98 Z1839 98),Z3881,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z546,Z2655,Z546,Z546⟩,⟨(R u18 Z1083 18),(R u90 Z3004 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3574,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2055 72) 112),Z4048,(R u112 (R u72 Z2055 72) 112),(R u112 (R u72 Z2055 72) 112)⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R Z2748 u125 125),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u72 Z1228 72),(R Z3199 u61 61),(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z1529,Z3641,Z1529,Z1529⟩,⟨(R u112 Z2261 112),Z4157,(R u112 Z2261 112),(R u112 Z2261 112)⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R u112 Z2463 112),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u112 (R u72 Z818 72) 112),Z2872,(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨Z1343,Z3325,Z1343,Z1343⟩,⟨(R u98 Z1739 98),Z3837,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2598,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z971 18),(R (R Z2961 u123 123) u125 125),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u90 Z1423 90),Z3491,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3885,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩,⟨⟨Z613,Z2678,Z613,Z613⟩,⟨(R u87 Z1156 87),(R Z3092 u59 59),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3589,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u45 Z2083 45),Z4074,(R u45 Z2083 45),(R u45 Z2083 45)⟩⟩,⟨⟨Z706,Z2761,Z706,Z706⟩,⟨(R (R Z1259 u17 17) u26 26),Z3223,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u90 Z1538 90),Z3756,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u112 Z2267 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z720,Z2782,Z720,Z720⟩,⟨Z1280,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1280,Z1280⟩,⟨(R Z1628 u31 31),Z3800,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u72 Z395 72),(R (R u112 Z2485 112) u128 128),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u18 Z890 18),Z2898,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3339,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1801 34),Z3861,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u90 Z491 90),Z2624,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2977,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R u90 Z1436 90),Z3505,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u98 Z1942 98),(R (R Z3929 u43 43) u107 107),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2699 u84 84) u114 114),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R Z3119 u123 123) u128 128),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨Z1503,Z3602,Z1503,Z1503⟩,⟨(R u98 Z2145 98),(R (R Z4119 u43 43) u107 107),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u45 Z2339 45),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z777,(R (R Z2805 u86 86) u114 114),Z777,Z777⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z3266 63),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3823,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),Z2499,(R u72 (R Z403 u71 71) 72),(R u72 (R Z403 u71 71) 72)⟩,⟨(R (R (R Z938 u3 3) u17 17) u23 23),(R Z2909 u128 128),(R (R (R Z938 u3 3) u17 17) u23 23),(R (R (R Z938 u3 3) u17 17) u23 23)⟩,⟨Z1394,Z3456,Z1394,Z1394⟩,⟨(R u98 Z1836 98),Z3875,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2646 u123 123),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2997,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3553,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u112 Z2051 112),Z4035,(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z2724 u55 55) u61 61),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u87 (R u72 Z1216 72) 87),Z3177,(R u87 (R u72 Z1216 72) 87),(R u87 (R u72 Z1216 72) 87)⟩,⟨Z1516,Z3620,Z1516,Z1516⟩,⟨(R u98 Z2160 98),(R (R Z4123 u43 43) u107 107),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u112 Z2370 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u72 Z814 72),(R u127 (R u87 Z2847 87) 127),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u63 Z3273 63),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3830,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u87 Z962 87),(R (R Z2934 u59 59) u61 61),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1404,Z3465,Z1404,Z1404⟩,⟨(R u98 Z1841 98),Z3882,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z2656,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 Z1087 18),(R u90 Z3007 90),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1481,Z3575,Z1481,Z1481⟩,⟨(R u112 (R u72 Z2057 72) 112),(R (R Z4054 u43 43) u107 107),(R u112 (R u72 Z2057 72) 112),(R u112 (R u72 Z2057 72) 112)⟩⟩,⟨⟨Z694,(R Z2752 u125 125),Z694,Z694⟩,⟨Z1235,(R Z3200 u61 61),Z1235,Z1235⟩,⟨Z1530,Z3733,Z1530,Z1530⟩,⟨(R u112 Z2262 112),Z4160,(R u112 Z2262 112),(R u112 Z2262 112)⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R u112 Z2465 112),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u112 Z819 112),(R Z2880 u55 55),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3328,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3854,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2615 u55 55) u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z981 18),(R (R Z2964 u123 123) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u90 Z1424 90),Z3493,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u34 Z1916 34),Z3886,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z614,Z2679,Z614,Z614⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),(R Z3093 u59 59),(R (R u87 (R Z1176 u71 71) 87) u95 95),(R (R u87 (R Z1176 u71 71) 87) u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3591,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),Z4075,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩⟩,⟨⟨Z715,Z2762,Z715,Z715⟩,⟨(R u90 Z1262 90),(R (R Z3224 u125 125) u128 128),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u90 Z1539 90),Z3763,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u112 Z2268 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441957 ok2441957)
