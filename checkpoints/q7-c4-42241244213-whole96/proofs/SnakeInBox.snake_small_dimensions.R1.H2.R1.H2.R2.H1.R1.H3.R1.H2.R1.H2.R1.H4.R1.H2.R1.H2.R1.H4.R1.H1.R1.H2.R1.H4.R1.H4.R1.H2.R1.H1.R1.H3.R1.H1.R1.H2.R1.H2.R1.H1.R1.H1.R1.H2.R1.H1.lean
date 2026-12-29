import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315365933) (lf 132505178595529) (lf 3440927)) (node (lf 5570224147) (lf 1482805) (lf 5973401625) (lf 3539297)) (node (lf 32437673615371) (lf 846779546229620890) (lf 8929260084949279064226) (lf 10201374744)) (node (lf 1876141) (lf 7047028807) (lf 16174948529) (lf 15369420854))) (node (node (lf 11208417415) (lf 3288719399) (lf 120410953392339) (lf 3522863)) (node (lf 117108525703317) (lf 12685058197) (lf 12765570287955624935450) (lf 3309941)) (node (lf 88521223397525) (lf 103915929829532) (lf 128108608413863) (lf 286750)) (node (lf 127004935774343) (lf 58829979607051) (lf 133605831098546) (lf 14362894422))) (node (node (lf 15944059559947) (lf 97318524526737) (lf 6241853525) (lf 3375425)) (node (lf 47832446984199) (lf 101167352037526) (lf 6241869901) (lf 3506559)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 2031646)) (node (lf 11879653543) (lf 7315529805) (lf 208914994790492) (lf 119861129461846))) (node (node (lf 5301985311) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3359055)) (node (lf 119307280507029) (lf 1116994424628740264) (lf 6376087639) (lf 15369109520)) (node (lf 319523) (lf 98531217785703672605851654) (lf 129207784521898) (lf 1966115)) (node (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 3449251) (lf 1966309)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 132505178546321) (lf 3195173)) (node (lf 12013707411) (lf 4094107701) (lf 119311441764505) (lf 3178857)) (node (lf 85232590831888008332066826) (lf 4094124077) (lf 893029) (lf 16107372568)) (node (lf 56628003282983) (lf 15638012103) (lf 64329148424243) (lf 16644489270))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 120410819158163) (lf 3277107)) (node (lf 17044108140563) (lf 31339772796967) (lf 120410684874907) (lf 3219847)) (node (lf 121508719730843) (lf 175925887434800) (lf 1044962122311188646) (lf 12482723870)) (node (lf 127005875298439) (lf 129206509478091) (lf 136905641320661) (lf 1876163))) (node (node (lf 112161729937549) (lf 132503030849681) (lf 14564368595) (lf 3522881)) (node (lf 118207768879239) (lf 3825655849) (lf 761933) (lf 9663922192)) (node (lf 2214846481) (lf 1679561) (lf 59930565173291) (lf 12483584058)) (node (lf 11879653513) (lf 15906480331) (lf 3129438) (lf 16644751446))) (node (node (lf 114910844559501) (lf 133602945179827) (lf 119311441748119) (lf 3342675)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 6375989279) (lf 133050571571216)) (node (lf 1368227) (lf 127008023060679) (lf 13429720636300764741676) (lf 100067235512366)) (node (lf 129205167038635) (lf 13960339658) (lf 3383707) (lf 2031845)))) (node (node (node (lf 73735) (lf 15906250925) (lf 50033618231379) (lf 3326245)) (node (lf 14161207443) (lf 7852236853) (lf 136903762026649) (lf 3391851)) (node (lf 120409073885339) (lf 4094124061) (lf 1941733) (lf 100066027552796)) (node (lf 56628540137479) (lf 14027399305) (lf 1666395641519685682) (lf 119859250413626))) (node (node (lf 110511187435657) (lf 11745444006) (lf 133605092909203) (lf 3522871)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 120960977551514) (lf 3473789)) (node (lf 8117288054694580748428) (lf 581699) (lf 1621353596925313064) (lf 14362001438)) (node (lf 1384489) (lf 1053955576194228418) (lf 16712114393) (lf 1966275))) (node (node (lf 5301739527) (lf 1466419) (lf 14832836821) (lf 3293509)) (node (lf 819738705199775878) (lf 11511025036863824265240) (lf 121510733389981) (lf 100065222246416)) (node (lf 2214797329) (lf 1026937276964864194) (lf 1630362445917274154) (lf 13825761358)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 3187075) (lf 16107913306))) (node (node (lf 936845489248239752) (lf 102816619585683) (lf 972895731106496662) (lf 3391835)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1585318752055590944) (lf 10200834072)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 1080994218402152652) (lf 16644423726)) (node (lf 1053944578930204834) (lf 5436465229) (lf 3522841) (lf 16644915306)))) (node (node (node (lf 4764917767) (lf 8707709976289488486540) (lf 50033618214931) (lf 3244331)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 1794139) (lf 3285391)) (node (lf 1286173) (lf 499741) (lf 1612345848116297766) (lf 119857237147676)) (node (lf 96218610196615) (lf 1663051) (lf 133605898215603) (lf 16107651130))) (node (node (lf 352267) (lf 3288719377) (lf 8929206032956583854226) (lf 3440955)) (node (lf 47832446984211) (lf 101717107859607) (lf 6241869901) (lf 3383707)) (node (lf 2080595991) (lf 1630403) (lf 136904835915977) (lf 15435874334)) (node (lf 3825606697) (lf 6241755211) (lf 16711884985) (lf 13825253454))) (node (node (lf 3154370571) (lf 32439284424723) (lf 16443416725) (lf 3342663)) (node (lf 963870385950048390) (lf 136901614297257) (lf 121510263619740) (lf 113259361976336)) (node (lf 10805805208) (lf 56630687948871) (lf 129758144512170) (lf 1335397)) (node (lf 58827831894059) (lf 1695823) (lf 3285391) (lf 15436914790))) (node (node (lf 1204243) (lf 6863008549520194945170) (lf 118211594469526) (lf 3375457)) (node (lf 50029859676187) (lf 102816351084699) (lf 106993846205060452603936802) (lf 13087473688)) (node (lf 1417385) (lf 8486466154191170060422) (lf 16175177937) (lf 113261912113206)) (node (lf 7315234859) (lf 5436416017) (lf 3391773) (lf 7315234859))))) (node (node (node (node (lf 1204359) (lf 90673421238059478307651596) (lf 114912858284177) (lf 3490079)) (node (lf 3422773267) (lf 3825639475) (lf 5973385241) (lf 3342691)) (node (lf 50029859659787) (lf 102816283967642) (lf 8929278099347788546210) (lf 15369175064)) (node (lf 1876149) (lf 5973352521) (lf 1085497268139327664) (lf 126456051843126))) (node (node (lf 13355901063) (lf 3154468903) (lf 133605092925651) (lf 3178801)) (node (lf 954862087250813074) (lf 16443220149) (lf 12765570287405265141786) (lf 3252619)) (node (lf 103914654638235) (lf 4094107697) (lf 127008828350631) (lf 1335326)) (node (lf 100617059360903) (lf 99739700883462732043010058) (lf 2007157) (lf 14630469699))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 7852466261) (lf 3408193)) (node (lf 100615582834835) (lf 100617260679318) (lf 6241869853) (lf 3539327)) (node (lf 2214846493) (lf 1646787) (lf 9150634525732254580904) (lf 12214255651)) (node (lf 12416524455) (lf 5436448781) (lf 208914994790460) (lf 14362124374))) (node (node (lf 9961593105863934033926) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3457359)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 6376087631) (lf 126453501706256)) (node (lf 352291) (lf 118211393167559) (lf 1941613) (lf 1966243)) (node (lf 90068884532266470469812234) (lf 114912858300615) (lf 3482023) (lf 16241279077)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 1080978823360118984) (lf 3227941)) (node (lf 14161191059) (lf 3825639445) (lf 136903762043081) (lf 3211625)) (node (lf 85232590957988797898440714) (lf 4094124061) (lf 958565) (lf 16644243480)) (node (lf 30239724199943) (lf 13490512009) (lf 63228563054643) (lf 13087752250))) (node (node (lf 92919001325703) (lf 96768768688294) (lf 133604958691475) (lf 3309875)) (node (lf 47830433718291) (lf 31339772796951) (lf 120960977617098) (lf 3375485)) (node (lf 121506840682645) (lf 175925887434784) (lf 127558852591782) (lf 548894)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 136905641320629) (lf 15436636262))) (node (node (lf 112161730035853) (lf 132503030833297) (lf 14832804051) (lf 3547567)) (node (lf 118209782161559) (lf 3825655833) (lf 6241755165) (lf 9663963152)) (node (lf 2214846481) (lf 1745097) (lf 58830516477995) (lf 1597475)) (node (lf 15637815465) (lf 13758980237) (lf 2040049) (lf 14630559834))) (node (node (lf 114910844690577) (lf 102816485367955) (lf 119311441649815) (lf 3424599)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 6241853521) (lf 16644177936)) (node (lf 1400995) (lf 118210990497927) (lf 132507057873101) (lf 113261375242286)) (node (lf 129205167055019) (lf 13960339654) (lf 3244303) (lf 16108011622)))) (node (node (node (lf 188423) (lf 12684992653) (lf 63227757764691) (lf 3162407)) (node (lf 12013756563) (lf 12416622771) (lf 136903761928345) (lf 3457387)) (node (lf 120409073868947) (lf 499765) (lf 2007269) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 1666395090623021106) (lf 15369453626))) (node (node (lf 900812294115631238) (lf 1450033) (lf 133605361344659) (lf 3211577)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 120410617757850) (lf 3506557)) (node (lf 8117414157133615939732) (lf 614467) (lf 136905372803303) (lf 14630469662)) (node (lf 3288670247) (lf 1053962173263995074) (lf 16712114361) (lf 2031683))) (node (node (lf 3154370577) (lf 32439284441139) (lf 16443449557) (lf 3342661)) (node (lf 963853893275631750) (lf 101717107974297) (lf 121510666338508) (lf 102264245534736)) (node (lf 270361) (lf 1630279) (lf 1630361895557480490) (lf 14362632278)) (node (lf 1400875) (lf 15906611405) (lf 3195139) (lf 133055537627226))) (node (node (lf 936845490254913676) (lf 133603213631667) (lf 118761685926038) (lf 3490139)) (node (lf 1269787) (lf 1414162721943142426) (lf 1585318751787155488) (lf 10939990040)) (node (lf 1384611) (lf 127008023044231) (lf 1080994218402152620) (lf 102266795671606)) (node (lf 1053944579064422562) (lf 5436465225) (lf 3244315) (lf 16242311282)))) (node (node (node (lf 10134560903) (lf 1433647) (lf 63227757748243) (lf 3309867)) (node (lf 86321931657363) (lf 12685090997) (lf 51133398278171) (lf 3482023)) (node (lf 51131384569877) (lf 103916399665309) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 127005338443943) (lf 50033081294923) (lf 134156727894226) (lf 16644522042))) (node (node (lf 614411) (lf 3288702993) (lf 8929206034056095482002) (lf 3506491)) (node (lf 30238650327047) (lf 828762948696850582) (lf 761947) (lf 3408255)) (node (lf 10551960966121102983190) (lf 1663171) (lf 136904835915945) (lf 15704342558)) (node (lf 3288670217) (lf 7315497035) (lf 1121530463204868280) (lf 126457662455886))) (node (node (lf 5301854219) (lf 63225878470707) (lf 1761367) (lf 3162443)) (node (lf 1253401) (lf 136901614297241) (lf 778331) (lf 117657408552976)) (node (lf 10805805200) (lf 47834057990151) (lf 1062978719843958954) (lf 15435874339)) (node (lf 58827026554891) (lf 5436465227) (lf 3293443) (lf 15704342629))) (node (node (lf 1543675923) (lf 8929061901273753084066) (lf 1777753) (lf 3408225)) (node (lf 50031738724379) (lf 103366643826858) (lf 106994141370980030466244642) (lf 113259898847256)) (node (lf 1482921) (lf 1646665) (lf 16175177905) (lf 117659958689846)) (node (lf 4094042157) (lf 12396576851988690042896) (lf 3490077) (lf 4094042157))))) (node (node (node (node (lf 1335431) (lf 11879686315) (lf 132505178595473) (lf 3522847)) (node (lf 5570256915) (lf 4094074931) (lf 5973286937) (lf 3424615)) (node (lf 50031738740763) (lf 1548349) (lf 827491) (lf 126454038577176)) (node (lf 1026919682631073954) (lf 14027399367) (lf 1990771) (lf 128655075131446))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 118211795902611) (lf 3211569)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 121510733439179) (lf 3449251)) (node (lf 121506572230805) (lf 4094107681) (lf 127558852821190) (lf 11677319198)) (node (lf 127005875364007) (lf 99740291179273090748661770) (lf 7852679221) (lf 14631329882))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 5973385237) (lf 3440961)) (node (lf 118207768879251) (lf 1515577) (lf 761941) (lf 83572547584016)) (node (lf 2214846489) (lf 1679555) (lf 9150666052578913616040) (lf 12215148598)) (node (lf 15637749927) (lf 14027432139) (lf 208914994659388) (lf 15369683030))) (node (node (lf 1187857) (lf 102816619602099) (lf 12617996333166656798742) (lf 3490127)) (node (lf 119309428007061) (lf 1531963) (lf 6376087583) (lf 128652524994576)) (node (lf 417827) (lf 127007486189767) (lf 7315742797) (lf 2031651)) (node (lf 102816082665643) (lf 114363102478534) (lf 3514795) (lf 16242221170)))) (node (node (node (lf 106663500726406) (lf 12685025453) (lf 1080978823225868432) (lf 3260709)) (node (lf 10403111059) (lf 7852204085) (lf 119311441666201) (lf 3309929)) (node (lf 102814874558611) (lf 499771) (lf 1876195) (lf 10469228572)) (node (lf 56628540203047) (lf 14564335817) (lf 1666395641519816786) (lf 113262180548666))) (node (node (lf 110511187370119) (lf 11812593834) (lf 133605361377491) (lf 3359031)) (node (lf 17044108140551) (lf 1396146674501828646) (lf 990912328639266970) (lf 3391869)) (node (lf 121508719763613) (lf 175925887369248) (lf 127008761233574) (lf 1597470)) (node (lf 8486285992611741450374) (lf 129207314800843) (lf 1103514964915290292) (lf 15705071722))) (node (node (lf 2080514059) (lf 132503030800529) (lf 16443416787) (lf 3178821)) (node (lf 118209782145171) (lf 3825639449) (lf 761885) (lf 10939924496)) (node (lf 270367) (lf 1745101) (lf 1630362445917470794) (lf 1597603)) (node (lf 12416524425) (lf 14832771277) (lf 2031856) (lf 15369715802))) (node (node (lf 792721505079361672) (lf 133603213615283) (lf 118211661586583) (lf 3490135)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 5973352481) (lf 85772107743256)) (node (lf 1466531) (lf 127008023109831) (lf 132507057873069) (lf 119858445107246)) (node (lf 837765199746654370) (lf 13893189830) (lf 3490065) (lf 16644882534)))) (node (node (node (lf 319495) (lf 15906349229) (lf 63228026200147) (lf 3309863)) (node (lf 14161240211) (lf 12685058227) (lf 1117012018962530504) (lf 3244397)) (node (lf 119857237680274) (lf 4094009373) (lf 1892455) (lf 13087506460)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 134706483716307) (lf 126456320278586))) (node (node (lf 106507) (lf 3288719405) (lf 8043744303020015894674) (lf 3359035)) (node (lf 30238650327059) (lf 101717107957927) (lf 1810525) (lf 3539325)) (node (lf 8117414157133615939724) (lf 680003) (lf 132506789404873) (lf 827422)) (node (lf 3825541159) (lf 1679437) (lf 16712016089) (lf 2031811))) (node (node (lf 5301854225) (lf 63225610018867) (lf 16443482325) (lf 3162439)) (node (lf 963870386017198226) (lf 136901614297269) (lf 121510666338460) (lf 9664225296)) (node (lf 270353) (lf 47834058006599) (lf 129207851638955) (lf 14630469667)) (node (lf 58827026571307) (lf 14832738445) (lf 3227907) (lf 16644784218))) (node (node (lf 936845490254913672) (lf 133602945163411) (lf 972895731106496662) (lf 3539291)) (node (lf 17044376608787) (lf 103916399648939) (lf 1859683) (lf 100065759117336)) (node (lf 1417379) (lf 7896134315035445444742) (lf 1067481769849749676) (lf 12214362166)) (node (lf 1417261) (lf 5436465169) (lf 3277083) (lf 2031856)))) (node (node (node (lf 11208302727) (lf 26941189349415) (lf 63228026183699) (lf 3457325)) (node (lf 117108257235091) (lf 12416622741) (lf 12765570287955625001034) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 128108608643271) (lf 16107405340)) (node (lf 100616656707719) (lf 58829979639883) (lf 134156727894194) (lf 13826023502))) (node (node (lf 2885902347) (lf 3288670225) (lf 5973385299) (lf 3522875)) (node (lf 47830836371463) (lf 101167352135846) (lf 6241869853) (lf 3441023)) (node (lf 1318945) (lf 1728707) (lf 9150666052579048063176) (lf 1966110)) (node (lf 3825541129) (lf 5167996941) (lf 7852630077) (lf 16107814990))) (node (node (lf 3154370567) (lf 63225610002451) (lf 48934106587207) (lf 3244363)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 778319) (lf 119856431841296)) (node (lf 10805772432) (lf 56630687883271) (lf 129758144315562) (lf 15436374118)) (node (lf 58827831861259) (lf 5436465223) (lf 3326211) (lf 15705350250))) (node (node (lf 1812111379) (lf 8929043885775664726162) (lf 5973401685) (lf 3490145)) (node (lf 32437673615379) (lf 103366643826842) (lf 133606435250403) (lf 117657945423896)) (node (lf 1876137) (lf 5436416071) (lf 16175145169) (lf 119858981978166)) (node (lf 3288702989) (lf 132505178595533) (lf 3359007) (lf 3288702989))))) (node (node (node (node (lf 1597575) (lf 12684992683) (lf 132505178579089) (lf 3178789)) (node (lf 10403094675) (lf 7852171315) (lf 136903762043093) (lf 3457383)) (node (lf 85231410240267290920763402) (lf 4094124085) (lf 860261) (lf 128653061865496)) (node (lf 1368103) (lf 14564270279) (lf 64329148555315) (lf 16107618358))) (node (node (lf 891803995751907463) (lf 97318524510375) (lf 133605361361107) (lf 3162419)) (node (lf 1237015) (lf 1499191) (lf 121510733373595) (lf 3187075)) (node (lf 103914386186381) (lf 3825606689) (lf 127558852821158) (lf 12214255646)) (node (lf 127005338427527) (lf 120410416455883) (lf 13724904574675183108148) (lf 1597541))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 7852433429) (lf 3506497)) (node (lf 100615582834823) (lf 3825655861) (lf 6241820701) (lf 85771570872336)) (node (lf 2214846489) (lf 1745091) (lf 1925227) (lf 12482723875)) (node (lf 12416589993) (lf 14832738507) (lf 208914457788476) (lf 16107880534))) (node (node (lf 82209907429036952849055752) (lf 100617462112403) (lf 12617996332616565440534) (lf 3244369)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 6376054815) (lf 16107307024)) (node (lf 811043) (lf 113812943986823) (lf 7315742765) (lf 2031779)) (node (lf 129204361732267) (lf 114363102478534) (lf 3547567) (lf 2031717)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 1728595) (lf 3309861)) (node (lf 12013723795) (lf 4094074901) (lf 136903762043033) (lf 3342697)) (node (lf 120407060603027) (lf 4094124077) (lf 1908965) (lf 10940022812)) (node (lf 56628003266567) (lf 15638077641) (lf 1666395641519816754) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 11812593830) (lf 120410953375891) (lf 3424567)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 120960977617050) (lf 3416479)) (node (lf 6936696433977169445004) (lf 175925618933792) (lf 1908841) (lf 13825064990)) (node (lf 8486322021408760414342) (lf 981897982156300482) (lf 1117027413064843444) (lf 1966147))) (node (node (lf 2080514055) (lf 1080961228892078224) (lf 14295916693) (lf 3227973)) (node (lf 118209782145159) (lf 3825541145) (lf 121510733455517) (lf 95667175669776)) (node (lf 270365) (lf 1876173) (lf 1630362445917470762) (lf 13825064995)) (node (lf 15637881001) (lf 15906513101) (lf 3162371) (lf 126458467762266))) (node (node (lf 936836693155217544) (lf 133602810945683) (lf 118761685926086) (lf 3359067)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 1585318752055656480) (lf 10200793112)) (node (lf 1859747) (lf 118211393151111) (lf 130307900154029) (lf 16107552814)) (node (lf 1053937981860438178) (lf 1712209) (lf 3424537) (lf 16108044394)))) (node (node (node (lf 581639) (lf 15906218125) (lf 63228026216531) (lf 3162411)) (node (lf 14161436819) (lf 12148170901) (lf 1117012018828214424) (lf 3309933)) (node (lf 119859250946194) (lf 499757) (lf 1612345848116297798) (lf 117658213859356)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 134706483585203) (lf 128655343566906))) (node (node (lf 221195) (lf 3288719401) (lf 8929188018558074372242) (lf 3391803)) (node (lf 47830836371475) (lf 101717107957911) (lf 6241869909) (lf 3359103)) (node (lf 8117414157133615890572) (lf 811075) (lf 132506789404841) (lf 1875998)) (node (lf 7046766631) (lf 5436448843) (lf 16712016057) (lf 119860592590926))) (node (node (lf 5301985297) (lf 63225878454323) (lf 14832803989) (lf 3211591)) (node (lf 963870386017198214) (lf 101717107875993) (lf 121510666272924) (lf 13087408144)) (node (lf 88521223381137) (lf 56630687899719) (lf 129758144512202) (lf 14631067738)) (node (lf 58827831877675) (lf 15906480269) (lf 3260675) (lf 15435874405))) (node (node (lf 7674638256168252833928) (lf 133603213598867) (lf 118761685827734) (lf 3318163)) (node (lf 32437673631771) (lf 103916399583387) (lf 63229100089443) (lf 102264782405656)) (node (lf 1482915) (lf 8486430125394151096454) (lf 1080994217999302828) (lf 13087719478)) (node (lf 3288703019) (lf 5436448785) (lf 3326235) (lf 16644980850)))) (node (node (node (lf 13355786375) (lf 3288719403) (lf 102158438020455122562727954) (lf 3457327)) (node (lf 99516339658901) (lf 16443187381) (lf 12765570287955625000986) (lf 3424627)) (node (lf 85837127663781805736280076) (lf 103916332548268) (lf 128108608643239) (lf 16644276252)) (node (lf 127005875314855) (lf 50033081278475) (lf 134156727763122) (lf 14362001475))) (node (node (lf 5033385995) (lf 11215841098488869093392) (lf 6241820755) (lf 3350935)) (node (lf 47832447049751) (lf 101167352135830) (lf 6241869909) (lf 3473791)) (node (lf 18144022470681) (lf 1859779) (lf 9150666052579048063144) (lf 16241279006)) (node (lf 7046897705) (lf 6241787981) (lf 7852499005) (lf 16644685902))) (node (node (lf 5301854215) (lf 92484965266054652776169490) (lf 48934106587159) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 136901614182553) (lf 778271) (lf 9664503824)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 15704809578)) (node (lf 90067113590792198824411146) (lf 5302214727) (lf 3350935) (lf 1966181))) (node (node (lf 3422740499) (lf 8929061900174174208146) (lf 5973401673) (lf 3514795)) (node (lf 50029859659795) (lf 103366643761306) (lf 8634112179769926238370) (lf 119856968712216)) (node (lf 1482925) (lf 5973286983) (lf 16175145137) (lf 12214640694)) (node (lf 7315267629) (lf 114912858316945) (lf 3408159) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd423fcc42d08dd 0xfbc1f447fb871a 0xfb41c283e88ffb 0x17f635c85fc8fff) (w 0x200e09d88018c82 0x4ea402c6b90c81 0xffc1f44807820a 0x19262f386489013)) (q (w 0x13f4292480b865e 0x203e2468350901b 0x20460a684df09e5 0x1722409c5fd0cf1) (w 0x204240ac5e90d6e 0x1ae435b48179026 0x206e2e488198cf2 0x1ae431a481d89e6))) (q (q (w 0x194433b860e8c6b 0x178c343481f82e2 0x4ea410c51b0d0f 0xeb42554817902e) (w 0x209623683ec9047 0x1512413c2c5057d 0xdbc1f64829838a 0x20b621684aa9057)) (q (w 0xfac417c3c50ff5 0x20ce1e283ea9063 0x20d61ff840306a1 0x20de0618275057d) (w 0x17b2302c5e70c09 0x7ac11845ed8cfe 0x89241dc1a31073 0xfbc1f5483d831a)))) (q (q (q (w 0x210613982fa907f 0x1794421c6c10b91 0xc2c38e48458c06 0x1c940f587288617) (w 0x212605382be908f 0xfb2425c0c908ed 0x73c15e48319062 0x14aa426c19f0a56)) (q (w 0x9dc006484f834e 0x1a9c313485182da 0x5c413086070c4f 0x2156186832890a7) (w 0x8b242bc29f0b5d 0xa4c13c48598486 0x217631a864090b7 0x19ea42fc1a50a4d))) (q (q (w 0x32430c6ad0d5e 0x39a3a9c7a10ea6 0x19fc33e47a185ae 0x13c4431c6470cfb) (w 0x198e34d866290cb 0x18ba332c67f0cc9 0x204c27845e18bc2 0x1ab435786428c5f)) (q (w 0x21a6087800c90cf 0x19e4435c6b90cdd 0x21be357863690db 0x21a43c848718bfe) (w 0x32434c78b0e92 0x4343abc7a50eae 0x323d2c8690222 0xf923a4c78b0e92))))) (q (q (q (q (w 0x1af42e4478b86da 0x203e244880e8d7b 0x12aa2f1c5e30c3d 0x18b230fc33b067a) (w 0x21a6320862d8d72 0x1532439c25105dd 0x19aa43ac5050a12 0x21de300866b8d4a)) (q (w 0x3243cc08d01b1 0x18823a2c7770e8a 0x69416146218bce 0x1ab635786ac90f7) (w 0x18222f2c5e50c05 0x180e0b886330d52 0x183413185d90c51 0x18ce32683408bb3))) (q (q (w 0x177e0b885df0c21 0xa2e1a0828b103d 0x79417d82b50461 0x1846289859c856b) (w 0x11ca40fc8630659 0x5b41614863885e 0x7ac115487d82d2 0xce419e847890ff)) (q (w 0x220e0f5855c9103 0x1982442c1a5045d 0x19c2330c6790d72 0x13f42d046b98d5e) (w 0x22261b683ea910f 0x8c21bcc33906f1 0x201435b488b834a 0xc6435bc5c9065a)))) (q (q (q (w 0xce419f852c900b 0x1f9c30182d0911b 0x220443e800c85a3 0x1e743a8800c8c07) (w 0x21f627b873a8ea3 0x166a447c2970149 0x156a448c50d0a26 0x156e1d481e70ade)) (q (w 0x224e244842508e5 0x1b020d6c1690359 0x9c415f46c18cfe 0xf1420648958186) (w 0x225e1f583ed071a 0x226628883cf0aed 0x226e1a5834d0819 0xbc244ec37107d5))) (q (q (w 0xcba44fc31103b2 0x103c25948a18472 0x2296119822e9147 0xfaa34fc6a50d3d) (w 0xcf423848a786de 0x219c19544718672 0xe5a433c3190b8a 0x14442ba4397839e)) (q (w 0xa4c14d82fc8aeb 0x22ae0f2822c9153 0x2176195885d05dd 0x181c456c6a70b9d) (w 0x76c457c1710002 0x1abc34e48b183aa 0x22ce1ca80328d3b 0x173e2e885cf0001)))))) (q (q (q (q (q (w 0xfaa2e8c38506f1 0x17441f448b58046 0x8140f845d187da 0x22de165870a83e3) (w 0x22e63cd81d90ee1 0xd4245dc3a707d9 0x179c31e48bd8802 0x18f60c6851a8bcf)) (q (w 0x14060b7850d0a01 0x8c245fc3ad07d9 0x7ac11648c183a6 0x44c21784b29187) (w 0x231e08984ae918b 0x8b2349c69b0d25 0x232e10388c9841a 0xbba0e0c1c10459))) (q (q (w 0x1abc34848cd84b6 0x233e22684368d23 0x8ba468c40107d5 0x179c17648d3848a) (w 0xcec19e84b291ab 0x196e353865a91af 0x74246cc3ad0965 0x1b9a46dc38b0712)) (q (w 0x237e3b788dd8472 0x12ca470c29f05c5 0x1a9434248e3885a 0x23961b683ec8d0b) (w 0x239e010802508f1 0x11da474c45106a1 0xdbc23c48eb804a 0x5e60bc82e291db)))) (q (q (q (w 0xfb2477c6930aa1 0x70c0d648f18672 0xb0c47ac2bf11e7 0x1be4379800c91ef) (w 0x23c619d88f08de7 0x17a62f486ab0b8d 0xd0400088ad0c99 0x94c12c88ae8c9b)) (q (w 0x22b615185ae84a7 0xb0a0b9c1730019 0xb1415e48f984e6 0x23f6139830291f7) (w 0x13ba27fc50d09fd 0xd3426b481f903e 0x10b423944d589aa 0x212e407884a89af))) (q (q (w 0x12bc47fc4550b35 0xeb41f24901884e 0x11e41c384729207 0x241e02986d0920b) (w 0x13ba2ecc5d902e1 0xf1c25749099026 0x2c409d490b8966 0x9cc2d0490d89ce)) (q (w 0x24462918500921f 0x17fa489c267057d 0x206c27749158d5e 0x246635c86ba922f) (w 0x12ec48dc5c9093a 0xe7c326491d89b6 0xe14295439b8736 0xc64195439f871e))))) (q (q (q (q (w 0x154c1758592923f 0x12742f4866e85d7 0x19be48a86708bd3 0x104620c84110c99) (w 0x10661ce80f90941 0xbea338c1a70019 0x4ea48ac2990546 0xdb423c492181ee)) (q (w 0x249625d84a09247 0x17220e0c1c10461 0xe641f446bb8d76 0x127c43684ee924f) (w 0x177431f865e9253 0x1672495c001074a 0x19841f0492d84e6 0x14dc293466189e6))) (q (q (w 0x12ec48b492f833e 0x1724360866c9263 0x201a499c4650d83 0x133448b4845908a) (w 0x67416b82c0926b 0x194e3298340926f 0x172249cc0250a4d 0x172c3b746bf8d7e)) (q (w 0x19b633f866c8edf 0x1b0a499c0bf1265 0xbce2e482f30bce 0x247a49dc6af0d75) (w 0x18c249ec6810c92 0xabc36186318c96 0x8c239493f8b92 0x54c48b494188de)))) (q (q (q (w 0x251616d85ba9287 0x11ba3b7c76f0ee1 0xb024a3c94106ee 0x6b24a4c0250046) (w 0xaf415f894b8042 0xafc0bd894a929b 0xf3c1f4494b857a 0x254605f813a929f)) (q (w 0xb0a4a9c091057d 0x67c29349558046 0x16724acc53b12af 0xd024adc5ab04d2) (w 0xdc4296464f8c9e 0x1494414852c92bb 0x18de49d86369053 0xa8c17e493b85e2))) (q (q (w 0x249e1f7892692bf 0x11bc23c80cb092d 0xd06328834092c3 0x1722328c3ab0955) (w 0xa642d7496389ca 0x14c24b2c59b0b42 0x6de28b851b036e 0xaba28bc67f0ce5)) (q (w 0x24f42774673817e 0x259e0a68916927b 0xbba4b4c3af0aad 0x206427846378c6e) (w 0x127a40cc4bb12c6 0xf8248cc5c91232 0xdb4237496386b2 0x140619f850092d7))))))) (q (q (q (q (q (q (w 0x2442447c089111d 0x5bc27f49118672 0x9fe0b6827e89ff 0x10d20d5c1690355) (w 0x144c2d64435867a 0x140e0b785028b5b 0x9f21bac33906e9 0xcf421c427d82da)) (q (w 0x7b60b581ec8873 0xeba0f7c16b03dd 0xcf421b43af8676 0x10ee19e843a886f) (w 0xdda0d7c169035d 0x5b413d43778672 0x9e60b6827884f7 0x16ba42bc51310ad))) (q (q (w 0x5ac0f945af8a26 0xece19d83b283e7 0x20ba1d8c33b0761 0x143c29f482f8676) (w 0x14f6287853c8a7f 0x15122a0c50f0a81 0x14442bb45458a1e 0x15c628885708aef)) (q (w 0x150a2b9c5110ae5 0x5b442d45438a1e 0x233e19e88ce90b7 0x22b20f8c16b03e1) (w 0x58c0f048ad88aa 0xe9619983a483c3 0x78a1d1c3330745 0x141c29841e382c6)))) (q (q (q (w 0x14c628585a68a0f 0x982131c16504c5 0x59412f426182ca 0x15a6284856884bf) (w 0x77a20fc335083d 0x5840ca41df82c6 0x64e0b08192832b 0xd7a1b0c33106c1)) (q (w 0x59c27c435f8662 0x13ee0b384fa89f3 0x201a2d3c0c51125 0x31c49b480789ca) (w 0x249626d89249127 0xb42429c16510a5 0x5ac33842d18eca 0x24ae199892a8ce3))) (q (q (w 0xe6a458c1631161 0x1374330439b8666 0x198626d893089bb 0x205a208c3350821) (w 0x136c494481789be 0x206626f88189253 0x22edc5db0001 0x174c00045dd8bba)) (q (w 0x17562ea80008ba7 0x5c2000c5d70001 0x18240b845d78c0e 0x182630581708c0f) (w 0x5c2305c60d02e1 0x187410141718c1e 0x172636185c88407 0x17ba2fcc6af0bf1))))) (q (q (q (q (w 0x1a6c10145ef8d4a 0x17ee33f85fa8407 0x19522f8c64b0be1 0x1a9c309460d8d4e) (w 0x184e35386168c1f 0x181a2e9c6a90ba5 0x1a8c2ea46078d52 0x182635186088bab)) (q (w 0x230bc6a30c9d 0x1a6430540018d32 0x176e33b85da8c17 0x17da1a0c6770681) (w 0x18fc2ee45f78c7e 0x5a60b4800c8bbb 0x320bbc1770019 0x57c006416f82de))) (q (q (w 0x5ae0b5800c82bf 0x320b6c16d0019 0x1d64006417582ea 0x18fe391800c8c3b) (w 0x32325c75d0019 0x1c3c006464f8ec6 0x19de3b3800c8cab 0x3233fc75f0019)) (q (w 0x140c2400d8d9a 0x260048184800b 0x13e20c2c74d0309 0xcdc27d44f9866e) (w 0x13e628284f889f7 0x13fa27dc50509f5 0x14342814699867e 0x1a6e28988ac8a07)))) (q (q (q (w 0x57a0b7c33f02dd 0x1e9c30e415f8e96 0x6163d481848c3b 0x192a31fc72d0c7d) (w 0x1ec4327464b8f56 0x195638a86548c9f 0x19fa33bc7b50ced 0x1b5c006467f8f5a)) (q (w 0x1a8e2738950801b 0x119a352c4e71265 0x1ae433584a30272 0x258a353c6bb0d7a) (w 0xadc42d46a9873a 0x1b0e002816c8d5f 0x1c9436780550ed5 0xc04888f68d9b))) (q (q (w 0xbf410381ee8d9f 0x1c5604a870f8606 0x18aa391c8150c81 0xe9c1f4462b8bb6) (w 0x1d2e07c86a28e4b 0x16823a6c44b11fd 0x17723acc59d089a 0xc5c2ef475d816e)) (q (w 0x1d8e391832e8ebf 0x19a23b3c0970869 0x103c2cf476b8bba 0x1ea612888268f4f) (w 0x1eae42185e50275 0xcaa413c41d0735 0x1c8c195485b8c92 0x23fe2c485c4915b)))))) (q (q (q (q (q (w 0x1584498c20b0aed 0x94442449338aae 0x15a41a086969093 0x19641b046978402) (w 0xeb449949378bba 0x258e207847292a3 0x11e2367c0970d9d 0xe7448d496d86a6)) (q (w 0x25be0a9832a9237 0x11dc23780910871 0x15a634a856892e3 0x13f41b485350a49) (w 0x1a5618b81708a6b 0x155a4b9c4fd12c9 0xda423b497589fa 0xefc1dc83e092ef))) (q (q (w 0x15ac1d585568773 0x25ee1e5806e92f3 0x1714430c86109dd 0x14b41c4852692fb) (w 0x16bc42b894a8713 0x25fe15185ae9297 0x13f44ba83c712d1 0x26061b9847692d3)) (q (w 0xc0c17f829504f9 0x18be317813a9307 0x10da4c2c641065d 0x119a4c3c4b1012a) (w 0xc3435b4989817a 0xe6e05e839a9317 0x1c524c6c35908c1 0x29c4b14715812e)))) (q (q (q (w 0x26461d884b0931f 0xcaa4c9c2730579 0x133c1a84995858a 0xf4c498499789a2) (w 0x782498c5570ac2 0x13c20f0c6090c32 0xa4c13f481b9036 0x20ba4ccc2c30582)) (q (w 0x2dc233499b8892 0x15ac2ab499d8836 0x122c2438350933f 0x15842b781ec9343) (w 0x14e429249a38aae 0x124c24883508a73 0x11441e687fa8927 0x261e4c384aa8ff7))) (q (q (w 0x12ba4d2c30d0655 0xc3419649a7821e 0xbfc049827c9353 0x1a7c2c649ab85f6) (w 0x9c416149ad8d7a 0x3ba4d8c0cd135f 0xe642af49b3805e 0x26d61cc84a28abf)) (q (w 0x207a20ac415104d 0x105c4c64827861a 0x7a417d46c18d82 0x10cc2d0498d84e6) (w 0x26e6057813a936f 0x26ee1e983c90955 0xbf24dec3cd06a1 0x9b42cf49bf84e6))))) (q (q (q (q (w 0x11403649c18b56 0x166c3b3859c9387 0x27161d683e88ecf 0x208a4e3c36d0a49) (w 0xea41a849c98892 0x273610581ec9397 0x273e11f86070c49 0x274648e839907d9)) (q (w 0xe96319865b0749 0x196e22a844d1045 0x118c230801906c1 0xd2c1b189708033) (w 0x272622889c893a7 0x2624cfc3a9133d 0xa0c429409d813a 0xd04350853093ab))) (q (q (w 0x1a861e388e88a63 0x14c24ebc14d0cc1 0x11ca148c2910886 0x166a221c431019a) (w 0x276e21189d98b52 0xa462e382910b81 0x277621981130965 0x22f2404c3a91011)) (q (w 0x2fc40348bd87fa 0x278613b830293bf 0x97a4f1c40507d5 0x9442c949e58c52) (w 0x27a61b883ec93cf 0x269a4f5c1a912b9 0xdc429549a78866 0x10e24f7c1a913db)))) (q (q (q (w 0x2444b549f18892 0x248a4f9c36d08ee 0x20a24fac095011a 0x14e24fbc5250726) (w 0xf3c1a8453986ca 0x27ee20b846293f3 0x11ba4fec41708c1 0xbf24ffc3630862)) (q (w 0xd8c2374a0190a2 0x281612882bc9407 0x122503c6310561 0x13f44144a098796) (w 0x8404881689053 0x8bc0d384fe9417 0xeb44f444ff83d6 0x283e1b78476941b))) (q (q (w 0xa2a413c4bb104d 0x6e40fe83c3088a 0x1c9a0fec11f023a 0x133449e428b829a) (w 0xc64266881e888b 0x28460f58302927b 0x219625d88651351 0xeca509c4fd0ac1)) (q (w 0x1de21ffc3ed07fe 0x15411f4a1580c2 0xfa2312c6070c4a 0x4042ee4a17880a) (w 0xa342e24a1981fa 0x175a146c3130656 0x176a50dc235046e 0xcaa50ec0ff0206)))))))) (q (q (q (q (q (q (q (w 0x5c250fc307059a 0xc0a510c235046e 0x1e1a511c2ff052a 0x11242cd4a258b96) (w 0x1543bc4a2788a6 0x28ae124822c9453 0x8c2516c4fd144d 0x24aa517c1c1035e)) (q (w 0x94118492b8076 0x24462c289109463 0x7c611781f10461 0x12ae25880950955) (w 0x149a519c249045d 0xf141d94a358336 0x13bc436849c946f 0x15641e483ae9473))) (q (q (w 0xbf251ec5611477 0x7140d74a3f84ee 0x1d1442889b6835f 0x16ac2ce4a418eee) (w 0x66c1154a4384da 0xbfc04982fa948b 0x4cc1098048948f 0x2343a24a498262)) (q (w 0x29361b283509497 0xf9a527c3050659 0x172c3a04a5186de 0x197252ac73d14a7) (w 0x282c23b465d8c12 0x11442574a5788de 0x293e1198a4e94b3 0x295252dc3cd07d1)))) (q (q (q (w 0x29641a84a5d89be 0x297e047816c94b3 0x12cc258844b1379 0xfb41f48385137b) (w 0x166c14c827894c3 0xb6c15f4a638b42 0x28de51b83ea94cb 0x266c23b4a6787da)) (q (w 0x29a61f6899b87d6 0x170a535c36f11da 0xe1c1bb4a6d8ace 0x10bc537c47908e6) (w 0x29ce21685a094e3 0x10b42cd82990b41 0xa6413c85a08533 0x242c52c4279885a))) (q (q (w 0xcbc119822c94b3 0x29de0d181f094eb 0x8c253cc1a50581 0x6aa53dc16b02d2) (w 0x6ae292852d038a 0xdbc476844908ed 0x15844e6855694fb 0x29fe1b6852c939b)) (q (w 0x6aa540c36906a1 0x9fc15f4a8386da 0x26640d6817b0386 0x63c0c488ae950b) (w 0x63e30985d68313 0x1642309c3cd0819 0x188411245918d3a 0x2a2612d82ac950f))))) (q (q (q (q (w 0x143428789c70fb1 0x23944cd89229517 0x1414457499b86da 0x8542bb4a8d866e) (w 0x11cc1b48a58951f 0x14b252cc88108f2 0x112c21b4a918046 0x2a56048859e9527)) (q (w 0x892468c36711a1 0x7c1f54a97830e 0x2a6e17c82c29533 0x1060208043115d) (w 0x10e2ac83c90ac1 0x1b2254ec0550e79 0x1b6202bc05700c2 0x15e02b872f00a6))) (q (q (w 0x1e6439e80f70e39 0x2a7e26684ee8db3 0xbfa550c56d0ab1 0x2a3e0218559151e) (w 0x2a8e1c6838f0b75 0xc3446ac8d50b91 0x77c2ed861a954b 0x1e4c002874883bf)) (q (w 0x5ac0b4822a8c37 0x2aa60c28005154f 0x2aa230dc0090c35 0x1431f4aa98012) (w 0x2aae39b80090e6e 0x2ab62ce875910ad 0x2abe0e381c3045d 0x9a558c8cb05fd)))) (q (q (q (w 0x13f42964ab386e2 0x2ade27e8526956b 0x167a55cc29b05f5 0x70c1154abb812a) (w 0x79c0f84abd838e 0x7945584abf8462 0x2ae61498ab89563 0x8ba560c3f50f79)) (q (w 0xe741f04ac38346 0x2b1e2188a6e958b 0xec6259890b0761 0x1c62564c1a30585) (w 0x1e0a565c4bb099a 0x6641174acd89ee 0x2b460d38230959f 0x28f2569cacf1555))) (q (q (w 0x7ac2b04a3d83d6 0x2b5e010883895ab 0x28fa3d3c5a30f4d 0x25040684abb9576) (w 0x69c1174ad988e6 0x794569816a95b7 0x8ba569c22d0e5a 0x79c5504add8042)) (q (w 0x2b8601880e895bf 0xd42571c39d0941 0x8cc40544098812 0x2b9608884ae9017) (w 0x1cca413ca5d104d 0xe1c4064ae78976 0x14ec2934ae98726 0x2bb62e5873c95d7)))))) (q (q (q (q (q (w 0xeba577c5b70581 0xb2c3b14af1869a 0x208435f476382a6 0xe3c2a2482189ee) (w 0x1f24240870a95e7 0x180e301875295eb 0x9fa57bc6990b41 0x2be616082bd011e)) (q (w 0x2bee01580c901dd 0x2bf60e581c5045d 0x2bfe1a483b30ffd 0xbf209fc13f1371) (w 0xe2c01949b994be 0x5340aa86c88717 0x2c0e0f589149603 0x1b42582c09f01e1))) (q (q (w 0xb745824a299452 0xcfc2814b058926 0x282e19e8a0a8a07 0x1b0a350c33b0d41) (w 0x13844fd46c38012 0x2b260678ac893f7 0x1aa220cc4e30831 0x139c4ce46a989c6)) (q (w 0x267626f884289cf 0x212a546c1671519 0x22444b2484b800e 0x14c628585309123) (w 0x1b021d2c3330749 0x235c4de46c189c6 0x77e0b181de92cb 0x2c1249ec14f1279)))) (q (q (q (w 0x136c43249bd8306 0x6260b0818890cb 0x35a274c4e90d4d 0x155a06ac0d50006) (w 0x61436140d7875e 0x138627089fc875f 0x2aea353c48b13a5 0x138c48d46c384ee)) (q (w 0x13fe00384fe9237 0x18e2ea85eb00c5 0x16722f5c7930c35 0x266230dc7590b5e) (w 0x12d425749d38346 0x13f449c837493fb 0x13dc28c4939901a 0x2c161d68a609577))) (q (q (w 0x6be0128521035d 0x14865338aff06f1 0x2c1e29383890a89 0x1562584c04500e5) (w 0x297c15e4b0b83da 0x2c3e1d687fe961b 0x2c462ac80430aed 0x19da589c00914f5)) (q (w 0x2c563f480050012 0x216258bc39d0aa5 0x23408a485983ca 0x15d61e485749633) (w 0xbf258dc3d70095 0x15c3664b1d811a 0x2c7e06582be8d9b 0x1632590c2731559))))) (q (q (q (q (w 0x240b7458d882e 0xeba591c50d000a 0x240b44b2584ca 0x1c7c26187d4964f) (w 0x113c22682a49653 0x291c08a82fe9657 0x2cbe0d38500965b 0x2502598c42d0b35)) (q (w 0x4442584b33885a 0xbfc18e8b24966b 0x2341814b378606 0x264c01082be9673) (w 0x2c9415f4b3b84e6 0x18fa59ec021033a 0xe1c4744b3f95ba 0x2d0623984791102))) (q (q (w 0x2d0e34c83730a55 0x2d1658882110ab1 0xafa5a3c197045d 0x69415e4b49819a) (w 0x2d3620789fc9697 0x1e9e24f87a70b89 0x210c40a85170d56 0x2d4612d82ae969f)) (q (w 0x2d4e55c8abd1645 0x2d5616a82d91645 0x1bca4afc95f1259 0x1c0c00287030012) (w 0x2d6638a859e96af 0x5aa5adc1e5148d 0xaf25aec009000a 0x3dc38c4b5f84ce)))) (q (q (q (w 0x2bc37e4b61820a 0x41438646fd817e 0x2c43bd40fb81f6 0x1c1237ec6fd0dea) (w 0x1cea3bdc18d015e 0x1cca372c6e500a6 0x2a1c2e44b6380a6 0x1e240c687ec950f)) (q (w 0x2d8e5b186dc96cb 0x1ba637480530e7d 0x10b44858b41095d 0x2da605f82b096cf) (w 0x7025b5ca5f08e5 0x15544874b6d83d6 0x44c4ee84330606 0x2c842d9892c96df))) (q (q (w 0x2dce2d9859e96e3 0x2dd616581450655 0x15ee2ac857b1689 0xafa5bbcb3d0581) (w 0x2a525bcc275152a 0xf5c2bb4a9594be 0x314064816a87af 0xcf41a3889096f7)) (q (w 0x9cc2cf4b7d867e 0x5e60bf817896ff 0x2e0610b821100e5 0x2e0e36d80530e61) (w 0x1d7a5c2ca5d1029 0x15ec116475f8626 0x78e01c81e28af7 0x8925c3c277136d))))))) (q (q (q (q (q (q (w 0x131432941e383c6 0x31c16044c58992 0x2e2e2c28af89713 0x6524aec1a712b9) (w 0x28d20cac225002a 0x9ac17e45378a6e 0x2bf45834b8d821a 0x183c0ca4b8f8a4e)) (q (w 0x10cc46341958bae 0x6945868a788c1f 0x2e46349854e961b 0x155a5c9c3ad0955) (w 0x253e1d68951129e 0x28160d282c51409 0x27125cac2331185 0x172c3e44b97880a))) (q (q (w 0x6940f84b998f8e 0x2e7608085ce9737 0x13f4575c19b15d5 0x15a63048568973f) (w 0x182626f814d1159 0x299a456c0150565 0x1d6421a4ba1804a 0xfd440d4ba38b42)) (q (w 0x1ab435c87a6974b 0x2e9e0cd822e8f4f 0x173a5d4c1870451 0x17c2e74bab8176) (w 0x19325d6c0fd0202 0x111c03d80130706 0x13c42e283c3006a 0x47c08e813b09de)))) (q (q (q (w 0x17ec2f2867d0d56 0x1334177863b0c6a 0xd626f831101ee 0x1ee3ff861307d1) (w 0x146428d83810a0d 0x47e07e8b9c823b 0x23521e1c0b51755 0x1642ed444783b2)) (q (w 0x1bf4398450780ba 0x18d628381708c27 0x21cc25d81050f4d 0x79c2ae4731820a) (w 0x814108855c90e7 0x101e203840891ab 0x2752204c1d905d9 0x2e7617882ed0106))) (q (q (w 0x255a5d5c4f70b25 0x1a442a94957839e 0x4725d7c4f70d76 0x2ec62ef868f8d1e) (w 0x2ece14a829b0579 0x26da5dac5071441 0x65c57c49b784ea 0xe461c880e8976f)) (q (w 0x1f52131c62b04c5 0xfd43df462b8976 0x9044554bb989e2 0xc0c10383209157) (w 0x2ac458a4bbb85fa 0x17542f9810a977b 0xd041e085c6977f 0x19a21a0c2c71442))))) (q (q (q (q (w 0x21420f810b0bee 0xcc419a84668217 0x19a6117876e8bef 0x2f0611981870442) (w 0x98e0b2808304c5 0x2f0e164823d065d 0x15725e2c4bb0b89 0x904116456f8ade)) (q (w 0x2f2616385d6978f 0x1b9a2b7c1e90add 0x2ee43754bcb80a6 0x2f36266871e9773) (w 0x14aa5e7cac10dcd 0x17450e4bd18a76 0x2f5603087be97a7 0x1e2250aca150e4d))) (q (q (w 0x1d545df4bd7916e 0x1bf405986ee97b3 0x9145a340b388b6 0x2d760c28b5c968f) (w 0x1d2e3a584bd1211 0x117e28b845f093d 0x272a484c0090229 0xe224e5c5570676)) (q (w 0x9341d741a18342 0x117c3d5424d8496 0x118a22fc9171086 0x245c3d5866d0936) (w 0x8e4375449b9086 0x18439e4bdb865a 0x2f7e0b482bc97bb 0x1c725f0c4bb0db9)))) (q (q (q (w 0x3e43e84be38632 0xebc5ae830297cb 0x132c263865297cf 0x132e082845e898f) (w 0x2be25f4c2510c6d 0x87c49d4af9833e 0x2fae082830d1316 0x2fb63e080bf0ef9)) (q (w 0x1a5a5f7c0ff0c99 0x17062e085c50782 0x149619f83390a49 0x1ba125c24b1611) (w 0xedc2504697808e 0x12e435d881b0d72 0x31c0d48ab29613 0xc08a4ab38052))) (q (q (w 0x2fce5f1832a97e3 0x45a5fac75f0989 0x4143b94bf78006 0x2fee04f80e697f3) (w 0x132a5efc16d17bd 0x1fc25fec7d50976 0xb5c4d948b99172 0x1c19c81aa9367)) (q (w 0x9a458f4bff867e 0x27c0754c0185a6 0x301612d86369807 0x2142ea85f3020d) (w 0x53c0aa86c6820f 0x17ce27a851a82ab 0x10562508415093d 0x146a603c4171239)))))) (q (q (q (q (q (w 0xe42ed4c0986b2 0xc7418d8aaa9817 0x11fc1f9881c981b 0x14004864e981f) (w 0x96c20b85929823 0xc7c10981309827 0x104e209864c8427 0x128a20cc4bd0831)) (q (w 0x2d721d0c1030742 0x63455d4c15840a 0xebc0048ba2982f 0x306e5ee87bc9833) (w 0x1c7c3a080f7113d 0x7643f7489f8f36 0x50c4904c1d8f32 0x1d2e0a1874a983f))) (q (q (w 0x1c225e5cbcb0e79 0x54c3774c2182a6 0x2c424d4c23829a 0x143ab449b8902) (w 0x1f846084c258012 0x309e1ac87ea9823 0x25d2612c7cd1849 0x1c72614ca130416)) (q (w 0x5443774c2b899a 0x51c36241518296 0x28a0a8c1510d92 0x28e097813508ae) (w 0x11e2362ca271121 0x2bcc1f54c2d8a46 0x30be4fb847695e7 0x30c606680cf02dd)))) (q (q (q (w 0x30be1b68a8b185d 0x2a2c4fb8a0b12d5 0x27de583851506da 0x2be2617c515185d) (w 0xdb423b4af982f6 0x6140028b269867 0x20c619d8830964f 0x2c8261ac36d11ca)) (q (w 0xfb261bc98d0d32 0x30c48948319062 0x6b601281ac9227 0x1baa61cc3ad1399) (w 0x30f63df8c3b80aa 0x158261fc41b177d 0x24c44c34c4182d6 0x2f7a621c34d0756))) (q (q (w 0x12043e34c458676 0xfac5e74c478e12 0x12043c74c4987de 0x120438b46f78dee) (w 0xf3c5c046ed8dda 0x2c6a1e7c5730ae2 0x85c1eb4571842e 0xf5e18d8b8c842f)) (q (w 0x2b12059c2a70165 0x137c60f457389c6 0xe8627283a08e2f 0x257a272c08f1639) (w 0x9dc5b7478f84ca 0x2a560018a9492bf 0x15a2562c27716b1 0x1e8c5ec45698a12))))) (q (q (q (q (w 0x1d2e26d874a9637 0xd226fc4df0c5d 0x59412940358286 0x94e26d87308287) (w 0x2a5226dc4fd0b35 0x138c571462f8016 0x11160a784448e63 0x105254ac9791885)) (q (w 0xd344c8441589c6 0x138e1d884370896 0x7ba105c20b16b9 0x14c39e4205840a) (w 0x2b8e1a988be9323 0x1e7a58ec0530e71 0x854588479f8bee 0x21fe0cb887e842b))) (q (q (w 0x2c1a5acc27102d9 0x44f24b6f834a 0xce41a3896093cb 0x8a60cb822892c3) (w 0x1b9a5c0c0550f79 0x5ec5db4b8d80aa 0x30bc0e289f6976f 0xbba4fbc9c714fe)) (q (w 0x258a5ecc31101ee 0x61c0f8496388f6 0x1ce4490871a983f 0x310e1388b48985f) (w 0x2582625c1e516b9 0x2d224b0c343067a 0x5ac5884c4d84ea 0x218e0668862989f)))) (q (q (q (w 0x314634c878f0c35 0x314e13988f511f1 0x9c462ac0cd11ed 0x225447989ae98af) (w 0x32c30148f38186 0x31660a6863e8197 0x2df40b78b2117bd 0x12ec4308bc498b7)) (q (w 0xeb449884aa90c3 0xb0c04b8998978b 0x317e1d685d098bb 0xf9a47ac8f5135d) (w 0x9c40b54c618806 0x39a631c2ff05fa 0x1bca632c09b02ae 0x55c09740cb8196))) (q (q (w 0x31a6138830298cf 0x36c1714c6b83d6 0x32c5ef817302ee 0x1c32065c45b12c2) (w 0x1cba4b0c14f029a 0x53439c4c6d829a 0x3ac45980e698df 0x25840868c589167)) (q (w 0x5c40098c0a98e3 0x245c4b1849e9817 0x39417149638a2e 0xb0c04c8197053a) (w 0x9d42188c4d0886 0x117c3e440e5819a 0x18462f87be85c7 0x1c8e39188a088bf))))))))) (q (q (q (q (q (q (q (q (w 0x31ce0b281670b25 0x32a47ac27111e9 0x105c5d54c7598ae 0x158419d816c9757) (w 0x31de63581eb0606 0x9cc18181eb18a1 0x5dc0b6861a98a3 0xe642e84c7982de)) (q (w 0x19244ca8b7898f7 0x13bc43086810b46 0x32a4cac4bb061a 0x91c11440cb81ca) (w 0x8a604b895281cb 0xfaa367c6cf1509 0x22f41f24953917a 0x2a1630f8c4087cb))) (q (q (w 0x310604980950b41 0x31f639d87310e5d 0x2c5a63fc10f18b1 0x1d342694c8189ee) (w 0x32160a687369907 0x278a209c41b0825 0x18423387bf06a6 0x1e6a643c8430cda)) (q (w 0xc341294c8997d6 0x105c4da4c8b90de 0xb8a4dac7c90ba2 0x105c25d8c870272) (w 0x315c02987c90dd6 0x1d040a686770b9a 0x1f5464487710fee 0xb8e3b88741029a)))) (q (q (q (w 0xc0c103845f03dd 0x1ed41388c5718c6 0x1dc417186770e82 0x22e463d8bae88bf) (w 0x31ee3fb87ed0fe2 0xd8c2568997113d 0x10bc2a984790732 0x22e463d84f7019a)) (q (w 0x1ed43f48c390fe2 0x17242f387f70a02 0x1fb43b886bb0d22 0x19dc3a0845f17aa) (w 0x1c2a171c2e30ee2 0x315c47987c90936 0x5345fe87c886c7 0xd8c3cd827518aa))) (q (q (w 0x53433b82e30faa 0x3345b343638e82 0x1a641d68bd488bf 0xd8c21985a10966) (w 0x1d043b882e304ea 0xd744c442e38cee 0xa1c12f86290002 0x145c34f83a10b26)) (q (w 0x210c35e89ad0cda 0xb9463b87f109ee 0x105c3d98765054e 0x41428b89b486bb) (w 0x6e424082d086c7 0x171c195892903fe 0xc3425d89a9051a 0x1acc3a08105029a))))) (q (q (q (q (w 0xd743cd83630c8e 0x1fb415387c9082e 0xb8c33b80790e82 0xd763ea87f70a02) (w 0x20841a98a6908f1 0x31dc4d787f1030e 0xbba1b1c0cd0fd2 0x191c31d832b0f52)) (q (w 0x41418684bb12c6 0xd7406683630f36 0x19dc3a0814d0fda 0x1f543fb850105c6) (w 0x13a41cd846686bb 0x1b04607835908fa 0xd8e421866d082e 0xc14631830d0f35))) (q (q (w 0x29bc11482c50c12 0x1efc1b187c9019a 0x1f9c3b287f706ba 0x1d040a687ed0f6a) (w 0xd763ea867700f2 0x2bd419582c5106d 0xc3464589950c86 0xd7462880cb0f36)) (q (w 0x19dc3a0814d0faa 0xdc428040cb85c6 0xb8e1d688bf139a 0x312a1aecb211675) (w 0xd8e1178231038e 0x29aa1cdc3190e25 0x10e4476463b819e 0x1022360c00314fa)))) (q (q (q (w 0xce42374409861a 0xf244c34771867a 0x33453843c9869a 0x295c0b78a7e8f53) (w 0x231a44fc36d13e6 0x255c57c48f3885e 0x2ce05986129253 0x2c1a309c175189d)) (q (w 0x184a4abc16902e6 0x83c025461382de 0x2a02025c06f00ea 0xfb24b1c7f90ee2) (w 0x2c53149878766 0x127a4c4c33f067a 0x201c3378a5d020a 0x26560a687328cdf))) (q (q (w 0x1c624d7c14d0e75 0x245a4dac7330282 0x53439e491794ba 0x29745f48b4e93e7) (w 0x2dd4057880294c7 0x29744c5480394ba 0xd241a584d29317 0x29c6124888494d3)) (q (w 0x25a427e83d31905 0x1d040828a6292d3 0x1f542e584b5061a 0xc345314a818b96) (w 0x2be6540873c94c7 0x12d457c810514c5 0x186a531ca810fa2 0x1aba540c1830a1a)))))) (q (q (q (q (q (w 0xb6c58f46af811e 0x94e437825295f3 0x250e52e89430e11 0x1fc258fc5cb0f79) (w 0x3140744be99236 0xd1c2694bfd8136 0x9cc4a54c0f868a 0x50439e492d925a)) (q (w 0x23ac629494b8e3a 0x7941d748eb91f2 0x297440d4c4b84da 0x1efc2078be89037) (w 0xdc028810697d3 0x19e4435849d0e62 0x29741ce83f509e2 0x41e2e5879a80a3))) (q (q (w 0x41a435c14d0e51 0x144364410794c6 0x30ec39d872b0e42 0x312c17e40518f7e) (w 0x12d40284c3b85fe 0x172c53184d50232 0x2a9e0868aa680a3 0xc7418d8ba71629)) (q (w 0x2b6c2e58aa71402 0x41c0288c4b8492 0x3214554405189aa 0x280418d831d174e) (w 0x2c041248adb154e 0x14626a810700a2 0x1edc25a8ba50db9 0x1e444ca8c4b14ba)))) (q (q (q (w 0x14626a8a6300a2 0x1dbc3df80610e81 0x33c47c405180a2 0x4340b541078352) (w 0x1425d2c841137e 0x172c3ea40518b96 0x313e0628c589897 0x2242628c14d0e81)) (q (w 0x14434c874d17d2 0x145894051896a 0x312c2e580509627 0x2fa648d87ee80a3) (w 0x2804625c10d02dd 0x31ee1228ba698ab 0x1b9a641c0510b99 0x2c8c39e805511a6))) (q (q (w 0x11bc62a8523063a 0x2c8a469c9c11282 0x7942db853b054a 0xbec1b9884f024a) (w 0x16542cc8c5505fa 0x14ec5a1816e824b 0xc741818b5d0ce2 0x166409281290636)) (q (w 0x1ef2092c50d0862 0x19c63cc812511a6 0x5bc469c373109d 0x16c42da859f04ee) (w 0x4963cc81250ce2 0x14b2338c19b17a1 0xbea5a1c373034e 0x2804428810d02d6))))) (q (q (q (q (w 0xc745758be69403 0xd3c5a18a010252 0x4943a68a4309a6 0x320c0288a630f32) (w 0x306c3b7412589aa 0x49602881250253 0x1db639980610ed9 0x250e247847b1285)) (q (w 0x250c4a3840f17d1 0x49464187bd14d2 0x1443e884b500a2 0x496531879a80a3) (w 0x220e1e983c71105 0x250e2258451128d 0x25a44418bd189a6 0x2f9e092805114d2))) (q (q (w 0xcac11980731601 0x2bec5eb43298652 0x4b45918329058a 0x3cc17e83050636) (w 0x10c42cc849f18f2 0x1ae425a8947081e 0x297440a86410d76 0x11ec4b38740825b)) (q (w 0x155c52e84b5025a 0xf4c1ea83c70ade 0x13544a184d3079a 0x1444b48a69024a) (w 0x6343bd8738825b 0x6746008b228653 0x30c447588f9092e 0x24b41e3856f18ea)))) (q (q (q (w 0x25a4534894309a6 0x4945f3812d00a2 0x298c2e58798824b 0x6343c3412d824a) (w 0x172c09444d58fd6 0x134c092812d1106 0x29a402889691286 0x1e44441876c824b)) (q (w 0x144534896917a2 0x1460928a630f6e 0xd8a092ca5d1231 0x303c028412d8386) (w 0x2b24066816a80a3 0x94442e44d38586 0x69453c82c3058a 0x4ee52e813a8adf))) (q (q (w 0x13ca230ca5d08c1 0x297427744f394ba 0x128652e84a089df 0x127224fca5d093d) (w 0x2974278449d94ba 0x119652e846489e3 0x118a233ca5d08cd 0x2974251446394ba)) (q (w 0xf8652e83e08947 0x17a23b6ca5d1009 0x297440f45e994ba 0x201652e89208ef7) (w 0x172240aca5d127d 0x297435e45c994ba 0x1aee52e86ba8d7b 0x1afa40fca5d1085))))))) (q (q (q (q (q (q (w 0x297417946bf94ba 0x1eae52e87aa85e7 0x621dcca5d0771 0x297440e401994ba) (w 0x210e52e8aa4903b 0x208242eca5d1279 0x29744d6482194ba 0x1d8e52e87629107)) (q (w 0x18da09fca5d027d 0x29745a7463794ba 0x111e52e844691d7 0x1e9a35bca5d0d6d) (w 0x29745d747a794ba 0x248652e8a869233 0x1112265ca5d0995 0x2974584444594ba))) (q (q (w 0x24ee52e893a925b 0x2ee22fbca5d0bed 0x29745f5493d94ba 0x126e52e849a927f) (w 0x2a7a4a1ca5d1809 0x297449a494794ba 0x1e7e52e879e926b 0x2182391ca5d0e45)) (q (w 0x29744be486194ba 0x211652e884492cf 0x28e24b4ca5d185d 0x2974065497d94ba) (w 0x26b628b881e8197 0x1c9a51cc66d08c9 0xfaa059c6fd0166 0x16ac60c46fd9292)))) (q (q (q (w 0x1843b747678ece 0x21de43b846694bb 0x1cb2531c35908cd 0x127a534c79d00c2) (w 0x1dba543c5ff0d72 0x61c08e4a9f80a6 0x2bee0f58b2c954b 0x1fca584c3a70f15)) (q (w 0x12143294b2d8b96 0xc142f444858906 0x283e0678a0e8bd3 0x2d3e1f884b909e1) (w 0x193259bc111166d 0x89221fc43f010a 0x10bc491464d836a 0x11161628444975f))) (q (q (w 0x4ea0cac64d0329 0x1f605480dd00fa 0x1de07487fb00ed 0x1aea054c069026d) (w 0xc3449d41378d5a 0xc1411986b68c9b 0xe341c389029773 0x20fe41f84f0871b)) (q (w 0xec259cc2711671 0x5a25e8c1130122 0xb0415f81a304e2 0x2fa60f58a2e97cf) (w 0x4925f5c1a50a59 0x105c2514c01882e 0x303e27b87f0980b 0x2d722b8c57100e1))))) (q (q (q (q (w 0x149260cc2df05ba 0x17c20a45338a66 0x128c09c8466882b 0x3156005800c985f) (w 0x127a4c2cb851309 0x21c4178449f882e 0x320e34f86bc98eb 0x50402c83c30275)) (q (w 0x200e0a28802990f 0x29d2644c86916d1 0x79c5e34a7583d6 0x24360a2890c978f) (w 0x1aea645c0bf0f55 0xe845f745918b22 0x1ae426084bf0946 0x1aec48d835b06aa))) (q (q (w 0x220a1aac39d09d2 0x154a1adc50b0a0a 0xd5225fc16302ce 0x105c274835b0662) (w 0xe7435d8691097e 0xd5607c813e8663 0xd6e41c826d165d 0x1dba260c85b0b91)) (q (w 0x1d2274c8a114ea 0x23bc35f485b8052 0xac06387a09143 0x1e8625d84ee8057) (w 0x4c2477c8010275 0x1a4c35f4a758136 0x84610888c2965f 0xfa41f583a71499)))) (q (q (q (w 0x25c13e4a4d906a 0x323603f85d897df 0x207a2ecc2850bb1 0xe744504c8f8cca) (w 0x324625d881a9143 0x2aa618e831b1551 0x324e20b839d0945 0x32563be87790f0a)) (q (w 0x1ccc39d8c930e7d 0x4dc2e3473f8e5e 0x325e1db83a29927 0xe400981d7115d) (w 0x1aec43787ab05e2 0x11f423f86528073 0x1aa664786a885e3 0x207a64cc4cd1035))) (q (q (w 0x326e1ac8a399472 0x440fd828f115d 0xcbc03e80dd0376 0xc34649401181be) (w 0xfdc1fc863281bf 0xfac1c386a08377 0x13dc3f541fb87d2 0x304414d82be851f)) (q (w 0x232c0cb87e1164a 0x68c3d88c6287f3 0x24c32748af87f2 0x79417d81a3115e) (w 0xb543fa43f987f2 0x1ec41fc8c1117ce 0x22be16083f9832e 0x8ac55e820d1821)))))) (q (q (q (q (q (w 0xfe41b14abd8536 0xb0c3f088af04ca 0x4419543f987f2 0xb5416c8c108023) (w 0x23bc19548af8fea 0x79455e82fa9927 0xfe415c82b7115e 0x282c34c890e856f)) (q (w 0x22be0f58993034a 0x2cec4578b390c9d 0x1c7255ec2b707f2 0x89c6238aa9126a) (w 0xaf418180c3032e 0x1ec452f864f1372 0x65e15b83f90fc2 0x126c2318935187d))) (q (q (w 0x3c0638709188e 0x1eac0798037032e 0x1d843d7845b029a 0x19b41fc80a705ca) (w 0x65e55e87f3103e 0xade06680cf0c9d 0xfe415b81970f8d 0x5043b641978e7a)) (q (w 0x126e336881e87f3 0x26124dccb2f0aa5 0x50438f4abd858a 0x1f4408287988283) (w 0x327612d82f2965f 0x2912438c87117b1 0x21a44d24bd9848e 0xc1c2eb486996a2)))) (q (q (q (w 0xc1e09c83c305de 0x1eac40a811f1791 0x17242f38143060e 0xb2402d805f0287) (w 0x1904196832f0612 0xb9c1954307970a 0x6ce0d981b9055a 0x3b21e2c3c512f5)) (q (w 0x55c570497b805a 0x3ac1ca88e895c3 0x434097439581ce 0x204e409813a91d3) (w 0xeba054c06b0151 0x3941158bc98486 0x172c3274c9f84ca 0xfb43ce4ca184e2))) (q (q (w 0x16461f84629947 0x24d435e87ab0cd6 0x1bfc39987c10902 0x245c5a684628f83) (w 0x311c5a6c6bd0cd6 0x308c39e87ab01e6 0x31c05385cb1732 0x1f0261fcca1019e)) (q (w 0x1e823e0c7d30eaa 0x207c33e87c1188e 0x1af4335879f1846 0xb942e581970ede) (w 0x33c063800f014e 0x1f066508273187e 0x826038820903dd 0x306a3e9cbe30659))))) (q (q (q (q (w 0x12ec3db4c3f8b96 0x3296573881a9943 0x15621f3c3d107cd 0x12ec2654ca783d6) (w 0x181409d873c8997 0xcac47787409953 0x23e41628b55014e 0x22a45ae48ef9326)) (q (w 0x22145124cab8386 0x32b44428788995b 0x18d2656c2350ede 0x5943b785cb0fbe) (w 0x1eaa31ac2830372 0xfbc40e4bad975a 0xd4c658c3eb195f 0x2eb43bc848108ca))) (q (q (w 0x182c2eb862904be 0x8cc31a88850efe 0x17dc14181b902ca 0x1dba305c0b10596) (w 0x1f9c44281710a0e 0x594119860b0f12 0x2c42fb82830372 0x8cc1658cad0596)) (q (w 0x182e57e85408bef 0x201231ac83307d9 0x18d41a8483390e2 0x6b60d683ea975b) (w 0x21263d588490c6d 0x1efa3e0c7c10581 0x1e9c3214cad8b96 0x31c43ea8bcd0656)))) (q (q (q (w 0x257c18e830501e6 0x1a6459182b518d6 0x2dc416982d718a6 0x316c41b80c3058a) (w 0x219c38f42b584e6 0x312c63885a3179a 0x21ec27e870f158a 0x20dc06182c516e2)) (q (w 0x11e216bc27318b6 0x20de1b68431019a 0xb5e2e582d70e15 0x172c16b82b50e15) (w 0x2de465582c2856b 0x23f410382730c5e 0x183c3ea42d7937e 0xc142d1869b10c2))) (q (q (w 0x2dfc04a82d690c3 0x1c7c22282be85af 0x9cc4308ba509ca 0x11ec2218af4888b) (w 0x2a0462d82d7088a 0x36c0a98b7d04e6 0x2c6a0a9c5cb056a 0x22fc3d0807d00b2)) (q (w 0x1dbc57a874111de 0x23e443f80cf0046 0x4642fe85ef0cfa 0x1914323819d038e) (w 0x25bc00283210c82 0x2a0417283050536 0xb141ae800f04e6 0x1f659d80db02f2)))))))) (q (q (q (q (q (q (q (w 0x13cc23d8a0f15e9 0x1bac27486470cfa 0x15541f483ef080a 0xd7406d807d1082) (w 0x23aa03ecb3b058a 0xc0c59487d501e6 0x7a418e88bf060a 0xb0c0028025186e)) (q (w 0x1c2c44980c705a6 0x9cc540869900fa 0x227203ec35d1676 0x6a41b8852b0afa) (w 0x1f6628807c81b7 0x5e6012802311f1 0x54c2e580db00f9 0x16dc2a2407d995a))) (q (q (w 0x36e426852b073e 0x54e59d869916e1 0x2c6418e8b550b99 0x2e8c2aa88410606) (w 0xfb406d8153117e 0x9cc01080cf07d6 0x36e0bc8b3b0006 0x2ae4591831d17e1)) (q (w 0x2cec2aa88410606 0x9cc16188bf033a 0xfb40a98b7102f2 0x9cc06d82c30352) (w 0x1f43de81791676 0x2ce410384e481b7 0x1f603e87bc82a7 0x184215ac3050981)))) (q (q (q (w 0x81c65584459646 0xa6c0e1827311fa 0x221c2918986840f 0x2c8c2ca88cb18a6) (w 0x81c08981c3053e 0x16cc42b834d0586 0xafc286816f05ae 0x148c53344e984e6)) (q (w 0x26340898c530b2b 0x2c8c27489bf16b6 0x14340b782d7053e 0x9cc16182bf0386) (w 0x13a613982bf16e2 0x5ac0b7833d121d 0x191642084e50c23 0x243c5b88a0b1325))) (q (q (w 0x21862aa85d0909b 0x264c457819f03de 0x54c5918b391862 0x14340b782d70546) (w 0x67e2748645109a 0xd8c0f784fd10c1 0x54c151819f0572 0x30c40b782d71672)) (q (w 0x13a4322884d0a1a 0x26fa03ec0db00fa 0x9cc15f82c3040e 0xb6c249897a81b7) (w 0x67e1238ba682a7 0x22ea103c83507d5 0x1f0415e42b986de 0x13a60ce82d905af))))) (q (q (q (q (w 0x2d72105c5110415 0x30b434c4445888a 0x2a82322ca73085a 0xb4c48947c183d2) (w 0x21860018c56909b 0x295a3d4c0030f51 0xf4c1e448678ee2 0xf4e00188f48793)) (q (w 0x2c4a108c211194d 0x58c0f04185830a 0x10fe19a843e83c3 0x54a19ac3350825) (w 0xc8c1a041538686 0x54e06381528683 0x2efa1a1c48f1665 0x72c5794413806e))) (q (q (w 0x21fe1b8884f15b6 0x292443c15b01e1 0x2fc53140a58242 0x22be5e08b688243) (w 0x1ffe3ff89f907d1 0x1bfa187c30f14d9 0x13cc27884810976 0x35e2bb80d68dff)) (q (w 0x221a109c2130265 0x72c52240338066 0x219436e41cb946a 0x4143c646d38da6) (w 0x168236ec72f0f6e 0x31f2432c43104ee 0x221e3998ae7135a 0x52e0a583f51035)))) (q (q (q (w 0x258245dc28304c5 0x2f8209ac13d026a 0x114c2d748eb80aa 0x23be0628c648b5f) (w 0x26247ac80f17f9 0xc341cd4913818a 0x25be1238bc88737 0x12ca230c35908c1)) (q (w 0xe924bdc4b11526 0x183434443a5876e 0x155c1058560876f 0x26fe61387bc8417) (w 0x7ea4fccc2109dd 0x5bc2d041fb8ff6 0x11cc2578a5f011a 0x3ba51ac42d1282))) (q (q (w 0x31c16d802d014a 0xfcc262402d82a6 0x175a052c4ef09e6 0x6e42e3828d03fe) (w 0x7820a9c32d0656 0xbbc176803d03ee 0x7f61c181fc948b 0x295e12082451555)) (q (w 0x1b41e884930e81 0xbc396873700ea 0x26c01780f114ae 0x1cdc0968a5715a6) (w 0x5ec611813d12c2 0x18fc1ad8b44825b 0x291c1248a5705f6 0xb9410d88471186)))))) (q (q (q (q (q (w 0x216c202888686b7 0x1cb40798111154e 0x2cfc1ca48478492 0x22a4099804704d6) (w 0x924423812f05fa 0x1cdc09e809f0e7a 0x30341ad8c230e5a 0xf3a423c12d12c2)) (q (w 0x794022821910b2 0x4f44238a571556 0x25840968c0d06b6 0x86604d88e8825b) (w 0x9d4218883715ed 0x6be0d783ea86b7 0x3a21e7c9ad0e61 0x1c4a14ec0ef053a))) (q (q (w 0x2d843c880f901f6 0x1c4e543813a81f7 0x20de3d580bf1451 0x1c2a0ecc1d91275) (w 0x2fe43be484796ea 0x1fbc5d587ea90b7 0x221e3e387f30fa2 0x13c4408847f098d)) (q (w 0x20460018ac6898f 0x6fe0df81b50a31 0x23a613a808d10f5 0xe224d6c4fd1881) (w 0x13f41b48ae910ce 0x1d645138b6a90cf 0x1e1252bc423068e 0xe341a84a63959a)))) (q (q (q (w 0x21445084a6d9392 0x1b9c0a4873c9503 0x2a4e16d8b88950f 0x28b65168ae906a1) (w 0x128a550c417185d 0x1f2553c417020a 0x5544c24aab87b2 0xb141b188a90222)) (q (w 0x1fc2562c22f0466 0x2b1e1cc87ed1232 0x99415d802307da 0x140c4f5823103a6) (w 0xb5c1ec807d1076 0x8c15d4acd8346 0x1f44bd83ed05f2 0x2b4e0d1823107b2))) (q (q (w 0x2b340c28247032d 0x68c117823103ca 0x68c56282d70fee 0x2b4a562c3d900fa) (w 0x5241cc8985058a 0x1f643ee87371232 0x8c40e986e10fca 0x27ac0d1822f0466)) (q (w 0xf6403e883b0a06 0x19741d146e1958a 0xeee28483bb0402 0x13dc0ca83150e35) (w 0x6d41dd854f0a0a 0x1884490803b02c2 0xa2435f86930b92 0x1b8c1de8066862b))))) (q (q (q (q (w 0x6fc0de8c970746 0x106c2ee88b10cbe 0x9442c785930a16 0x74c2a581db05f6) (w 0x1afc343831502c6 0x261414486bb0d3a 0x1ba419986b7060a 0x106c4f3406782aa)) (q (w 0x6fc0e988b105f6 0x1afc34384f71232 0x2c740dec6bb0d3a 0x1adc18289850512) (w 0x76c029872a83b7 0x1b540de86e283b7 0xa245c186e903b6 0x21d435b8305130a))) (q (q (w 0x4445c1815500ce 0x19e35f86930932 0xcdc0ca81bd0dd1 0x26e40fa8b830a12) (w 0xbfc0e981ef0aa2 0x261435b8289060a 0x1724310876f054e 0x2c0435f8693097e)) (q (w 0xa9c033897b0732 0x27ac40f85ed001e 0x1f4370876f0a06 0x1643ae406787b2) (w 0x1b1c36484c70f56 0x3cc08883ef02aa 0x1b7c007897b07d2 0x65636d86cb0daa)))) (q (q (q (w 0x237411c85cb0dd5 0x1b94370876f00ce 0x652033c6e10ede 0x1dbc40f867d00a6) (w 0x8e43b64195875a 0x5540ca86c90e1a 0x19c1d6897b0222 0xf6403e86e10ede)) (q (w 0x8c54d856080cf 0x22fc4bd8501004a 0xf6403e83ad141a 0x3b422c85ba82ab) (w 0x656063802905b6 0x11ec2748541188e 0x207c33e84f30fea 0x10143f088350806))) (q (q (w 0x1f428189eb07de 0x3a20dec00707b2 0xa457280a10892 0x4f46118961018e) (w 0x1c3f08835037a 0x258440d41bd880a 0x1f840de84b5132e 0x1c1f784050806)) (q (w 0x93439e41bd82aa 0x4b4387807504ca 0x308c0a681110052 0x55409e8c8512c2) (w 0x8220edc067037a 0xc1411782ff040a 0xb144c284c10466 0x9400f80230582))))))) (q (q (q (q (q (q (w 0x6f40aa811107d6 0x160a102c1db00ce 0x150c4c282330ae2 0x5641608893058a) (w 0xfac02580250046 0x27ac46885cb0e4a 0xf6403e8a990a06 0xfac16289488097)) (q (w 0x8260018067037a 0x2fca144cac30edd 0x81402585c90c92 0x5540de820903b6) (w 0x12e00180670006 0x1fd2033c5b705ad 0x22740d480670afa 0x23442a1415593de))) (q (q (w 0x5540e785b70a7e 0x14f42748540837b 0x1f8c2c687c283b7 0x81628585050f96) (w 0xfac1c7857d03b5 0x6f60aa81bd1292 0x226c13285ad0b75 0x1f4274894d112e)) (q (w 0x76e4a483eb07b2 0x76c3b789910dd5 0x18d41d9883b037a 0x5544a483ed0096) (w 0xaf40e88b2483b7 0x7465bb8b3d0036 0x7443f28c070f99 0xe640ed85810f82)))) (q (q (q (w 0x18d41f583ed0766 0x554280804b1292 0x2e640de83d900fa 0x299c132895482ab) (w 0x6f60d1883b06c6 0x1dbc58087230dd5 0xb142e587e9037a 0x2374543898483a3)) (q (w 0x7940be824e83b7 0x68c11881bd045e 0x6f40ed876e837b 0x12c0aa82c503a2) (w 0xe640798c0482ab 0x2c920dec56105fe 0x143c16082c3039e 0x1c2c0a2874083a3))) (q (q (w 0x19b428b8aa083b7 0x1fdc3ea8741133a 0xd4c1f483990f92 0x12c0aa840507d6) (w 0x275a104c7f51556 0x1f3439b85bb08f6 0x652132c5130a1e 0x6b431a88350926)) (q (w 0x15020cacab3000e 0x55c447834b0b96 0x20c218ac0ef01da 0x13a40ca83150922) (w 0xb5c0aa80291566 0x31c15f800717ce 0x99410482db1292 0x556104804b05b6))))) (q (q (q (q (w 0xfbc40f867d0dfd 0xb5c5cc81ad1846 0x55410484e90096 0x6f60f481bc84cb) (w 0x97c04180ab1951 0x221c1428a1b0c4e 0x8142e484c1054e 0x1d843e386bb0d3a)) (q (w 0x1f1c3e881bd130a 0x145c18287090fe6 0x1f4280881f0982 0xb1416a80050b96) (w 0x13a402582e504ca 0x55461183d90ede 0x19c4f740ab8412 0x19e10480ab0352))) (q (q (w 0x1f3461184810f41 0x207c33e81550e06 0x12e02580670f8a 0xb5c1198c231579) (w 0x55402581a3045e 0x209c612404b8412 0xd3c24085cb12a2 0x145ab85eb1646)) (q (w 0x12c0f88abf1732 0x308c0d1822f0466 0x2b2c1cd877a80cf 0x1220aacc470157) (w 0x5540518a0907ce 0x57445f831f17ee 0x71c1238b471292 0x7c455f800300ce)))) (q (q (q (w 0x68c11782330096 0x1a409740499846 0x8bc12788b500d6 0xa5c1608bb302f6) (w 0x172c0d182d5057a 0x252445f8bf7157e 0x12416a81a303e2 0x20cc37740678096)) (q (w 0x2ac37684810dee 0x8bc1198b9900ce 0x94416080a71846 0xb544a488bf057a) (w 0x68c02581f10092 0x2732024c1a31526 0x4ac26c40678752 0x124c07680ef08ae))) (q (q (w 0x1a616d80c7000e 0x7403485cb0fc1 0x1a654980250c6a 0x1f74035c30d088d) (w 0x7b44a6855904a2 0x14340c085110f26 0x31c18a81948147 0x940ce81a905b6)) (q (w 0x14c36940ab803a 0x2a8c2cb84af0e7a 0x226c20688df005a 0x253414b827f0156) (w 0x1a40d683ef0b96 0x124c077813d01da 0x1dbc0d4819d0146 0x9431a80030096)))))) (q (q (q (q (q (w 0x2a4c00e80070092 0x2432016c2db018e 0x287c50d873d023e 0x1ebc3ef87610f32) (w 0x26142f286490e12 0x1dbc007881f0b92 0x20741f786fc80d3 0x2cbc48687088147)) (q (w 0xc3417740ab8e7a 0xb462380a281db 0x4ac16280688257 0x12c024802d1732) (w 0x269440088068093 0x4ae00189d280d3 0x1220aac5b9141d 0x1220aac1550b96))) (q (q (w 0x11ec05140498c76 0x554289850f0b76 0x283a024c5cb0092 0x124611802d091e) (w 0x20d41e28a50805b 0xa41b780071096 0x31c53e813d190a 0x28e1698bfa8093)) (q (w 0x28407484510151 0x114106806f106a 0xd9c24a40a99386 0xac4d980270142) (w 0x28c0548005033a 0xa40248961190a 0xb4003813d1602 0x33c476402b818e)))) (q (q (q (w 0xae0158c228093 0x36a051c80b045d 0x243c5d180950122 0x44c63440a984e6) (w 0x236206dc56102de 0x30020aac091011a 0x16e4221419581e6 0x126c23341ad989a)) (q (w 0x8262e5871c837b 0x8bc12fc57f0a4d 0x1b144a04265834e 0xaf60108a9084ff) (w 0x2c1a18ac1a7171d 0xcba0e7c527039e 0xcbe3248631115e 0x1c7a199c4051169))) (q (q (w 0x8542ac42098412 0x8461088b10842b 0x29aa19bc5b109b5 0x29fc541834f8042) (w 0xdb45458bac8747 0xef6436849c8777 0xf9e09d804f023d 0x1ada108c1eb0421)) (q (w 0x1eaa22cc305172a 0xf7440e448181e6 0x125659687f68923 0x207425b83f30ca5) (w 0x19f45a78485122e 0xb3c4c244c7903e 0x3d42e742cf846e 0x136e16485d7190e))))) (q (q (q (q (w 0x3fc3d580810945 0x2492040c81f0a2e 0x17ec0fe44a38732 0x207c49a8c990982) (w 0xb2c260450d899a 0x27c16e82a48a1f 0x1446149887a854b 0x2d4a0d7c1af045d)) (q (w 0xba440a4513841a 0x193229ec7ab0982 0x144c17d453f81e6 0x8ae0d2822b1696) (w 0x2d2c442826912dd 0x167c2d988e08a27 0x104e209813a8a87 0x18da2a5cc8f0ae5))) (q (q (w 0x2ad424a45718622 0x12dc25c86328b1b 0x2a2410e82ec8973 0x26844b1459784b6) (w 0x12522d6c4d1099e 0x28b451a45b394e6 0x94e12984948b73 0x17ae19f833b15a9)) (q (w 0x12522d0c5a10929 0x179440f45ed89ee 0x189e4fa86768bf7 0x299c53985ed1371) (w 0x7ac17c87f10d32 0xfb41cc87ed03a6 0xd3c11845ed86de 0x45a1a7c7e90bda)))) (q (q (q (w 0x17b61b78003117e 0x1a4c2a685bd0b1d 0x250c35e86bf0d3e 0x1e2424a825b09ee) (w 0x1a645338a7704f2 0xc07987ed0fe2 0x1e6c1b783ed0732 0x19da1a7c34f0bda)) (q (w 0x2544b645ed9362 0x7ac3f8816b1042 0x25844c2463b8f6a 0x8cc621810d058a) (w 0x61c31d822d0cee 0xf6403e84950bda 0x291a2f6c6270fda 0x17b41bc445988b2))) (q (q (w 0x11645178a6715fe 0x1454089808d0006 0xde608687410282 0x1f2422ccc8b0f11) (w 0xde43f689f510f6 0x24c08687410282 0x19da1bcc0f3011a 0x12c22c45ed95a2)) (q (w 0x1f24079845b0cee 0xd3e2f68677069e 0x2c5222cc8cb1629 0xde45238a231192) (w 0x116417f43798382 0xd3a22cc1c11446 0x83458a831b0282 0x5061bc822d0382)))))))))) (q (q (q (q (q (q (q (w 0x76a2f6c379069d 0x19dc010801d01ce 0xa4c14b85ed027a 0xbec11881c1162a) (w 0x5061bc84590282 0x9043758149069d 0xde422c822d0282 0x114c4bf41418e82)) (q (w 0x288c5b68bbc83b7 0x278424a429783d6 0xde64088494869f 0x16743ac897f147d) (w 0x1ada2f6c2771882 0x189e3cc830b1296 0x18dc09286ab11fd 0x24fc3c6463b970a))) (q (q (w 0x15a232ec0610f6e 0x16f42a6456983fe 0x3b608280ec8cbf 0x2912362c31b1645) (w 0x1b1e0dc825b058e 0x1252365c5851355 0x9a424a442d885a 0x9b6136849484d3)) (q (w 0x1252137c26f0929 0x167424a45ab8b56 0x166e2cd84948b3b 0x12522cfc59f0929) (w 0x214424a44fd89fa 0x140e2c285028da7 0x9f22ccc5990929 0x161421c427d8b0a)))) (q (q (q (w 0x108e21184948873 0x1252213c4270929 0x161421b442b8856 0x10ee2c2843a886f) (w 0x1252219c4330929 0x9cc24a44318862 0x9ee2c2827a84e7 0x12522d4c5a90929)) (q (w 0x9d424a427784ee 0x1b56471849484eb 0x140236dc585119d 0x240424a45018b0a) (w 0x1b8644884948dbf 0x1252372c8f90929 0x16144b846e992e6 0x14d629a84948ddb))) (q (q (w 0x125237bc80d0929 0x1d6424a46fd8e9a 0x1c0e4ed84948dff 0x125238dc9750929) (w 0x110c24a472b8ff2 0x1cde4ee84948887 0x12523a6c8290929 0x27fc24a4759944e)) (q (w 0x1a9e2c286a68ebb 0x12523bdc9a70929 0xa6424a427984f2 0x1e4e2c289988533) (w 0x12523e1ca430929 0x28fc24a47c59482 0x1b0e36184948f9b 0x12523eccaad0929))))) (q (q (q (q (w 0x186c24a47dd9642 0x1f8e49c84948c37 0x12523f2cb330929 0x2cec24a47e99662) (w 0x1fde42084948fe7 0x12523fcc9930929 0x2dfc24a480196fa 0x20364e084949017)) (q (w 0x12523c7c78f0929 0x135c24a4811931a 0x209e5b3849489af 0x1252414c95f0929) (w 0x18bc24a483b970e 0x21064ad84948c5f 0x1252425cba30929 0x284c24a47a78f4e))) (q (q (w 0x183e307849490a3 0x1252436cb9f0929 0x161454a48759852 0x223e2c28bb6910f) (w 0x1b3a448c9b70929 0x16141e446cf8b0a 0x225e62684948793 0x1252457c58518b9)) (q (w 0x161436048c998f2 0xb8e2c282e28d83 0x12521aec35d0929 0x117c24a48cf98b6) (w 0x23762c2892888bf 0x1252470cc410929 0x41c24a405180a2 0x238e5008494820f)))) (q (q (q (w 0x1252416c82d0929 0x262424a48f99876 0x23f647e849491ff 0x1252271c58509c5) (w 0x1d9c24a490196e6 0x243e55b84948ecf 0x125239fc5850e7d 0x111424a407d80fa)) (q (w 0x18463088494888b 0x27c2494c5851305 0x191424a49398b0a 0xd0e1a184948c8b) (w 0x12520bcc1790929 0x16144bd494d93b2 0xd6e1ad849492a3 0x1252432c8650929))) (q (q (w 0x26b424a486790ce 0x256e516849492ab 0x4aa102c5850409 0x2a0424a412b8b0a) (w 0x258e52b849492bf 0x2fba474c8e90929 0x6b424a45858b0a 0x9fe13f8494835b)) (q (w 0x1252054c0a90929 0x144c24a4337866e 0x150e2a184948a27 0x12522d6c5ad0929) (w 0x17b424a45b98b72 0x17b61858798892b 0x25b63e6816b05fd 0xec21e7c4c3079d)))))) (q (q (q (q (q (w 0x11ec2dd44c3885a 0x25ce5eb898492e3 0x2e424bac25b1029 0x2fb24bdc6bf09ee) (w 0x1dca4c1c0a710f6 0x1e563cb8795182e 0x1c243c382cb12e9 0x26260e989b88f2f)) (q (w 0x27ea4c6c05b0669 0xec60249918936 0x264e049859e8077 0xb82106c20d063d) (w 0x9442cf42e18536 0x26665eb8010863f 0x26761458bd71349 0x160a4d3c4fd0421))) (q (q (w 0x10141f481af0aea 0x160e11b8bb08aeb 0x23d24d5c00718b1 0x23c41348f58016) (w 0x9e613c85b311c2 0x1e1c368824d00e1 0x251a038c78107ea 0x1c4407987271026)) (q (w 0x29c1458ae5095e 0x1cac23d842d08f2 0x1d12126c78104f2 0x1ddc48589a10fca) (w 0x9e42d98277085a 0x56403743f58f02 0x11e4476801f1452 0x1c9c145813b014e)))) (q (q (q (w 0x11ec27786790bfa 0xf341ea87e50686 0x3cc08884d90f8a 0x10b414586e107ea) (w 0x1bf425a878104f2 0xf2c03884dc82b3 0x1d6441783510ef2 0xdac1b7801f08f6)) (q (w 0xe641a987c50fca 0x9e40ac882d049a 0x1ddc14585b30532 0x26843c4401f8f02) (w 0x11e41b986990756 0x7c21687810eee 0x1c9a038c7e5105a 0x1c4053828b0f56))) (q (q (w 0x1c621684af01e6 0x191450a81f10ed1 0x114c1a883a70756 0x11e426b859f070e) (w 0x1d14307808d0126 0x1ddc41684af00e2 0xc7a038c42d0f02 0xc444b382ef0b46)) (q (w 0x1344388828b0ee6 0x1c9c09d80a71682 0x179c302842d01e6 0xa2c3c084ef0d02) (w 0x56603884b508f6 0x242c4d0880f1339 0x1924216877302b2 0x1ddc3c084ef0d02))))) (q (q (q (q (w 0x1c425a847b0516 0x4ec01b899882b3 0x268440780a70dea 0x1dfc25383c7104e) (w 0x181432487750e86 0x1e0427786810be2 0x12d423d828b0eee 0x1da2126c72700e2)) (q (w 0x239c3688a151466 0x93439b816f00aa 0x1de43c381590e4e 0x7ea0acc01f085a) (w 0x56403887770f02 0x1a6452588d882b3 0x1f9400f842d12d6 0x17020fdc15909ae))) (q (q (w 0x1aac27884ef0906 0x1dfc126cb850cf2 0x1c425a828b0eea 0x13f41bb837b0a8e) (w 0x31437a81fb0e56 0x167c2d1801f02de 0x1f9426b877714be 0x1c9a14cc42d02b2)) (q (w 0x171435a8605100a 0x135c05384b50516 0xda44cb87110622 0x564395801f0d32) (w 0xc463bb80710f02 0x167c12880350e4d 0x1dfc3b983110b46 0x1c4421687750e86)))) (q (q (q (w 0x7c34c8369132e 0x1c43c081590e56 0x1d1200fc2990eee 0x1f9414c801f17a2) (w 0x7e0fd815909ae 0x1e1c01ac5cb0f11 0x6620b801880e3 0x9ea0accafd0309)) (q (w 0x16fc2c841fb852a 0x96c20b89431802 0xc4616288488533 0x60c0c085cb1629) (w 0x33c095417d82fa 0x60606786c08257 0x13c20bec17d0fc1 0x14c0064183877a))) (q (q (w 0x29542348a0f063f 0xcf453d43878122 0x1dbc0488469141e 0x101415b4387870e) (w 0x118a1c3c38707d6 0x2e6435e866b15ea 0x103c05380d3005a 0x2512069c3870122)) (q (w 0x100c58a844d0a82 0x341f58835080a 0x5dc0ba817300a6 0x20c2006c17d067a) (w 0x29ec3b7800d0892 0x24419e80d3018e 0x261a006c17d14aa 0x10d421d834d0b1a))))))) (q (q (w 0xe7c213835081a7 0x22fc45a86350a06 0xe7e0be852d067a 0x34296816f01a6) (w 0x3650583870122 0x34e20781bd1731 0x34a1c3cbcb0edd 0x342368353014e)) (q (w 0x22d42e5840c801b 0x3406c80230c6a 0x34e04884370696 0x16ec0f882dd06c5) (w 0x1b1c17d0c16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(4,1026919682631073939),(6,116012369764503),(8,29233222134314316329596796922178171858345584148490),(12,6937391256114866212516770131591240),(15,986406528108871734),(21,113811735502881),(22,136903090692231),(25,4381495706021261474609938815910022),(26,16174727222),(28,1193225992035504769351963476334033625973735442),(29,12765664862997775073291),(32,16616688715103144019930474951534026758),(33,129207784546474),(36,968389382498607239),(37,963884132261617799),(40,995415378846400626),(43,13825605679),(49,193138595101796551330933850118),(51,8670987641972487307438),(52,3357573164581626568726),(53,58827831918639),(56,1490998),(59,310374242490502703344517289643383903584392),(61,1080985420496978064),(62,102816619053134),(64,409868250168680467),(78,64383048328715367900954771),(81,1950154857059385376),(82,123323420558928413895180320),(84,8338910223695779127410),(85,10552618593931683364951),(89,117659959230487),(101,9150621008333282427014),(105,75263528427847544776818803),(106,117659959230615),(107,72544220164525770350887084),(109,71032472486093690145947782),(111,7248511035),(114,1085468127255675049),(118,1414180314733232159),(125,981886983817388059),(131,8523364138790316728434),(133,282277532887434866873424109578),(142,13283268078368901627942),(143,117570471193471488694116358),(144,103366957998188231465033759),(146,50583642456090),(148,16107815086),(149,7932937721842857205875),(150,842269347316768798),(154,990895282450432033),(155,381),(157,1288047087694594070),(159,10551785325185745502233),(160,1117006519592149162),(161,136123914096138964260731154650880609959942),(165,50582836731921),(168,10201727009),(169,960756330244685100811729256480),(170,1058466322848080019),(172,1049464069583921324),(175,9798991907),(180,106663836270726),(181,106664104706182),(182,106664641577094),(183,15234908294),(184,14905419600110310195234),(185,106663970488454),(186,106664238923910),(187,106664775794822),(188,896319142465953906),(190,229),(192,8043748803868984664179),(193,3394610782213994266656),(194,1026919682832433320),(196,2089335797133173826439968242941962),(199,11031603344631304355874),(201,10847144907794660253702),(202,698121170335785047),(203,131953946189999),(207,132506654728361),(208,1040455772226789511),(213,8523413684433464967302),(214,1121514516997365874),(215,8597119600882812846255),(217,792375319070627035314632597536),(219,108816532097999145540321350),(221,14315123807346273828881),(222,47834259308566),(223,1612345298024603689),(224,11745444009),(229,1040455770481967273),(231,9150666051479267647654),(232,8597025012095827361942),(236,481918149437284378),(237,136355885293757),(239,163425616307353245215308726278),(240,262473513392659557448776220682),(241,747805852612901954708832616486),(246,102266259734699),(247,128654538801323),(248,128655344132262),(249,128655344124075),(253,851282596369686643),(254,25942769225122153660669548427196984680334556897306),(257,128452353101016640017219596),(258,1666451723256750181),(259,8412670174545300701329),(260,1277980),(261,1058470170803470504),(262,103916332548273),(264,1080993118353318063),(265,66497783078335928956305556),(266,1080993118353334442),(267,16108069005),(268,56826413324833400894414988),(276,116010826260627),(277,69823841746828046554751146),(293,8892267487368991449233),(294,287234129338191196944202989593),(297,15385098017863092363295),(303,1085494518957351078),(304,11289920813158069854226),(305,282270278373146871828672757766),(306,1085494518957334663),(308,100617462112370),(310,102816485367922),(311,99517816004722),(313,102816619585650),(314,100617327632498),(315,102816350888050),(316,68917110632761708053446770),(317,837769598330101875),(318,819754100241612915),(319,9150602992287317287026),(324,100617126207534),(325,12214255649),(326,1711543786435682336),(327,1080990362124509283),(328,7707597932361278720592461202784322),(331,1117021912754938010),(332,4243161012352003268634),(334,7969808679346279465096),(338,75264635128894884081279129),(346,12684034080),(347,131955825238167),(348,986406529787338887),(350,127008760848519),(359,25841274978329),(360,74955503988154381854113816),(363,1121499123901980838),(368,1116996623853338792),(369,71032472508611137922719859),(373,7505387856700126030729720984199195),(376,15052993573043837698114),(377,32438948806682),(387,2028436574840827119644608366379039),(389,131951864815675),(391,1711431637256331309),(392,55310570122401846132989978),(394,9150666051479267565703),(399,657604719426265119),(404,8486186851289478258711),(407,15975272211790069760031),(408,4243233072146943696927),(409,1085481319784390791),(410,2332724718724998253256490438705158),(411,9187537021627946123378),(416,4237277715955412646778460564567175162835099682),(417,9187464955233519591538),(423,842266599142613106),(426,10551947467966604615705),(429,8634044614227690414194),(430,9150602976892342558834),(431,12027664488512367419398),(432,12027736546106405347334),(433,41377170871030747055619587027653410969),(442,963883583378350214),(443,1035941177416278150),(444,8486470661086043594866),(451,16107552912),(452,127008761258150),(453,896308694488260742),(454,1058466323519627465),(456,65289705903524282327285908),(458,4624936620792319960538468557439124),(459,65289669010057027776749704),(461,12483526717),(463,571994494623927941041799487623),(464,12765628834200420605963),(465,69823878815974173573562542),(466,262473514573408822846990909450),(471,1026919683100868776),(472,1053962723422486682),(473,128657491853515),(475,2957639),(476,1504253408134668358),(477,69823399137573463825858662),(481,117570471175457090184601610),(482,923349534779777160),(484,1067473522573025395),(487,481935193209544730),(489,8486344547653704138899),(491,102816485187731),(496,1504246261309063238),(498,72846193301955953345216706),(499,7890565457472423925014783756255249),(508,3221479453),(511,8634058126127695184017),(515,8892357580805304238225),(516,1414189110826254383),(520,2028466291749516060052333485178886),(521,389297982911288827668288268795826355191814),(522,57491443542417847953778846112267100186),(524,12765628834200219279389),(527,12470512453668838203410),(529,118211795902578),(531,120410819158130),(533,117112149532786),(534,120410953375858),(536,118211661160562),(537,120410684416114),(538,981902380739747986),(539,963886882650996851),(540,981901281160478835),(543,2028471242300489109506482273075206),(545,972895729294139506),(546,6641629601838587510898),(547,481918149437308975),(556,1116995523670524058),(559,68916852360312683276427378),(560,12618036865563303231567),(561,1540279456911474710),(562,1540279456911376406),(563,1540278906820018198),(568,118761685803158),(576,85214298890262),(578,15052993573043099418649),(584,48383813804064),(585,9187505488733100589209),(586,1117016964952383602),(589,343),(590,1558296054712647754),(591,12765664863547799822362),(592,1558296054712582170),(593,190229135450138),(597,120960977551507),(604,14315123812294747291714),(607,199018785882147),(608,4026990624),(609,8634062633025789968498),(610,1837523629790265410),(611,123314123359377918959812633),(613,409875398806208543),(617,64986920965243517535608998),(618,1080990366620311591),(619,986407080079573106),(621,26125456894393832926306953222071927337215678562310),(623,3394561215127013769238),(624,12618090910408166268998),(625,70730241085243671794827379),(626,103366643605651),(627,12618090908207934595091),(628,1121499123834757255),(631,193520221224992),(632,193520221159456),(633,193519952724000),(636,194620672491619),(637,194621209395299),(638,129208120270962),(639,8375664079363223412871),(640,15436898419),(641,15705333875),(643,14942159963120948469778),(646,247607957346929680281940238362),(647,32989040082969),(648,8523229028602338467990),(649,72846304054465343981478002),(651,3514715),(656,8634112174271495790726),(658,15571148995),(664,35365286459720864111280180),(665,136905372786883),(666,8892389116448459006066),(667,1085494518957334697),(668,1121523315976560841),(670,2176968032515577339926),(671,10402357290),(672,1080992019110232232),(673,7748465774756885626994),(674,1117024664621220008),(677,481935193277063238),(685,8670987641972487217325),(687,1062978719843696715),(692,32947139636544433706827810),(695,571983612963129055019895357466),(696,32438948700186),(697,12322906976431257542726),(698,596757828733772546724802691217),(699,131957301805228),(701,129207784300714),(705,59485042147181789892837731798043901986),(706,950359589014364275),(710,1058472919313989746),(712,63779392602162),(714,8634116682819193921703),(715,6369444173129812637842476311650351),(716,124808731189362),(717,134155586912370),(718,134155586650226),(719,134154512908402),(720,124258908258418),(723,118211795427475),(724,136905641074802),(725,136905640812658),(726,5050891988524341946570840460206194),(727,136355885293748),(729,1017933926738837618),(732,4766938254073181667147432194490482),(740,432),(743,14351864145614343323654),(744,1035945575932575878),(745,14499438098204019736582),(746,14647012050793696149510),(747,14315123789751604543522),(748,2312442301262406305528384630046738),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,3449143),(753,3481903),(754,3514655),(755,3547451),(756,6973355699205608980554),(757,129205704024239),(758,131953878859837),(759,3449113),(760,3547417),(761,1612413468081176614),(763,56829182271842393012879949434601021458),(764,3416349),(765,287),(766,3383583),(769,824241204979875926),(770,3547423),(771,14499591230488700059682),(772,4026990623),(774,3187015),(775,990912327095312498),(776,6899906536317224271986),(777,1080993116205498502),(779,14647165200672710262850),(781,1117016964482875506),(782,9798991973),(783,14765744323),(784,3547439),(786,2028436570609217775577336796954655),(787,131953878859824),(789,16644784221),(790,3383607),(791,134150553231474),(792,3547447),(793,14315123807345938333762),(794,13893214406),(795,32989308665882),(797,4243165518150721036314),(798,13208332681418425950255),(799,9798991902),(804,3547457),(805,126453636186214),(806,3959767066),(807,16107323526),(808,1058466873409683661),(809,15052993570294320398402),(810,85771705958428),(813,1103511116020621519),(814,8043708259918338588703),(815,13355969689352567078973),(816,6107627552),(817,3481935),(818,3514703),(820,11812519982),(821,3449175),(822,3514711),(823,27808651527885493341773846),(824,1121523314097250473),(825,11437373169657520209951),(827,16644194438),(830,3514721),(831,128652659441770),(834,3449191),(835,3481959),(839,15054155509445018583078),(840,3416427),(841,3481963),(842,14905419605058649391138),(843,7674768860558251925640),(844,15705358563),(845,136355885326525),(846,3416435),(847,3449203),(848,1026942225639629000),(849,10551929453568162258970),(850,396364600662482975),(851,9187460451637516640371),(852,3948067152569081397327),(854,3416445),(855,102266997989527),(859,4026925088),(860,3416411),(861,416),(862,420),(863,424),(864,8043748803866770071667),(865,1098981675721973874),(866,8375673092609590755485),(867,52174531574135881641439197620817240110),(869,6936818044912748806259),(870,13825851536),(871,569516195771272647961903939699),(873,873801144060657778),(874,986406529451376754),(876,131953878859803),(877,1103499570611110003),(878,981897980947316763),(879,1017933926604423282),(882,842273746773524594),(884,74962071826278524797993074),(886,8043753311868605218931),(889,83572682702872),(891,1058473471284658290),(895,124259109585010),(897,1121520566459342962),(903,1053945129088696474),(905,27808651527870649867649046),(906,1053958323832209555),(907,1288061931101593622),(909,1062978720179503218),(913,30789479956497),(914,120410483581133),(920,12765628834750780792858),(927,856725237389638826925274415130),(930,100065357119542),(932,102264380375098),(933,3357703786014794047517),(934,614090803705735665615608791154),(936,113259496652878),(937,117657543163990),(939,119856566419546),(942,7969961827575354515570),(943,1842027227269890082),(945,3691380761),(947,5050884560279532621497785340199026),(949,12507189738243388162054),(950,3221487645),(951,1425454),(952,14497276099),(957,990912325082046578),(965,1040449725382910154),(967,8338770595064497520754),(969,6863013045421294633075),(970,7261682063565781206096727329161263),(971,8855256894083367919638),(975,188030850195478),(976,193520154116128),(978,707150362641645626),(979,126037084249176273226006554),(980,8486488680436113793171),(981,17594266632214),(992,1085496717980688557),(993,1121520564580032626),(998,846779544618819698),(1001,1441283832623267872),(1004,1117016964818419826),(1006,9150602976892477169778),(1009,71032952232058840738758770),(1010,986407080079450226),(1012,1099002568590942322),(1017,842274297670066290),(1019,846779546565165170),(1020,842274297670320242),(1021,1026942225639678146),(1022,13893189713),(1023,8744783628215493673154),(1024,16644595826),(1025,270246216292581401),(1027,10551947470165694996502),(1028,129206509478033),(1029,1098993770350174322),(1030,1121511768487010418),(1031,8412692696941886718105),(1032,8670816494190054449266),(1034,30790016974870),(1035,3246987262537337356310),(1036,50033148035103),(1037,6174670880),(1038,5906235424),(1039,428),(1040,517972787932479526),(1041,1058466873409683663),(1042,968389932254576791),(1043,8412701704137785655410),(1044,8670956105778502721650),(1045,118211393175687),(1048,1026940026280861894),(1049,2176940998273362272278),(1050,8412670175645416308881),(1051,62266394973562410019053594),(1052,129205167055014),(1053,1017933924859535474),(1054,11142297321521979711530),(1055,1585380881576198176),(1056,1121520564311597170),(1057,3959832618),(1058,409860003831472150),(1059,11807033183448611610655),(1061,8338910223695174844530),(1062,100617461899411),(1063,1044962120431952007),(1064,1058472919582457970),(1065,282280554095039643588122443794),(1066,175925820325936),(1067,136355885252793),(1068,132503701938349),(1069,8043618185727237677083),(1070,5905973277),(1071,1044962122311065775),(1072,8486470650642897944723),(1073,986407080079843475),(1074,1017931725836279922),(1075,1058472920455127154),(1076,4243016880121228558358),(1077,12482723873),(1078,9187537021625127215218),(1079,3416379),(1080,1292565532004048925),(1081,1062978718233125037),(1082,1058472919582482546),(1083,1292580927314640918),(1084,963870386218524806),(1085,1040432131183337622),(1086,1053905541636317214),(1087,9150666051477992497287),(1088,14430003350),(1089,63779392733266),(1090,127005875372207),(1091,8670987648570161209459),(1092,127008023118031),(1093,127005875364010),(1094,15503745190),(1095,6863017558368448749683),(1096,1017933924591100018),(1097,100616656593031),(1098,842274297670213779),(1099,968375087236538482),(1100,131957301846188),(1101,131955691233424),(1102,127007553347719),(1103,8523368657784717983878),(1104,486447589735653418),(1105,120410080493651),(1106,11745411121),(1107,118211460325511),(1108,102816753819802),(1109,102816082665617),(1110,1396146124410241031),(1111,7785363769252576936051),(1112,2170465435547780508135207559380998),(1113,455612715245090992391564951686),(1114,114363102060679),(1115,136349642858551),(1116,1117021362932006955),(1117,282270278373169389826809610246),(1118,8892357580805304344770),(1119,129207314800838),(1120,11745411115),(1121,129205167063215),(1122,986406529451647123),(1123,990912328639144083),(1124,1116999370014769266),(1125,12685009069),(1126,11585073225236054728730),(1127,9150427334305368817778),(1128,132505044328583),(1129,1044962121572802695),(1130,129206173704365),(1131,14698438810),(1132,1058466323049865370),(1133,7416487435123968778406),(1134,8523413677836462268531),(1135,131953073455153),(1136,124255217016946),(1137,7158183480144126066802),(1138,127008023109834),(1139,118211594215559),(1140,8523220017003292156018),(1141,981863889845739551),(1143,64986551913254707258335368),(1144,1695939),(1145,990912328974688403),(1146,564565645203929936007949082760),(1147,8486326530506415587462),(1148,68915708536074926610923634),(1149,100617260679225),(1150,842273747041992818),(1151,107214867447922),(1152,1121511768352768114),(1153,1058466322915647686),(1154,118211594494102),(1155,819734300642893855),(1156,68916815309192502525001883),(1157,120410617782426),(1158,1288077324264357913),(1159,1058473471284396146),(1160,124807925784691),(1161,64987511238522682488291475),(1162,134702725243050),(1163,6174736416),(1164,517972787932512298),(1165,481935743771099215),(1166,6107578442),(1167,175925618802717),(1168,26391433527334),(1169,1040449725517127830),(1170,190221619118106),(1171,13892198475),(1172,6899902032168378056819),(1173,32039412254177977467813894),(1174,50032946708506),(1175,1085494518957400233),(1176,1080993118353596618),(1177,1080993118353457354),(1178,5905842205),(1179,2068998919981883390543564107759622),(1180,981904029939548275),(1181,32989308600346),(1182,12987624833858474311712),(1183,409860004838113311),(1184,118761685926023),(1185,517946946456313882),(1187,193519952330781),(1188,109413756493959),(1189,16107405345),(1190,1121520566325100658),(1191,1080993118353580239),(1192,8080637785666051260531),(1193,8892357580805170053314),(1194,1058472916428152946),(1195,74962256293718161173397638),(1196,1121523315976364201),(1197,71032915325061543570718834),(1198,1040455772629491847),(1199,71031550081329411241590898),(1200,1277985),(1201,1017931727581003890),(1202,8412701700842472407194),(1203,522468140215926816),(1204,86446682307337513307734038),(1205,1040450275608510671),(1206,7158183480143924740210),(1207,8892357563211104788655),(1208,1121530463204606041),(1209,1116992773346951200),(1210,517946396499173398),(1211,1040450275608436886),(1212,1085496717980950733),(1213,517973337956999210),(1214,3394610785512663367712),(1215,136355885252797),(1216,1040450275608019079),(1217,571994192503022884788084400151),(1218,3758489632),(1220,94015425626186),(1221,3959816224),(1222,19109680895795185801375669406971191302),(1223,118761684885527),(1224,517963990832963606),(1225,1098993768202395762),(1226,14630469665),(1227,8412710713539151020189),(1229,1040456872678252694),(1231,1085496717980852429),(1232,9187505488733838868674),(1233,8670987640872774353070),(1234,175925820325920),(1235,8855495628299160641650),(1236,175925820260384),(1237,13087424545),(1239,15704342561),(1240,968376736504135827),(1242,119857237147681),(1244,58830449360938),(1245,130306826453197),(1246,616555801939071663091001532552),(1247,1080990368231252039),(1250,129207314809039),(1251,1044962122311327951),(1252,1058466323519676623),(1253,71335294353922738880110792),(1254,1058470170803519662),(1255,247603725700719154157431570448),(1256,113812741775442),(1258,282280554205729115229634494482),(1263,86441553801713007995387935),(1265,132505044304017),(1266,1338782651207984607975840436797446),(1268,127007486197895),(1269,1040455772629557383),(1270,1044962121035858055),(1271,1044962121035997319),(1273,1966113),(1274,1040449725315375251),(1275,9150666051479267893455),(1276,1585399020431048792),(1278,120410617364573),(1281,972895731106570441),(1282,1040432130981044275),(1283,1950089428668301334),(1285,14161338519),(1287,972895730905047175),(1288,1058448728716075162),(1290,113261911916591),(1291,132505044336785),(1292,123615100291544634567647238),(1293,14315123789751940145186),(1294,122407096840658888262115334),(1296,14905419600110645796898),(1297,102816485294234),(1298,16711598134),(1301,132502896590993),(1303,1035927981598785670),(1304,109413152407687),(1305,132502896558225),(1307,1053962173465321670),(1308,48384350666774),(1309,8670987648019868508330),(1310,8670987648019868377263),(1314,52174349017582079009859655311515041832),(1315,103366643761299),(1316,66498447071048940483936400),(1318,69823878784447326914625681),(1319,175934545469472),(1321,1974302),(1322,30),(1324,69823878784448976383066262),(1325,121509928083658),(1326,11677589535),(1327,106664641618054),(1328,8412701699742960730266),(1329,8634112154473641828406),(1330,1121496924475826326),(1331,128657491878086),(1332,13826023471),(1333,1026938926433222791),(1334,71032804604064704868483266),(1335,8486470663288824971398),(1336,1085494516071653521),(1338,66496823744058005826723980),(1339,1053944579668435079),(1340,1040432681274695830),(1341,106664373141638),(1343,1040455773166624934),(1346,71032730821593108833255558),(1350,29922832695026112912244742),(1351,8855495625550381531290),(1355,1360178899908419626),(1358,16106774545),(1359,11677196305),(1362,13283268113553609736232),(1363,104576326557677776622018591),(1364,68915745429563624255717533),(1367,12416573609),(1368,102816082665626),(1372,102816753819818),(1373,13208386729564038815782),(1376,131955220422673),(1377,100617126535303),(1379,9150639029330203533354),(1380,968374537145409671),(1381,14631010397),(1383,96768768680071),(1384,127005338452103),(1387,1058448728514551943),(1388,7969961829223346929810),(1389,127005405601927),(1390,96768768532615),(1391,1085496717980590253),(1392,65289410557456870878118033),(1393,129207314800711),(1395,14630494238),(1397,1121523315976298665),(1398,2039838),(1399,1121524412602171542),(1400,119861063303371),(1402,136353804386393),(1404,1121514516997619865),(1405,8670951602728899829916),(1406,15637799081),(1408,1179681),(1409,1103511113872875695),(1410,8670996655768946098330),(1412,8523382168583667310797),(1413,8707921672960638042284),(1414,8523269561548874834054),(1415,129207314800841),(1416,1080993118353195178),(1418,136351522848936),(1419,13355924648408021327914),(1420,119857237680279),(1421,539769060099315557196938428422),(1423,16711794766),(1425,124806650757288),(1426,8412557571359201657000),(1427,1026919682631073959),(1429,7859263338288086687922),(1431,1080983769818849307),(1434,990912328102273181),(1435,68916852234211894783967389),(1440,8412710711340798935190),(1441,1040455773166362759),(1443,100617059377297),(1444,968375087236792467),(1445,1040432681274720431),(1446,8080367507011749019670),(1447,1585317101915709472),(1448,11437499272096421175318),(1449,8375664084311025746090),(1452,873801144329461894),(1453,846779546028318867),(1454,1026919682631098536),(1455,828762948898177171),(1457,119856431841327),(1458,1117019163639275559),(1460,11437373169657520111647),(1462,129205167055017),(1463,74962256293718160435437736),(1466,1441184869798633497),(1469,968380583989420183),(1472,131955220013073),(1474,413),(1477,6863017558368784269427),(1478,131951059656735),(1481,1058466873409659027),(1483,1085496717511090321),(1484,1753174),(1485,1053969318881452207),(1486,52174511276858908223245567086349860904),(1488,1053962173465026695),(1492,96768768688167),(1495,8523382168583599734931),(1496,7261357683982152086525294183497762),(1497,103916131229862),(1498,247607957051781782249547227154),(1500,12685025312),(1501,842272098311438490),(1503,1825580289944514897476308764278790),(1505,1441182120080048145),(1506,8855495625552529318035),(1507,129204361732241),(1509,16107307055),(1510,16644276317),(1511,131955220938833),(1513,122407096840666035289055259),(1514,136353266655263),(1515,136351656902713),(1516,1085494515534741673),(1517,11807033179050565034016),(1518,16106774575),(1519,873799495061749894),(1520,119856431865872),(1521,16107405373),(1522,1080983759416959003),(1523,7158178974896976421014),(1524,8671005645374336917638),(1525,1040455772025577647),(1526,8043744286519219970071),(1528,119857237680263),(1529,1441283832623333408),(1530,30226576909058900492615714),(1535,127006680727726),(1536,517964540790104090),(1537,65288783476248604570755222),(1538,12765664862997775466522),(1540,13208332681419566997542),(1541,2028404384168011874736454016098322),(1543,1117021358166696035),(1544,131953476337832),(1545,111829881506892948957519927),(1546,1026919682966642856),(1548,9187505471138766872729),(1549,16107814959),(1550,1080992565912002603),(1551,128655344132135),(1553,1245217),(1557,16107405405),(1560,124808999657623),(1561,1040450275608486038),(1562,8523422702080295076047),(1564,8670987648569691291822),(1566,136353267449887),(1567,16711794735),(1569,968376736571383955),(1570,914331891708084358),(1571,131955757875289),(1572,131954684067921),(1573,1022419930287661190),(1575,968358042658717729),(1576,2031649),(1578,107212048482320),(1580,9798991905),(1583,8671005662968670707846),(1584,932356187030601873),(1585,7158183480145871061126),(1587,56825306493165181198278796),(1590,13825064993),(1591,15435874337),(1593,203417369329699),(1594,1292566082363932698),(1595,71032730672954528108855430),(1597,127005338443921),(1599,986374640459890721),(1600,109412029908202684592807978),(1601,371),(1604,11843201539279130247199),(1605,391843406298734618),(1606,2312442300355490579888528234397719),(1608,6107562016),(1609,2213861508018545573910),(1610,7018293144695921571928420030791706),(1612,5368971293),(1613,463919145969901590),(1614,517946396431958042),(1615,596756014607177867081553363110),(1616,119860592615502),(1617,111063963557966),(1618,119852136398878),(1621,68915671633577930871070874),(1622,16174923854),(1623,14026473504),(1624,113812741750816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c0f7817f04f9 0x25845f941ef9252 0xb1407182dd0426 0x135455d40e38b76) (w 0x4f40ab89690fde 0x15043ca82df01e2 0x1dbc0f780e30a5e 0x1794324868506c6)) (q (w 0x101440f85c90d7a 0x1b6c1a5844f01a6 0x6c01080a7086e 0x129425488b5117e) (w 0xcf406a849307da 0x24406c80230c6a 0x206a00dc17d001a 0x1b9c35b8bc317ea))) (q (q (w 0x172432487870fbe 0x1a443cf84bf114a 0x29c40f86bb0cda 0x2c041bd83ef0042) (w 0x20d445e83870fde 0xcf400d842706a2 0xe6445a8635117e 0x24406c802307da)) (q (w 0x173200dc17d001a 0x22d419e8427117a 0x6c006809101b2 0x19045ed40d382fa) (w 0x2b7206ac76f170a 0x220a071c8b50b02 0x1a443f684f70cbe 0x226c07180d50d76)))) (q (q (q (w 0x22d420780d3086e 0x36401183ed0732 0x2c0400d800d0122 0x36401188bf0fe2) (w 0x34e00d800d0122 0x164c12d89290f35 0x1fb448c84f703a6 0x1af434f87890fe2)) (q (w 0x6c0698835084e 0x22d445f840f067a 0x8c1f684a90732 0x5f4006809101b2) (w 0x3640118021073e 0x22d200dc00d0122 0xd2c00680d9081a 0x24400d8435069a))) (q (q (w 0x3565f084f081a7 0x2c045c280530cf2 0x38c3b788b507de 0x24406c801b01a6) (w 0xe640c140d3801a 0x8c45a83ed07de 0x34c4e8873281c7 0x3406c8023081e)) (q (w 0x1cca069c0910036 0x5340714183923a 0xe640c187d10976 0xccc011840f07da) (w 0x24406c801b01a6 0xcf4103401b801a 0x5f400d842308da 0xfac45e861281a7))))) (q (q (q (q (w 0x11b4048833d0192 0x3660be801b0846 0x60e5b184bb01c5 0x34c207876f02a2) (w 0x24400680d901a2 0x1e441f3863283df 0x13243d187550f96 0x11045f085e50976)) (q (w 0x329440d881f103a 0xfbc0698151014e 0x11b431a835106f6 0x6c453833d0846) (w 0x36406881ef15ae 0x34e0be8091001a 0x21a206cc0fb09bd 0x1c9c37787290596))) (q (q (w 0x5745248acb01b2 0x5440538ad7022e 0x38a06cc09101a2 0x1dba071c73315ce) (w 0x229c1f780d90306 0x3420780d102a2 0x112c227834d0122 0x11a423680d30dda)) (q (w 0x14042bd40d98036 0x1dba07dc89f02d6 0x18fc19e80fb063e 0x34c04880d90192) (w 0x17a2069c01b08d2 0x158418085630732 0x19bc07987490ab2 0x297c3ab84bb0e26)))) (q (q (q (w 0x3245bd863f02de 0x244207833d014e 0xfbc40c40d98036 0x101420780e30fa2) (w 0x36406880d3114e 0x34e00d8091001a 0x34c61180c918b1 0x11b445f80910036)) (q (w 0x209400d40d38036 0xa1c04189e481b3 0x220c2c982eb006e 0x1e14531800f0f56) (w 0x1d0c3ba87450516 0x1aec34886bd0d3e 0x1fbc46085528107 0x1d8a071c6bb0d22))) (q (q (w 0x1c1c07dc22f0466 0x13dc07d8704822f 0x29fc06480e3022e 0x5ac11840e38a06) (w 0x29c1c3808301c6 0xcf41cc8091081e 0x140c06c8a0b14fe 0x6c216800d01a6)) (q (w 0x1084236833d12a6 0x11b4103817d0036 0x5f400d833d0842 0x74c49487288107) (w 0x1a442c9855304b6 0x1af435d887d0d3e 0x20c393873b0e72 0xe642548a0b14fe)))))) (q (q (q (q (q (w 0x103c216850301b2 0x34c00d800d0122 0x34c2368a66801b 0x20c2006c01b001a) (w 0x6e0be846b0912 0x20e0be89a115b1 0x203a069c17d06a1 0x5f441840d982fa)) (q (w 0x3ee0be86e881c7 0x12004c17d0011 0x5f44d0400582fa 0x5760be87fa822f) (w 0x124a0c1c17d132d 0x5f43a641ef82fa 0x9f60be8a6a840f 0x2592143c17d1335))) (q (q (w 0x5f453042df82fa 0xc060be83ae85d7 0x22f218fc17d14b1 0x5f4350433382fa) (w 0xd460be8b248697 0x209a1b1c17d1681 0x5f44e5439f82fa 0xef60be8908875f)) (q (w 0x30d21e3c17d16b9 0x5f41f243cb82fa 0xf960be845e87ab 0x30621fac17d11f1) (w 0x5f4203440382fa 0x1de0be8076880f 0x1d9a0c2c17d0309 0x5f459b440d82fa)))) (q (q (q (w 0x10ee0be8aa8886f 0xe52220c17d1829 0x5f441a439582fa 0x112e0be8b268893) (w 0x32aa226c17d193d 0x5f43ff444f82fa 0x11a60be896e88bf 0x2c12235c17d1499)) (q (w 0x5f44ad446d82fa 0xe8e0be83a28907 0x16e2249c17d14d9 0x5f42d644a782fa) (w 0x13760be85128953 0x9e226fc17d11e9 0x5f40ac427982fa 0x2143b5841e82b3))) (q (q (w 0xd6464d81bd087a 0x2163d5803700be 0x30ca0bec12d1601 0x1eca20fc96b001a) (w 0x45c20f45138b96 0x2b6c2c0889c8a5f 0x15ee34d859e8a83 0x2dd448682e90ce5)) (q (w 0x43c09942e98596 0x27241ea45818306 0x34c22a84a687ab 0x13f429a89790fd2) (w 0x107c1b683d4894f 0x12ec4be43d5875a 0x9e413f86d28a6b 0x30e213fc42d0b66))))) (q (q (q (q (w 0x18d408b45ad89fa 0x38a2dcc41f06da 0x10cc46c40e386de 0x320c2c945bf92aa) (w 0x144e28987ae8b83 0x21ca2f4c4271299 0x394591456d8ada 0x1f722b6c56d0ac2)) (q (w 0x3cc46c460b96a6 0x18d6053800d0276 0x57620f815d0f15 0x17ac63b811302d1) (w 0x10ac4a646458346 0x56418d83f48cbf 0x1b141fa415995fa 0x13a627480048cdf))) (q (q (w 0x1b4618804b00ad 0x71c0e6876f0dca 0x1430587dd033a 0x324a02bc7f309d2) (w 0x180c0a288fb014e 0xcf422d86f302d2 0x233c2d0884b15f2 0x4340798c4b0c7e)) (q (w 0xc7402b82730222 0xc1409181270636 0x65c3cc40578fee 0x18fc53d8a5c80db) (w 0x288c0c241238ea2 0x49e0f58b6d1562 0x1b520cec43102d5 0x109404e41cd875a)))) (q (q (q (w 0x109620288a6813b 0x118a22dcc750275 0xdc45d44e9887e 0x18c435182b316d2) (w 0x26aa301c5130c0a 0x1a945cc460b8016 0x271a350c35306da 0x2eba1c9c41f0726)) (q (w 0x120c4bb46b5819a 0x672362c88101a6 0x67644084731302 0x2c0229ac5350fa9) (w 0xe6429a813d078a 0x16d4103856b0e36 0x11e400e840f085a 0x11ec24186f70b1a))) (q (q (w 0x22044c0837310ce 0x245c25e87d0803b 0x10c44b180fa840f 0x108c23940fb89fa) (w 0xf1644084830d8a 0x7444080fb02d5 0x3ee27e83c50086 0x5ac0ce8431066d)) (q (w 0x10c00e888101f6 0xa1a07dc4fd078a 0xcde5cc819d814e 0x261402e82210c05) (w 0x4ea1e2c0bf0b92 0x24da241c51317a6 0x11fc01b80ff002e 0x105c4c887ab037a))))))) (q (q (q (q (q (q (w 0x13ac1f045358a26 0x30243ad43e1893a 0x1302275c16102ce 0xf0c25c43118622) (w 0x207448b83f300b6 0x13dc4c4456b8a26 0x4722dac7cd148e 0x15240c8c5cf0322)) (q (w 0xbb434585c3007a 0x181c2eb85a30c6e 0x1684163859b04a2 0x1e444884330f0e) (w 0x17242f38b850d56 0x1f7c3b086bd0d0a 0x1a2c0c845498a26 0x1e1c16386070bae))) (q (q (w 0x64628987df0ec2 0x4722cdcb5f1715 0x146c00b85d30d16 0x144c03c859b030e) (w 0x13dc4dc81dd0322 0x1a1403c87990a92 0xb1411e823b0d7a 0x64635b87610982)) (q (w 0x8f635180f3024d 0x16322a4ca110251 0x7600e802106e6 0x4ea362ca3711c9) (w 0x22ac0ac80f3028a 0x1c742958c1b0ede 0xdcc02a83550dce 0x1cf438481070f0e)))) (q (q (q (w 0x8436285fb0f7a 0xdcc3e880a70192 0xe7448e4021803a 0x103c00e87ef0fa2) (w 0x41e1b9802108f2 0x41c0acc2870f79 0x123c4fb40218042 0x17b42604107883e)) (q (w 0x189c10f893a86ab 0x44c07985ed0f32 0x23da295c76f021e 0x24c04680030436) (w 0x1b9c1d68b808d8b 0x79c1168bc711aa 0xb0c14f81c30896 0x1b143b741c3857e))) (q (q (w 0x224434c859f0386 0x1cf404a8093011a 0x7dc0dc8c0a8387 0x24ec1aa862704ae) (w 0x1f7c3b087ab0c6e 0x252c2f687990e7a 0x1e40e181e78a26 0x70e087811301e6)) (q (w 0x1e64079825b0ae1 0x1e1c087871d0226 0xf344e2429f8386 0xde434c84931046) (w 0x23400585b309ae 0x1f1a2b8c0950126 0x1cf407985711916 0x258414f81c30f0e))))) (q (q (q (q (w 0xaac31b41c3821e 0x17b43cc87ab06aa 0x3cc295887b0f0e 0x1cf40898093011a) (w 0x70e087894b0386 0xcb419581b91739 0x1c3a14fc6490bce 0x122c3fa4355832e)) (q (w 0x9340a3873c8917 0x122c3ae83b10a8e 0x168c22a80d306f6 0x31404787090b3e) (w 0x242c3ef800b073e 0x10cc0e184af096a 0x1924174408f8a26 0x1cf434086310c0a))) (q (q (w 0x12d43848c4709de 0x1e6421981c3095e 0x9363c3808f0f8e 0x6ee28983e70375) (w 0x3c40e3820f1821 0xc403a806f137a 0x26c0dd86e702ae 0xfbc23e86d90306)) (q (w 0x206c48b87ab0bca 0x12d43ef8761103e 0x1cf400581ef0f32 0x242c126873d017e) (w 0x1f1c21981c3095e 0x1d64f98787011e 0xc342d181370b89 0x23e21982750b3e)))) (q (q (q (w 0x1e6203ac0750fe9 0x70c25784b5011e 0x4a203ac43300ea 0xc3698a1111b2) (w 0x70c21980750016 0x19c40f28444811f 0xd94406870f069e 0x12bc2cf845501a6)) (q (w 0x23c34c83b11216 0x1d436984330b42 0x23e0e1800b0006 0x12bc047869b11c5) (w 0x1d436981c30b3e 0x1364219800b0006 0x1b4c2cf84551216 0x12bc005800300ea))) (q (q (w 0x319a03ac4330386 0x124451c408f808e 0x17b436c863681e3 0xb6c2e641378f32) (w 0x55c10984d1072a 0xc0058a5f0112 0x4dc5c681c304ce 0x4de39e87bd04a2)) (q (w 0x6ee3738a9d0f79 0x4f40ab88330e39 0x1c744a58832841f 0x39c0188581049b) (w 0x297c0448251041e 0x2fc39e80030016 0x1e1c3cc81bb0e7a 0x1d413d829303f6)))))) (q (q (q (q (q (w 0x27e2044c7c7026e 0x19e425784b5188e 0x22404b81c3170a 0x4de18f87a88113) (w 0x70c044831f14dd 0x25c001800b14be 0x242c1b184ae8113 0x70c001800b14be)) (q (w 0x6fc4e741bb812e 0x16f44d289a90322 0x1f7c3b0814d0b4a 0x1a1c3cc8b850c82) (w 0x13dc35f86930a9a 0x163c39e819180ea 0x1aec60e81d70d3a 0x9443f5891909ee))) (q (q (w 0x236428187ef0f32 0x25c259839900ea 0x16dc0e741fb8386 0x73e53c885f034a) (w 0x73c3b78c1d1085 0x1cf2107c8d90f32 0x14e43fa424d849a 0x1e64126818304cf)) (q (w 0x1e1c39e80bf095e 0x9440fd87c7041e 0x140c001800b14be 0x25c0e1808911b2) (w 0x1faa044c1bb00ea 0x70460841bb8b6a 0x1fd457581ba83f7 0xe6460881fb05ea)))) (q (q (q (w 0x140c3f7826b0966 0x2240e1807511b2 0x70c0448ab1012e 0xc145da86b68377) (w 0xa343ef876100f2 0x12d45c286410d56 0x80435b41fb8a26 0x104c2a882c709b6)) (q (w 0x17402c82230442 0x1a4c05f86730566 0x144c35e85e10d7e 0x12643ef87610e7a) (w 0x80640f85e505ca 0x27cc10083630f8d 0x23643f781bb0ede 0x2c52f825100f2))) (q (q (w 0x1e1c48588c70006 0x224259839904e2 0x1cf20ddc1c3012e 0x1dbc03a86cb03f6) (w 0x9c413588c7024e 0x2240dd89f30762 0x4a20fdc1c3012e 0x6ec1d881fb03d6)) (q (w 0x7ee04481c3012e 0x1fbc48c839905d5 0x2c3f58501178a 0x70c18181d300ea) (w 0x70c00582ea8403 0x10a413380d2841f 0x9ee1d3800b049b 0x12d433e89f3107d))))) (q (q (q (q (w 0x17142c482b28527 0x18c31686ad002a 0xcb403286410c86 0xdc0d78233049e) (w 0x2bac20186a30b76 0xd2c3fa8c471296 0xf8c23384650306 0x12d4149835306ca)) (q (w 0x2fc107827b118e 0x140c0f283050e7a 0x86c508830305fa 0x70c3b080790016) (w 0x1e1c1ec87c700ea 0x144c0fd866d0bca 0x34c22a81fb0e1e 0xeb41d381c30016))) (q (q (w 0xeb42818267118e 0xeb4281824d00ea 0x83c03a800b074e 0x83e25282ea835f) (w 0xd52126c00b0386 0x161c2e2424f84e2 0x12d4267839b0812 0x237c54b42718f32)) (q (w 0x9c4069846b0712 0x26e435585e310de 0x30745c286bf0d76 0x12bc485800b0ede) (w 0x140c3f784b30732 0x70c46c824f00ea 0x79e36c81e684e3 0x1cf418681910b89)))) (q (q (q (w 0x1aac4dc8c1d03ae 0x12d43f58b8509ee 0x70c46c85030fde 0x9c20c8c79900ea) (w 0x12bc12781911736 0x70c46c84b30732 0x99c0c1830a8323 0x1e640e1800b095e)) (q (w 0xe642de855084cf 0x103c12685910962 0x111c35f869304ce 0x70c3f78503183a) (w 0x1dbc03a879904b6 0x2e4c12688d884cf 0x1faa126c1c304ce 0x13dc0c3838f0a52))) (q (q (w 0xd4c2c982b307d6 0x1af40de869d0bc2 0x1f1c20780bf0d76 0x140c3f7873d085e) (w 0x1d40e1800b08da 0x1fac27b85c084cf 0x103c1338787039e 0x11b428187ef0122)) (q (w 0xe9c06980750386 0x1ada133c4290016 0x5c11980630292 0x7741738821045a) (w 0x7c448c818703a6 0x93c0e7806d0fd6 0x86c1ec876100f2 0x140c3f780910e7a)))))))) (q (q (q (q (q (q (q (w 0x1d40e1800b08da 0x1b628982670732 0x74c48c827b0fd5 0x1e1c12d87990606) (w 0x25c1cc826700da 0x2c23685030fde 0x83c25880750386 0xe1c036c1c30016)) (q (w 0x2c2368714812f 0x1b3a0a4c06d0386 0x244005800308d6 0x2ed449040918852) (w 0x24404b41cf8a26 0x24603a814900da 0x96c126828f0b25 0x1aec34e80910f0e))) (q (q (w 0x1e64036840f0fde 0x2c23680750292 0x2460c8806d8386 0x1e1c04bc25b1085) (w 0x1d43b78c1d0122 0x1e640e1806d11b2 0x52660f82b28123 0x1b446c86390bc2)) (q (w 0x1e6412d80910386 0x22b2048c0a700ea 0x175c08f86bd0bc2 0x1f7c3b082c9058e) (w 0x25d428987990e7a 0x23643f781d704b6 0x24417782ed0f32 0xc3403a825b014e)))) (q (q (q (w 0x2463cc81c300da 0xb2c057814510d1 0x24404c809b0e12 0x22439e879900ea) (w 0x1e40f381c300da 0x6443c3408980ea 0x1302044c06d0112 0x3141b1409193e6)) (q (w 0x273c03280328133 0x115c3e985c703fe 0x60c06986470d66 0x80429c8aeb035e) (w 0xb2c38481ef0132 0xb143fa82c9058e 0xc17e83050122 0x140c3ef87610016))) (q (q (w 0x231c25a890b00ea 0x1b446c824f0f0e 0x27cc044821b0386 0x7ec38740338376) (w 0x1b446c80330112 0x7ec17e40338386 0xcc60d40658386 0x1dbc50883b080db)) (q (w 0x1b60e1803300da 0x2260e180330a91 0x2eea048c0330251 0x154204cc17f063a) (w 0x273c1ef856703ee 0x86c48f80550372 0x24438e894b0fa6 0x26460882810636))))) (q (q (q (q (w 0x190403287df0ec2 0x1fbc35f8693170a 0x93c3c380bf08ce 0x1f1c207873d0112) (w 0x207c336806d085e 0x1960e180330f7a 0x1543b78c7b0dcd 0x19439e87bd1836)) (q (w 0x1e1c05f8467137e 0x103c39e8089049e 0x19b4036842f0f8e 0x7ec0e18033103e) (w 0x1b627b87ee80cb 0x311c058814701e1 0x1f1c39e87bd0e12 0xd641dc881a8113))) (q (q (w 0x1854178819307e2 0x17c07885db0bba 0x199403087ab0202 0x6d40a68513103e) (w 0x1af440a85e10566 0x1ef43ef876100f2 0x1943cc825b0066 0x1cf43e380bf00ea)) (q (w 0x26643887168123 0x1e1c0618a650b99 0x7ec01980890122 0x70c15b81368113) (w 0x246044842f0066 0x1cf438480af0f2d 0x26c0f341378f0e 0x1e404881371226)))) (q (q (q (w 0x1d403287990386 0x1d6044842f03f6 0x2aa044c2cb0e11 0x9d453240918c0a) (w 0x1341fd40ab8186 0x185c1e1866700b6 0x4de28984b70972 0x22c20a2c0c508e5)) (q (w 0x144c2ea41478a26 0x6289800082ff 0x17720c8c5130bb5 0x144c31941af8a26) (w 0x70e28986528377 0x174a0eec5130b9d 0x144c14841e78a26 0x7fe289853083f7))) (q (q (w 0x2862100c5131439 0x144c0ef420f8a26 0x626289818883bf 0x1312020c5130081) (w 0x144c283424d8a26 0x99e28983c2849f 0xd0208fc513023d 0x144c5df42718a26)) (q (w 0x98e289826284f7 0xe2147c5130909 0x144c0a140398a26 0x4628980108287) (w 0xbc2148c513060d 0x144c03142938a26 0x7f628981fc80c7 0x131a052c5130149)))))) (q (q (q (q (q (w 0x144c28642b78a26 0xba628983e685cf 0x12e2178c5130825 0x144c04243078a26) (w 0x159c0dc89ce810b 0x135450385c88617 0x23f218fc7870ede 0x65c094405780ae)) (q (w 0x4401b813a8253 0x1a0432486050be2 0x1e1c38484ef116e 0x33c06484b50106) (w 0xe7c257890b014e 0x10b43d887610fbe 0x5343f2847b00ea 0x37408d84ee8023))) (q (q (w 0x18042fe85ef0cf2 0xb2c0578803027e 0x33c1614083829a 0xd0c3fa40dd84e6) (w 0x44438e80830e12 0x1f9423d801101e6 0x10b447380dd0f0e 0x4603a864f0e7a)) (q (w 0x1dba06ecbdd0edd 0xdbc327411b914a 0xf841ed8c90827f 0x1ef44f987d10cc2) (w 0x4440f85170cca 0xd4c2078431027e 0x1f4209fc47708e6 0x11ec4f980110cc2)))) (q (q (q (w 0x2b5c533413f827e 0x8438482cb063e 0x29c00880c90046 0xf6403e8787027e) (w 0x21944af86988023 0x4fc3d8864f011a 0xd4c2f940218022 0x123c128846f0b42)) (q (w 0x178434287090566 0x135435e82cb0fea 0x1fac010876f063e 0x1e1c09f800d014e) (w 0x342010c3d900fa 0x173424785b10c5e 0x1f40088021083e 0x28a008c13f07b2))) (q (q (w 0x29c158818713e6 0x1af42f085c9027e 0x314064864e8043 0x1e1c0108089027e) (w 0x1dbc0088c1a8043 0x4600881290042 0x8620f89391245 0x6ba044c48f0b99)) (q (w 0x6f2009c013016e 0x21dc3514129881e 0x3264386413f817e 0xd3e12e82b28683) (w 0x12ac0b78b931509 0xd8e21684ae86ab 0x2c5c2a681f903bd 0x7c43b741df873a))))) (q (q (q (q (w 0xdf41df843e83e3 0xdee0fb89d483f3 0xbba1c3c0cf04f9 0x1eaa1cac2ed007a) (w 0x175a1cdc6370556 0x16a42cf43c383ba 0x7ac0d543df8856 0xf8e47f816a87c3)) (q (w 0x2e621f3c0bf0e59 0xacc05383e71102 0x1d2412d86bd0bc2 0x5ac19c852d030e) (w 0x27340f943e782de 0x5bc1f3877717d6 0xf9e0b5833b0672 0x2fac0f9887503d9))) (q (q (w 0xce40b783e707c6 0x328a0f9c16b0676 0x2fac3b7833b00c2 0x5ac31f816f0672) (w 0x7940e2844a87c7 0xce40d585250a5a 0x187c08884d887cf 0x7cc1a2834711ae)) (q (w 0x29c23a434582d6 0xfee13685a0868f 0x162c44080a70565 0x1af44dc87530bc2) (w 0xe741fd83311236 0x19fc0c388f10ea2 0x74c1f083e70a5a 0x5ac19c833d02de)))) (q (q (q (w 0x12ec1f1874503e6 0x5ac39683450eae 0x1dbc4788a68868b 0x23c43ce43e182d6) (w 0x41432643e782d6 0x32043d681eb0e92 0x5ac0e986bf0d26 0xd1432583e707c2)) (q (w 0x38409943fb8eae 0x1dc453782f905ea 0x14619e80510b42 0x1d4c05f82931935) (w 0xadc37c815700a2 0x10640408655035e 0x17ac3a2867f073a 0x5bc30e815f0c22))) (q (q (w 0x19f45a7851707b2 0x192c0b583e1103e 0x1463ab83e7068a 0x15ac3a9847b08e1) (w 0x4314826113be 0x24ec053807f050a 0x1d24082884505e6 0x74c40f85e500a2)) (q (w 0x1d5c1f3861d02be 0x16c36b83fb02d6 0x5ac1f3805500be 0x5aa028c16b0e5a) (w 0x1ada03fc0511356 0x1954070c31905ce 0x5ac4d5861d02be 0x55c3d288d682af))))))) (q (q (q (q (q (q (w 0x5ac03f82e50932 0x55c07988d682af 0x235a0abc16b00fe 0x74c0b5807f0a7e) (w 0x208203fc1570e92 0x2c03f4157830e 0x29e20afc4d31592 0x230c3b742618a22)) (q (w 0xade07f81dc850b 0xfcc3d581370829 0x4de40f851707e2 0xa72120c2411601) (w 0x167a14ec0c90052 0x1dba137c26f0b56 0x79c32b42e790fe 0xa1c00d841e83cf))) (q (q (w 0xbce1b480d28037 0x36219ec4311325 0x2584003813d0d2e 0xd166118b010052) (w 0x34c002836b072d 0x1bc0038047008a 0xa7407480ef0142 0x2c040648029068a)) (q (w 0x1be09e8c2312c2 0xd1658080291845 0x8bc11881c70881 0x11dc01280dd06d3) (w 0x284203844918da 0x4f414e80ef01d2 0x25841a2806f000e 0x28661180c91602)))) (q (q (q (w 0x22624484070111 0x1c61180a11602 0x43c256406f80de 0x25840378c59085e) (w 0x3760378c588143 0x26c0c180d915c1 0x134406e800b018a 0x2c044b08c230142)) (q (w 0x60c01884de8143 0xa54109403189a2 0x10bc48980310266 0x1bc09e8c590136) (w 0xcec58089611846 0x1bc4b080a118fe 0x286515876e8063 0x10e2074cba90edd))) (q (q (w 0xd341e683d114ea 0x2c040448c228267 0x313a109c3390113 0x10e214acc2300de) (w 0x102c1a68133012a 0xa5423980fb0b96 0x2584611813d18a2 0x84c1c2806f06ee)) (q (w 0x152c4d741338062 0xc44ca83ef0266 0x1dba018c35318da 0x31423b41339466) (w 0x308c018808901ba 0x10144f940318c16 0x762018c0311602 0x8340394089861a))))) (q (q (q (q (w 0x3ac04a812f0536 0x314018813d08e6 0x123c62840318136 0x2c06980470062) (w 0x123457040318b4e 0x2c0404d80c50062 0x172c4f9403192c2 0x836124876e80e7)) (q (w 0xc6611803101b9 0x37604f831b025d 0x11418e821918b1 0x308c018806f027a) (w 0x1da022cb0112c2 0x2401788ef038e 0x31404d80dd0262 0x1bc09e8c59021a))) (q (q (w 0x2c044b08c230062 0x27203bc0450c16 0xbc069800904d6 0x434062809b15c2) (w 0x11c62c80d909be 0x2c04305804500ee 0x1bc09e8c2312c2 0x12c53b40098062)) (q (w 0x22741b883fe805f 0x1eac4c781248063 0x11941be84f2808b 0x11e264824d0526) (w 0x522037c05f041d 0x1eaa03bc5c90c62 0x5c410409b81fe 0xfc4dc409d802a)))) (q (q (q (w 0x96c159403f807a 0x49642e871881bb 0x1dba097c2430edd 0xb14260413183ca) (w 0x796558876e8293 0x1f3a109c6710edd 0x143a10cc755010a 0xc543b74243861a)) (q (w 0x1dbc0888126849b 0x8f611e876e852b 0xfd2093c1270edd 0x1efa14ec66f063a) (w 0x1f543f887410662 0xce64d3876e862b 0x5c01b83bf09d1 0x1eac48b866d06fa))) (q (q (w 0x1f2c40e881f1472 0x7e21a2c9910eaa 0x245c40e87b90e9e 0x1eac01b801701e2) (w 0x119440f866d08c6 0x18a0fcc81f0cda 0x18341834017802e 0x19b4270837d0032)) (q (w 0x6640f8917103a 0xee41f9898d08c1 0x207405e866b0cc6 0x326c35e86bf122e) (w 0x9841b4406386b2 0x1852130c1a514f2 0x30120c9c1930322 0x207c28b892d1256)))))) (q (q (q (q (q (w 0xc8e19186c6860f 0x2dba16ec2dd1805 0x2fc06e434d91ba 0xdae03a864e81bb) (w 0x14d449680130525 0xc8c4d240138032 0x21bc5c286411316 0xcc43be40198d76)) (q (w 0xec00943238f0a 0x31cc40f851710b6 0xee20b86bb0d3a 0x31cc01d80bf0a69) (w 0x105c35d869d040a 0x1a8c64a403b9732 0xdde0ad88b28663 0x1efa1bec0bf00e1))) (q (q (w 0xe163b287ed010a 0x1a0a14fc235053d 0x1dba1cbc4fb035e 0xf6c250422d845a) (w 0x29c13043b99036 0x6945198c3c84c3 0x98613087aa877f 0x9841e6c1050f35)) (q (w 0xee625d83b887a3 0x1f5435d86b9079a 0x1abc3ec43cd98a2 0xdd21f0c4fd01f6) (w 0x2fac1c483e104ca 0xe2627e81a509ba 0x23321dfc3bf14b9 0x15ba1f0c789061a)))) (q (q (q (w 0x281407643fb814e 0x201c2ff886f00d2 0x3b6082830d07f6 0x81420b8c730025) (w 0x29c02c82871732 0x145435d88450d3a 0x19743b74287820a 0xfee1e686dd04c2)) (q (w 0xf443b782870f35 0x2112143c3fb079a 0x1efc01d879b033a 0xee1e68515050e) (w 0x1dba0cec6490659 0x1efa076c93f01da 0xdb45334287879a 0x3b6076879a879b))) (q (q (w 0x2f5c49180a700d1 0xff419980d90846 0xec3cd841f1112 0x2e6201dc0ed050e) (w 0x23c401d879b0996 0xee0a687d5050e 0x1014124824b0ae9 0x184130876e80d3)) (q (w 0x207c28b83b881db 0x92e3df8249820a 0x1baa01dc03b0fe9 0x30c43d4261953e) (w 0x15fc4a4884e850f 0x222c117859b00fe 0x17240d280a3058a 0x132427840a38d9a))))) (q (q (q (q (w 0xa3c052422f87e2 0x8bc16685df051f 0x29721dcc2d1059b 0x28e05187bf14e2) (w 0x62133c26705d1 0x1843c487e70a8e 0x1734051879b0f7e 0xf441c48a5c87a3)) (q (w 0x83c11782928713 0x2e143d5805f0cf2 0x1f9c3b280f181e2 0x2e641c4837d86fa) (w 0xf4401d8801094e 0xe263df87f50f36 0x29e45a5854114bd 0xfc6079846c87a3))) (q (q (w 0xf44130cb9704c1 0x24c46c43d18f6a 0x69443d88af0f26 0x17f431a82610127) (w 0xf4416289a50c82 0x9861c4803b0f36 0x24c43f815502dd 0xb8c1b54093869a)) (q (w 0xec1c482610126 0x1c7c58781828127 0x5745cc80bf0132 0x1e2412d89e906aa) (w 0x24c1d687b50f36 0xf9a049c03b0712 0x214461c895d0b7e 0xf641d6809309fa)))) (q (q (q (w 0x24e0a6803b0712 0x1dba04cc36518c1 0xefc3df415d97d6 0xd365cd876e84c3) (w 0x3c2052c2930149 0x75c31243898272 0x111c42181b9058e 0x96c148830d134a)) (q (w 0x1f9c3b2879b0f12 0x2e1432087f10f7e 0x5343fa80a30126 0x95c2fb82d08147) (w 0x22143b78447046a 0x262c4d282330372 0x207c320866d061a 0x1e435a8b99170a))) (q (q (w 0x140c15389eb0cee 0x24c3f8879b0076 0x29c5d78676877f 0x61c1d182b312ba) (w 0xbb21e8c78914fe 0xb240a1830903ae 0x1a8c3398101002a 0x179c1e88b9901ba)) (q (w 0x172412d85e50bc2 0xefc3c4881f0d7a 0x1f9c3b2879b0fe2 0x5604985030076) (w 0x27ac53f86b502d1 0x5600a80a282d3 0x28e0d2859b17bd 0x2c2200ac14d0029))))))))) (q (q (q (q (q (q (q (q (w 0x1732184c0d907de 0xa1c2a1426184c2 0x5bc557843304ea 0x2272143ca7709ba) (w 0xe6450b43bf880a 0x22e402989b90dd6 0xec27a82870ede 0x19da143c0930fe2)) (q (w 0x17321e8c89113d6 0xec13083d1050e 0x3cc2614261802a 0x190418689a50736) (w 0xdf45cc4287970a 0x314400a803b050e 0x1efc13087890f36 0xc2438542878126))) (q (q (w 0x1ed407b8083102e 0x211a041c41f08f6 0x13bc24686810c92 0x11ec3da84b50306) (w 0xc261f788b481ef 0xd8c33b80f3102e 0x1c7c18680f70ef6 0x11ec49180a70106)) (q (w 0xec3cd841f085a 0xf040ff40838f12 0xc3440d80df0b8a 0x177a07bcb850d56) (w 0x132402381ff061e 0x2d3423f847d01ee 0x19b407982c9058e 0x1eac29e86790d56)))) (q (q (q (w 0x3de05f8b85103e 0x1d943f380831732 0x1e2404987f10f36 0x314413082870076) (w 0x5bc2d94015802a 0xe7c5cc403b82da 0x205c184816e8107 0x107c23d80f313ea)) (q (w 0x1bc3d541ff814e 0x98605b830680df 0x92e3cd824b0fa9 0x3c433b87a91731) (w 0x1d943f380a715ba 0x169452242878f7e 0x1a7c15f82510b1e 0xc1e2e485e70d7a))) (q (q (w 0x29142c385690b85 0x210c0e980e48613 0xc241408257162a 0x86c56f8287060e) (w 0x179c35585470a02 0x8bc3b287e70b92 0xb1418686790f7e 0x2e1432089a50372)) (q (w 0x1efc52e898b0466 0x1e240308018850f 0x1e6c14387bf0fce 0x92e00a85470496) (w 0x1f5431581050c75 0x2b0c25a8354850f 0x642b1878901be 0x30e41d6821b0aae))))) (q (q (q (q (w 0xc344c58233050e 0x14042a387e70f36 0x92e2e6824b002a 0x75e0eb85670a9d) (w 0x177c5cc80b1008d 0x94412b8b4905a2 0x1d943f3858f0b8a 0xba2023c2a7058a)) (q (w 0x273c01c811f015a 0x11c2d282d10bae 0x86c561867700f2 0x1af434f87650fce) (w 0xe615381b90466 0x3f412b8189039d 0x22e40ec84470202 0x1fc43b287e70ede))) (q (q (w 0xc3401c84c0808f 0x99c4e740399316 0xf8416381010bae 0x11c10d80390f12) (w 0x179c34881b903ae 0x1794336867d0d56 0x172435d898b0982 0x1fc440f8b8509ee)) (q (w 0xc343f387650fda 0xe600a824b0f36 0x2b24160826906d1 0x29c05f8082808f) (w 0x33c0d180468107 0x1240b685b2808f 0x142056c891085a 0x11c1628a2b112e)))) (q (q (q (w 0x30f4321876f134a 0xc343ea825300c2 0xe43cd87f507b2 0x1e241cd84c080a3) (w 0x11ec22186768163 0x1f54129867b0f42 0x1efc3cd830d070e 0x414058803900a2)) (q (w 0x1463cd830d0faa 0x13040dc80b706f5 0x262c3d5893b0c6e 0x2c415380511732) (w 0x1e6c3ea830d020a 0x1ada028c0390fce 0x11ec0224189862e 0x19da0e7c4bb0cc2))) (q (q (w 0x3cc1f2839f019e 0x92e09c838483b3 0x94e079849908da 0xbc3b788b9053d) (w 0x1a64448824b0cee 0x2004153849904a6 0x7642e4898b1732 0x170a017c7e7061a)) (q (w 0xba0ecc50b0a12 0x1e6c0288039002a 0x6e40fb83b8805f 0x19e417789a90506) (w 0x17fc2fe886f0c82 0xc3409d8c9308b6 0x2972125c7650fce 0x92c0538a6f008e)))))) (q (q (q (q (q (w 0x11e21682a707b2 0x12d423d85a312cd 0x73441184d7067a 0x12434c8c310cee) (w 0x200402387bf015a 0x214a023c42d061a 0x2dc14181f703b2 0x18dc49d81b90d56)) (q (w 0x262c5c284c10f56 0xc3401780471732 0xe400a82a70f36 0x31433b402f80a2) (w 0xe6c079839f0192 0x11e18684c1003e 0x1efc23680f70fe1 0x1fb43c480bf010a))) (q (q (w 0x1aac0ec84990eca 0x2f5c0238b99170a 0xbc3cd830d0982 0xe402888d7002a) (w 0x1e6c18680b101e6 0xfc43514015805e 0x560a68014805f 0x23ac65040398b96)) (q (w 0xc344a140479036 0x12659787990f0e 0x1f443cc82490f79 0x3341bc40518072) (w 0x2f1c5a38184815b 0x2de09c83108163 0xe43cc40c5861a 0x33649884b08193)))) (q (q (q (w 0xe452e812b06d5 0x1f7c1c441cd80a2 0x3245cc80ed0ec2 0x292076c1cd0072) (w 0x3c411780bd041e 0x1ef2052c7610fbe 0x193a05ec03901da 0x2bba076c00b0a66)) (q (w 0x6a4487858d0046 0x13f444885cb0c26 0x2f400a8a5d1736 0x1c07640bd80a2) (w 0x3b405e8b1e81db 0x2dc07840bd802a 0x1a1427587d7061a 0xa4c03140b78d7a))) (q (q (w 0x3b616c888e80c7 0x6e411f811f0c45 0x262c4d281d70622 0x1d843f784f7061a) (w 0x184c02a8b850c82 0x1ea410d812b00be 0x1e643f586bb0d22 0x297402880bd0072)) (q (w 0x8bc0ec8062823f 0x17c02d81af061a 0x1aac33c835909ce 0x2dc40f866d170a) (w 0x2e6435e868509d6 0x2f401c8799023e 0x2de01c87bc80c7 0x172c3d8406380c6))))) (q (q (q (q (w 0x48a031c01500c6 0x33e056839f019e 0xc3406780f30621 0x18c2e580bd0f32) (w 0x212067c01500a2 0x1a1427587eb018a 0x33c5cc87990d7a 0x18c2e580bd0932)) (q (w 0x172c3d8801500a2 0x62031c0b7002a 0x123c06840858fb6 0x1c00588810ee2) (w 0xc340ec80f0816f 0x2f65c286ab017e 0x1e1a062c7df0521 0xf0a067c0630072))) (q (q (w 0xb2416381f701fa 0x26944218943072a 0x1d843ef80c5061a 0x17242f38b850c82) (w 0x33c064825b00be 0x31601c87bd0072 0x1e6406e81610179 0x5ba05ec6bd0bc2)) (q (w 0x1d412187090686 0x7c13c85cb0f32 0x54062806300a2 0x1eac0528798803f) (w 0x1ef45c28679017e 0x7c5cc80390f0e 0x5840c9401f80c6 0x10841794039836a)))) (q (q (q (w 0xaca028c47308ee 0x96c5a880fd0072 0x2963508cb08073 0x145420f84870775) (w 0x11441e540c991e2 0x248c20f81ff06c6 0x297c2d040cf885a 0x1a9c06440dd801a)) (q (w 0x22c1c840c99732 0x26446c890302a2 0x60c0878365071a 0x22e0aa83ad027a) (w 0x2661f68a31145d 0x2462078c1cf0f9d 0x11b43de40fd8732 0x47e07988d700c2))) (q (q (w 0x208c32880d90df5 0x11ec19f8917096a 0x2e6426b8279085a 0x1eac35180a7015e) (w 0x207c2f2811f00c2 0x47e0b3839681b3 0xd7a095cae30a35 0x2fc05d80b503ce)) (q (w 0xac4141826282a3 0xdc0c6805d0566 0x4ee30286310276 0xd520aac4550b3d) (w 0x10bc0a2407b80f6 0xcec19f8560828b 0x59e005800700fe 0x1fb203dc9e900f5))))))) (q (q (q (q (q (q (w 0x164a0c9c47b083e 0x9e45cc41a989f2 0x1c7c266893c835f 0x64e0c98af4836b) (w 0x255a0e6c5630abd 0x7ac3b741f782de 0x68e0d1876e83d7 0x1dba0d3c1a70edd)) (q (w 0x213c3b741998332 0x83e123876e83ff 0x1dba0f6c21b03d9 0x6943b742318462) (w 0x66e0cd876e834b 0x1dba11fc2450edd 0x156c3b74227844e 0x91e465876e848b))) (q (q (w 0x268a0e0c1c10edd 0x13fc3b742498436 0x94e517876e8497 0x6aa12bca7b0edd) (w 0x28f43b741ab8436 0x99e41c876e84c7 0x1dba134cac90edd 0x222c3b7427995ba)) (q (w 0xa1e57e876e8507 0x1dba148cacf0edd 0x14dc3b7429396b6 0xb0610d8b0a853f) (w 0x1dba168c86d0edd 0x22ac3b742d9968e 0xbbe10d886085d3 0x1dba179c21b1871)))) (q (q (q (w 0x86c1e940e581ca 0xb8e10d82e2860f 0x1dba184c3f50edd 0x86c387430f95d6) (w 0xcee5a1876e8623 0x1dba19ecadb0edd 0x57c3b7433f91a6 0xde65f3876e82bf)) (q (w 0x1dba0c2c1850edd 0x28443b7437b95f6 0xe1621d876e86fb 0x1dba0cbc1970edd) (w 0x2f643b7419f833e 0xe36568876e8713 0x1dba1c8c44d0edd 0x2c343b7412d825a))) (q (q (w 0xe7e234876e872f 0x1dba0e5c1cb0edd 0x86c1d143b99606 0xeee474876e8747) (w 0x19a108c2110edd 0x9943b740678436 0xf0656b876e84cb 0x1dba14bc2970edd)) (q (w 0x11643b7422b8456 0x5060a0876e8787 0x1dba1e5c4dd0edd 0x25743b743d19306) (w 0xf8642c876e87a7 0x1dba1f2c5750edd 0x15043b7417d82fa 0xfb62b6876e87cf))))) (q (q (q (q (w 0x1dba1fac6450edd 0x2fa43b7429d853a 0xc7e10d831e87f7 0x1dba1b4c3690edd) (w 0x9043b7407780ee 0xff610d85ac8483 0x1dba10dc21b17fd 0x3b43b740b18162)) (q (w 0x28e051876e81db 0x1dba04cc0990edd 0x245cc406980d2 0x13d460984fc87ff) (w 0x102600a8740880f 0x1ada205c0250cd1 0x7f42784413860a 0x142c282858e83fb))) (q (q (w 0x1a7c00cc019082b 0x1e6412d85470d7a 0x108e024873c8833 0x10a628082a705e6) (w 0x10a4215c0c50e79 0x74c0e644298832 0x2b9c421891d01be 0x265420b8299020a)) (q (w 0x4d20e6c25b07fe 0x158c10b80df096a 0x74c0798559042a 0x96c18688431286) (w 0x37e214850110d6 0x774341841b0351 0xe6a09ac5df0bae 0x4ac39c41a987e2)))) (q (q (q (w 0xb1c52282a90352 0x262c4d281d90372 0x151c4a784f5061a 0x179c5c286ab0c82) (w 0x4ae35e86850b92 0x26941868b2f0735 0x4ac39e8b850c82 0x1e6406f82a711fe)) (q (w 0x1bc08f868e8257 0x4043f587bd00be 0x59435e86850736 0x291412c82ab0552) (w 0x6e42e485e7058e 0x76432089a51316 0x1cf41868b850d56 0x1e6406f812b0a8e))) (q (q (w 0x47e49f87d080df 0x1bc3cc873d01b2 0x1be4f980df054e 0x36648e81030749) (w 0x1ba00cc25b0031 0x17d2037c4090b96 0x2e406081090002 0x179c40a8637072a)) (q (w 0x22c5c940018b92 0x179c2cb88548117 0x2e618686490c62 0x24e03780930e81) (w 0xaca06fc27109e1 0x1722084c0c10316 0x28ec42840b98172 0x1aac06f832c8257)))))) (q (q (q (q (q (w 0x245a06fc6410cf2 0x2f43c6418b88f6 0x1a7c2a380190e52 0x172c20c40198d7a) (w 0x25c43540bd8126 0x15dc16081d3017a 0x25e04985cb1622 0x12ac124833b03e5)) (q (w 0xeac02188871262 0x10e037809712f2 0x32742c980f31145 0x25e35e869f04b6) (w 0x11ba05ec0c50e51 0x168c20785bb0a3a 0x2d442c78593058a 0x172431884f504b6))) (q (q (w 0x10c3cc86bd0d3e 0x24c08b8051014e 0xba028c06f02ce 0x25c0b3872910d6) (w 0x18141d6855d03a6 0x155404b402f8b92 0x6204bc4f503a6 0x6627a802f13e6)) (q (w 0xbe1d681ed0ab9 0x27cc062c01f0e79 0x2e640218019005e 0xbe04589608033) (w 0x1462bb80510031 0x142045c86b0179 0x1ea028c0930b96 0x1bc02883ab1012)))) (q (q (q (w 0x2404b80bc80f7 0x10c2ae807b0032 0x2f200cc0510756 0x1af434f859304b6) (w 0x26ec0048b09081e 0x1bc00c83c91132 0x172c028804309ea 0x101c4ca40198126)) (q (w 0x1af434f83ff039a 0x14615384228087 0x10e037804310d5 0x14203dc3530379) (w 0x6604985cb0032 0x144171807502e9 0x1bc15384190436 0x31404985cb0032))) (q (q (w 0x5d2028c0930b96 0xeb40b389e9005e 0xbe037801900a2 0xf416382c903c1) (w 0xc3442186370002 0xffc2a387210e6a 0x60a6814f0932 0x105417681630269)) (q (w 0xb1c1648109072a 0x18c42f3869f064a 0x42e486bd0172 0x22c12d83ff0a8e) (w 0x14400c81f50a2a 0x142000c02f00de 0x34a000c0010086 0x3ec32f840d048a))))) (q (q (q (q (w 0xb441e9861301ba 0x6627e8539129e 0x13f44a78799023e 0x2954153809311fe) (w 0x295400f806f0002 0x197c03380d28003 0x40a68a54803f 0x1cf2000c0930b96)) (q (w 0x45c2374015802a 0x9f41b782b9001a 0xf62478144805f 0x2dc01780330c9d) (w 0x75a00ac015054e 0x40401c814309ee 0x18c430280bf0d46 0x105435d86910b92))) (q (q (w 0x6cc35e869f04b6 0x1d8439e898b1086 0x18c45c28641010a 0x1da019c25b0b92) (w 0x1e6412d80330182 0x10ac00080151732 0x541538048802b 0x1b43f540158e7a)) (q (w 0x564f980148067 0x1e6412d806b0fdd 0x107a00ac001002a 0x3dc0d74039891e) (w 0xe6c3b087ef165e 0xa9c18689a503b2 0x190434c8799002a 0x1cf40008b850d56)))) (q (q (q (w 0xe6c07b8b2e8087 0x1aac0ec84c1002a 0x1d843cc830d170a 0x2e6439e80010fde) (w 0x173402187090072 0x27cc06287990486 0x561b280d28003 0xe60ea82351079)) (q (w 0xcac4c283130b05 0x1af43428b850c82 0x1261648bb08087 0xac418982371919) (w 0x19041958985055a 0x1462e48631170a 0x4033c5cb0811 0x1ae0d389ec8003))) (q (q (w 0xfa2036c0010f0d 0x11ec08b83a7195e 0x1734016825710c6 0x73a037c8f100da) (w 0x1be03787d1165e 0x1f4403bc02d06d5 0xb42e88399154e 0x1b43cc881f0a2e)) (q (w 0x1cf40378b990b9a 0x2ac04885c880df 0x6b45cc85d1075a 0x1734016806f0c26) (w 0x95a042c8f100da 0x95a045c8f11122 0x21401688f106b6 0x24603685cd00de)))))))) (q (q (q (q (q (q (q (w 0x1e645cc84cb0fa1 0x1a6404580910e7a 0x1bc036802d010a 0xb54051406f8b9a) (w 0x3b414186690882 0x1b401681a5111a 0x7c2042c5cd00de 0x1b40d2888d0032)) (q (w 0x662e6808500de 0x308c62c884d0161 0x64145802b1602 0x904225406f8002) (w 0x31141168231109a 0x17441cc891903a6 0x246118c6f05b6 0x22c29040858056))) (q (q (w 0x1a6458082d9010a 0x2403789af0b9a 0x400c828b0056 0x2c4169839680df) (w 0x22340158b011846 0x4145834d034a 0x6033801900de 0x47a00cc06700d9)) (q (w 0x1cf4000850105e6 0x296c26c402b8f32 0x10cc1ef88d9021e 0xeb41aa861304ea) (w 0x1b60b38409005a 0x1b4000811f0e79 0xae3cc80190056 0x14d402e813904c1)))) (q (q (q (w 0xf643a387290f22 0x1ff440d406d8002 0xb41d68355096a 0x322037c4090032) (w 0x14542a3840900da 0x2036c06f0056 0x1cf4036806f023e 0x14bc0b6884a80db)) (q (w 0x210400f820b0752 0xff40b389590a72 0x4015806d09fa 0x5342048019005a) (w 0x1dc204401f8e7a 0x47c3cc402b8032 0xae015873d0002 0x4e00981390a69))) (q (q (w 0x44ca81050111 0xac00f89af10d6 0x64204802d06d6 0x9ba000c0670e7a) (w 0x18c39e401f8862 0xda2000c0190002 0x27cc000401985aa 0xae117828e8003)) (q (w 0xb94000c0670001 0x19e1fd800080c7 0x822036c1270001 0x8b408882330eda) (w 0x1b600081eb00da 0x4036829512c1 0xc0c2c283b080db 0x280a037c0011446))))) (q (q (q (q (w 0x10bc1d38183022e 0xbc0b588c511e6 0x3f44a840858002 0x21400080650fd6) (w 0x21600081d30222 0x3c0a980f503b9 0x30ac5f180e1007e 0x1f7c019864f0e3a)) (q (w 0x1aac32080650ec2 0x1cf40008085170a 0x27cc2e6806d0fde 0x1961358000807f) (w 0x2042c26d0001 0x7a400040898636 0x2460f580008117 0x2049c6d30001))) (q (q (w 0x44400040978226 0x2ae17c80008147 0x2058c10d0001 0xbfc00040b785f6) (w 0x2f617e80008173 0x2060c3030001 0x4c400040c584e6 0x37613b80008193)) (q (w 0x2076c2f50001 0xbdc00040f5863a 0x3ee44a800081ef 0x207ec6e50001) (w 0x92c0004101922a 0x4265238000820b 0x2086ca8f0001 0x98c000410f8f86)))) (q (q (q (w 0x44e36180008223 0x208fc2670001 0x22a4000412783ca 0x4d655c80008263) (w 0x20a1c7dd0001 0x1394000414586a2 0x54e3fb8000829f 0x78a0b3c7f90001)) (q (w 0x202c000418380c6 0x6b640680008353 0x20d7c78f0001 0xa4c00041b39022) (w 0x7361eb80008373 0x20eac8290001 0x183c00041d79076 0x7860318b1a83b3))) (q (q (w 0x42a0f1c06304f5 0xba4000410b80c6 0x7a6177800083cb 0x20f5cc430001) (w 0xd7400041ed860e 0x7ce631800083e3 0x20fac8e30001 0xc24000420b9896)) (q (w 0x85e1888000842b 0x210dcb350001 0x23f400042419362 0x9161bc80008487) (w 0x2124c6cb0001 0xdf4000424b86f6 0x96e21b800084b3 0x2130c3850001)))))) (q (q (q (q (q (w 0xa140004197832e 0x99e479800084c7 0x203ec07d0001 0xe44000426b85ae) (w 0x9be227800084db 0x2138c7c10001 0x4b4000417982f2 0x9ce4328000825b)) (q (w 0x213ac3b90001 0x36c00041d183a2 0x846108800081b7 0x2054c0a90001) (w 0xf04000404b8096 0x9ee14b800084ef 0x2142c06305e1 0x8ac0004293892a))) (q (q (w 0xa561e180008457 0x214bca230001 0x1fcc00041418282 0xa9e1f080008533) (w 0x2154c96d0001 0xce4000417d82fa 0xb061fa80008557 0x2168cb590001)) (q (w 0x15c000429d853a 0xb56462800080af 0xf1216bc0630c05 0x8f400042db80c6) (w 0x60088000847b 0x1762008c06303bd 0x18c09d41df80c6 0x14603180508277)))) (q (q (q (w 0x206a031c06d0fdd 0xe6410d84b507b6 0xb244e7421b9372 0x1f4c48f828d0296) (w 0x159c10d871d1856 0x1ef43f5803312f6 0x19043c387610fbe 0x18c39e8b850d56)) (q (w 0x27cc01f81d300da 0x18e0e08184807f 0xbc12940f581ea 0xa5c09380628297) (w 0x1e1c35180f3024f 0x1724302814b1732 0x52e39e85cd007e 0x1d843ef80e10e39))) (q (q (w 0x52c03780f30146 0xfe4f9806d007e 0x312400689fd1035 0xe9c0698367004e) (w 0x16c4077402785d6 0x16740ad80a70166 0x3cc05580a30f56 0x71c2f480270e7a)) (q (w 0xa440cc81c9047e 0xf1c0eb807f005e 0x1b434c85cd021e 0x130a013c0c9007e) (w 0xa42017c5b30156 0x26fc0de406f847e 0x1a8c07983b1081e 0x1cf42e48605017e))))) (q (q (q (q (w 0x1a640178b990f0e 0x9e01f806d004e 0x9fc04985b10fc9 0x1b434c85b30fd2) (w 0x1a8c39e402f807e 0x2fc07482b2807f 0x293c39e87870c62 0x1b605c80c104a2)) (q (w 0x1d0c3bf80e10e21 0x3cc051803f0173 0x2e143208b9900da 0x9c01785c90c0a) (w 0xe1c025402793e6 0x9e0cb8026805f 0xa4201fc11b0d6d 0x2b1c175406d841e))) (q (q (w 0x1efa060c09103a6 0x1e243a087ed0242 0x1b41e340e99732 0xec4217807f0112) (w 0x3be15380bd0122 0x25ec02a830b0c11 0x1fb43f887bf07f2 0xa0410487e70e82)) (q (w 0x24418281d3000a 0x10bc03f80ef00da 0x19b434f8c7301d2 0xec4207881f0d7a) (w 0x9c15380bd0182 0xd1c3d540058122 0xfbc40e834108f6 0xdbc06983eb0842)))) (q (q (q (w 0x1cd4070406d8572 0x1a8c10480ef8e42 0x1b45cc87890237 0x9c46885c90c0a) (w 0x83461e874080db 0x11ec20584768243 0x3ba0a5c279126a 0x8240a58b990d46)) (q (w 0x181401380b90242 0x25c03f806d0b92 0x1600280f30146 0xccc468872501a5) (w 0x3bc24d80e881df 0x103c219842700fe 0x142d980270b42 0x302002c0910d32))) (q (q (w 0x1fb2060c0050156 0x1a7c2c980e9981e 0x3041d8840f0d7a 0x1405582510122) (w 0x8541cf82908183 0x3b40608093010a 0x1601380050156 0x306153829700c5)) (q (w 0x3be0028bb90459 0x2dc0b6806d0241 0x28c04b822d01de 0x1401380c101e6) (w 0x1b60508b00800b 0xf92060c0270122 0xd6409440ef841a 0x2fc0778c6d0762))))))) (w 0x2c0463780a3025a 0xffc14580c112c2 0x1601382a7000a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107888754),(2,9150621008883776667694),(4,1761313),(6,14161666199),(8,7342497225312352008637223834566662),(9,19109721492803252272932525194952826890),(10,8523350638987960705218),(11,23576673127328011427905546),(12,1121498024323104814),(13,127008023109785),(14,1058472920454586482),(15,1121514516863148146),(16,69823509831548701609443443),(19,1080990369104543790),(21,15054128486196711784473),(22,136903090692231),(23,13893034119),(24,8634116677870652891271),(25,1080992568865349731),(26,16174727222),(28,11142315362309238022189),(29,8080642284867095150706),(30,1121516718168154259),(31,91263492014112),(32,2028369718219765427300904573444102),(33,2089335806804727957309591250026528),(34,65289926773522866186215450),(35,8043708236830808997919),(36,59485042147181790077332196881682710562),(37,117661637206151),(40,2312442299751138332531257260654624),(43,100616723734642),(49,98967590617134),(50,12148170899),(51,1058472368484171822),(52,596757828733772537927501488174),(53,1044962121035604014),(54,132502560030753),(55,92918464438318),(56,1490998),(57,2039841),(58,16107921555),(59,1121528263309123767),(61,109407246106646),(62,12281856078),(63,11476811910),(64,409868250168680467),(65,8080367521303252688919),(66,12148170866),(68,12685058205),(69,15772000427),(71,61964384938171274156474513),(72,15771983918),(73,106664641478770),(75,14698111123),(76,8486434630092149047342),(77,409845160357314579),(78,63229100089351),(80,132502560841774),(81,14698127515),(82,8523328055558881411103),(84,1017933376915955826),(85,12013887643),(86,8486470661088258187378),(88,10537361555),(89,117659959230487),(91,12617924778),(92,819740897712537626),(94,12617924762),(98,12282388594),(100,11611234350),(101,9150621008333282427014),(102,8855495625552529277082),(103,571996912770751109220832378911),(105,116561924391106),(106,12987489691780497276944),(107,72544220164525770350887084),(108,17614299410440978100799818062121656347),(109,8670956114024840118406),(110,12013690994),(111,560801957901843578461484892612726463152160),(112,450378656582443034),(113,977399330868158599),(114,1085468126920122414),(116,1117021365884313699),(118,12685041835),(119,72846414640353093813936174),(120,69521278376587312035520538),(122,851279297029316654),(123,12684976283),(125,101167351931027),(126,100616455241842),(128,16443154602),(130,1022413883913068590),(131,8855477611153751400601),(132,12617859219),(133,34457706651298199509360650),(134,1080993118353178778),(135,136904365744242),(136,1058470171877425198),(137,134153036259442),(139,1121515618656944322),(141,10552240219536180379674),(142,13283268078368901627942),(143,15771942958),(145,113262717976710),(146,981870486714253360),(147,11409768494),(149,71032915316054894205812850),(150,79717680291870),(151,132503030833198),(152,12416622746),(153,132502292406318),(154,12416622762),(155,19109680905698101652654307808546906138),(157,1072090532207275337998464704534),(159,26297162157928485549760538),(160,136353334771758),(161,1117016964818460786),(162,100617327837352),(163,264949393471234821048244518918),(164,12415631392),(167,12617703571),(168,193140409412957761349448032266),(169,103366375325810),(170,995412629731557490),(171,752164366870962246),(172,1080990918591561806),(174,1040455772025577518),(175,7932924208294927843374),(179,101167352037490),(180,69823804997472681343860919),(181,106664104706182),(183,15234908294),(184,14905419600110310195234),(185,106663970488454),(186,106664238923910),(187,106664775794822),(188,109413688991858),(190,3087278110),(191,1787947744971800582),(192,8043748803868984664179),(193,91284894117780385517895718),(194,98967590600750),(196,3221594144),(197,14563377184),(199,11031603344631304355874),(200,1823976541990764550),(201,1117006517242740825),(202,698121170335785047),(203,16107626542),(205,127004935774254),(206,238048294338592),(207,132506654679086),(208,1040455772226789511),(209,100616522227758),(210,127005875298350),(211,127004801294382),(212,134154512949362),(213,8523413684433464639535),(214,136903292002418),(215,1017914133247639666),(217,1058449278807416946),(218,12987624833859280044064),(219,108816532097999145540321350),(220,103365704048686),(221,1747451636638908488),(222,47834259308566),(223,1612345298024603689),(225,1837523629186318408),(229,1040455770146414638),(230,12147990675),(231,968323949811458074),(232,1049439330035351702),(234,1058466321237434482),(235,124259511984242),(236,120960977100914),(237,136355885293757),(238,1751918947952836614),(239,282280554353289553171869614098),(240,65889777709046191922167814),(241,27202085446041802861789190),(242,11611021358),(243,1472695771055865862),(244,1035946124077326383),(245,118209849516179),(246,1035928529676689455),(247,1121515617918664857),(248,1117016964683849842),(249,873801694085070982),(250,873801692340076658),(251,9150666051477119844486),(252,7600454922966447415318),(253,940868888227695156322321924168),(254,3925317732327428008371228157758173362503524378),(255,1044962120431624238),(256,14942272545964605792262),(257,128452353101016640017219596),(258,1666451723256750181),(259,1080983763242188829),(260,1277980),(261,124805107114118),(262,132503030603822),(263,132503030800430),(264,131957167767598),(265,1121523314097201198),(266,846769099258085422),(267,128654807089199),(268,4665493985154719288114523450630166),(275,97318256042030),(276,116010826260627),(277,8523418179786486661166),(278,11812552750),(279,193519348719648),(280,11409866798),(286,86446866464004036719018015),(287,97318121644078),(288,118209782268051),(289,100616723710066),(290,873799495061782574),(291,12684992558),(292,846776797584769139),(293,1058465771817238574),(294,9150666051479267237934),(295,1823983689890258962),(299,106662426886190),(300,129204562903086),(301,986388935117963421),(303,1085494518957351078),(304,851277097871843374),(305,15772024878),(306,1085494518957006894),(307,120960977658003),(308,968374537145081902),(309,136901547188390),(310,8892154900677513232430),(311,833260500540514458),(312,132506923581613),(313,124259243548786),(314,134705946468398),(315,129202750808110),(316,96767157788718),(317,136355213688878),(318,118211392749703),(319,74961739730834854463848562),(321,127005875322926),(322,5800991986128499307670444194283526),(323,15637749806),(324,100617126207534),(325,12214255649),(326,1711543786435682336),(327,123323420558923465891250201),(329,136354609651826),(330,136350851612718),(331,12148097178),(332,101167351783538),(334,8375578500523533156398),(335,1085494518957285422),(338,75264635128894884081279129),(339,16174653486),(340,873801692138750066),(341,1080993118688264238),(346,12684034080),(347,117571393418083533951418374),(350,127008760848519),(352,8670987648568080523310),(358,7139655792371633129678117485674521),(359,25841274978329),(360,106664910282886),(362,120410953302163),(363,8782565635006296249892509514383366),(364,100616656527406),(365,34457595844717575797997599),(366,75263602079690012673384598),(367,986403230916870298),(368,1116996623853338792),(371,9150666051477992169518),(373,986402131405193370),(384,98968060395688),(391,1121523315976249390),(394,9150639022733335093335),(399,8855473083354196598806),(401,579421831557859770564293869599),(404,8486186851289478258711),(407,15975272211790069760031),(408,470998320466051795553780915749505871372314),(409,1085484072456282306),(410,2332724718724998253256490438705158),(411,127007485247511),(413,1040455773166034990),(414,127005405274158),(415,1044962121572474926),(417,9187464955233519591538),(418,65890700316498841330507798),(421,121510599155912),(423,11437499269896189689875),(431,12027664488512367419398),(432,12027736546106405347334),(433,990912328974418034),(436,101716906524718),(442,963883583378350214),(443,455612715097517039801888538758),(451,118211393020039),(452,1085494515199189038),(453,896308694488260742),(454,127005002620974),(457,1040455773166624969),(464,12765628834200420605963),(465,8523413693780991590447),(471,8707921672962383143112),(472,1053962723422486682),(473,128657491853515),(475,2957639),(477,8523220006007638736942),(478,8043591158639566749851),(479,1085494517682020487),(483,98967590625448),(485,8892371076209278074926),(486,1053969321029198031),(487,481935193209544730),(488,571994192503022838055887429655),(489,1040455772629164078),(490,72846451641947976141234370),(497,1040432130713337990),(499,1085494517681938478),(502,72846451511323793389076526),(511,704545),(513,1121498023584948377),(520,2028466291749516060052333485178886),(521,12683968544),(527,127008090284239),(530,1085485721588998279),(531,120410819158130),(534,120410953375858),(536,118211661160562),(537,120410684416114),(538,981902380739747986),(559,1067469673812541634),(563,1540278906820018198),(565,8523382166934332653713),(566,1058466322848432282),(576,85214298890262),(577,1002817873374779577945752330262),(585,8670956122272788218050),(590,1558296054712647754),(591,12765664863547799822362),(593,190229135450138),(596,616563963184649408843139489906),(607,199018785882147),(608,4026990624),(609,8634062633025789968498),(618,1080990366620311591),(625,70730241085243671794827379),(627,12618090908207934595091),(638,129208120270962),(640,15436898419),(641,15705333875),(651,3514715),(656,8634112174271495790726),(666,2332729671694228797331117286088726),(674,1117024664621220008),(697,12322906976431257542726),(701,9150580471538992431218),(710,1058472919313989746),(714,8634116682819193921703),(716,124808731189362),(718,134155586650226),(719,134154512908402),(725,136905640812658),(727,136355885293748),(729,1017933926738837618),(732,1121523315238363330),(740,432),(751,15089887040847405711394),(752,3449143),(753,3481903),(754,3514655),(764,3416349),(765,287),(766,3383583),(770,3547423),(771,14499591230488700059682),(777,1080993116205498502),(781,1117016964482875506),(784,3547439),(789,16644784221),(791,134150553231474),(792,3547447),(794,86446867058562757462065183),(798,13208332681418425950255),(804,3547457),(805,126453636186214),(807,16107323526),(813,1103511116020621519),(816,6107627552),(818,3514703),(820,11812519982),(822,3514711),(827,16644194438),(830,3514721),(834,3449191),(835,3481959),(840,3416427),(841,3481963),(842,14905419605058649391138),(844,15705358563),(847,3449203),(849,10551929453568162258970),(850,396364600662482975),(851,9187460451637516640371),(852,3948067152569081397327),(854,3416445),(859,4026925088),(860,3416411),(861,416),(862,420),(863,424),(864,8043748803866770071667),(879,1017933926604423282),(891,1058473471284658290),(895,124259109585010),(897,1121520566459342962),(913,30789479956497),(920,12765628834750780792858),(927,856725237389638826925274415130),(933,3357703786014794047517),(943,1842027227269890082),(945,3691380761),(950,3221487645),(976,193520154116128),(979,126037084249176273226006554),(980,8486488680436113793171),(981,17594266632214),(1001,1441283832623267872),(1009,71032952232058840738758770),(1028,129206509478033),(1034,30790016974870),(1037,6174670880),(1039,428),(1040,517972787932479526),(1045,118211393175687),(1051,62266394973562410019053594),(1061,8338910223695174844530),(1067,136355885252793),(1084,963870386218524806),(1089,63779392733266),(1097,100616656593031),(1102,127007553347719),(1104,486447589735653418),(1115,136349642858551),(1124,1116999370014769266),(1133,7416487435123968778406),(1136,124255217016946),(1144,1695939),(1152,1121511768352768114),(1153,1058466322915647686),(1154,118211594494102),(1155,819734300642893855),(1160,124807925784691),(1163,6174736416),(1165,481935743771099215),(1166,6107578442),(1167,175925618802717),(1168,26391433527334),(1170,190221619118106),(1171,13892198475),(1175,1085494518957400233),(1177,1080993118353457354),(1184,118761685926023),(1187,193519952330781),(1191,1080993118353580239),(1200,1277985),(1208,1121530463204606041),(1209,1116992773346951200),(1213,517973337956999210),(1215,136355885252797),(1218,3758489632),(1226,14630469665),(1231,1085496717980852429),(1239,15704342561),(1242,119857237147681),(1244,58830449360938),(1250,129207314809039),(1265,132505044304017),(1269,1040455772629557383),(1271,1044962121035997319),(1273,1966113),(1274,1040449725315375251),(1275,9150666051479267893455),(1287,972895730905047175),(1290,113261911916591),(1293,14315123789751940145186),(1296,14905419600110645796898),(1298,16711598134),(1321,1974302),(1322,30),(1329,8634112154473641828406),(1330,1121496924475826326),(1331,128657491878086),(1332,13826023471),(1350,29922832695026112912244742),(1362,13283268113553609736232),(1373,13208386729564038815782),(1376,131955220422673),(1381,14631010397),(1398,2039838),(1400,119861063303371),(1402,136353804386393),(1408,1179681),(1418,136351522848936),(1419,13355924648408021327914),(1420,119857237680279),(1425,124806650757288),(1429,7859263338288086687922),(1446,8080367507011749019670),(1447,1585317101915709472),(1458,1117019163639275559),(1460,11437373169657520111647),(1474,413),(1484,1753174),(1488,1053962173465026695),(1497,103916131229862),(1505,1441182120080048145),(1509,16107307055),(1510,16644276317),(1511,131955220938833),(1514,136353266655263),(1515,136351656902713),(1521,16107405373),(1522,1080983759416959003),(1526,8043744286519219970071),(1528,119857237680263),(1529,1441283832623333408),(1536,517964540790104090),(1549,16107814959),(1553,1245217),(1557,16107405405),(1567,16711794735),(1571,131955757875289),(1576,2031649),(1578,107212048482320),(1583,8671005662968670707846),(1590,13825064993),(1591,15435874337),(1593,203417369329699),(1600,109412029908202684592807978),(1604,11843201539279130247199),(1605,391843406298734618),(1608,6107562016),(1612,5368971293),(1618,119852136398878),(1622,16174923854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1600285cb004d 0x1724302811b0171 0x9b428082c08173 0x30604882590486) (w 0x5dc13b81a30575 0x51405b8321026a 0x30404b822d025e 0x30604880e504b6)) (q (w 0x396120826f03d5 0x91457a80a71699 0x19a41378b9901f6 0x504064807f01ca) (w 0x1401385cb005e 0x2c0416c826081cb 0xbc0f980e512c2 0x2c0435b40e5800a))) (q (q (w 0xc140728233041a 0x9c002802f03e6 0x3ee144816a81cb 0x524114411b8f52) (w 0x138c00181f3060a 0xa5406083b10236 0x6bc30d411b8b96 0x2f2090c5cb018a)) (q (w 0x4bc10781450826 0x1a64090811b0466 0x172c0728c510182 0x502060c005004e) (w 0x8b2072c02f00fe 0x14060809701f6 0x2e1433c81b481f7 0x28c4b080fb041a)))) (q (q (q (w 0x172c060809701ca 0x5aa002c005004e 0x19a013c27304fa 0x2e84118406784fa) (w 0x1ef205bc0b70126 0x3063f587d11902 0x3960de84170fa1 0x3ee05f8a6706a6)) (q (w 0x18145cc86a30f0d 0x17c008411b8b92 0x1a240db41218fde 0x27453381dd06a6) (w 0x1fbc64886610706 0x1d843ef87eb0066 0x1afc34380ff0206 0x73c3e885010422))) (q (q (w 0x3ec3c3409d8fa2 0x1404108809d1732 0x2fb204ec0050e7a 0x29c03380990946) (w 0x24435d87ab0d72 0x82c012811e80cf 0x3841f7870d07d6 0x19c3908735194a)) (q (w 0x244093821101e6 0x38c4a04025800a 0x9cc0138173001a 0x32408783c70e06) (w 0x5843ef8410801b 0xecc16b81bd076a 0x299c1f4800f06a6 0x40c2e480bf0a42))))) (q (q (q (q (w 0xfbc23f87870d46 0x18143e88c910cc2 0x1a640068b990b92 0x238407a8114801b) (w 0x3e0878127016e 0x1a64007800d0e79 0x1734002809d004a 0x3e06087ee801b)) (q (w 0x40c01981210f79 0x140410881cf01fe 0x5a012c6bf0d26 0x40c24e846707b6) (w 0xcc420b80bf01fe 0x3c0b180251732 0x1f4464884bb1582 0x181433685170d26))) (q (q (w 0x172440f86bf0f0e 0x3e280873d0422 0x5e002800d0002 0x965cc85fb0479) (w 0x1eda00bc787002e 0x104448d40278432 0x1fbc02f8b4f0976 0x9c3b087df0f7a)) (q (w 0x2fc0fc803708fe 0x19e40008b990d46 0x1e1c2e48b850c0a 0x34007873d002e) (w 0x5340be400d800a 0x3cc0e7400d801a 0x1e2401287d504f6 0x342e580050e82)))) (q (q (q (w 0x3e006809100da 0x74c64889271371 0x1f540a080e90fe2 0x70a00bc005001e) (w 0xe642ef891d087a 0xfbc0fd83e90ace 0xa341fb8bc30706 0x1bac3f886611922)) (q (w 0x1f9c3b287d50c56 0x17245c286490d56 0x3c00682a701de 0x172c3c48017000a) (w 0xa9c0778b01001a 0x4200bc00f001a 0x246c02f805b083a 0x18ac3df87f101d2))) (q (q (w 0x1d043ea86bf0d26 0xadc0dd4011800a 0x1cc448d843d07e6 0x324402f805b169e) (w 0x18ac3df87f10cc2 0x19e43ea87e70eca 0x1d0440f8517170a 0x172c0078017000a)) (q (w 0x13b4352400d801a 0x31b4354812d06b2 0x26bc63789951602 0x5c00683ff0516) (w 0x442006c005001e 0x1428080910282 0x215c57883ec801f 0x25415f81a90536)))))) (q (q (q (q (q (w 0x2fc42e688c91632 0x90c0a9805707b2 0x244007807d018a 0x55a007c00d000a) (w 0x299c290815f06a6 0x32c3f687f10156 0x14007802f0282 0x2c40bb4017801a)) (q (w 0x5c0078010804b 0x9a405686768023 0x1f406280a907b2 0x1400786990022) (w 0x1d7c35b4005801a 0x142e58196801f 0x12f46004005801a 0x3b44bf859c801b))) (q (q (w 0x5e05189608023 0x3240b5806f078d 0xbe04b864a804f 0x1e2420b80bf0379) (w 0x151202bcb990faa 0xfac294838f050e 0xfa02dc1a706e2 0x9340b540678b2a)) (q (w 0xfe182803e8133 0x10cc1d8409d817a 0xb541a582668153 0xcaa056c41f0726) (w 0x80c35840b79912 0x5c42b3823b0b8e 0x64405b82c90082 0x2f34375804f009a)))) (q (q (q (w 0x1d043f387650fe2 0x74c1048669030e 0x73403c828101de 0x324048819f078e) (w 0x89c12f4041860a 0x1043c4404d800a 0x5ac056804d1732 0x1734048850307a6)) (q (w 0x2441e64041800a 0x105c07c813e809b 0x299c1a987d50e3e 0xf1c0e687890e82) (w 0x1345cc80c9033e 0x5ac05e80410122 0x244281800507a6 0xf4c0b580650b9a))) (q (q (w 0x1734002819f078e 0x10604885030192 0x140b5833b09c5 0x6f2027c0910a06) (w 0x1efc05f8c9907ba 0x2243c482090e82 0x244281829f078e 0x13c2178b990192)) (q (w 0x173400283b1081e 0xf1a020c0910082 0x3e407040ad833e 0x8243f387650faa) (w 0x3061918778816f 0x1d040208089016d 0x140c14f83c7017a 0x32400285cd0122))))) (q (q (q (q (w 0x194132816a8083 0x1734281829f078e 0x24402080c9000a 0x5ac0e683c68083) (w 0x2c04106833d033e 0x14064804112c2 0x167a020c1270b9a 0x386218841f03b6)) (q (w 0x38e219857b03b1 0x18bc07381930e95 0xa841c5820902b6 0x299c170829d0546) (w 0x1e243ea819f030a 0x32404880ef0a2a 0x3845cc829307ce 0xaa4049874101c6))) (q (q (w 0x1402083e702d6 0x1ec0ff40e18b9a 0x1e2405f81050afe 0x5ac0088b990e82) (w 0x130c054840f084e 0x3842e680050762 0x4602080bd0122 0x2b205bc0b70e81)) (q (w 0x2f400880b70112 0x4606485cd000a 0x14076819f0429 0x26541ce89b8815b) (w 0x186c63680a909ea 0x2c040448069004e 0x4409e8961135e 0x74c04880ad017a)))) (q (q (q (w 0x4609385cd0082 0x1e1a013c00d0e65 0x25c10480271916 0x2e6402d816b0162) (w 0x244281800513ee 0x262020c01101e6 0x1a62818005012e 0x81a04cc0910022)) (q (w 0x254104847308f6 0xcec0b5808d0162 0x2442818011000a 0xcc439f40a98132) (w 0x145c04c80a91732 0x3cc020881f0bca 0x26d2020c0910022 0x25c0588209001a))) (q (q (w 0x3cc002805b02d6 0x16e1ff80910a06 0x16c18a809100d1 0x244008804107fe) (w 0x2e6441b87408083 0x69c19d83d30266 0x3cc002809702d6 0x10404885030022)) (q (w 0xf44006871080b7 0x365cc87ab017e 0x17fc35c849f0fa9 0x2e6456587890d46) (w 0x1340b580b10e82 0x44079800507a6 0x13602d80910a06 0x254565818b08e5))))))) (q (q (q (q (q (q (w 0xcec0b5808d0162 0x2442818011000a 0xc545cc406980b6 0x24402d804d00d2) (w 0x83419e816a809b 0x1344b08b010162 0x10600880050082 0x824048831900cd)) (q (w 0x5ac0fa809711c2 0x10400880f705ce 0xc643d3404d800a 0x1d0435185ff0faa) (w 0x8245658b990f12 0x5ac0fa809713ea 0x3dc079804d07ce 0x1402080110156))) (q (q (w 0x16e1198104809b 0x99419f857f0209 0x1a605c8b9880cf 0x28c04b816b00ce) (w 0x142e6801101e6 0x3dc03381f48133 0x1402085cd0022 0x5ec099837680cf)) (q (w 0x16bc2918857092e 0x2414239847908a6 0x238404a80870226 0x19c5f881151632) (w 0x1042e6801101ee 0x2952033c099000a 0x7d40d38133106e 0x13400880f701e6)))) (q (q (q (w 0x2e6400280410b9a 0x19c5cc80b900ce 0x2582026c01101e6 0x19e00282e703ea) (w 0x1ef43e88b170fe1 0x74c058884b09ea 0x2ac35f86930012 0x5c07b80670122)) (q (w 0x10402689610022 0x5c0998b00802f 0x1344b081f5034e 0x4400280f70082) (w 0x1060588612802f 0x136002838d0c25 0x19e046809508f1 0x26600280b103ed))) (q (q (w 0x7fa054c0170281 0xe3412b40ad8afe 0x5c0088097016f 0x244411840bd800a) (w 0x444105811500ce 0x1f54565849e80cf 0x19d4182819c81c3 0x8cc08a80e10212)) (q (w 0x82c0338b9904c6 0x2a405e811101e6 0x5c1c680170022 0x5c1164067800a) (w 0x1efc1e7871e81c3 0x2da071c7f10faa 0x2a405e80e30162 0x44079800500ce))))) (q (q (q (q (w 0x2644b04067802e 0x4400280a9871a 0x19c0368067002e 0x8cc3b64067802e) (w 0x4404c820901c2 0x2a40028017071a 0x1b600b80050022 0x4042cf809504ad)) (q (w 0x3840978185010a 0x19c002806d0712 0x12008c011002e 0x4600b8011071a) (w 0x6940b3813106d1 0x19e0cb8010802f 0x8c5d9814f02ed 0x149c0ae83c703a2))) (q (q (w 0x2440648503125e 0x140088067034a 0x8e00280110506 0xf8c0bc80ad04f1) (w 0x50c11580170776 0x8c06283cb01fa 0x1400881a500ce 0x5e03a816a8023)) (q (w 0x1f4423d80f90089 0x32011c73d040e 0x2b2c39e802317ca 0x1940e68209002e) (w 0x140c18783c702d6 0x32400280110122 0x4e416482ae802f 0x80448d858b02e2)))) (q (q (q (w 0x159c02f81370976 0xe744dc88a10ae6 0x1f7c3f787bd0fa2 0x199431887870ec2) (w 0x74c40f85c90e7a 0x2fc07240458122 0x2e641a9873d0182 0xf4c19d852d009e)) (q (w 0x140c0028003034e 0x7344b0404f8122 0x244281830f078e 0x5c00880c9000a) (w 0x1a200bc04f02d6 0x28c04b816b0676 0x5c07980910a06 0xd4c022404f800a))) (q (q (w 0xa040d383d30a5a 0x244281830f078e 0x3401340458192 0x82456580231732) (w 0xf1c0278045004a 0x3240488503061e 0x1400b80ab01e6 0xaf4073400d8022)) (q (w 0x942018029013e 0x4f44b08c231602 0xc3c1e38017001a 0x1404880c90a06) (w 0x5e093800d8022 0x86010810701a1 0x10412482470641 0xc82011c017001a)))))) (q (q (q (q (q (w 0x28c04b824902ea 0x5c0588256804f 0x864fa80208053 0xa41de82470491) (w 0x8c28181cb004e 0x8e00b800d000a 0x492013c09702ed 0x47c24f851f12e2)) (q (w 0x844119819d0cea 0x27d45cc82631596 0x92c09a8305009a 0x34002801104ea) (w 0x8c013802501e6 0x46c3994029802e 0x845cc8acb1802 0x9401380290a06))) (q (q (w 0x5c07980050046 0x8e05881228043 0x192411682330fa5 0x5c01080230b92) (w 0x7940314021801a 0x341c680211602 0x944b04023800a 0xe340108023002e)) (q (w 0x19a2006c005001a 0xfc1544017847e 0x3241e3819b001a 0x166404e4021800a) (w 0x2f3c023873c8047 0x9401183b0804b 0x66c010837100de 0x3241e3830f0426)))) (q (q (q (w 0x1400682ab0022 0x2cc3d54021824e 0x24042d8873d01d6 0x254043811302b6) (w 0x5c0b581f510f2 0x3dc079806b06da 0x34055853b0336 0x5e00280110426)) (q (w 0xdd4012823f11b5 0x25c48085b108e6 0x5ac04680950226 0x4410980ab01ee) (w 0x3400b80050336 0x9405180b88047 0x8c03783731732 0x3241e38213002e))) (q (q (w 0x8407980050022 0x91c0dc8174802f 0x5c002838d00c6 0x2f9405c401793e6) (w 0x7c2198b990e7a 0xa7410481ad02de 0x4400b810f02f6 0x104c10a401f801a)) (q (w 0x5ec14b801f00b6 0x340088017021e 0x1e1c162832e803f 0x10d4595873d0b92) (w 0x22405180011732 0x6b400f8095010a 0x860068011002e 0x8408a842d00d1))))) (q (q (q (q (w 0x6b400f80f3012a 0x7e0068011002e 0x258461180890549 0x5c04285ab003e) (w 0x442e58011001a 0x69400c826a801b 0x160028011001a 0x178415683291029)) (q (w 0x63c0c1400d8d7a 0x95416382ac8023 0x1adc18b8182802f 0x5fc12786191442) (w 0x1f4449983990102 0x17402c894f1012 0x14c37385471836 0x178c3ef873d0ec2))) (q (q (w 0x12402140198d7e 0x7e01987ef0072 0x1a1c2f080170032 0x135435f86bd0bc6) (w 0x1d843ef87870fd6 0x864f980050a02 0x93c5468a210311 0xe641a980810a36)) (q (w 0x10143ea83e907d6 0x1bac00b81b108da 0x1f9c3b28b150f7e 0x174030805900a6) (w 0x14041388005031a 0x178435f86870042 0x1e243a087ed0d7a 0x1844f187be8047)))) (q (q (q (w 0x14c31e86eb06a6 0x9635f868701d2 0x9e3a080050fda 0x8e01080230f12) (w 0xfac1f7840501a9 0x8a01fc46d0053 0x15a011c0210b96 0x101423683eb06a6)) (q (w 0x24580806118da 0x8401185cb000a 0x13dc0df811c8083 0x93c34685cb0fe2) (w 0xac4159816504ba 0xffc14580bf031a 0x1af42f086bf0d0e 0x840208c6f000a))) (q (q (w 0x860108a530046 0x62011c1d3052d 0xa0428087eb031a 0x663c380050042) (w 0x7a020c38102a1 0xa040c687610fbe 0x1fac35f86870bc6 0x8400280190f0e)) (q (w 0x7e0c689208033 0x1fb4021c5cb0031 0xc5c3f38010808b 0x58c4c286b70592) (w 0x1afc2f1818d003e 0xd3a008c0050a8e 0xfc3df4047816a 0x11c546851b06a6)))))))) (q (q (q (q (q (q (q (w 0x10c0088237046a 0x174030805900a6 0x63400c80210502 0x1afc343881f0cfa) (w 0x1402286bd0bc2 0x7e011801e8023 0x4600880430e81 0x4600880430f11)) (q (w 0x4400c85cb004d 0x154c11188208047 0xfa41f5839906a6 0x1a4c50a8907080a) (w 0x298c39387830d7e 0x6400880230f0a 0x7c6374011800a 0x84008828b000a))) (q (q (w 0x17841938b688033 0x14637818d0d7a 0x7e008828b07fe 0x1d0404781ef05b9) (w 0x2cc4b08089013e 0x1b242f082b1014e 0x63411c83270d7a 0x84002801f0e72)) (q (w 0x441458009027a 0x14c37540098032 0xe6449287d48023 0x4420289c507d2) (w 0x1440f85170b96 0x3cc0028061195a 0xeba008ca530012 0x45c24383a908be)))) (q (q (q (w 0x1b04309809508e6 0x29c3fa894f0d4e 0x17943518b990f56 0x140460d80f3103e) (w 0x1cf400280110012 0x4600887870022 0xcc31e80410a31 0x63435f86870ec2)) (q (w 0x109401780f08033 0x1843dd87eb0dc6 0x7e079800500a6 0x2e6400f85cb0049) (w 0x3cc40f85e50d46 0x6400480050022 0x1a8c02c8b99003e 0x2407980610f56))) (q (q (w 0x14008881f0bca 0x2e62004c07114aa 0x1eac35180a702b2 0x462e4860500c2) (w 0x89200cc5b913ed 0xb243f381471442 0xcda00bc2b1002e 0x172430287ab0d46)) (q (w 0x18c411082b0803f 0x22dc2e489730043 0x9661f80048047 0x1d02013c00517aa) (w 0x247a012c027004a 0x8a013ca1b058e 0x9400285b90036 0x14d43e8401b8012))))) (q (q (q (q (w 0x1d84236801b1732 0x1400880f30272 0x2401283d90a2a 0x326402382848047) (w 0x227429683ef030e 0x126403a864f06e2 0x1724318881f0bca 0x6ac20b807a805f)) (q (w 0x2f2c01780310fa2 0x445cc81390ec2 0x17401185030032 0x460048025000a) (w 0x660b880bb0401 0x26c1b08c7303cd 0x15c3ea837f08ba 0x2e6435e869f068a))) (q (q (w 0x774013876c8047 0x119c20b875503c2 0xd4c1028b9909ce 0x4e401f846d0036) (w 0x19f4324869f01e6 0x172435e801f0cda 0x240128011103e 0x14029805d00b2)) (q (w 0x1bac1df86768037 0x5c110876c804f 0x9c03c819103c6 0xe643f884bf0932) (w 0x18c434880f305d6 0x172435d801f0c42 0x2fc029805d00b2 0x1428183a31732)))) (q (q (q (w 0xf6401140178b96 0x17402c8b99017e 0x442e58515002e 0x9400d85030746) (w 0x1cf4004c0050012 0x1e1c004c00914a6 0x12004c009006a 0x1d7c147401180c2)) (q (w 0x19f411782cd0982 0x1d7c1954017903e 0xac11a8237059a 0xd7a00dc6410cf2) (w 0x2aec08e8381076e 0x13dc02e82211042 0x7e35e8685046e 0x181c135868b1549))) (q (q (w 0xc5c18982c5037e 0x1af434286b7130a 0xb142de84c08047 0x61c10e826b12f6) (w 0x1694303868b023a 0x8dc11a86bd0d0a 0x25c309402b8046 0x4c3e8402f88da)) (q (w 0x16e401780319732 0x1d841ec851500b2 0x172c01687df000a 0x7b40618c46805f) (w 0x1f44327866103d2 0x140178501129e 0x2401285cb005a 0x16e403b8030805b)))))) (q (q (q (q (q (w 0x143b087df00b2 0x942e5851507b2 0x159419a402f8012 0x220c410897b06ae) (w 0xac110821f003e 0x1fbc3f580330046 0x1d843ef805900ba 0xbc2e583d9000a)) (q (w 0x7e0168009004a 0xb4410b40238b9a 0x7a433b402b800a 0x1e843ea402d800a) (w 0xf54018c47b005f 0xce40f867d083e 0xafc161809704dd 0x36c168808b00fe))) (q (q (w 0x36201fc3ad0c6a 0x105c600847d0706 0x1f54315802f1036 0x814017c81f0cfa) (w 0x1a7c0198b99007e 0xf6440f86bd0bca 0x15f448140338a8e 0xdc44f7804b0302)) (q (w 0x5a401840338066 0x19f40198503083e 0x25c33b4031903e 0x1d94009402b8056) (w 0x207c28b84170742 0x14543f887c90faa 0xac35e869f040a 0x140c4f583d90062)))) (q (q (q (w 0x8c00f80090066 0x124c0c04013804a 0x317a016c02d141e 0xbc3e440318096) (w 0xc435e869f040a 0x151c280899f005a 0x941ec801f0026 0x19da011c0230012)) (q (w 0x4c00281e9070e 0xb60048025003e 0x18ac3ea81950195 0x12c015804b0f92) (w 0x240098023005a 0x1cf4004c01f004a 0x27cc004c00914a6 0x294c0a680088027))) (q (q (w 0xeb416a40098026 0x24008807c8027 0x1bec1658778803f 0x9609d85c88047) (w 0xae4c2823500a1 0x1de2016c01f0e79 0xbe00886fb0ec6 0x1d3c3bc822100a1)) (q (w 0x172c5eb80110f72 0x2401782350002 0xb6a017cc23000a 0x2403087790046) (w 0x308c0178b99000a 0x2e1400d87628047 0x1cbc39387350e42 0x1461180230dde))))) (q (q (q (q (w 0x6c0c480168047 0x1c8439a86ef059e 0x1f40028b85003e 0x5e61180230012) (w 0x1fc06981a1078d 0x75c36f83ab0116 0x13f4066810d021e 0x14ec3f1401b8012)) (q (w 0x22c06b83c70692 0x13f409584fd021e 0xbe00480008047 0xf6403e80cf0745) (w 0x5a018c009000a 0xb2c16d40338b72 0x1e1c38480050012 0x1cf400483d900fa))) (q (q (w 0x172c00b80331732 0xfe09c81ce8067 0x1e1c38482cb063d 0x1f400080050166) (w 0xcc004801707b2 0xc400b40338b96 0x2416d80048063 0x2f5c0188b990f12)) (q (w 0x5c1ec807d0066 0xa400040318012 0xdb45c287230cf2 0x52000c009000a) (w 0x1404981ab0dfe 0x5600483d900fa 0x163404281c50601 0xc1b8884b0dee)))) (q (q (q (w 0xb6c3c44003802a 0x1401880011732 0xf6403e803317ae 0x652a8009002e) (w 0x142e480211309 0x241ec807d0f12 0x1c0437881de802b 0x1405780b5001a)) (q (w 0x8dc00a87890012 0x144c284c1046a 0x1f4019800117ae 0x1d04004801707b2) (w 0xaa000cc230066 0x143f3876516ca 0x4ec3dd400d8012 0x1400485c900c2))) (q (q (w 0x4600887be802b 0xeb4009882b0c25 0x2401280048027 0xd0c01e803a802f) (w 0x251a010c0090002 0x1f4c6158be303fa 0x19e43b08bf30fbe 0x17fc2fe85f90c82)) (q (w 0x28c50a82090d46 0x1452a801b01e6 0x5200dc0211732 0x1450a8b99017e) (w 0x173439e801b0042 0x2fc240846c802b 0x540098b990f0e 0x172c00840138e7a))))))) (q (q (q (q (q (w 0x167a00ac01314aa 0x109c32d855d0156 0x1004199857905be 0x4c00a83ad07d2) (w 0x31c30940138012 0x24062800114ca 0xad40d940158b9a 0x7c416282d31646)) (q (w 0x172c46482991126 0x2400981d5002a 0x9cc30940138002 0x5600484fd003a) (w 0x11f4127869501bd 0x26c16482c708fe 0x145c282db014a 0x6e25d80bf0012))) (q (q (w 0x29543e887610fbe 0x2400a80231732 0x1faa00ac0130f0e 0x1e1c00ec0bf002e) (w 0x1cf400a802f1732 0x1f5401f8016802b 0x543fa40218fda 0x8e2e58015805a)) (q (w 0x267c00140258022 0x13f413880250746 0x540098009000a 0x4c01087888007) (w 0x1fb2009c0230006 0x1e24010c0bf002e 0xc00980259732 0x7c01187410046)))) (q (q (q (w 0xe00a85cb0e82 0xc6288aed029a 0x2425483628007 0x8843e940138146) (w 0x1724320805d05ae 0xbc5cc80bf170a 0x562e580050012 0xd84110800f0cb1)) (q (w 0x6f43ef876105ae 0xb2401b810b00ba 0x1eac2e4847f08fa 0x240308b4d05b6) (w 0x28c08c85150932 0x240518083000a 0x172c00a80131732 0xd0c04985b2801f))) (q (q (w 0x2e62000c0090002 0x3c34c8001003a 0x651280030b96 0xc5c0b884830fa1) (w 0x1d8416b82210d6e 0xb1c2f2805d0fbe 0xb6c40f85c90592 0x240178b99017e)) (q (w 0x28942e58001000a 0x1fd4000c5cb0e7a 0x140008bd4801f 0x10cc0aa81d88027) (w 0x1bac013846b01ba 0x1402980110012 0x245a008c00f0002 0x4c20f847b0c56))))) (q (q (q (w 0x6a009c0110002 0xb5c3ea81610fce 0x17405f80090b92 0x4c5cc8bd5000a) (w 0xd40088001000a 0x9fc012400f801e 0x3c00186990012 0xb2400c40098002)) (q (w 0x5c01c81cf051a 0x1fc43ea862b001a 0x19043f387ed0eca 0x1435f85e3170a) (w 0x1aec35680211732 0x400780030012 0x43a080010f12 0x1cc000ca55003e))) (q (q (w 0x1c000c00118a2 0x1600580008007 0x193a003c00300fe 0x3152002c003000a) (w 0x1cb402a8a690142 0x400380050f3a 0x23c400040038006 0x6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h60 h61 h62 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1094 18),Z2043,Z3463⟩,⟨(R u1 Z421 1),Z1288,(R u48 Z2230 48),Z3764⟩,⟨Z632,(R Z1498 u125 125),Z2538,Z3932⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R u128 Z2905 128),Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R u7 Z1135 7),Z2091,Z3543⟩,⟨Z498,(R u82 Z1331 82),(R Z2300 u61 61),Z3848⟩,⟨Z698,(R (R Z1552 u96 96) u126 126),Z2630,(R Z3961 u79 79)⟩,⟨Z953,Z1872,(R (R Z2964 u123 123) u125 125),Z4082⟩⟩,⟨⟨Z249,Z1211,(R u34 Z2128 34),Z3614⟩,⟨Z532,(R (R Z1392 u95 95) u123 123),(R u62 Z2337 62),Z3885⟩,⟨(R u32 Z780 32),(R u34 (R Z1729 u2 2) 34),Z2696,(R (R Z3979 u60 60) u79 79)⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4114⟩⟩,⟨⟨(R u7 Z320 7),Z1259,(R Z2191 u59 59),Z3680⟩,⟨Z595,(R Z1442 u96 96),(R u63 Z2394 63),Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,(R (R Z2752 u119 119) u125 125),(R Z4009 u56 56)⟩,⟨Z1046,(R Z1979 u55 55),Z3333,(R Z4146 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),Z2056,Z3489⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2253,Z3793⟩,⟨Z640,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),(R Z3936 u56 56)⟩,⟨Z924,(R u98 Z1828 98),Z2922,(R Z4048 u60 60)⟩⟩,⟨⟨Z172,(R (R Z1176 u71 71) u95 95),Z2097,Z3559⟩,⟨Z513,Z1343,Z2320,Z3868⟩,⟨Z707,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2643 u119 119),(R Z3965 u79 79)⟩,⟨Z963,Z1881,Z2994,Z4090⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1218,(R u98 Z2145 98),Z3619⟩,⟨Z547,(R u32 Z1399 32),(R u62 (R u48 Z2343 48) 62),(R Z3897 u79 79)⟩,⟨(R u32 Z785 32),(R u98 Z1735 98),Z2707,Z3986⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4122 u60 60)⟩⟩,⟨⟨Z395,Z1265,Z2200,Z3706⟩,⟨Z613,Z1453,(R u63 Z2402 63),Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R Z2776 u56 56),Z4017⟩,⟨Z1058,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3341,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u82 Z1115 82),Z2065,Z3496⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),Z2265,Z3803⟩,⟨Z654,(R u62 Z1510 62),(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨Z937,(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z4055⟩⟩,⟨⟨Z185,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2106,Z3579⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3877⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2673 u56 56) u60 60),(R Z3970 u79 79)⟩,⟨Z970,(R Z1901 u69 69),(R u128 Z3109 128),(R Z4096 u56 56)⟩⟩,⟨⟨(R u7 Z307 7),Z1235,(R u98 Z2154 98),Z3639⟩,⟨(R Z559 u79 79),(R Z1418 u60 60),Z2364,Z3901⟩,⟨(R u48 Z795 48),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3994⟩,⟨Z1021,(R u98 Z1944 98),Z3318,(R Z4129 u56 56)⟩⟩,⟨⟨(R Z402 u71 71),Z1273,(R Z2218 u111 111),Z3735⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R (R u48 Z2459 48) u64 64),Z3920⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,(R Z2800 u126 126),(R Z4032 u60 60)⟩,⟨(R Z1074 u69 69),(R u48 Z2013 48),Z3439,(R Z4160 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1126,Z2077,Z3521⟩,⟨Z455,(R u82 Z1323 82),Z2276,Z3823⟩,⟨Z671,(R u62 (R u32 Z1516 32) 62),(R (R Z2616 u55 55) u59 59),Z3951⟩,⟨Z949,Z1852,Z2958,(R Z4061 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1190 32),Z2115,Z3593⟩,⟨Z528,Z1375,(R u48 Z2331 48),Z3881⟩,⟨(R u7 Z735 7),(R u98 (R u65 Z1689 65) 98),Z2681,(R Z3975 u79 79)⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R u128 Z3116 128),Z4106⟩⟩,⟨⟨(R u7 Z314 7),Z1247,(R u98 Z2163 98),Z3651⟩,⟨(R Z564 u79 79),Z1429,(R (R Z2381 u112 112) u126 126),Z3906⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1763,(R (R Z2748 u119 119) u125 125),Z4003⟩,⟨Z1038,Z1958,Z3324,Z4142⟩⟩,⟨⟨Z406,Z1282,(R (R Z2222 u111 111) u123 123),Z3758⟩,⟨Z622,Z1490,Z2511,Z3927⟩,⟨(R u82 Z906 82),Z1796,(R u128 Z2899 128),Z4038⟩,⟨(R u18 Z1083 18),(R u48 Z2029 48),Z3452,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1100,Z2044,Z3465⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),(R u48 Z2236 48),Z3774⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),Z2539,Z3933⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R Z2908 u119 119),Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R u7 Z1141 7),Z2093,Z3545⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R Z2302 u61 61),Z3854⟩,⟨Z700,(R u32 Z1617 32),Z2636,(R Z3962 u79 79)⟩,⟨Z960,Z1874,Z2965,Z4083⟩⟩,⟨⟨Z261,Z1212,(R u34 Z2131 34),Z3615⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),(R u62 Z2339 62),Z3886⟩,⟨(R u48 Z781 48),(R u98 Z1730 98),Z2697,Z3983⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4116⟩⟩,⟨⟨(R u7 Z323 7),Z1260,(R Z2193 u59 59),Z3684⟩,⟨Z597,(R Z1446 u96 96),(R u63 Z2396 63),Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,Z2753,(R Z4010 u56 56)⟩,⟨Z1048,Z1985,Z3335,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1109 82),(R Z2058 u112 112),Z3491⟩,⟨(R u65 Z441 65),(R u18 Z1302 18),Z2257,Z3794⟩,⟨Z643,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),(R Z3938 u60 60)⟩,⟨Z934,(R u98 Z1829 98),Z2932,Z4052⟩⟩,⟨⟨Z175,(R (R Z1177 u95 95) u119 119),Z2100,Z3560⟩,⟨Z516,Z1344,(R (R Z2323 u111 111) u125 125),Z3873⟩,⟨Z710,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨Z964,Z1886,Z2995,Z4092⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1224,(R u98 Z2148 98),Z3620⟩,⟨Z548,(R u32 Z1400 32),(R u48 Z2344 48),Z3898⟩,⟨(R u48 Z786 48),(R u98 Z1736 98),Z2719,Z3990⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u128 (R u127 Z3295 127) 128),Z4125⟩⟩,⟨⟨Z399,Z1267,Z2205,Z3719⟩,⟨Z614,Z1464,(R u48 Z2446 48),(R Z3916 u60 60)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2782,Z4022⟩,⟨Z1064,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3385,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1119 82),Z2067,Z3498⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2269,Z3806⟩,⟨Z663,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨Z940,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4058⟩⟩,⟨⟨(R Z190 u66 66),Z1182,Z2109,Z3582⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3878⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2678,(R Z3971 u79 79)⟩,⟨(R u18 Z971 18),(R Z1903 u69 69),(R u128 Z3110 128),(R Z4099 u60 60)⟩⟩,⟨⟨(R u7 Z308 7),Z1236,(R u98 Z2157 98),Z3641⟩,⟨(R Z560 u79 79),Z1423,(R (R Z2376 u112 112) u126 126),Z3902⟩,⟨(R u48 (R u32 Z796 32) 48),Z1746,(R (R Z2726 u55 55) u61 61),Z3996⟩,⟨Z1023,(R u98 Z1948 98),Z3319,Z4130⟩⟩,⟨⟨(R Z403 u71 71),Z1274,(R (R Z2219 u111 111) u123 123),Z3739⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R (R u48 Z2460 48) u64 64),Z3921⟩,⟨(R u82 Z901 82),Z1792,(R Z2801 u126 126),Z4034⟩,⟨(R Z1075 u69 69),(R u48 Z2016 48),Z3445,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1129,Z2080,Z3524⟩,⟨Z486,(R u82 Z1325 82),Z2283,Z3830⟩,⟨Z690,Z1532,(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨Z950,Z1854,(R (R Z2959 u123 123) u125 125),(R Z4063 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1196 32),Z2116,Z3595⟩,⟨Z529,(R Z1388 u95 95),(R u62 (R u48 Z2332 48) 62),Z3882⟩,⟨(R Z747 u31 31),(R u98 (R u65 Z1692 65) 98),Z2682,(R Z3976 u79 79)⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),(R Z3121 u123 123),Z4108⟩⟩,⟨⟨(R u7 Z315 7),Z1248,Z2170,Z3661⟩,⟨Z565,Z1430,(R u63 (R u48 Z2385 48) 63),Z3907⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1764,(R Z2749 u119 119),Z4005⟩,⟨Z1039,(R u7 Z1962 7),Z3325,Z4143⟩⟩,⟨⟨(R u1 Z408 1),Z1283,Z2223,Z3759⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2513,Z3928⟩,⟨(R u82 Z907 82),Z1799,(R u128 Z2900 128),Z4039⟩,⟨(R u18 Z1087 18),(R Z2034 u56 56),Z3456,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1103 82),Z2047,Z3467⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),(R u48 Z2241 48),Z3787⟩,⟨Z634,Z1500,(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2912,Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),Z2094,Z3546⟩,⟨(R Z510 u66 66),Z1337,Z2307,Z3861⟩,⟨Z704,(R u32 Z1618 32),(R (R Z2641 u119 119) u123 123),(R Z3963 u79 79)⟩,⟨Z961,Z1875,(R u62 Z2972 62),Z4084⟩⟩,⟨⟨Z287,Z1214,(R u34 Z2132 34),Z3616⟩,⟨Z542,Z1394,(R u62 (R u48 Z2341 48) 62),Z3895⟩,⟨(R u32 Z783 32),(R u98 Z1731 98),Z2699,Z3984⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4117⟩⟩,⟨⟨Z353,Z1262,(R Z2195 u59 59),Z3686⟩,⟨Z607,Z1447,(R u63 Z2398 63),Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,(R u62 Z2761 62),(R Z4013 u60 60)⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z3337,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u82 Z1113 82),(R Z2063 u112 112),Z3493⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2258,Z3799⟩,⟨Z650,(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2577 82) 98),(R Z3940 u79 79)⟩,⟨Z935,(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),Z4053⟩⟩,⟨⟨Z176,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2102,Z3572⟩,⟨Z517,(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3874⟩,⟨Z713,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),(R Z3968 u79 79)⟩,⟨Z966,Z1892,(R Z3016 u126 126),Z4094⟩⟩,⟨⟨(R u7 Z302 7),Z1227,(R u98 Z2151 98),Z3632⟩,⟨Z554,(R u32 Z1406 32),(R u62 (R u48 Z2345 48) 62),Z3899⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3992⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z4126⟩⟩,⟨⟨(R Z400 u71 71),Z1268,Z2211,Z3722⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R u48 Z2453 48),Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z2783,Z4024⟩,⟨(R Z1070 u69 69),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3397,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1120 82),Z2070,Z3505⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),(R Z2270 u112 112),Z3813⟩,⟨(R (R Z666 u69 69) u79 79),(R u32 Z1514 32),Z2594,Z3948⟩,⟨Z941,(R u98 Z1840 98),Z2946,Z4059⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u32 Z1184 32),Z2112,Z3589⟩,⟨Z524,Z1369,Z2329,Z3879⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2679,(R Z3973 u79 79)⟩,⟨(R u18 Z972 18),Z1905,(R u128 Z3114 128),(R Z4100 u60 60)⟩⟩,⟨⟨(R u7 Z309 7),Z1239,(R u98 Z2160 98),Z3642⟩,⟨(R Z561 u79 79),Z1424,(R (R Z2378 u112 112) u126 126),Z3904⟩,⟨(R u48 (R u32 Z797 32) 48),Z1751,Z2745,Z3997⟩,⟨Z1027,(R u98 Z1949 98),Z3321,(R Z4131 u60 60)⟩⟩,⟨⟨(R Z404 u71 71),Z1277,(R Z2220 u123 123),Z3741⟩,⟨Z619,Z1478,Z2488,Z3923⟩,⟨(R u82 Z902 82),Z1794,(R Z2804 u126 126),Z4036⟩,⟨Z1076,(R u48 Z2020 48),Z3446,(R (R Z4163 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1130,Z2083,Z3531⟩,⟨Z489,(R u82 Z1328 82),(R Z2297 u61 61),Z3835⟩,⟨Z694,Z1534,Z2623,(R Z3957 u56 56)⟩,⟨Z951,Z1866,(R (R Z2960 u123 123) u125 125),Z4080⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1199 32),(R u34 Z2119 34),Z3596⟩,⟨Z530,(R (R Z1389 u95 95) u123 123),(R u48 Z2333 48),Z3883⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),Z2694,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u18 Z984 18),(R u34 Z1912 34),(R u62 Z3195 62),(R Z4110 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z1251,Z2172,Z3665⟩,⟨Z588,Z1436,(R u63 (R u48 Z2390 48) 63),Z3908⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1766,(R (R Z2750 u119 119) u125 125),Z4006⟩,⟨Z1043,(R u7 Z1965 7),Z3327,Z4144⟩⟩,⟨⟨(R u1 Z411 1),Z1285,(R u48 Z2224 48),Z3762⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2525,Z3929⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R u128 Z2902 128),Z4040⟩,⟨(R u18 Z1088 18),Z2040,Z3460,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u82 Z1107 82),Z2053,Z3488⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),Z2252,Z3789⟩,⟨Z639,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨Z917,(R u98 Z1827 98),Z2921,(R Z4046 u56 56)⟩⟩,⟨⟨(R Z139 u71 71),Z1156,Z2096,Z3553⟩,⟨Z512,Z1341,Z2311,Z3866⟩,⟨Z705,(R u32 Z1623 32),(R (R Z2642 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨Z962,Z1880,(R Z2989 u60 60),Z4089⟩⟩,⟨⟨Z288,Z1215,(R u34 Z2137 34),Z3618⟩,⟨Z546,(R u32 Z1395 32),(R u48 Z2342 48),Z3896⟩,⟨(R u48 Z784 48),(R u98 Z1732 98),Z2700,Z3985⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4120 u56 56)⟩⟩,⟨⟨Z379,Z1264,(R Z2196 u59 59),Z3691⟩,⟨Z612,Z1452,(R u63 Z2401 63),(R Z3914 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,(R u62 Z2762 62),(R Z4014 u60 60)⟩,⟨Z1053,(R (R Z2006 u71 71) u111 111),Z3339,(R Z4149 u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),Z2064,Z3495⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),Z2259,Z3800⟩,⟨Z651,(R u62 Z1509 62),(R u98 (R u82 Z2583 82) 98),Z3942⟩,⟨Z936,(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z4054⟩⟩,⟨⟨Z184,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2103,Z3575⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3875⟩,⟨Z718,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2647,(R Z3969 u79 79)⟩,⟨Z967,(R Z1900 u69 69),(R Z3017 u126 126),(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1234 u96 96),(R u98 Z2152 98),Z3635⟩,⟨Z558,(R u32 Z1411 32),Z2362,Z3900⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3993⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3317,Z4127⟩⟩,⟨⟨(R Z401 u71 71),Z1271,(R (R Z2217 u111 111) u123 123),Z3733⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R (R u48 Z2458 48) u64 64),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2789,(R Z4030 u56 56)⟩,⟨(R Z1072 u69 69),Z2011,Z3434,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1121 82),Z2076,Z3517⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),(R Z2275 u112 112),Z3816⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 (R u32 Z1515 32) 62),(R (R Z2615 u55 55) u59 59),Z3950⟩,⟨Z948,Z1850,Z2948,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1187 32),Z2114,Z3591⟩,⟨Z525,Z1370,(R u48 Z2330 48),Z3880⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2680,(R Z3974 u79 79)⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R u128 Z3115 128),Z4104⟩⟩,⟨⟨(R u7 Z310 7),Z1242,(R u98 Z2161 98),Z3644⟩,⟨(R Z563 u79 79),Z1428,(R (R Z2379 u112 112) u126 126),Z3905⟩,⟨Z814,Z1754,(R (R Z2747 u119 119) u125 125),Z3998⟩,⟨Z1032,(R u98 Z1950 98),Z3323,Z4141⟩⟩,⟨⟨Z405,Z1280,(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨Z621,Z1481,Z2499,Z3924⟩,⟨(R u82 Z903 82),Z1795,(R Z2805 u126 126),Z4037⟩,⟨(R u18 Z1077 18),(R u48 Z2026 48),Z3449,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u7 Z1132 7),Z2089,Z3540⟩,⟨Z497,(R u82 Z1329 82),(R Z2299 u61 61),Z3837⟩,⟨Z695,(R (R Z1548 u96 96) u126 126),Z2624,(R Z3959 u60 60)⟩,⟨Z952,Z1867,(R (R Z2961 u123 123) u125 125),Z4081⟩⟩,⟨⟨(R u1 Z212 1),(R Z1205 u56 56),(R u34 Z2122 34),Z3613⟩,⟨Z531,(R (R Z1390 u95 95) u123 123),(R u62 Z2335 62),Z3884⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),Z2695,(R Z3978 u79 79)⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R u62 Z3196 62),(R Z4112 u60 60)⟩⟩,⟨⟨(R u7 Z318 7),Z1256,Z2174,Z3670⟩,⟨Z590,Z1440,(R u63 (R u48 Z2392 48) 63),Z3910⟩,⟨Z830,Z1768,(R Z2751 u125 125),Z4008⟩,⟨Z1044,(R u7 Z1971 7),Z3328,(R Z4145 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1286,(R u48 Z2228 48),Z3763⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2537,Z3930⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R u128 Z2903 128),Z4042⟩,⟨(R u18 Z1089 18),Z2041,Z3462,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
